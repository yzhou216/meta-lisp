/-
SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>

SPDX-License-Identifier: GPL-3.0-or-later
-/

/-!
# Floats

The kernel's floats are IEEE 754 binary64 values, as Lean's `Float` and Rust's `f64` are, so the
model computes their arithmetic and square roots with Lean's operations, which the compiled
model runs as the processor's.  This module adds what the interpreter does through Rust's
library and malachite, where Lean's library does something else or nothing:

- reading a literal as the nearest float, a value halfway between two floats going to the one
  whose last bit is zero, as Rust's `str::parse` does,
- converting an integer to the nearest float in the same way, and a float to its integer part,
  as malachite does,
- the IEEE 754 total order, which `%compare` uses through Rust's `f64::total_cmp`, and
- printing a float as `mlisp run` does: Rust's shortest decimal that reads back to the same
  float, as its `Debug` format gives it, always with a point.

Each works on the bits of a float with integers of arbitrary precision, so that none depends
on how a C library rounds.

Lean's floats identify all NaNs: `Float.toBits` gives every NaN the bits `0x7FF8000000000000`,
the quiet NaN without its sign bit, so the model has that one NaN.  The interpreter sees the
processor's bits, and every NaN that a kernel program makes is the processor's default NaN,
since no literal is a NaN, an operation without a result, such as `0.0 / 0.0`, gives the default
NaN, and an operation on a NaN gives that NaN back.  On AArch64 and RISC-V the default NaN is
the model's.  On x86 its sign bit is set, so there the interpreter puts a NaN in parentheses as
a constructor's field and orders it before every other float, where the model does not.
-/

namespace Model.Floats

/-- The bits of a float, the same for every NaN. -/
def bits (value : Float) : Nat :=
  value.toBits.toNat

/-- The fields of a float's bits: whether its sign bit is set, its biased exponent and its
fraction. -/
structure Parts where
  negative : Bool
  exponent : Nat
  fraction : Nat
  deriving Repr, Inhabited

def parts (value : Float) : Parts :=
  let pattern := bits value
  { negative := decide (2 ^ 63 ≤ pattern), exponent := pattern / 2 ^ 52 % 2 ^ 11,
    fraction := pattern % 2 ^ 52 }

/-- The float of a sign, a biased exponent and a fraction. -/
def ofParts (negative : Bool) (exponent fraction : Nat) : Float :=
  Float.ofBits (UInt64.ofNat ((if negative then 2 ^ 63 else 0) + exponent * 2 ^ 52 + fraction))

/-- Whether a float's sign bit is set, as it is for negative zero and the negative infinity. -/
def isSignNegative (value : Float) : Bool :=
  (parts value).negative

/-- The magnitude of a finite float as a significand and a power of two: `significand * 2 ^
power`. -/
def magnitude (parts : Parts) : Nat × Int :=
  if parts.exponent = 0 then (parts.fraction, -1074)
  else (parts.fraction + 2 ^ 52, (parts.exponent : Int) - 1075)

/-- Whether `numerator / denominator` is at least `2 ^ power`. -/
def atLeastPower (numerator denominator : Nat) (power : Int) : Bool :=
  if 0 ≤ power then decide (denominator * 2 ^ power.toNat ≤ numerator)
  else decide (denominator ≤ numerator * 2 ^ (-power).toNat)

/-- The float nearest to `numerator / denominator`, negated when `negative`.  A value halfway
between two floats goes to the one whose last bit is zero, and a value at least halfway between
the largest finite float and the next power of two gives an infinity, as IEEE 754 rounding to
nearest does.  The denominator is positive. -/
def nearest (negative : Bool) (numerator denominator : Nat) : Float :=
  if numerator = 0 then ofParts negative 0 0
  else
    -- The binary logarithm of the quotient is at most one below the difference of logarithms
    let estimate : Int := (numerator.log2 : Int) - denominator.log2
    let logarithm :=
      if atLeastPower numerator denominator estimate then estimate else estimate - 1
    -- The power of the last bit: 52 bits below the leading one, or that of subnormals
    let power := max (logarithm - 52) (-1074)
    let (scaled, divisor) :=
      if 0 ≤ power then (numerator, denominator * 2 ^ power.toNat)
      else (numerator * 2 ^ (-power).toNat, denominator)
    let quotient := scaled / divisor
    let twice := 2 * (scaled % divisor)
    let rounded :=
      if divisor < twice ∨ (twice = divisor ∧ quotient % 2 = 1) then quotient + 1 else quotient
    let (significand, power) :=
      if rounded = 2 ^ 53 then (2 ^ 52, power + 1) else (rounded, power)
    if significand < 2 ^ 52 then ofParts negative 0 significand
    else
      let exponent := power + 1075
      if 2046 < exponent then ofParts negative 2047 0
      else ofParts negative exponent.toNat (significand - 2 ^ 52)

/-- The float nearest to an integer, as malachite's conversion rounding to nearest gives it. -/
def ofInteger (value : Int) : Float :=
  nearest (value < 0) value.natAbs 1

/-- The integer part of a float, truncated toward zero, which an infinity or a NaN does not
have. -/
def truncate (value : Float) : Option Int :=
  let parts := parts value
  if parts.exponent = 2047 then none
  else
    let (significand, power) := magnitude parts
    let whole : Nat :=
      if 0 ≤ power then significand * 2 ^ power.toNat else significand / 2 ^ (-power).toNat
    some (if parts.negative then -(whole : Int) else whole)

/-- The value of decimal digits, if there is at least one and all are digits. -/
def digitsValue (digits : List Char) : Option Nat :=
  if !digits.isEmpty && digits.all Char.isDigit then
    some (digits.foldl (fun value digit => value * 10 + (digit.toNat - '0'.toNat)) 0)
  else none

/-- The exponent of a literal after its `e` or `E`, with an optional sign. -/
def exponentValue : List Char → Option Int
  | '-' :: digits => (digitsValue digits).map fun value => -(value : Int)
  | '+' :: digits => (digitsValue digits).map Int.ofNat
  | digits => (digitsValue digits).map Int.ofNat

/-- The float that a decimal value `significand * 10 ^ exponent` rounds to, negated when
`negative`.  A value of more than 310 digits before the point is an infinity and one below
`10 ^ -330` is zero, so the computation stays small whatever the exponent. -/
def ofDecimal (negative : Bool) (significand : Nat) (exponent : Int) : Float :=
  let size : Int := (Nat.toDigits 10 significand).length
  if significand = 0 then ofParts negative 0 0
  else if 310 < exponent + size then ofParts negative 2047 0
  else if exponent + size < -330 then ofParts negative 0 0
  else if 0 ≤ exponent then nearest negative (significand * 10 ^ exponent.toNat) 1
  else nearest negative significand (10 ^ (-exponent).toNat)

/-- The float that a literal denotes: `digits "." digits`, then optionally `e` or `E`, a sign
and digits, as the kernel's grammar writes it, with a `-` in front for a negative float, as
`mlisp expand` prints one.  Nothing for any other spelling. -/
def ofLiteral (spelling : String) : Option Float :=
  let (negative, characters) := match spelling.toList with
    | '-' :: rest => (true, rest)
    | rest => (false, rest)
  let whole := characters.takeWhile Char.isDigit
  match characters.drop whole.length with
  | '.' :: afterPoint =>
    let fraction := afterPoint.takeWhile Char.isDigit
    let exponent : Option Int :=
      match afterPoint.drop fraction.length with
      | [] => some 0
      | marker :: rest => if marker == 'e' || marker == 'E' then exponentValue rest else none
    match digitsValue whole, digitsValue fraction, exponent with
    | some _, some _, some exponent =>
      (digitsValue (whole ++ fraction)).map fun significand =>
        ofDecimal negative significand (exponent - fraction.length)
    | _, _, _ => none
  | _ => none

/-- The key of a float in the IEEE 754 total order: its bits as an integer, with the order of
those with the sign bit set reversed below the others, as Rust's `f64::total_cmp` computes it.
Negative NaNs come first, then the negative infinity, the negative numbers, negative zero,
positive zero, the positive numbers, the infinity, and positive NaNs. -/
def orderKey (value : Float) : Int :=
  let pattern := bits value
  if 2 ^ 63 ≤ pattern then -((pattern - 2 ^ 63 : Nat) : Int) - 1 else pattern

/-- The IEEE 754 total order, in which two floats are the same only when their bits are. -/
def totalCompare (left right : Float) : Ordering :=
  Ord.compare (orderKey left) (orderKey right)

/-- The shortest decimal digits of a positive finite float, as Rust's `flt2dec` computes them
by the Dragon4 algorithm of Steele and White: the fewest digits whose value lies in the interval
of the reals that read back to the float, rounded down or up, whichever lies in the interval,
the closer when both do, and up when they are as close.  The digits `d` and the exponent `k`
stand for `0.d * 10 ^ k`.

As in Rust's decoder, a normal float whose significand is a power of two has a lower neighbor
half as far as the upper one, and the interval includes its ends when the significand is even,
which a subnormal's doubled significand always is. -/
def shortest (parts : Parts) : List Nat × Int :=
  let (significand, power) := magnitude parts
  -- The float and its distances to the ends of its interval, in units of `2 ^ power`
  let (value, lower, upper, power, inclusive) :=
    if parts.exponent = 0 then (2 * significand, 1, 1, power - 1, true)
    else if significand = 2 ^ 52 then (4 * significand, 1, 2, power - 2, true)
    else (2 * significand, 1, 1, power - 1, decide (significand % 2 = 0))
  -- The same over a common denominator `scale`
  let (value, lower, upper, scale) :=
    if 0 ≤ power then
      (value * 2 ^ power.toNat, lower * 2 ^ power.toNat, upper * 2 ^ power.toNat, 1)
    else (value, lower, upper, 2 ^ (-power).toNat)
  -- Whether `left` is below `right`, or at most `right` when the interval includes its ends
  let below (left right : Nat) : Bool :=
    if inclusive then decide (left ≤ right) else decide (left < right)
  -- The multiplier of the numerators and of the denominator that divide by `10 ^ exponent`
  let tenths (exponent : Int) : Nat × Nat :=
    if 0 ≤ exponent then (1, 10 ^ exponent.toNat) else (10 ^ (-exponent).toNat, 1)
  -- Whether `10 ^ exponent` is below the upper end of the interval
  let tooSmall (exponent : Int) : Bool :=
    let (multiplier, divisor) := tenths exponent
    below (scale * divisor) ((value + upper) * multiplier)
  -- The least exponent that is not too small, searched upward from three below an estimate
  -- from the binary logarithm, which is at most two away from it
  let rec least (exponent : Int) : Nat → Int
    | 0 => exponent
    | steps + 1 => if tooSmall exponent then least (exponent + 1) steps else exponent
  let logarithm : Int := ((value + upper).log2 : Int) - scale.log2
  let exponent := least (logarithm * 1292913986 / 2 ^ 32 - 3) 12
  -- Digits from the position `10 ^ (exponent - 1)` on
  let (multiplier, divisor) := tenths (exponent - 1)
  let scale := scale * divisor
  -- One digit at a time, last first, until the digits round down or up into the interval:
  -- the digits, the remainder, and whether rounding down and rounding up land in it
  let rec generate (remaining lower upper : Nat) (digits : List Nat) (steps : Nat) :
      List Nat × Nat × Bool × Bool :=
    let digits := remaining / scale :: digits
    let remaining := remaining % scale
    let down := below remaining lower
    let up := below scale (remaining + upper)
    match steps with
    | 0 => (digits, remaining, down, up)
    | steps + 1 =>
      if down || up then (digits, remaining, down, up)
      else generate (remaining * 10) (lower * 10) (upper * 10) digits steps
  let (reversed, remaining, down, up) :=
    generate (value * multiplier) (lower * multiplier) (upper * multiplier) [] 30
  -- Rounding up adds one to the last digit, carrying through nines; digits that are all nines
  -- become a one and as many zeros, at the next exponent
  let rec carry : List Nat → List Nat × Bool
    | [] => ([1], true)
    | 9 :: rest =>
      let (rest, overflow) := carry rest
      (0 :: rest, overflow)
    | digit :: rest => ((digit + 1) :: rest, false)
  if up && (!down || scale ≤ 2 * remaining) then
    match carry reversed with
    | (digits, false) => (digits.reverse, exponent)
    | (digits, true) => (digits.reverse, exponent + 1)
  else (reversed.reverse, exponent)

/-- Decimal digits as text. -/
def digitText (digits : List Nat) : String :=
  String.ofList (digits.map fun digit => Char.ofNat ('0'.toNat + digit))

/-- Digits `d` for `0.d * 10 ^ exponent` in positional notation, with at least one digit after
the point. -/
def positional (digits : List Nat) (exponent : Int) : String :=
  if exponent ≤ 0 then
    "0." ++ String.ofList (List.replicate (-exponent).toNat '0') ++ digitText digits
  else if exponent.toNat < digits.length then
    digitText (digits.take exponent.toNat) ++ "." ++ digitText (digits.drop exponent.toNat)
  else
    digitText digits ++ String.ofList (List.replicate (exponent.toNat - digits.length) '0') ++ ".0"

/-- Digits `d` for `0.d * 10 ^ exponent` in scientific notation, with a point after the first
digit. -/
def scientific (digits : List Nat) (exponent : Int) : String :=
  let rest := match digits.drop 1 with
    | [] => "0"
    | rest => digitText rest
  digitText (digits.take 1) ++ "." ++ rest ++ "e" ++ toString (exponent - 1)

/-- The least magnitude that Rust prints in positional notation, the float nearest to
`0.0001`. -/
def positionalFrom : Float := nearest false 1 10000

/-- The least magnitude from which Rust prints in scientific notation again, `10 ^ 16`. -/
def positionalBelow : Float := nearest false (10 ^ 16) 1

/-- A float in literal notation, as `mlisp run` and `%float.toString` print it: the shortest
digits that read back to the float, in positional notation from `0.0001` up to `10 ^ 16` and in
scientific notation outside, always with a point, and `inf`, `-inf` and `NaN` for the values
that have no digits, as Rust's `Debug` format prints them.  The sign of negative zero shows,
and that of a NaN does not. -/
def literal (value : Float) : String :=
  let parts := parts value
  let sign := if parts.negative then "-" else ""
  if parts.exponent = 2047 then
    if parts.fraction = 0 then sign ++ "inf" else "NaN"
  else if parts.exponent = 0 ∧ parts.fraction = 0 then sign ++ "0.0"
  else
    let (digits, exponent) := shortest parts
    -- Positive floats are ordered as their bits are
    let absolute := bits value % 2 ^ 63
    if absolute < bits positionalFrom || bits positionalBelow ≤ absolute then
      sign ++ scientific digits exponent
    else sign ++ positional digits exponent

/-- A literal read and printed again. -/
def reprinted (spelling : String) : Option String :=
  (ofLiteral spelling).map literal

#guard reprinted "1.0" == some "1.0"
#guard reprinted "100.0" == some "100.0"
#guard reprinted "0.30000000000000004" == some "0.30000000000000004"
#guard reprinted "0.00001" == some "1.0e-5"
#guard reprinted "12345678901234567.0" == some "1.2345678901234568e16"
#guard reprinted "1.0e23" == some "1.0e23"
#guard reprinted "-2.5E-3" == some "-0.0025"
#guard reprinted "5.0e-324" == some "5.0e-324"
#guard reprinted "2.0e-324" == some "0.0"
#guard reprinted "1.7976931348623158e308" == some "1.7976931348623157e308"
#guard reprinted "1.0e400" == some "inf"
#guard reprinted "1e10" == none
#guard reprinted "1." == none
#guard literal (ofParts true 0 0) == "-0.0"
#guard literal (ofParts true 2047 0) == "-inf"
#guard literal (ofParts false 2047 1) == "NaN"
#guard literal (ofInteger 9007199254740993) == "9007199254740992.0"
#guard literal (ofInteger 9007199254740995) == "9007199254740996.0"
#guard literal (ofInteger (2 ^ 1024 - 2 ^ 970)) == "inf"
#guard literal (ofInteger (2 ^ 1024 - 2 ^ 970 - 1)) == "1.7976931348623157e308"
#guard (ofLiteral "-2.5").bind truncate == some (-2)
#guard (ofLiteral "1.0e20").bind truncate == some 100000000000000000000
#guard truncate (ofParts false 2047 0) == none
#guard totalCompare (ofParts true 0 0) (ofParts false 0 0) == .lt
#guard totalCompare (ofParts false 2047 0) (ofParts false 2047 1) == .lt
#guard totalCompare (ofParts true 2047 0) (ofParts true 2046 0) == .lt

end Model.Floats
