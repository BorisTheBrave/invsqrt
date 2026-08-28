import Init.Data.Float
import Init.Data.Rat

/-!
# The fast inverse square root: definitions

This file defines the "Carmack" (Quake III) fast inverse square root for IEEE `binary64`
(`Float`), using the 64-bit magic constant `0x5FE6EB50C7B537A9` [Robertson 2012], together
with the exact rational semantics of `Float` needed to state its correctness.

## Main definitions

* `Float.rsqrtMagic`: the magic constant.
* `Float.rsqrtGuess x`: the bit hack `ofBits (rsqrtMagic - (toBits x >>> 1))`.
* `Float.rsqrtNewton x y`: one Newton–Raphson step `y * (1.5 - 0.5 * x * y * y)`.
* `Float.rsqrt x n`: the guess followed by `n` Newton steps (default `1`).
* `Float.IsPosNormal x`: `x` is a positive normal number.
* `Float.Model.UnpackedFloat.toRat`, `Float.Model.toRat`, `Float.toRat`: the exact rational
  value of a float (with junk value `0` on `NaN` and `±∞`).

## References

* [Chris Lomont, *Fast Inverse Square Root*, 2003]
* [Matthew Robertson, *A Brief History of InvSqrt*, 2012] (source of the 64-bit constant)
-/

namespace Float

/-- The 64-bit magic constant for the fast inverse square root. -/
def rsqrtMagic : UInt64 := 0x5FE6EB50C7B537A9

/-- The initial guess of the fast inverse square root: the bit pattern of `x`, shifted right by
one, subtracted from `rsqrtMagic`, and reinterpreted as a `Float`. -/
def rsqrtGuess (x : Float) : Float :=
  Float.ofBits (rsqrtMagic - (x.toBits >>> 1))

/-- One Newton–Raphson step for `1/√x` starting from the approximation `y`:
`y * (3/2 - x/2 * y * y)`. -/
def rsqrtNewton (x y : Float) : Float :=
  y * (1.5 - 0.5 * x * y * y)

/-- The fast inverse square root: the bit-hack guess followed by `n` Newton steps
(one by default, as in Quake III). -/
def rsqrt (x : Float) (n : Nat := 1) : Float :=
  n.repeat (rsqrtNewton x) (rsqrtGuess x)

/-- A `Float` is a *positive normal* number if its sign bit is clear and its biased exponent
field lies in `[1, 2046]`, i.e. it is neither `±0`, subnormal, `±∞`, `NaN`, nor negative. -/
def IsPosNormal (x : Float) : Prop :=
  (1 : UInt64) ≤ x.toBits >>> 52 ∧ x.toBits >>> 52 ≤ (2046 : UInt64)

instance : DecidablePred IsPosNormal := fun _ => inferInstanceAs (Decidable (_ ∧ _))

end Float

namespace Float.Model

namespace UnpackedFloat

/-- The exact rational value of an unpacked float, with junk value `0` on `NaN` and `±∞`. -/
def toRat : UnpackedFloat → Rat
  | .finite s m e _ => (s.apply m : Rat) * 2 ^ e
  | _ => 0

@[simp] theorem toRat_finite (s m e h) :
    toRat (.finite s m e h) = (s.apply m : Rat) * 2 ^ e := rfl

@[simp] theorem toRat_zero (s) : toRat (.zero s) = 0 := rfl

@[simp] theorem toRat_infinity (s) : toRat (.infinity s) = 0 := rfl

@[simp] theorem toRat_notANumber : toRat .notANumber = 0 := rfl

end UnpackedFloat

/-- The exact rational value of a `Float.Model`, with junk value `0` on `NaN` and `±∞`. -/
def toRat (f : Float.Model) : Rat := f.unpack.toRat

end Float.Model

/-- The exact rational value of a `Float`, with junk value `0` on `NaN` and `±∞`. -/
def Float.toRat (x : Float) : Rat := x.toModel.toRat
