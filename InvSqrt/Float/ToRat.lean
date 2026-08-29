import Mathlib.Tactic
import InvSqrt.Float.Model.Fields

/-!
# The exact value of a `Float`

`Float.toRat x : ℚ` is the exact rational value of a `Float`, defined through the logical model
`Float.Model` (`Float.toModel x |>.unpack`), with junk value `0` on `NaN` and `±∞`.

## Main definitions

* `Float.Model.UnpackedFloat.toRat`, `Float.Model.toRat`, `Float.toRat`.
-/

namespace Float.Model

namespace UnpackedFloat

/-- The exact rational value of an unpacked float, with junk value `0` on `NaN` and `±∞`. -/
def toRat : UnpackedFloat → ℚ
  | .finite s m e _ => (s.apply m : ℚ) * 2 ^ e
  | _ => 0

@[simp] theorem toRat_finite (s m e h) :
    toRat (.finite s m e h) = (s.apply m : ℚ) * 2 ^ e := rfl

@[simp] theorem toRat_zero (s) : toRat (.zero s) = 0 := rfl

@[simp] theorem toRat_infinity (s) : toRat (.infinity s) = 0 := rfl

@[simp] theorem toRat_notANumber : toRat .notANumber = 0 := rfl

end UnpackedFloat

/-- The exact rational value of a `Float.Model`, with junk value `0` on `NaN` and `±∞`. -/
def toRat (f : Float.Model) : ℚ := f.unpack.toRat

end Float.Model

namespace Float

/-- The exact rational value of a `Float`, with junk value `0` on `NaN` and `±∞`. -/
def toRat (x : Float) : ℚ := x.toModel.toRat

theorem unpack_toModel (x : Float) :
    x.toModel.unpack = Model.UnpackedFloat.unpack Model.Format.binary64 x.toBits.toBitVec := rfl

end Float
