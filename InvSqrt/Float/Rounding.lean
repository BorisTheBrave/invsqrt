import InvSqrt.Float.Rounding.Zpow
import InvSqrt.Float.Rounding.Shift
import InvSqrt.Float.Rounding.RoundWithAccuracy
import InvSqrt.Float.Rounding.RelErr
import InvSqrt.Float.Rounding.ValueSpec
import InvSqrt.Float.Rounding.MulSub
import InvSqrt.Float.Rounding.Pack
import InvSqrt.Float.Rounding.Lift
import InvSqrt.Float.Rounding.Subnormal

/-!
# Rounding-error bounds for the `binary64` model

We prove that `Float.Model`'s `roundWithAccuracy`, `round`, `normalize`, `mul` and `sub` are
round-to-nearest on the normal range, and derive the standard relative error bound

  `|fl(x) - x| ≤ 2^(-53) · |x|`

(stated as `RelErr x (fl x) := 2^53 · |fl x - x| ≤ |x|`), plus the half-ulp absolute bound, for
`Float.Model` and `Float` multiplication and subtraction whose exact result lies in the normal
range `[2^(-1022), 2^1023)`.

This file only re-exports the development, which is organised as follows:

* `InvSqrt.Float.Rounding.Zpow`: powers of two in `ℚ`; `Rat.abs` versus `|·|`.
* `InvSqrt.Float.Rounding.Shift`: semantics of shifting an exact mantissa (`ShiftSpec`) and of
  rounding to nearest even (`roundedMantissa_spec`).
* `InvSqrt.Float.Rounding.RoundWithAccuracy`: integer-level specification of `roundWithAccuracy`
  (`ExactRounding`, `roundWithAccuracy_exact_spec`).
* `InvSqrt.Float.Rounding.RelErr`: the value-level predicates `RoundedNormal` and `RelErr`.
* `InvSqrt.Float.Rounding.ValueSpec`: value-level specifications of `roundWithAccuracy`, `round` and
  `normalize`.
* `InvSqrt.Float.Rounding.MulSub`: `mul_finite_spec`, `sub_finite_spec` on `UnpackedFloat`.
* `InvSqrt.Float.Rounding.Pack`: `unpack ∘ pack` on normal floats; `Float.Model.toRat_mul`,
  `Float.Model.toRat_sub`.
* `InvSqrt.Float.Rounding.Lift`: `Float.toRat_mul`, `Float.toRat_sub`, `Float.isPosNormal_unpack`.
* `InvSqrt.Float.Rounding.Subnormal`: rounding into the top subnormal binade
  `[2^(-1023), 2^(-1022))`;
  `Float.toRat_mul_subnormal`.

## Main results

* `Float.toRat_mul`, `Float.toRat_sub`: if the inputs are finite (normal, for `mul`) and the
  exact result lies in the normal range, the `Float` result is normal, its value satisfies
  `RoundedNormal`, and it is within relative error `2^(-53)` (`RelErr`) of the exact result.
* `Float.isPosNormal_unpack`: the unpacked form of a positive normal `Float`.
* `Float.toRat_mul_subnormal`: if the exact product lies in `[2^(-1023), 2^(-1022))`, the
  `Float` result is `m' · 2^(-1074)` with `2^51 ≤ m' ≤ 2^52`, within half a subnormal ulp
  `2^(-1075)` of the exact product (hence within relative error `2^(-52)`).
-/
