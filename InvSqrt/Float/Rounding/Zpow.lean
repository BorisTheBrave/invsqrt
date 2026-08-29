import Mathlib
import InvSqrt.Float.ToRat

/-!
# Powers of two in `ℚ`, and `Rat.abs`

Small lemmas about `(2 : ℚ) ^ (a : ℤ)` used throughout the rounding proofs, and the bridge
between core's `Rat.abs` (used in the *statements* of this development) and Mathlib's `|·|`
(used in the *proofs*).

## Main results

* `two_zpow_pos`, `two_zpow_add`, `two_zpow_add_natCast`, `two_zpow_le_two_zpow`,
  `lt_of_two_zpow_lt`, `natCast_two_pow`: arithmetic of `2 ^ (· : ℤ)` in `ℚ`.
* `ratAbs_eq_abs`: `q.abs = |q|`.
-/

namespace Float.Model.UnpackedFloat

/-- `2 ^ a` is positive in `ℚ` for every integer `a`. -/
theorem two_zpow_pos (a : Int) : (0 : Rat) < 2 ^ a := by positivity

/-- `2 ^ (a + b) = 2 ^ a * 2 ^ b` in `ℚ`. -/
theorem two_zpow_add (a b : Int) : (2 : Rat) ^ (a + b) = 2 ^ a * 2 ^ b :=
  zpow_add₀ (by norm_num) a b

/-- `2 ^ (a + k) = 2 ^ a * 2 ^ k` in `ℚ`, for a natural number `k`. -/
theorem two_zpow_add_natCast (a : Int) (k : Nat) : (2 : Rat) ^ (a + k) = 2 ^ a * 2 ^ k := by
  rw [two_zpow_add, zpow_natCast]

/-- `a ↦ 2 ^ a` is monotone on `ℤ`. -/
theorem two_zpow_le_two_zpow {a b : Int} (h : a ≤ b) : (2 : Rat) ^ a ≤ 2 ^ b :=
  zpow_le_zpow_right₀ (by norm_num) h

/-- `2 ^ a < 2 ^ b` in `ℚ` forces `a < b`. -/
theorem lt_of_two_zpow_lt {a b : Int} (h : (2 : Rat) ^ a < 2 ^ b) : a < b :=
  (zpow_lt_zpow_iff_right₀ (by norm_num)).mp h

/-- Casting the natural number `2 ^ n` to `ℚ`. -/
theorem natCast_two_pow (n : Nat) : ((2 ^ n : Nat) : Rat) = (2 : Rat) ^ n := by norm_cast

/-- Core's `Rat.abs` agrees with Mathlib's absolute value `|·|`. -/
theorem ratAbs_eq_abs (q : Rat) : q.abs = |q| := by
  unfold Rat.abs
  split
  · exact (abs_of_nonneg ‹_›).symm
  · exact (abs_of_neg (not_le.mp ‹_›)).symm

end Float.Model.UnpackedFloat
