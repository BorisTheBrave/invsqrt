import Mathlib.Tactic

/-!
# Rational arithmetic helpers

Transporting integer bounds `L · 2^s ≤ D · X · Y² ≤ U · 2^s` to bounds on the rational number
`(X · 2^ex) · (Y · 2^ey)²` when `ex + 2 · ey = -s`.

## Main results

* `InvSqrt.bounds_of_nat_bounds`: the transport lemma.
-/

namespace InvSqrt

/-- `2^ex · (2^ey)² = 1 / 2^s` when `ex + 2 · ey = -s`. -/
theorem two_zpow_mul_sq {ex ey : Int} {s : Nat} (hs : ex + 2 * ey = -(s : Int)) :
    (2 : Rat) ^ ex * ((2 : Rat) ^ ey) ^ 2 = ((2 : Rat) ^ s)⁻¹ := by
  rw [← zpow_ofNat, ← zpow_mul, ← zpow_add₀ two_ne_zero, show ex + ey * 2 = -(s : Int) by omega,
    zpow_neg, zpow_natCast]

/-- Transport `L · 2^s ≤ D · X · Y² ≤ U · 2^s` (in `ℕ`) to
`L/D ≤ (X · 2^ex) · (Y · 2^ey)² ≤ U/D` (in `ℚ`), given `ex + 2 · ey = -s`. -/
theorem bounds_of_nat_bounds {X Y : Nat} {ex ey : Int} {s L U D : Nat} (hD : 0 < D)
    (hs : ex + 2 * ey = -(s : Int))
    (hlo : L * 2 ^ s ≤ D * (X * Y ^ 2)) (hhi : D * (X * Y ^ 2) ≤ U * 2 ^ s) :
    (L : Rat) / D ≤ (X : Rat) * 2 ^ ex * ((Y : Rat) * 2 ^ ey) ^ 2 ∧
      (X : Rat) * 2 ^ ex * ((Y : Rat) * 2 ^ ey) ^ 2 ≤ (U : Rat) / D := by
  have hD_pos : (0 : Rat) < D := by exact_mod_cast hD
  have hlo' : (L : Rat) * 2 ^ s ≤ D * (X * Y ^ 2) := by exact_mod_cast hlo
  have hhi' : (D : Rat) * (X * Y ^ 2) ≤ U * 2 ^ s := by exact_mod_cast hhi
  have hprod : (X : Rat) * 2 ^ ex * ((Y : Rat) * 2 ^ ey) ^ 2 = (X * Y ^ 2) / 2 ^ s := by
    rw [div_eq_mul_inv, ← two_zpow_mul_sq hs]; ring
  rw [hprod]
  constructor
  · rw [div_le_div_iff₀ hD_pos (by positivity)]; linarith
  · rw [div_le_div_iff₀ (by positivity) hD_pos]; linarith

end InvSqrt
