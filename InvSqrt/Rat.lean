import Init.Data.Rat
import Init.Grind

/-!
# Rational arithmetic helpers

Transporting integer bounds `L · 2^s ≤ D · X · Y² ≤ U · 2^s` to bounds on the rational number
`(X · 2^ex) · (Y · 2^ey)²` when `ex + 2 · ey = -s`.
-/

namespace InvSqrt

theorem two_zpow_mul_sq {ex ey : Int} {s : Nat} (hs : ex + 2 * ey = -(s : Int)) :
    (2 : Rat) ^ ex * ((2 : Rat) ^ ey) ^ 2 = ((2 : Rat) ^ s)⁻¹ := by
  have h2 : ((2 : Rat) ^ ey) ^ 2 = 2 ^ ey * 2 ^ ey := by
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
  rw [h2, ← Rat.zpow_add (by decide), ← Rat.zpow_add (by decide),
    show ex + (ey + ey) = -(s : Int) by omega, Rat.zpow_neg, Rat.zpow_natCast]

theorem div_le_mul_of_mul_le {L D Z P T : Rat} (hD : 0 < D) (hPT : P * T = 1) (hT : 0 < T)
    (hlo : L * P ≤ D * Z) : L / D ≤ Z * T := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hlo (Rat.le_of_lt hT)
  have h2 : L ≤ D * (Z * T) := by
    calc L = L * (P * T) := by rw [hPT, Rat.mul_one]
      _ = L * P * T := by rw [Rat.mul_assoc]
      _ ≤ D * Z * T := h1
      _ = D * (Z * T) := by rw [Rat.mul_assoc]
  have h3 : D * (L / D) ≤ D * (Z * T) := by
    rw [Rat.mul_comm D (L / D), Rat.div_mul_cancel (Rat.ne_of_gt hD)]; exact h2
  exact Rat.le_of_mul_le_mul_left h3 hD

theorem mul_le_div_of_le_mul {U D Z P T : Rat} (hD : 0 < D) (hPT : P * T = 1) (hT : 0 < T)
    (hhi : D * Z ≤ U * P) : Z * T ≤ U / D := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hhi (Rat.le_of_lt hT)
  have h2 : D * (Z * T) ≤ U := by
    calc D * (Z * T) = D * Z * T := by rw [Rat.mul_assoc]
      _ ≤ U * P * T := h1
      _ = U * (P * T) := by rw [Rat.mul_assoc]
      _ = U := by rw [hPT, Rat.mul_one]
  have h3 : D * (Z * T) ≤ D * (U / D) := by
    rw [Rat.mul_comm D (U / D), Rat.div_mul_cancel (Rat.ne_of_gt hD)]; exact h2
  exact Rat.le_of_mul_le_mul_left h3 hD

/-- Transport `L · 2^s ≤ D · X · Y² ≤ U · 2^s` (in `ℕ`) to
`L/D ≤ (X · 2^ex) · (Y · 2^ey)² ≤ U/D` (in `ℚ`), given `ex + 2 · ey = -s`. -/
theorem bounds_of_nat_bounds {X Y : Nat} {ex ey : Int} {s L U D : Nat} (hD : 0 < D)
    (hs : ex + 2 * ey = -(s : Int))
    (hlo : L * 2 ^ s ≤ D * (X * Y ^ 2)) (hhi : D * (X * Y ^ 2) ≤ U * 2 ^ s) :
    (L : Rat) / D ≤ (X : Rat) * 2 ^ ex * ((Y : Rat) * 2 ^ ey) ^ 2 ∧
      (X : Rat) * 2 ^ ex * ((Y : Rat) * 2 ^ ey) ^ 2 ≤ (U : Rat) / D := by
  have hprod : (X : Rat) * 2 ^ ex * ((Y : Rat) * 2 ^ ey) ^ 2 =
      ((X : Rat) * Y ^ 2) * ((2 : Rat) ^ s)⁻¹ := by
    rw [← two_zpow_mul_sq hs]; grind
  have hpos : (0 : Rat) < 2 ^ s := Rat.pow_pos (by decide)
  have hTpos : (0 : Rat) < (2 ^ s)⁻¹ := Rat.inv_pos.mpr hpos
  have hcancel : (2 : Rat) ^ s * (2 ^ s)⁻¹ = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hpos)
  have hlo' : (L : Rat) * 2 ^ s ≤ D * (X * Y ^ 2) := by
    have := Rat.natCast_le_natCast.mpr hlo; simpa using this
  have hhi' : (D : Rat) * (X * Y ^ 2) ≤ U * 2 ^ s := by
    have := Rat.natCast_le_natCast.mpr hhi; simpa using this
  have hDpos : (0 : Rat) < D := Rat.natCast_pos.mpr hD
  rw [hprod]
  exact ⟨div_le_mul_of_mul_le hDpos hcancel hTpos hlo',
    mul_le_div_of_le_mul hDpos hcancel hTpos hhi'⟩

end InvSqrt
