import InvSqrt.Float.Normal
import InvSqrt.Float.Rounding
import InvSqrt.Analysis.RelApprox

/-!
# One rounded operation, as a `RelApprox`

The rounding lemmas of `InvSqrt.Float.Rounding` are stated in terms of `unpack` and `RelErr`.
Here they are repackaged for positive operands in the form used by the error analysis of the
Newton step: a rounded `*` or `-` on positive floats whose exact result is positive and in the
normal range yields a positive normal float that is a `RelApprox eps` of the exact result.

## Main results

* `InNormalRange`, `RelApprox.inNormalRange`: the side condition of the rounding lemmas.
* `Float.mul_spec`, `Float.sub_spec`.
* `Float.half_spec`: `0.5 * x` for positive normal `x`, whose result may be subnormal
  (relative error `2 * eps`).
-/

set_option exponentiation.threshold 4096

namespace Float

open Float.Model Float.Model.UnpackedFloat InvSqrt

/-- A positive rational in the normal range of `binary64`: `2⁻¹⁰²² ≤ q < 2¹⁰²³`. -/
def InNormalRange (q : ℚ) : Prop := 1 / 2 ^ 1022 ≤ q ∧ q < 2 ^ 1023

theorem InNormalRange.pos {q : ℚ} (h : InNormalRange q) : 0 < q :=
  lt_of_lt_of_le (by positivity) h.1

/-- An approximation (with `δ ≤ 1/100`) of a value in `[2⁻¹⁰²¹, 2¹⁰²²]` is in the normal range. -/
theorem _root_.InvSqrt.RelApprox.inNormalRange {δ a b : ℚ} (h : RelApprox δ a b)
    (hδ : δ ≤ 1 / 100) (ha_lo : 1 / 2 ^ 1021 ≤ a) (ha_hi : a ≤ 2 ^ 1022) : InNormalRange b := by
  obtain ⟨h1, h2⟩ := h.mem_Icc hδ ha_lo ha_hi (by positivity)
  exact ⟨by linarith, by linarith⟩

/-- The normal range in the form used by the rounding lemmas. -/
theorem InNormalRange.abs {q : ℚ} (h : InNormalRange q) :
    (2 : ℚ) ^ (-1022 : ℤ) ≤ q.abs ∧ q.abs < 2 ^ (1023 : ℤ) := by
  rw [Rat.abs_of_nonneg h.pos.le]
  constructor
  · simpa [zpow_neg, one_div] using h.1
  · simpa using h.2

/-- `RelApprox eps` from the rounding lemmas' `RelErr`, for positive exact values. -/
theorem relApprox_of_relErr {q r : ℚ} (hq : 0 < q) (h : RelErr q r) : RelApprox eps q r := by
  obtain ⟨h1, h2⟩ := RelErr.of_pos hq h
  have : eps = 1 / 2 ^ 53 := rfl
  exact ⟨by rw [this]; nlinarith, by rw [this]; nlinarith⟩

/-- **Rounded multiplication.** If `a` is positive (possibly subnormal), `b` is positive normal,
and the exact product lies in the normal range, then `a * b` is positive normal and a
`RelApprox eps` of the exact product. -/
theorem mul_spec {a b : Float} (ha : a.IsPosFinite) (hb : b.IsPosNormal)
    (h : InNormalRange (a.toRat * b.toRat)) :
    (a * b).IsPosNormal ∧ RelApprox eps (a.toRat * b.toRat) (a * b).toRat := by
  obtain ⟨hr_lo, hr_hi⟩ := h.abs
  obtain ⟨m₁, e₁, h₁, ha⟩ := ha
  obtain ⟨m, e, h', hu, hR, hr⟩ := toRat_mul ha (isPosNormal_unpack hb)
    (le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ h₁)) hr_lo hr_hi
  exact ⟨isPosNormal_of_unpack hu hR.mant_lo hR.mant_hi, relApprox_of_relErr h.pos hr⟩

/-- **Rounded subtraction.** If `a, b` are positive normal and the exact difference is positive
and in the normal range, then `a - b` is positive normal and a `RelApprox eps` of the exact
difference. -/
theorem sub_spec {a b : Float} (ha : a.IsPosNormal) (hb : b.IsPosNormal)
    (h : InNormalRange (a.toRat - b.toRat)) :
    (a - b).IsPosNormal ∧ RelApprox eps (a.toRat - b.toRat) (a - b).toRat := by
  obtain ⟨hr_lo, hr_hi⟩ := h.abs
  obtain ⟨s, m, e, h', hu, hR, hr⟩ :=
    toRat_sub (isPosNormal_unpack ha) (isPosNormal_unpack hb) hr_lo hr_hi
  have hpos : 0 < a.toRat - b.toRat := h.pos
  -- the result is positive, so its sign is `positive`
  have hs : s = .positive := by
    obtain ⟨-, h2⟩ := RelErr.of_pos hpos hr
    have : 0 < (a - b).toRat := by nlinarith
    unfold Float.toRat Float.Model.toRat at this
    rw [hu, toRat_finite] at this
    cases s
    · exfalso
      have : (Sign.apply .negative (m : ℤ) : ℚ) * 2 ^ e ≤ 0 := by
        simp only [Sign.apply]; push_cast
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) (by positivity)
      linarith
    · rfl
  subst hs
  exact ⟨isPosNormal_of_unpack hu hR.mant_lo hR.mant_hi, relApprox_of_relErr hpos hr⟩

/-- **Halving.** For positive normal `x`, `0.5 * x` is positive (normal, or subnormal when `x` is
in the bottom binade) and within relative error `2 * eps = 2⁻⁵²` of `x / 2`. -/
theorem half_spec {x : Float} (hx : x.IsPosNormal) :
    (0.5 * x).IsPosFinite ∧ RelApprox (2 * eps) (x.toRat / 2) (0.5 * x).toRat := by
  have hx_pos := toRat_pos_of_isPosNormal hx
  have hx_lo := toRat_ge_of_isPosNormal hx
  rcases le_or_gt (1 / 2 ^ 1021) x.toRat with h_normal | h_bottom
  · -- `x ≥ 2⁻¹⁰²¹`: the product `x/2` is normal
    obtain ⟨h_norm, h⟩ := mul_spec isPosNormal_half.isPosFinite hx
      ⟨by rw [toRat_half]; linarith, by rw [toRat_half]; nlinarith [toRat_lt_of_isPosNormal hx]⟩
    rw [toRat_half, one_div_mul_eq_div] at h
    exact ⟨h_norm.isPosFinite, h.mono (by linarith [eps_pos]) (by positivity)⟩
  · -- `x ∈ [2⁻¹⁰²², 2⁻¹⁰²¹)`: the product `x/2 ∈ [2⁻¹⁰²³, 2⁻¹⁰²²)` is subnormal
    have hprod_pos : 0 < (0.5 : Float).toRat * x.toRat := by rw [toRat_half]; positivity
    obtain ⟨m, e, h, hu, -, -, -, -, herr⟩ := toRat_mul_subnormal
      (isPosNormal_unpack isPosNormal_half) (isPosNormal_unpack hx)
      (le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega)))
      (by rw [Rat.abs_of_nonneg hprod_pos.le, toRat_half]; norm_num [zpow_neg]; linarith)
      (by rw [Rat.abs_of_nonneg hprod_pos.le, toRat_half]; norm_num [zpow_neg]; linarith)
    refine ⟨⟨m, e, h, hu⟩, ?_⟩
    -- `2^52 · |fl - x/2| ≤ x/2`, i.e. relative error `≤ 2⁻⁵² = 2 eps`
    rw [toRat_half, one_div_mul_eq_div, ratAbs_eq_abs, ratAbs_eq_abs,
      abs_of_pos (by positivity : (0 : ℚ) < x.toRat / 2)] at herr
    have habs : |(0.5 * x).toRat - x.toRat / 2| ≤ x.toRat / 2 / 2 ^ 52 := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    obtain ⟨h1, h2⟩ := abs_le.mp habs
    have : eps = 1 / 2 ^ 53 := rfl
    exact ⟨by rw [this]; linarith, by rw [this]; linarith⟩

end Float
