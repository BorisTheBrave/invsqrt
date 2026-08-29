import InvSqrt.Float.Normal
import InvSqrt.Float.Rounding
import InvSqrt.Analysis.RelRange

/-!
# One rounded operation, as a `RelRange`

The rounding lemmas of `InvSqrt.Float.Rounding` are stated in terms of `unpack` and `RelErr`.
Here they are repackaged for positive operands in the form used by the error analysis of the
Newton step. Each program variable is *tracked* as a `RelRange lo hi` of its ideal value; a rounded
operation on tracked operands yields the tracked result, its range being the product of the
operands' ranges and the rounding range `[1 - eps, 1 + eps]`.

## Main results

* `InNormalRange`, `RelRange.inNormalRange`: the side condition of the rounding lemmas.
* `Float.mul_spec`, `Float.sub_spec`: one rounded operation.
* `Float.half_spec`: `0.5 * x` for positive normal `x`; the result may be subnormal, with rounding
  range `[1 - 2 eps, 1 + 2 eps]`.
* `Float.toRange`: a float used as an operand, tracked exactly.
* `Float.mul_approx`, `Float.sub_const_approx`: rounded operations on tracked values.
-/

set_option exponentiation.threshold 4096

namespace Float

open Float.Model Float.Model.UnpackedFloat InvSqrt

/-- A positive rational in the normal range of `binary64`: `2⁻¹⁰²² ≤ q < 2¹⁰²³`. -/
def InNormalRange (q : ℚ) : Prop := 1 / 2 ^ 1022 ≤ q ∧ q < 2 ^ 1023

theorem InNormalRange.pos {q : ℚ} (h : InNormalRange q) : 0 < q :=
  lt_of_lt_of_le (by positivity) h.1

/-- A value in the relative range `[lo, hi] ⊆ [1/2, 2]` of some `a ∈ [2⁻¹⁰²¹, 2¹⁰²²]` is in the
normal range (`a < 2¹⁰²²` keeps the upper bound strict). -/
theorem _root_.InvSqrt.RelRange.inNormalRange {lo hi a b : ℚ} (h : RelRange lo hi a b)
    (hlo : 1 / 2 ≤ lo) (hhi : hi ≤ 2) (ha_lo : 1 / 2 ^ 1021 ≤ a) (ha_hi : a < 2 ^ 1022) :
    InNormalRange b := by
  have ha : 0 ≤ a := le_trans (by positivity) ha_lo
  exact ⟨by nlinarith [h.lo_le], by nlinarith [h.le_hi, h.hi_nonneg]⟩

/-- The normal range in the form used by the rounding lemmas. -/
theorem InNormalRange.abs {q : ℚ} (h : InNormalRange q) :
    (2 : ℚ) ^ (-1022 : ℤ) ≤ q.abs ∧ q.abs < 2 ^ (1023 : ℤ) := by
  rw [Rat.abs_of_nonneg h.pos.le]
  constructor
  · simpa [zpow_neg, one_div] using h.1
  · simpa using h.2

/-- The rounding range `[1 - eps, 1 + eps]` from the rounding lemmas' `RelErr`, for positive
exact values. -/
theorem relRange_of_relErr {q r : ℚ} (hq : 0 < q) (h : RelErr q r) :
    RelRange (1 - eps) (1 + eps) q r := by
  obtain ⟨h1, h2⟩ := RelErr.of_pos hq h
  have : eps = 1 / 2 ^ 53 := rfl
  exact ⟨by rw [this]; norm_num, by linarith [eps_pos], by rw [this]; nlinarith,
    by rw [this]; nlinarith⟩

/-- **Rounded multiplication.** If `a` is positive (possibly subnormal), `b` is positive normal,
and the exact product lies in the normal range, then `a * b` is positive normal and a
`RelApprox eps` of the exact product. -/
theorem mul_spec {a b : Float} (ha : a.IsPosFinite) (hb : b.IsPosNormal)
    (h : InNormalRange (a.toRat * b.toRat)) :
    (a * b).IsPosNormal ∧ RelRange (1 - eps) (1 + eps) (a.toRat * b.toRat) (a * b).toRat := by
  obtain ⟨hr_lo, hr_hi⟩ := h.abs
  obtain ⟨m₁, e₁, h₁, ha⟩ := ha
  obtain ⟨m, e, h', hu, hR, hr⟩ := toRat_mul ha (isPosNormal_unpack hb)
    (le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ h₁)) hr_lo hr_hi
  exact ⟨isPosNormal_of_unpack hu hR.mant_lo hR.mant_hi, relRange_of_relErr h.pos hr⟩

/-- **Rounded subtraction.** If `a, b` are positive normal and the exact difference is positive
and in the normal range, then `a - b` is positive normal and a `RelApprox eps` of the exact
difference. -/
theorem sub_spec {a b : Float} (ha : a.IsPosNormal) (hb : b.IsPosNormal)
    (h : InNormalRange (a.toRat - b.toRat)) :
    (a - b).IsPosNormal ∧ RelRange (1 - eps) (1 + eps) (a.toRat - b.toRat) (a - b).toRat := by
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
  exact ⟨isPosNormal_of_unpack hu hR.mant_lo hR.mant_hi, relRange_of_relErr hpos hr⟩

/-- **Halving.** For positive normal `x`, `0.5 * x` is positive (normal, or subnormal when `x` is
in the bottom binade) and lies in the relative range `[1 - 2 eps, 1 + 2 eps]` of `x / 2`
(half a subnormal ulp is `2⁻⁵² · x/2`). -/
theorem half_spec {x : Float} (hx : x.IsPosNormal) :
    (0.5 * x).IsPosFinite ∧ RelRange (1 - 2 * eps) (1 + 2 * eps) (x.toRat / 2) (0.5 * x).toRat := by
  have hx_pos := toRat_pos_of_isPosNormal hx
  have hx_lo := toRat_ge_of_isPosNormal hx
  rcases le_or_gt (1 / 2 ^ 1021) x.toRat with h_normal | h_bottom
  · -- `x ≥ 2⁻¹⁰²¹`: the product `x/2` is normal
    obtain ⟨h_norm, h⟩ := mul_spec isPosNormal_half.isPosFinite hx
      ⟨by rw [toRat_half]; linarith, by rw [toRat_half]; nlinarith [toRat_lt_of_isPosNormal hx]⟩
    rw [toRat_half, one_div_mul_eq_div] at h
    exact ⟨h_norm.isPosFinite,
      h.mono (by positivity) (by linarith [eps_pos]) (by linarith [eps_pos]) (by linarith [eps_le])⟩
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
    exact ⟨by rw [this]; norm_num, by linarith [eps_pos], by rw [this]; linarith,
      by rw [this]; linarith⟩

/-- A float used directly as an operand is exact: it lies in the range `[1, 1]` of its own value. -/
theorem toRange (y : Float) : RelRange 1 1 y.toRat y.toRat := RelRange.exact

/-! ### Tracked operations

The side conditions (nonnegativity of the ideal values, the ranges staying within `[1/2, 2]`, the
ideal result staying comfortably inside the normal range) are auto-params: they are discharged at
the call site by `positivity`, `norm_num [eps]` and `linarith`, and only need to be spelled out
when those fail. -/

/-- **Rounded multiplication of tracked values.** If `a ∈ [lo₁, hi₁] · A` and `b ∈ [lo₂, hi₂] · B`
with `A·B ∈ [2⁻¹⁰²¹, 2¹⁰²²]` and ranges within `[1/2, 2]`, then `a * b` is positive normal and lies
in `[lo₁ lo₂ (1 - eps), hi₁ hi₂ (1 + eps)] · (A·B)`. -/
theorem mul_approx {a b : Float} {A B lo₁ hi₁ lo₂ hi₂ : ℚ} (ha : a.IsPosFinite) (hb : b.IsPosNormal)
    (hA : RelRange lo₁ hi₁ A a.toRat) (hB : RelRange lo₂ hi₂ B b.toRat)
    (hA0 : 0 ≤ A := by first | positivity | linarith)
    (hB0 : 0 ≤ B := by first | positivity | linarith)
    (hlo : 1 / 2 ≤ lo₁ * lo₂ := by norm_num [eps]) (hhi : hi₁ * hi₂ ≤ 2 := by norm_num [eps])
    (hAB_lo : 1 / 2 ^ 1021 ≤ A * B := by linarith) (hAB_hi : A * B < 2 ^ 1022 := by linarith) :
    (a * b).IsPosNormal ∧
      RelRange (lo₁ * lo₂ * (1 - eps)) (hi₁ * hi₂ * (1 + eps)) (A * B) (a * b).toRat := by
  have hprod := hA.mul hB hA0 hB0
  obtain ⟨h_normal, h_round⟩ := mul_spec ha hb (hprod.inNormalRange hlo hhi hAB_lo hAB_hi)
  exact ⟨h_normal, hprod.trans h_round⟩

/-- **Rounded subtraction from a constant, for tracked values.** If `b ∈ [lo, hi] · B` with
`B ≤ u < C` (and `lo ≤ 1 ≤ hi`), then `C - b` lies in the relative range
`[1 - (hi - 1) r, 1 + (1 - lo) r]` of `C - B`, where `r = u / (C - u)` is the conditioning of
the subtraction; then rounding multiplies the range by `[1 - eps, 1 + eps]`. -/
theorem sub_const_approx {c b : Float} {C B u lo hi : ℚ} (hc : c.IsPosNormal) (hb : b.IsPosNormal)
    (hC : c.toRat = C) (hB : RelRange lo hi B b.toRat) (hBu : B ≤ u)
    (hB0 : 0 ≤ B := by first | positivity | linarith) (huC : u < C := by norm_num)
    (hlo : lo ≤ 1 := by norm_num [eps]) (hhi : 1 ≤ hi := by norm_num [eps])
    (hlo' : 1 / 2 ≤ 1 - (hi - 1) * (u / (C - u)) := by norm_num [eps])
    (hhi' : 1 + (1 - lo) * (u / (C - u)) ≤ 2 := by norm_num [eps])
    (hCB_lo : 1 / 2 ^ 1021 ≤ C - B := by linarith) (hCB_hi : C - B < 2 ^ 1022 := by linarith) :
    (c - b).IsPosNormal ∧
      RelRange ((1 - (hi - 1) * (u / (C - u))) * (1 - eps))
        ((1 + (1 - lo) * (u / (C - u))) * (1 + eps)) (C - B) (c - b).toRat := by
  set r := u / (C - u) with hr
  have hCu : 0 < C - u := by linarith
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hCu.le
  have hur : u = r * (C - u) := by rw [hr]; field_simp
  have hCB : C - u ≤ C - B := by linarith
  -- the exact subtraction, as a relative range of `C - B`
  have hsub : RelRange (1 - (hi - 1) * r) (1 + (1 - lo) * r) (C - B) (C - b.toRat) := by
    refine ⟨by linarith, by nlinarith, ?_, ?_⟩
    · -- `C - b ≥ C - hi B = (C - B) - (hi - 1) B ≥ (C - B) - (hi - 1) r (C - B)`
      have h1 : (hi - 1) * B ≤ (hi - 1) * (r * (C - B)) := by
        rw [hur] at hBu; nlinarith [mul_le_mul_of_nonneg_left hCB hr0]
      nlinarith [hB.le_hi]
    · -- `C - b ≤ C - lo B = (C - B) + (1 - lo) B ≤ (C - B) + (1 - lo) r (C - B)`
      have h1 : (1 - lo) * B ≤ (1 - lo) * (r * (C - B)) := by
        rw [hur] at hBu; nlinarith [mul_le_mul_of_nonneg_left hCB hr0]
      nlinarith [hB.lo_le]
  obtain ⟨h_normal, h_round⟩ := sub_spec hc hb
    (by rw [hC]; exact hsub.inNormalRange hlo' hhi' hCB_lo hCB_hi)
  rw [hC] at h_round
  exact ⟨h_normal, hsub.trans h_round⟩

end Float
