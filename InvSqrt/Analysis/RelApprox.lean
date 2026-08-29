import Mathlib.Tactic

/-!
# Relative approximation

`RelApprox δ a b` says that `b` approximates `a ≥ 0` to within relative error `δ`:
`(1 - δ) a ≤ b ≤ (1 + δ) a`. A correctly rounded floating-point operation returns a
`RelApprox eps` of its exact result, where `eps = 2⁻⁵³` is the unit roundoff of `binary64`.

Approximations compose multiplicatively: `δ₁` followed by `δ₂` gives `(1 + δ₁)(1 + δ₂) - 1`. This
is exact on the upper side and a valid over-approximation on the lower side, so no second-order
fudge terms ever need to be argued about; a readable bound such as `5 * eps` is obtained once, at
the end, with `RelApprox.mono`.

## Main results

* `RelApprox.trans`, `RelApprox.mul`, `RelApprox.sq`, `RelApprox.mul_const`,
  `RelApprox.const_mul`: the algebra of relative approximations.
* `RelApprox.mono`, `RelApprox.congr`, `RelApprox.congr_δ`: weakening and rewriting.
* `RelApprox.mem_Icc`: an absolute interval for `b` from one for `a`.
-/

namespace InvSqrt

/-- The unit roundoff of `binary64`. Proofs only use `0 < eps ≤ 1/10000`, never its value, except
for the final numeric evaluation. -/
def eps : ℚ := 1 / 2 ^ 53

theorem eps_pos : 0 < eps := by norm_num [eps]
theorem eps_nonneg : 0 ≤ eps := eps_pos.le
theorem eps_le : eps ≤ 1 / 10000 := by norm_num [eps]

/-- `b` approximates `a` to within relative error `δ ≥ 0`: `(1 - δ) a ≤ b ≤ (1 + δ) a`. -/
structure RelApprox (δ a b : ℚ) : Prop where
  δ_nonneg : 0 ≤ δ
  lo : (1 - δ) * a ≤ b
  hi : b ≤ (1 + δ) * a

namespace RelApprox

variable {δ δ' δ₁ δ₂ a b c d : ℚ}

/-- An exact value approximates itself with error `0`. -/
theorem exact : RelApprox 0 a a := ⟨le_rfl, by simp, by simp⟩

theorem nonneg (h : RelApprox δ a b) (hδ : δ ≤ 1) (ha : 0 ≤ a) : 0 ≤ b :=
  le_trans (mul_nonneg (by linarith) ha) h.lo

theorem pos (h : RelApprox δ a b) (hδ : δ < 1) (ha : 0 < a) : 0 < b :=
  lt_of_lt_of_le (mul_pos (by linarith) ha) h.lo

/-- Weakening the error bound. -/
theorem mono (h : RelApprox δ a b) (hδ : δ ≤ δ') (ha : 0 ≤ a) : RelApprox δ' a b :=
  ⟨le_trans h.δ_nonneg hδ, le_trans (by nlinarith) h.lo, le_trans h.hi (by nlinarith)⟩

/-- Rewriting the exact value. -/
theorem congr (h : RelApprox δ a b) (hac : a = c) : RelApprox δ c b := hac ▸ h

/-- Rewriting the error bound. -/
theorem congr_δ (h : RelApprox δ a b) (hδ : δ = δ') : RelApprox δ' a b := hδ ▸ h

/-- Scaling by a nonnegative constant on the right. -/
theorem mul_const (h : RelApprox δ a b) (hc : 0 ≤ c) : RelApprox δ (a * c) (b * c) :=
  ⟨h.δ_nonneg, by nlinarith [h.lo], by nlinarith [h.hi]⟩

/-- Scaling by a nonnegative constant on the left. -/
theorem const_mul (h : RelApprox δ a b) (hc : 0 ≤ c) : RelApprox δ (c * a) (c * b) :=
  ⟨h.δ_nonneg, by nlinarith [h.lo], by nlinarith [h.hi]⟩

/-- Composing approximations: `b ≈ a` within `δ₁` and `c ≈ b` within `δ₂` give `c ≈ a` within
`(1 + δ₁)(1 + δ₂) - 1`. -/
theorem trans (h₁ : RelApprox δ₁ a b) (h₂ : RelApprox δ₂ b c) (ha : 0 ≤ a) :
    RelApprox ((1 + δ₁) * (1 + δ₂) - 1) a c := by
  have hδ₁ := h₁.δ_nonneg
  have hδ₂ := h₂.δ_nonneg
  refine ⟨by nlinarith, ?_, ?_⟩
  · -- lower bound: `(1 - δ₂) b ≤ c`, and `b` is squeezed between `(1 ∓ δ₁) a`
    rcases le_or_gt δ₂ 1 with hδ₂' | hδ₂'
    · nlinarith [mul_le_mul_of_nonneg_left h₁.lo (sub_nonneg.2 hδ₂'), h₂.lo,
        mul_nonneg (mul_nonneg hδ₁ hδ₂) ha]
    · nlinarith [mul_le_mul_of_nonneg_left h₁.hi (sub_nonneg.2 hδ₂'.le), h₂.lo]
  · -- upper bound: `c ≤ (1 + δ₂) b ≤ (1 + δ₂)(1 + δ₁) a`
    nlinarith [mul_le_mul_of_nonneg_left h₁.hi (by linarith : (0 : ℚ) ≤ 1 + δ₂), h₂.hi]

/-- Multiplying approximations: `b ≈ a` and `d ≈ c` give `b d ≈ a c` within
`(1 + δ₁)(1 + δ₂) - 1`. -/
theorem mul (h₁ : RelApprox δ₁ a b) (h₂ : RelApprox δ₂ c d) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hδ₁ : δ₁ ≤ 1) : RelApprox ((1 + δ₁) * (1 + δ₂) - 1) (a * c) (b * d) :=
  (h₁.mul_const hc).trans (h₂.const_mul (h₁.nonneg hδ₁ ha)) (mul_nonneg ha hc)

/-- Squaring an approximation. -/
theorem sq (h : RelApprox δ a b) (ha : 0 ≤ a) (hδ : δ ≤ 1) :
    RelApprox ((1 + δ) ^ 2 - 1) (a ^ 2) (b ^ 2) := by
  have := h.mul h ha ha hδ
  simpa only [pow_two] using this

/-- If `a ∈ [l, u]` then `b ∈ [(1 - δ) l, (1 + δ) u]`. -/
theorem mem_Icc {l u : ℚ} (h : RelApprox δ a b) (hδ : δ ≤ 1) (hl : l ≤ a) (hu : a ≤ u) :
    (1 - δ) * l ≤ b ∧ b ≤ (1 + δ) * u :=
  ⟨le_trans (by nlinarith [h.δ_nonneg]) h.lo, le_trans h.hi (by nlinarith [h.δ_nonneg])⟩

end RelApprox

end InvSqrt
