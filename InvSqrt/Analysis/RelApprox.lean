import Mathlib.Tactic

/-!
# Relative approximation

`RelApprox δ a b` says that `b` approximates `a` to within relative error `δ`:
`(1 - δ) a ≤ b ≤ (1 + δ) a`. For `a > 0` this is `|b - a| ≤ δ a`.

This is the standard model of a correctly rounded floating-point operation: the computed result
is a `RelApprox eps` of the exact one, where `eps = 2⁻⁵³` is the unit roundoff of `binary64`
(and `2 * eps` for a subnormal result at the top of the subnormal range).

## Main results

The algebra of relative approximations, used to propagate rounding errors through a computation
without ever expanding products of `(1 ± δ)` factors by hand:

* `RelApprox.mono`: weaken the error bound.
* `RelApprox.mul_const`, `RelApprox.const_mul`: scale by a nonnegative constant.
* `RelApprox.trans`: compose two approximations (`δ₁ + δ₂ + δ₁ δ₂`).
* `RelApprox.mul`: multiply two approximations (`δ₁ + δ₂ + δ₁ δ₂`).
* `RelApprox.sq`: square an approximation (`2 δ + δ²`).
* `RelApprox.congr`: rewrite the exact value.
* `RelApprox.mem_Icc`: an interval for the approximation from an interval for the exact value.
-/

namespace InvSqrt

/-- The unit roundoff of `binary64`. Proofs only use `0 < eps ≤ 1/1000`, never its value. -/
def eps : ℚ := 1 / 2 ^ 53

theorem eps_pos : 0 < eps := by norm_num [eps]
theorem eps_nonneg : 0 ≤ eps := eps_pos.le
theorem eps_le : eps ≤ 1 / 1000 := by norm_num [eps]
theorem eps_le_one : eps ≤ 1 := by linarith [eps_le]

/-- `b` approximates `a` to within relative error `δ`: `(1 - δ) a ≤ b ≤ (1 + δ) a`. -/
structure RelApprox (δ a b : ℚ) : Prop where
  lo : (1 - δ) * a ≤ b
  hi : b ≤ (1 + δ) * a

namespace RelApprox

variable {δ δ₁ δ₂ a b c d : ℚ}

theorem refl (hδ : 0 ≤ δ) (ha : 0 ≤ a) : RelApprox δ a a := ⟨by nlinarith, by nlinarith⟩

theorem of_abs_sub_le (h : |b - a| ≤ δ * a) : RelApprox δ a b := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  exact ⟨by linarith, by linarith⟩

theorem abs_sub_le (h : RelApprox δ a b) : |b - a| ≤ δ * a :=
  abs_le.mpr ⟨by linarith [h.lo], by linarith [h.hi]⟩

theorem pos (h : RelApprox δ a b) (hδ : δ < 1) (ha : 0 < a) : 0 < b :=
  lt_of_lt_of_le (by nlinarith) h.lo

theorem nonneg (h : RelApprox δ a b) (hδ : δ ≤ 1) (ha : 0 ≤ a) : 0 ≤ b :=
  le_trans (mul_nonneg (by linarith) ha) h.lo

/-- Weakening the error bound. -/
theorem mono (h : RelApprox δ₁ a b) (hδ : δ₁ ≤ δ₂) (ha : 0 ≤ a) : RelApprox δ₂ a b :=
  ⟨le_trans (by nlinarith) h.lo, le_trans h.hi (by nlinarith)⟩

/-- If `a ∈ [lo, hi]` and `δ ≤ 1/100`, then `b ∈ [0.99 lo, 1.01 hi]`. -/
theorem mem_Icc {lo hi : ℚ} (h : RelApprox δ a b) (hδ : δ ≤ 1 / 100)
    (hlo : lo ≤ a) (hhi : a ≤ hi) (hlo0 : 0 ≤ lo) : 99 / 100 * lo ≤ b ∧ b ≤ 101 / 100 * hi :=
  ⟨le_trans (by nlinarith) h.lo, le_trans h.hi (by nlinarith)⟩

/-- Rewriting the exact value. -/
theorem congr (h : RelApprox δ a b) (hac : a = c) : RelApprox δ c b := hac ▸ h

/-- Scaling by a nonnegative constant on the right. -/
theorem mul_const (h : RelApprox δ a b) (hc : 0 ≤ c) : RelApprox δ (a * c) (b * c) :=
  ⟨by nlinarith [h.lo], by nlinarith [h.hi]⟩

/-- Scaling by a nonnegative constant on the left. -/
theorem const_mul (h : RelApprox δ a b) (hc : 0 ≤ c) : RelApprox δ (c * a) (c * b) :=
  ⟨by nlinarith [h.lo], by nlinarith [h.hi]⟩

/-- Composing approximations: if `b ≈ a` and `c ≈ b` then `c ≈ a`. -/
theorem trans (h₁ : RelApprox δ₁ a b) (h₂ : RelApprox δ₂ b c) (ha : 0 ≤ a)
    (hδ₁ : 0 ≤ δ₁) (hδ₁' : δ₁ ≤ 1) (hδ₂ : 0 ≤ δ₂) (hδ₂' : δ₂ ≤ 1) :
    RelApprox (δ₁ + δ₂ + δ₁ * δ₂) a c := by
  have hb : 0 ≤ b := h₁.nonneg hδ₁' ha
  constructor
  · calc (1 - (δ₁ + δ₂ + δ₁ * δ₂)) * a ≤ (1 - δ₂) * ((1 - δ₁) * a) := by
          nlinarith [mul_nonneg hδ₁ hδ₂]
      _ ≤ (1 - δ₂) * b := by gcongr; exact h₁.lo
      _ ≤ c := h₂.lo
  · calc c ≤ (1 + δ₂) * b := h₂.hi
      _ ≤ (1 + δ₂) * ((1 + δ₁) * a) := by gcongr; exact h₁.hi
      _ = (1 + (δ₁ + δ₂ + δ₁ * δ₂)) * a := by ring

/-- Multiplying approximations: if `b ≈ a` and `d ≈ c` then `b d ≈ a c`. -/
theorem mul (h₁ : RelApprox δ₁ a b) (h₂ : RelApprox δ₂ c d) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hδ₁ : 0 ≤ δ₁) (hδ₁' : δ₁ ≤ 1) (hδ₂ : 0 ≤ δ₂) (hδ₂' : δ₂ ≤ 1) :
    RelApprox (δ₁ + δ₂ + δ₁ * δ₂) (a * c) (b * d) :=
  (h₁.mul_const hc).trans (h₂.const_mul (h₁.nonneg hδ₁' ha)) (mul_nonneg ha hc) hδ₁ hδ₁' hδ₂ hδ₂'

/-- Squaring an approximation. -/
theorem sq (h : RelApprox δ a b) (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    RelApprox (2 * δ + δ ^ 2) (a ^ 2) (b ^ 2) := by
  have := h.mul h ha ha hδ hδ' hδ hδ'
  simpa only [pow_two, two_mul, add_assoc] using this

end RelApprox

end InvSqrt
