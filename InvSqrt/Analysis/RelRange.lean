import Mathlib.Tactic

/-!
# Relative ranges

`RelRange lo hi a b` says that `b` lies within the relative range `[lo, hi]` of `a ≥ 0`:
`lo · a ≤ b ≤ hi · a`, i.e. `b / a ∈ [lo, hi]`. A correctly rounded floating-point operation
returns a `RelRange (1 - eps) (1 + eps)` of its exact result, where `eps = 2⁻⁵³` is the unit
roundoff of `binary64`.

The point of tracking a *range* rather than a single error bound `δ` is that ranges compose
exactly: composing `[lo₁, hi₁]` with `[lo₂, hi₂]` gives `[lo₁ lo₂, hi₁ hi₂]`, with no
second-order fudge term. Numeric weakening (`RelRange.mono`) is done once, where a readable bound
is wanted.

## Main results

* `RelRange.trans`, `RelRange.mul`, `RelRange.sq`, `RelRange.mul_const`, `RelRange.const_mul`:
  the algebra of relative ranges.
* `RelRange.mono`, `RelRange.congr`: weakening the range and rewriting the exact value.
* `RelRange.mem_Icc`: an absolute interval for `b` from one for `a`.
-/

namespace InvSqrt

/-- The unit roundoff of `binary64`. Proofs only use `0 < eps ≤ 1/10000`, never its value, except
for the final numeric evaluation. -/
def eps : ℚ := 1 / 2 ^ 53

theorem eps_pos : 0 < eps := by norm_num [eps]
theorem eps_nonneg : 0 ≤ eps := eps_pos.le
theorem eps_le : eps ≤ 1 / 10000 := by norm_num [eps]

/-- `b` lies within the relative range `[lo, hi]` of `a`: `lo · a ≤ b ≤ hi · a`, where
`0 ≤ lo ≤ hi`. -/
structure RelRange (lo hi a b : ℚ) : Prop where
  lo_nonneg : 0 ≤ lo
  lo_le_hi : lo ≤ hi
  lo_le : lo * a ≤ b
  le_hi : b ≤ hi * a

namespace RelRange

variable {lo hi lo₁ hi₁ lo₂ hi₂ a b c d : ℚ}

/-- An exact value lies in its own relative range `[1, 1]`. -/
theorem exact : RelRange 1 1 a a := ⟨zero_le_one, le_rfl, by simp, by simp⟩

theorem nonneg (h : RelRange lo hi a b) (ha : 0 ≤ a) : 0 ≤ b :=
  le_trans (mul_nonneg h.lo_nonneg ha) h.lo_le

theorem pos (h : RelRange lo hi a b) (ha : 0 < a) (hlo : 0 < lo) : 0 < b :=
  lt_of_lt_of_le (mul_pos hlo ha) h.lo_le

theorem hi_nonneg (h : RelRange lo hi a b) : 0 ≤ hi := le_trans h.lo_nonneg h.lo_le_hi

/-- Weakening the range. -/
theorem mono {lo' hi' : ℚ} (h : RelRange lo hi a b) (ha : 0 ≤ a) (hlo : lo' ≤ lo) (hhi : hi ≤ hi')
    (hlo' : 0 ≤ lo') : RelRange lo' hi' a b :=
  ⟨hlo', by linarith [h.lo_le_hi], le_trans (by nlinarith) h.lo_le, le_trans h.le_hi (by nlinarith)⟩

/-- Rewriting the exact value. -/
theorem congr (h : RelRange lo hi a b) (hac : a = c) : RelRange lo hi c b := hac ▸ h

/-- Scaling by a nonnegative constant on the right. -/
theorem mul_const (h : RelRange lo hi a b) (hc : 0 ≤ c) : RelRange lo hi (a * c) (b * c) :=
  ⟨h.lo_nonneg, h.lo_le_hi, by nlinarith [h.lo_le], by nlinarith [h.le_hi]⟩

/-- Scaling by a nonnegative constant on the left. -/
theorem const_mul (h : RelRange lo hi a b) (hc : 0 ≤ c) : RelRange lo hi (c * a) (c * b) :=
  ⟨h.lo_nonneg, h.lo_le_hi, by nlinarith [h.lo_le], by nlinarith [h.le_hi]⟩

/-- Composing ranges: if `b ∈ [lo₁, hi₁] · a` and `c ∈ [lo₂, hi₂] · b` then
`c ∈ [lo₁ lo₂, hi₁ hi₂] · a`. -/
theorem trans (h₁ : RelRange lo₁ hi₁ a b) (h₂ : RelRange lo₂ hi₂ b c) :
    RelRange (lo₁ * lo₂) (hi₁ * hi₂) a c := by
  refine ⟨mul_nonneg h₁.lo_nonneg h₂.lo_nonneg,
    mul_le_mul h₁.lo_le_hi h₂.lo_le_hi h₂.lo_nonneg h₁.hi_nonneg, ?_, ?_⟩
  · calc lo₁ * lo₂ * a = lo₂ * (lo₁ * a) := by ring
      _ ≤ lo₂ * b := by gcongr; exacts [h₂.lo_nonneg, h₁.lo_le]
      _ ≤ c := h₂.lo_le
  · calc c ≤ hi₂ * b := h₂.le_hi
      _ ≤ hi₂ * (hi₁ * a) := by gcongr; exacts [h₂.hi_nonneg, h₁.le_hi]
      _ = hi₁ * hi₂ * a := by ring

/-- Multiplying ranges: if `b ∈ [lo₁, hi₁] · a` and `d ∈ [lo₂, hi₂] · c` then
`b d ∈ [lo₁ lo₂, hi₁ hi₂] · (a c)`. -/
theorem mul (h₁ : RelRange lo₁ hi₁ a b) (h₂ : RelRange lo₂ hi₂ c d) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    RelRange (lo₁ * lo₂) (hi₁ * hi₂) (a * c) (b * d) :=
  (h₁.mul_const hc).trans (h₂.const_mul (h₁.nonneg ha))

/-- Squaring a range. -/
theorem sq (h : RelRange lo hi a b) (ha : 0 ≤ a) : RelRange (lo ^ 2) (hi ^ 2) (a ^ 2) (b ^ 2) := by
  have := h.mul h ha ha
  simpa only [pow_two] using this

/-- If `a ∈ [l, u]` then `b ∈ [lo · l, hi · u]`. -/
theorem mem_Icc {l u : ℚ} (h : RelRange lo hi a b) (hl : l ≤ a) (hu : a ≤ u) :
    lo * l ≤ b ∧ b ≤ hi * u :=
  ⟨le_trans (by nlinarith [h.lo_nonneg]) h.lo_le, le_trans h.le_hi (by nlinarith [h.hi_nonneg])⟩

end RelRange

end InvSqrt
