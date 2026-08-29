import InvSqrt.Analysis.RelApprox

/-!
# The Newton–Raphson step for `1/√x`

One Newton step for `1/√x` maps an approximation `y` to `y (3/2 - x y² / 2)`. Writing
`t = x y²` (so `t = 1` exactly when `y = 1/√x`), the step multiplies `t` by `(3/2 - t/2)²`:

  `x · (y (3/2 - t/2))² = t (3/2 - t/2)² = 1 - (t - 1)² (3 - (t - 1)) / 4`.

So if `t ∈ [233/250, 107/100]` (the bound for the bit-hack initial guess) the new value of `t`
lies in `[249/250, 1]`: the relative error drops from `< 3.5 %` to `< 0.2 %`.

## Main results

* `newton_poly_bounds`: the exact step, `249/250 ≤ t (3/2 - t/2)² ≤ 1`.
* `newton_float_bounds`: if the computed `y₁` approximates the exact step to within `δ`, then
  `x y₁² ∈ [(1 - δ)² · 249/250, (1 + δ)²]`.
-/

namespace InvSqrt

/-! ### The exact step -/

/-- The exact Newton step `y ↦ y (3/2 - x/2 · y²)` for `1/√x`. -/
def newtonStep (x y : ℚ) : ℚ := y * (3 / 2 - x / 2 * y ^ 2)

theorem mul_newtonStep_sq (x y : ℚ) :
    x * newtonStep x y ^ 2 = (x * y ^ 2) * (3 / 2 - x * y ^ 2 / 2) ^ 2 := by
  unfold newtonStep; ring

theorem newton_poly_identity (t : ℚ) :
    t * (3 / 2 - t / 2) ^ 2 = 1 - (t - 1) ^ 2 * (3 - (t - 1)) / 4 := by
  ring

/-- The exact step: `t ∈ [233/250, 107/100]` gives `t (3/2 - t/2)² ∈ [249/250, 1]`. -/
theorem newton_poly_bounds {t : ℚ} (ht_lo : 233 / 250 ≤ t) (ht_hi : t ≤ 107 / 100) :
    249 / 250 ≤ t * (3 / 2 - t / 2) ^ 2 ∧ t * (3 / 2 - t / 2) ^ 2 ≤ 1 := by
  rw [newton_poly_identity]
  -- `(t - 1)² ≤ 0.0049` and `3 - (t - 1) ∈ [2.93, 3.07]`, so the correction is in `[0, 0.0038]`
  have he_sq : (t - 1) ^ 2 ≤ 49 / 10000 := by nlinarith
  have hcorr_nonneg : 0 ≤ (t - 1) ^ 2 * (3 - (t - 1)) := mul_nonneg (sq_nonneg _) (by linarith)
  have hcorr_le : (t - 1) ^ 2 * (3 - (t - 1)) ≤ 49 / 10000 * (3 - (t - 1)) :=
    mul_le_mul_of_nonneg_right he_sq (by linarith)
  constructor <;> linarith

/-! ### The floating-point step

`y * (1.5 - 0.5 * x * y * y)` performs five rounded operations; `InvSqrt.Float.Ops` tracks each
intermediate as a `RelApprox` of its ideal value, ending with `y₁ ≈ y (3/2 - t/2)`. -/

/-- **The floating-point step.** If the computed `y₁` approximates the exact Newton step
`y (3/2 - t/2)` to within relative error `δ ≤ 1`, then `x y₁² ∈ [(1 - δ)² · 249/250, (1 + δ)²]`. -/
theorem newton_float_bounds {x y y₁ δ : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht_lo : 233 / 250 ≤ x * y ^ 2) (ht_hi : x * y ^ 2 ≤ 107 / 100)
    (hy₁ : RelApprox δ (y * (3 / 2 - x * y ^ 2 / 2)) y₁) (hδ : δ ≤ 1) :
    (1 - δ) ^ 2 * (249 / 250) ≤ x * y₁ ^ 2 ∧ x * y₁ ^ 2 ≤ (1 + δ) ^ 2 := by
  obtain ⟨hp_lo, hp_hi⟩ := newton_poly_bounds ht_lo ht_hi
  -- `g := y (3/2 - t/2) ≥ 0`, and `x g² = t (3/2 - t/2)²`
  have hg : 0 ≤ y * (3 / 2 - x * y ^ 2 / 2) := mul_nonneg hy (by linarith)
  have hxg : x * (y * (3 / 2 - x * y ^ 2 / 2)) ^ 2 = x * y ^ 2 * (3 / 2 - x * y ^ 2 / 2) ^ 2 := by
    ring
  have hy₁_nonneg : 0 ≤ y₁ := hy₁.nonneg hδ hg
  -- square the two-sided bound on `y₁` and scale by `x`
  have h_lo := pow_le_pow_left₀ (mul_nonneg (by linarith) hg) hy₁.lo 2
  have h_hi := pow_le_pow_left₀ hy₁_nonneg hy₁.hi 2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h_lo hx]
  · nlinarith [mul_le_mul_of_nonneg_left h_hi hx]

end InvSqrt
