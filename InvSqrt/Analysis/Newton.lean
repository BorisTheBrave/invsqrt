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
* `newton_perturbed_bounds`: the same with `t/2` replaced by a `RelApprox (5 eps)` of it, which is
  what the three rounded multiplications computing `x/2 · y · y` produce.
* `newton_float_bounds`: error propagation through the five rounded operations of the
  floating-point step `y * (1.5 - 0.5 * x * y * y)`, in terms of `RelApprox` hypotheses only:
  `249/250 - 2⁻⁴⁹ ≤ x y₁² ≤ 1 + 2⁻⁴⁹`.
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

/-! ### The perturbed step

With `e = c - t/2`, `t (3/2 - c)² = t (3/2 - t/2)² - 2 t (3/2 - t/2) e + t e²`. -/

/-- The step with `t/2` replaced by an approximation `c` of relative error `5 eps`:
the result stays within `6 eps` of `[249/250, 1]`. -/
theorem newton_perturbed_bounds {t c : ℚ} (ht_lo : 233 / 250 ≤ t) (ht_hi : t ≤ 107 / 100)
    (hc : RelApprox (5 * eps) (t / 2) c) :
    249 / 250 - 6 * eps ≤ t * (3 / 2 - c) ^ 2 ∧ t * (3 / 2 - c) ^ 2 ≤ 1 + 6 * eps := by
  obtain ⟨hp_lo, hp_hi⟩ := newton_poly_bounds ht_lo ht_hi
  obtain ⟨hc_lo, hc_hi⟩ := hc
  -- the perturbation `e = c - t/2` satisfies `|e| ≤ K := 5 eps · 107/200 ≈ 2.7 eps`
  set K : ℚ := 5 * eps * (107 / 200) with hK
  have hεt := mul_le_mul_of_nonneg_left ht_hi eps_nonneg
  have he_hi : c - t / 2 ≤ K := by nlinarith
  have he_lo : -K ≤ c - t / 2 := by nlinarith
  -- `t g₀ = t (3/2 - t/2) ∈ [0, 1.08]`
  have hg_nonneg : 0 ≤ t * (3 / 2 - t / 2) := by nlinarith
  have hg_le : t * (3 / 2 - t / 2) ≤ 108 / 100 := by nlinarith
  -- products bounding the cross term `2 t g₀ e` and the square term `t e²`
  have hcross_hi : (c - t / 2) * (t * (3 / 2 - t / 2)) ≤ K * (108 / 100) := by
    nlinarith [mul_nonneg (sub_nonneg.2 he_hi) hg_nonneg]
  have hcross_lo : -(K * (108 / 100)) ≤ (c - t / 2) * (t * (3 / 2 - t / 2)) := by
    nlinarith [mul_nonneg (neg_le_iff_add_nonneg.1 he_lo) hg_nonneg]
  have hsq_nonneg : 0 ≤ t * (c - t / 2) ^ 2 := by positivity
  have hsq_le : t * (c - t / 2) ^ 2 ≤ 107 / 100 * K ^ 2 := by
    have : (c - t / 2) ^ 2 ≤ K ^ 2 := sq_le_sq' he_lo he_hi
    nlinarith [sq_nonneg (c - t / 2)]
  have hident : t * (3 / 2 - c) ^ 2 =
      t * (3 / 2 - t / 2) ^ 2 - 2 * ((c - t / 2) * (t * (3 / 2 - t / 2))) +
        t * (c - t / 2) ^ 2 := by
    ring
  rw [hident]
  -- `K² ≤ 3K / 1000` since `K ≤ 3/1000`
  have hK0 : 0 ≤ K := by rw [hK]; have := eps_pos; linarith
  have hK_le : K ≤ 3 / 1000 := by rw [hK]; linarith [eps_le]
  have hK_sq : K ^ 2 ≤ 3 * K / 1000 := by nlinarith
  rw [hK] at hcross_hi hcross_lo hsq_le hK_sq
  constructor <;> nlinarith [eps_pos, eps_le]

/-! ### The floating-point step

`y * (1.5 - 0.5 * x * y * y)` performs five rounded operations
`a = fl(x/2)`, `b = fl(a y)`, `c = fl(b y)`, `d = fl(3/2 - c)`, `y₁ = fl(y d)`.
Each is a `RelApprox eps` of its exact value, except `a`, which may be subnormal and is allowed
`2 eps`. -/

/-- **Error propagation through one floating-point Newton step.** -/
theorem newton_float_bounds {x y a b c d y₁ : ℚ} (hx : 0 < x) (hy : 0 < y)
    (ht_lo : 233 / 250 ≤ x * y ^ 2) (ht_hi : x * y ^ 2 ≤ 107 / 100)
    (ha : RelApprox (2 * eps) (x / 2) a) (hb : RelApprox eps (a * y) b)
    (hc : RelApprox eps (b * y) c) (hd : RelApprox eps (3 / 2 - c) d)
    (hy₁ : RelApprox eps (y * d) y₁) :
    249 / 250 - 1 / 2 ^ 49 ≤ x * y₁ ^ 2 ∧ x * y₁ ^ 2 ≤ 1 + 1 / 2 ^ 49 := by
  have hε := eps_nonneg
  have hε1 := eps_le_one
  have hε' := eps_le
  have hε2 : eps * eps ≤ eps / 1000 := by nlinarith
  -- `c` approximates `t/2 = (x/2) y y` through three roundings
  have hc' : RelApprox (5 * eps) (x * y ^ 2 / 2) c := by
    have h₁ := (ha.mul_const hy.le).trans hb (by positivity) (by linarith) (by linarith) hε hε1
    have h₂ := (h₁.mul_const hy.le).trans hc (by positivity) (by nlinarith) (by nlinarith) hε hε1
    exact (h₂.mono (by nlinarith) (by positivity)).congr (by ring)
  obtain ⟨hg_lo, hg_hi⟩ := newton_perturbed_bounds ht_lo ht_hi hc'
  -- `g = 3/2 - c ≥ 0`, and `y₁` approximates `y g` through two roundings
  have hg_nonneg : 0 ≤ 3 / 2 - c := by
    have := hc'.hi; nlinarith [mul_le_mul_of_nonneg_left ht_hi eps_nonneg]
  have hyg_nonneg : 0 ≤ y * (3 / 2 - c) := mul_nonneg hy.le hg_nonneg
  have hy₁' : RelApprox (eps + eps + eps * eps) (y * (3 / 2 - c)) y₁ :=
    (hd.const_mul hy.le).trans hy₁ hyg_nonneg hε hε1 hε hε1
  -- hence `x y₁²` approximates `t g²` within `5 eps`
  have hfinal : RelApprox (5 * eps) (x * y ^ 2 * (3 / 2 - c) ^ 2) (x * y₁ ^ 2) := by
    have := (hy₁'.sq hyg_nonneg (by positivity) (by nlinarith)).const_mul hx.le
    exact (this.mono (by nlinarith) (by positivity)).congr (by ring)
  obtain ⟨hf_lo, hf_hi⟩ := hfinal
  have h49 : (1 : ℚ) / 2 ^ 49 = 16 * eps := by norm_num [eps]
  rw [h49]
  constructor <;> nlinarith

end InvSqrt
