import Mathlib.Tactic
import InvSqrt.Guess

/-!
# The Newton–Raphson step in exact arithmetic

If `t = x · y₀²` lies in `[233/250, 107/100]`, then after one *exact* Newton step
`y₁ = y₀ (3/2 - t/2)` we have `x · y₁² = t (3/2 - t/2)² ∈ [249/250, 1]`: the relative error
drops from `< 3.5%` to `< 0.2%`.

The identity behind this is `t (3/2 - t/2)² = 1 - (t - 1)² (3 - (t - 1)) / 4`.

## Main results

* `InvSqrt.newton_poly_identity`: the identity above.
* `InvSqrt.newton_poly_bounds`: the polynomial bound above.
* `Float.rsqrtGuess_ratNewton_spec`: `249/250 ≤ x · y₁² ≤ 1` for the guess followed by one exact
  Newton step.

This file deals with exact rational arithmetic; the rounding errors of the floating-point
Newton step `Float.rsqrtNewton` (four rounded operations, each with relative error `≤ 2^-53`)
are not accounted for here.
-/

namespace InvSqrt

/-- The Newton polynomial in terms of the error `e = t - 1`: `t (3/2 - t/2)² = 1 - e² (3 - e)/4`. -/
theorem newton_poly_identity (t : Rat) :
    t * (3 / 2 - t / 2) ^ 2 = 1 - (t - 1) ^ 2 * (3 - (t - 1)) / 4 := by
  ring

/-- If `t ∈ [233/250, 107/100]` then `t (3/2 - t/2)² ∈ [249/250, 1]`. -/
theorem newton_poly_bounds {t : Rat} (h1 : 233 / 250 ≤ t) (h2 : t ≤ 107 / 100) :
    249 / 250 ≤ t * (3 / 2 - t / 2) ^ 2 ∧ t * (3 / 2 - t / 2) ^ 2 ≤ 1 := by
  rw [newton_poly_identity]
  -- the error `e = t - 1` satisfies `|e| ≤ 7/100`, so `e² ≤ 49/10000` and `3 - e ≥ 0`
  have he_sq : (t - 1) ^ 2 ≤ 49 / 10000 := by nlinarith
  have hcubic_nonneg : 0 ≤ 3 - (t - 1) := by linarith
  constructor
  · -- `e² (3 - e) ≤ (49/10000) · (3 - e) ≤ (49/10000) · (3 + 17/250) < 4/250`
    have := mul_le_mul_of_nonneg_right he_sq hcubic_nonneg
    linarith
  · have := mul_nonneg (sq_nonneg (t - 1)) hcubic_nonneg
    linarith

end InvSqrt

namespace Float

open InvSqrt

/-- The exact Newton step `y ↦ y (3/2 - x/2 · y²)` for `1/√x`, on rationals. -/
def ratNewton (x y : Rat) : Rat := y * (3 / 2 - x / 2 * y ^ 2)

/-- `x · y₁²` after one exact Newton step depends only on `t = x · y₀²`: it is `t (3/2 - t/2)²`. -/
theorem mul_ratNewton_sq (x y : Rat) :
    x * ratNewton x y ^ 2 = (x * y ^ 2) * (3 / 2 - (x * y ^ 2) / 2) ^ 2 := by
  unfold ratNewton; ring

/-- **Fast inverse square root, one exact Newton step.** For positive normal `x`, the guess
`y₀ = rsqrtGuess x` followed by one exact Newton step `y₁` satisfies `249/250 ≤ x · y₁² ≤ 1`,
i.e. `-0.002 < y₁ · √x - 1 ≤ 0`. -/
theorem rsqrtGuess_ratNewton_spec {x : Float} (hx : x.IsPosNormal) :
    249 / 250 ≤ x.toRat * ratNewton x.toRat (rsqrtGuess x).toRat ^ 2 ∧
      x.toRat * ratNewton x.toRat (rsqrtGuess x).toRat ^ 2 ≤ 1 := by
  obtain ⟨h1, h2⟩ := rsqrtGuess_spec hx
  rw [mul_ratNewton_sq]
  exact newton_poly_bounds h1 h2

end Float
