import InvSqrt.Guess

/-!
# The Newton–Raphson step in exact arithmetic

If `t = x · y₀²` lies in `[233/250, 107/100]`, then after one *exact* Newton step
`y₁ = y₀ (3/2 - t/2)` we have `x · y₁² = t (3/2 - t/2)² ∈ [249/250, 1]`: the relative error
drops from `< 3.5%` to `< 0.2%`.

The identity behind this is `t (3/2 - t/2)² = 1 - (t - 1)² (3 - (t - 1)) / 4`.

## Main results

* `InvSqrt.newton_poly_bounds`: the polynomial bound above.
* `Float.rsqrtGuess_ratNewton_spec`: `249/250 ≤ x · y₁² ≤ 1` for the guess followed by one exact
  Newton step.

This file deals with exact rational arithmetic; the rounding errors of the floating-point
Newton step `Float.rsqrtNewton` (four rounded operations, each with relative error `≤ 2^-53`)
are not accounted for here.
-/

namespace InvSqrt

theorem newton_poly_bounds {t : Rat} (h1 : 233 / 250 ≤ t) (h2 : t ≤ 107 / 100) :
    249 / 250 ≤ t * (3 / 2 - t / 2) ^ 2 ∧ t * (3 / 2 - t / 2) ^ 2 ≤ 1 := by
  have hA : 0 ≤ (107 / 100 - t) * (t - 233 / 250) := Rat.mul_nonneg (by grind) (by grind)
  have hsq : 0 ≤ 49 / 10000 - (t - 1) ^ 2 := by grind
  have hB : 0 ≤ (49 / 10000 - (t - 1) ^ 2) * (3 - (t - 1)) := Rat.mul_nonneg hsq (by grind)
  have hC : 0 ≤ (t - 1) ^ 2 * (3 - (t - 1)) :=
    Rat.mul_nonneg Lean.Grind.OrderedRing.sq_nonneg (by grind)
  constructor <;> grind

end InvSqrt

namespace Float

open InvSqrt

/-- The exact Newton step `y ↦ y (3/2 - x/2 · y²)` for `1/√x`, on rationals. -/
def ratNewton (x y : Rat) : Rat := y * (3 / 2 - x / 2 * y ^ 2)

theorem mul_ratNewton_sq (x y : Rat) :
    x * ratNewton x y ^ 2 = (x * y ^ 2) * (3 / 2 - (x * y ^ 2) / 2) ^ 2 := by
  unfold ratNewton; grind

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
