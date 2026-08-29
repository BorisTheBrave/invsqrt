import InvSqrt.Guess
import InvSqrt.Float.Ops
import InvSqrt.Analysis.Newton

/-!
# End-to-end correctness of `Float.rsqrt`

Combining the bound on the bit-hack guess (`Float.rsqrtGuess_spec`), the round-to-nearest lemmas
for `Float`'s `*` and `-` (`InvSqrt/Rounding.lean`) and the rounding-error propagation lemma
(`InvSqrt.newton_float_bounds`), we obtain a theorem about the actual floating-point program
`Float.rsqrt x = rsqrtNewton x (rsqrtGuess x)`:

  `249/250 - 2⁻⁵⁰ ≤ x · (rsqrt x)² ≤ 1 + 2⁻⁵⁰`, i.e. `|rsqrt x · √x - 1| < 0.002`,

for every positive normal `x`. For `x` in the bottom binade `[2⁻¹⁰²², 2⁻¹⁰²¹)` the intermediate
`0.5 * x` is subnormal; it is then within relative error `2⁻⁵²` of `x/2` (half a subnormal ulp),
which `InvSqrt.newton_float_bounds` allows for.

The proof mirrors the five operations of the program: each `Float.mul_spec` / `Float.sub_spec`
application needs the exact result to be in the normal range (`rsqrtGuess_magnitude` supplies the
magnitudes of `y` and `x y`), and yields a `RelApprox eps` fed to `newton_float_bounds`.

## Main results

* `Float.rsqrtGuess_newtonStep_spec`: the guess followed by one *exact* Newton step.
* `Float.rsqrt_spec`: the end-to-end bound.
-/

set_option exponentiation.threshold 4096

namespace Float

open Float.Model Float.Model.UnpackedFloat InvSqrt

/-! ### The main theorem -/

/-- The guess followed by one *exact* Newton step: `249/250 ≤ x · y₁² ≤ 1`. -/
theorem rsqrtGuess_newtonStep_spec {x : Float} (hx : x.IsPosNormal) :
    249 / 250 ≤ x.toRat * newtonStep x.toRat (rsqrtGuess x).toRat ^ 2 ∧
      x.toRat * newtonStep x.toRat (rsqrtGuess x).toRat ^ 2 ≤ 1 := by
  obtain ⟨h1, h2⟩ := rsqrtGuess_spec hx
  rw [mul_newtonStep_sq]
  exact newton_poly_bounds h1 h2

/-- Magnitudes of the guess `y` and of `x y`, without square roots: from `t = x y²`,
`(x y)² = x t` and `y² x = t`, with `x ∈ [2⁻¹⁰²², 2¹⁰²⁴)` and `t ∈ [233/250, 107/100]`. -/
theorem rsqrtGuess_magnitude {x y : Float} (hx : x.IsPosNormal) (hy : y.IsPosNormal)
    (ht_lo : 233 / 250 ≤ x.toRat * y.toRat ^ 2) (ht_hi : x.toRat * y.toRat ^ 2 ≤ 107 / 100) :
    (1 / 2 ^ 1020 ≤ x.toRat * y.toRat ∧ x.toRat * y.toRat < 2 ^ 1000) ∧
      (1 / 2 ^ 1020 ≤ y.toRat ∧ y.toRat < 2 ^ 1000) := by
  have hx_pos := toRat_pos_of_isPosNormal hx
  have hy_pos := toRat_pos_of_isPosNormal hy
  have hx_lo := toRat_ge_of_isPosNormal hx
  have hx_hi := toRat_lt_of_isPosNormal hx
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1
    calc (1 / 2 ^ 1020 : ℚ) ^ 2 ≤ 1 / 2 ^ 1022 * (233 / 250) := by norm_num
      _ ≤ x.toRat * (x.toRat * y.toRat ^ 2) := by gcongr
      _ = (x.toRat * y.toRat) ^ 2 := by ring
  · apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1
    calc (x.toRat * y.toRat) ^ 2 = x.toRat * (x.toRat * y.toRat ^ 2) := by ring
      _ ≤ x.toRat * (107 / 100) := by gcongr
      _ < 2 ^ 1024 * (107 / 100) := by gcongr
      _ ≤ (2 ^ 1000 : ℚ) ^ 2 := by norm_num
  · by_contra hlt
    have hlt := not_le.mp hlt
    have : y.toRat ^ 2 * x.toRat < (1 / 2 ^ 1020 : ℚ) ^ 2 * 2 ^ 1024 := by gcongr
    nlinarith
  · by_contra hle
    have hle := not_lt.mp hle
    have : (2 ^ 1000 : ℚ) ^ 2 * (1 / 2 ^ 1022) ≤ y.toRat ^ 2 * x.toRat := by gcongr
    nlinarith

/-- **Fast inverse square root, end to end.** For every positive normal `x`, the floating-point
program `rsqrt x = y₀ * (1.5 - 0.5 * x * y₀ * y₀)` with `y₀ = rsqrtGuess x` satisfies
`249/250 - 2⁻⁴⁸ ≤ x · (rsqrt x)² ≤ 1 + 2⁻⁴⁸`, i.e. `|rsqrt x · √x - 1| < 0.002`.

Each intermediate is tracked as a relative range of its ideal value; the ranges multiply through
the five operations, and the final numeric evaluation happens once, in the last line. -/
theorem rsqrt_spec {x : Float} (x_normal : x.IsPosNormal) :
    249 / 250 - 1 / 2 ^ 48 ≤ x.toRat * (rsqrt x).toRat ^ 2 ∧
      x.toRat * (rsqrt x).toRat ^ 2 ≤ 1 + 1 / 2 ^ 48 := by
  rw [rsqrt_one]
  -- Let y = rsqrtGuess x
  -- Then `x y² ∈ [233/250, 107/100]`
  -- and  `x y  ∈ [1/2 ^ 1020, 2 ^ 1000)`
  -- and  `  y  ∈ [1/2 ^ 1020, 2 ^ 1000)`.
  obtain ⟨xyy_lo, xyy_hi⟩ := rsqrtGuess_spec x_normal
  have y_normal := isPosNormal_rsqrtGuess x_normal
  obtain ⟨⟨xy_lo, xy_hi⟩, y_lo, y_hi⟩ := rsqrtGuess_magnitude x_normal y_normal xyy_lo xyy_hi
  generalize rsqrtGuess x = y at *
  have x_pos := toRat_pos_of_isPosNormal x_normal
  have y_pos := toRat_pos_of_isPosNormal y_normal
  have y_approx := y.relApprox_self
  -- At this point, we've got all the facts about y
  -- Now to apply one step of the Newton iteration on y,
  -- tracking the accuracy of the floating point operations vs the ideal rational precision.
  unfold rsqrtNewton
  -- `a = 0.5 * x`:  `a ≈ x/2` (`a` may be subnormal).
  obtain ⟨a_finite, a_approx⟩ := half_spec x_normal
  -- `b = a * y`:  `b ≈  x/ 2 · y`.
  obtain ⟨b_normal, b_approx⟩ := mul_approx a_finite y_normal a_approx y_approx
  -- `c = b * y`:  `c ≈ x / 2 · y · y ∈ [0.466, 0.535]` (from xyy_lo/hi).
  obtain ⟨c_normal, c_approx⟩ := mul_approx b_normal.isPosFinite y_normal b_approx y_approx
  -- `d = 1.5 - c`:  `d ≈ 3/2 - x / 2 · y · y`
  -- the subtraction is well conditioned since `x / 2 · y · y ≤ 0.535`.
  obtain ⟨d_normal, d_approx⟩ := sub_const_approx (u := 107 / 200) isPosNormal_threeHalves c_normal
    toRat_threeHalves c_approx (by linarith)
  -- `y₁ = y * d`:  `y₁ ≈ y (3/2 - x / 2 · y · y) = yd`.
  -- yd is the ideal value of the Newton iteration (full rational precision)
  -- and y₁ the float computed value.
  have yd_lo : 1 / 2 ^ 1021 ≤ y.toRat * (3 / 2 - x.toRat / 2 * y.toRat * y.toRat) := by
    nlinarith [mul_le_mul_of_nonneg_left
      (show (9 : ℚ) / 10 ≤ 3 / 2 - x.toRat / 2 * y.toRat * y.toRat by linarith) y_pos.le]
  have yd_hi : y.toRat * (3 / 2 - x.toRat / 2 * y.toRat * y.toRat) < 2 ^ 1022 := by
    nlinarith [mul_le_mul_of_nonneg_left
      (show 3 / 2 - x.toRat / 2 * y.toRat * y.toRat ≤ (11 : ℚ) / 10 by linarith) y_pos.le]
  obtain ⟨-, y₁_approx⟩ := mul_approx y_normal.isPosFinite d_normal y_approx d_approx
    (hAB_lo := yd_lo) (hAB_hi := yd_hi)
  -- The accumulated error is a little tighter than `5 ε`; round it up to that.
  have y₁_5eps : RelApprox (5 * eps) (y.toRat * (3 / 2 - x.toRat / 2 * y.toRat * y.toRat))
      (y * (1.5 - 0.5 * x * y * y)).toRat :=
    y₁_approx.mono (by norm_num [eps]) (by linarith)

  -- Given y₁ is a good approximation of yd, which is an ideal newton step of y
  -- and that y itself was a good approximation of the inverse square of x
  -- conclude that y₁ is an even better approximation of the inverse square of x.
  -- Specifically `x y₁² ∈ [(1 - 5ε)² · 249/250, (1 + 5ε)²]`.
  obtain ⟨h_lo, h_hi⟩ := newton_float_bounds x_pos.le y_pos.le xyy_lo xyy_hi
    (y₁_5eps.congr (by ring)) (by linarith [eps_le])
  norm_num [eps] at h_lo h_hi ⊢
  constructor <;> linarith

end Float
