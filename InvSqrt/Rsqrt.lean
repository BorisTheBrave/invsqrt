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
theorem rsqrt_spec {x : Float} (hx : x.IsPosNormal) :
    249 / 250 - 1 / 2 ^ 48 ≤ x.toRat * (rsqrt x).toRat ^ 2 ∧
      x.toRat * (rsqrt x).toRat ^ 2 ≤ 1 + 1 / 2 ^ 48 := by
  rw [rsqrt_one]; unfold rsqrtNewton
  -- The guess `y`: `t = x y² ∈ [233/250, 107/100]`, and the magnitudes of `y` and `x y`.
  obtain ⟨t_lo, t_hi⟩ := rsqrtGuess_spec hx
  have y_normal := isPosNormal_rsqrtGuess hx
  obtain ⟨⟨xy_lo, xy_hi⟩, y_lo, y_hi⟩ := rsqrtGuess_magnitude hx y_normal t_lo t_hi
  generalize rsqrtGuess x = y at *
  have x_pos := toRat_pos_of_isPosNormal hx
  have y_pos := toRat_pos_of_isPosNormal y_normal
  -- `a = 0.5 * x`:  `a ∈ [1 - 2ε, 1 + 2ε] · (x/2)` (`a` may be subnormal).
  obtain ⟨a_finite, a_range⟩ := half_spec hx
  -- `b = a * y`:  `b ≈ x/2 · y`, an ideal value in `[2⁻¹⁰²¹, 2⁹⁹⁹]`.
  obtain ⟨b_normal, b_range⟩ := mul_approx a_finite y_normal a_range RelRange.exact
    (by positivity) y_pos.le (by norm_num [eps]) (by norm_num [eps]) (by linarith) (by linarith)
  -- `c = b * y`:  `c ≈ x/2 · y · y = t/2 ∈ [0.466, 0.535]`.
  obtain ⟨c_normal, c_range⟩ := mul_approx b_normal.isPosFinite y_normal b_range RelRange.exact
    (by positivity) y_pos.le (by norm_num [eps]) (by norm_num [eps]) (by linarith) (by linarith)
  -- `d = 1.5 - c`:  `d ≈ 3/2 - t/2`; the subtraction is well conditioned since `t/2 ≤ 0.535`.
  obtain ⟨d_normal, d_range⟩ := sub_const_approx (u := 107 / 200) isPosNormal_threeHalves c_normal
    toRat_threeHalves c_range (by positivity) (by linarith) (by norm_num) (by norm_num [eps])
    (by norm_num [eps]) (by norm_num [eps]) (by norm_num [eps]) (by linarith) (by linarith)
  -- `y₁ = y * d`:  `y₁ ≈ y (3/2 - t/2)`, an ideal value in `[2⁻¹⁰²¹, 2¹⁰⁰¹]`.
  have yd_lo : 1 / 2 ^ 1021 ≤ y.toRat * (3 / 2 - x.toRat / 2 * y.toRat * y.toRat) := by
    nlinarith [mul_le_mul_of_nonneg_left
      (show (9 : ℚ) / 10 ≤ 3 / 2 - x.toRat / 2 * y.toRat * y.toRat by linarith) y_pos.le]
  have yd_hi : y.toRat * (3 / 2 - x.toRat / 2 * y.toRat * y.toRat) < 2 ^ 1022 := by
    nlinarith [mul_le_mul_of_nonneg_left
      (show 3 / 2 - x.toRat / 2 * y.toRat * y.toRat ≤ (11 : ℚ) / 10 by linarith) y_pos.le]
  obtain ⟨-, y₁_range⟩ := mul_approx y_normal.isPosFinite d_normal RelRange.exact d_range y_pos.le
    (by linarith) (by norm_num [eps]) (by norm_num [eps]) yd_lo yd_hi
  -- Conclude: `x y₁² ∈ [L² · 249/250, H²]` with `L, H` concrete products of `1 ± k ε`.
  obtain ⟨h_lo, h_hi⟩ := newton_float_bounds x_pos.le y_pos.le t_lo t_hi (y₁_range.congr (by ring))
  norm_num [eps] at h_lo h_hi ⊢
  constructor <;> linarith

end Float
