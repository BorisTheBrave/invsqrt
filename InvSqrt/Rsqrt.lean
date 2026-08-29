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
`249/250 - 2⁻⁴⁹ ≤ x · (rsqrt x)² ≤ 1 + 2⁻⁴⁹`, i.e. `|rsqrt x · √x - 1| < 0.002`. -/
theorem rsqrt_spec {x : Float} (hx : x.IsPosNormal) :
    249 / 250 - 1 / 2 ^ 49 ≤ x.toRat * (rsqrt x).toRat ^ 2 ∧
      x.toRat * (rsqrt x).toRat ^ 2 ≤ 1 + 1 / 2 ^ 49 := by
  rw [rsqrt_one]
  -- The guess `y`: `t = x y² ∈ [233/250, 107/100]`, and the magnitudes of `y` and `x y`.
  obtain ⟨t_lo, t_hi⟩ := rsqrtGuess_spec hx
  have y_normal := isPosNormal_rsqrtGuess hx
  obtain ⟨⟨xy_lo, xy_hi⟩, y_lo, y_hi⟩ := rsqrtGuess_magnitude hx y_normal t_lo t_hi
  generalize rsqrtGuess x = y at *
  have x_pos := toRat_pos_of_isPosNormal hx
  have y_pos := toRat_pos_of_isPosNormal y_normal
  have hε := eps_le
  -- `a = 0.5 * x`:  `a ≈ x/2` (error `2ε`; `a` may be subnormal).
  obtain ⟨a_finite, a_approx⟩ := half_spec hx
  -- `b = a * y`:  `a y ≈ x y / 2 ∈ [2⁻¹⁰²¹, 2⁹⁹⁹]`.
  have ay_approx := a_approx.mul_const y_pos.le
  obtain ⟨b_normal, b_approx⟩ := mul_spec a_finite y_normal
    (ay_approx.inNormalRange (by linarith) (by linarith) (by linarith))
  -- `c = b * y`:  `b y ≈ t/2 ∈ [0.466, 0.535]`, so `c ∈ [0.45, 0.55]`.
  have by_approx : RelApprox (4 * eps) (x.toRat * y.toRat ^ 2 / 2) ((0.5 * x * y).toRat * y.toRat) :=
    (((ay_approx.trans b_approx (by positivity) (by linarith [eps_pos]) (by linarith)
      eps_nonneg eps_le_one).mul_const y_pos.le).mono (by nlinarith [eps_pos]) (by positivity)).congr
      (by ring)
  obtain ⟨c_normal, c_approx⟩ := mul_spec b_normal.isPosFinite y_normal
    (by_approx.inNormalRange (by linarith) (by linarith) (by linarith))
  obtain ⟨by_lo, by_hi⟩ := by_approx.mem_Icc (lo := 233 / 500) (hi := 107 / 200) (by linarith)
    (by linarith) (by linarith) (by norm_num)
  obtain ⟨c_lo, c_hi⟩ := c_approx.mem_Icc (by linarith) by_lo by_hi (by norm_num)
  -- `d = 1.5 - c`:  `3/2 - c ∈ [0.95, 1.05]`.
  obtain ⟨d_normal, d_approx⟩ := sub_spec isPosNormal_threeHalves c_normal
    ⟨by rw [toRat_threeHalves]; linarith, by rw [toRat_threeHalves]; linarith⟩
  rw [toRat_threeHalves] at d_approx
  -- `y₁ = y * d`:  `y (3/2 - c) ∈ [2⁻¹⁰²¹, 2¹⁰⁰¹]`.
  have yd_approx := d_approx.const_mul y_pos.le
  obtain ⟨-, y₁_approx⟩ := mul_spec y_normal.isPosFinite d_normal
    (yd_approx.inNormalRange (by linarith) (by nlinarith) (by nlinarith))
  exact newton_float_bounds x_pos y_pos t_lo t_hi a_approx b_approx c_approx d_approx y₁_approx

end Float
