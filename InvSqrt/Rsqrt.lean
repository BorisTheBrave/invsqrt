import InvSqrt.Guess
import InvSqrt.Float.Ops
import InvSqrt.Analysis.Newton
import InvSqrt.Analysis.Sqrt

/-!
# End-to-end correctness of `Float.rsqrt`

Combining the bound on the bit-hack guess (`Float.rsqrtGuess_spec`), the round-to-nearest lemmas
for `Float`'s `*` and `-` (`InvSqrt/Rounding.lean`) and the rounding-error propagation lemma
(`InvSqrt.newton_float_bounds`), we obtain a theorem about the actual floating-point program
`Float.rsqrt x = rsqrtNewton x (rsqrtGuess x)`:

  `2491/2500 - 2⁻⁴⁸ ≤ x · (rsqrt x)² ≤ 1 + 2⁻⁴⁸`, i.e. `|rsqrt x · √x - 1| < 0.002`,

for every positive normal `x`. For `x` in the bottom binade `[2⁻¹⁰²², 2⁻¹⁰²¹)` the intermediate
`0.5 * x` is subnormal; it is then within relative error `2⁻⁵²` of `x/2` (half a subnormal ulp),
which `InvSqrt.newton_float_bounds` allows for.

The proof mirrors the five operations of the program: each `Float.mul_spec` / `Float.sub_spec`
application needs the exact result to be in the normal range (`rsqrtGuess_magnitude` supplies the
magnitudes of `y` and `x y`), and yields a `RelApprox eps` fed to `newton_float_bounds`.

## Main results

* `Float.rsqrtGuess_newtonStep_spec`: the guess followed by one *exact* Newton step.
* `Float.rsqrtNewton_spec`: one floating-point Newton step approximates the exact step within `5ε`.
* `Float.rsqrt_spec`: the end-to-end bound.
* `Float.rsqrt_real_spec`: the same, stated over `ℝ` as a relative error of `1/√x`:
  `|rsqrt x · √x - 1| < 1/500`.
-/

set_option exponentiation.threshold 4096

namespace Float

open Float.Model Float.Model.UnpackedFloat InvSqrt

/-! ### The main theorem -/

/-- The guess followed by one *exact* Newton step: `2491/2500 ≤ x · y₁² ≤ 1`. -/
theorem rsqrtGuess_newtonStep_spec {x : Float} (hx : x.IsPosNormal) :
    2491 / 2500 ≤ x.toRat * newtonStep x.toRat (rsqrtGuess x).toRat ^ 2 ∧
      x.toRat * newtonStep x.toRat (rsqrtGuess x).toRat ^ 2 ≤ 1 := by
  obtain ⟨h1, h2⟩ := rsqrtGuess_spec hx
  rw [mul_newtonStep_sq]
  exact newton_poly_bounds h1 h2

/-- Magnitudes of an approximation `y` and of `x y`, without square roots: from `t = x y²`,
`(x y)² = x t` and `y² x = t`, with `x ∈ [2⁻¹⁰²², 2¹⁰²⁴)` and `t ∈ [233/250, 107/100]`. -/
theorem magnitude_of_bounds {x y : Float} (hx : x.IsPosNormal) (hy : y.IsPosNormal)
    (ht_lo : 233 / 250 ≤ x.toRat * y.toRat ^ 2) (ht_hi : x.toRat * y.toRat ^ 2 ≤ 107 / 100) :
    (1 / 2 ^ 1020 ≤ x.toRat * y.toRat ∧ x.toRat * y.toRat < 2 ^ 1000) ∧
      (1 / 2 ^ 1020 ≤ y.toRat ∧ y.toRat < 2 ^ 1000) := by
  have hx_pos := hx.toRat_pos
  have hy_pos := hy.toRat_pos
  have hx_lo := hx.toRat_ge
  have hx_hi := hx.toRat_lt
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

/-- **One floating-point Newton step.** If `y` is positive normal with `x y² ∈ [233/250, 107/100]`,
then `rsqrtNewton x y = y * (1.5 - 0.5 * x * y * y)` is positive normal and
`(rsqrtNewton x y).toRat ≈[5 ε] y (3/2 - x y² / 2)`, the exact Newton step; each floating-point
operation is tracked against its ideal rational value. -/
theorem rsqrtNewton_spec {x y : Float} (x_normal : x.IsPosNormal) (y_normal : y.IsPosNormal)
    (xyy_lo : 233 / 250 ≤ x.toRat * y.toRat ^ 2) (xyy_hi : x.toRat * y.toRat ^ 2 ≤ 107 / 100) :
    (rsqrtNewton x y).IsPosNormal ∧
      (rsqrtNewton x y).toRat ≈[5 * eps] y.toRat * (3 / 2 - x.toRat * y.toRat ^ 2 / 2) := by
  obtain ⟨⟨xy_lo, xy_hi⟩, y_lo, y_hi⟩ := magnitude_of_bounds x_normal y_normal xyy_lo xyy_hi
  have x_pos := x_normal.toRat_pos
  have y_pos := y_normal.toRat_pos
  have y_approx := y.relApprox_self
  unfold rsqrtNewton
  -- `a = 0.5 * x`:  `a ≈ x/2` (error `2ε`).
  obtain ⟨a_finite, a_approx⟩ := half_spec x_normal
  -- `b = a * y`:  `b ≈ x/2 · y` (error `3ε + O(ε²)`).
  obtain ⟨b_normal, b_approx⟩ := mul_approx a_finite y_normal a_approx y_approx
  -- `c = b * y`:  `c ≈ x/2 · y · y`, an ideal value in `[0.466, 0.535]` (from xyy_lo/hi)
  -- (error `4ε + O(ε²)`).
  obtain ⟨c_normal, c_approx⟩ := mul_approx b_normal.isPosFinite y_normal b_approx y_approx
  -- `d = 1.5 - c`:  `d ≈ 3/2 - x/2 · y · y`;
  -- the subtraction is well conditioned since `x/2 · y · y ≤ 0.535` (conditioning `≈ 0.55`)
  -- (error `3.3ε + O(ε²)`).
  obtain ⟨d_normal, d_approx⟩ := sub_const_approx (u := 107 / 200) isPosNormal_threeHalves c_normal
    toRat_threeHalves c_approx (by linarith)
  -- `y₁ = y * d`:  `y₁ ≈ y (3/2 - x/2 · y · y) = yd`.
  -- yd is the ideal value of the Newton iteration (full rational precision)
  -- and y₁ the float computed value.
  have yd_lo : 1 / 2 ^ 1021 ≤ y.toRat * (3 / 2 - x.toRat / 2 * y.toRat * y.toRat) := by
    nlinarith [mul_le_mul_of_nonneg_left
      (show (9 : ℚ) / 10 ≤ 3 / 2 - x.toRat / 2 * y.toRat * y.toRat by linarith) y_pos.le]
  have yd_hi : y.toRat * (3 / 2 - x.toRat / 2 * y.toRat * y.toRat) < 2 ^ 1022 := by
    nlinarith [mul_le_mul_of_nonneg_left
      (show 3 / 2 - x.toRat / 2 * y.toRat * y.toRat ≤ (11 : ℚ) / 10 by linarith) y_pos.le]
  obtain ⟨y₁_normal, y₁_approx⟩ := mul_approx y_normal.isPosFinite d_normal y_approx d_approx
  -- The accumulated error is a little tighter than `5 ε`; round it up to that.
  exact ⟨y₁_normal, (y₁_approx.mono (by norm_num [eps]) (by linarith)).congr (by ring)⟩

/-- **Fast inverse square root, end to end.** For every positive normal `x`, the floating-point
program `rsqrt x = y₀ * (1.5 - 0.5 * x * y₀ * y₀)` with `y₀ = rsqrtGuess x` satisfies
`2491/2500 - 2⁻⁴⁸ ≤ x · (rsqrt x)² ≤ 1 + 2⁻⁴⁸`, i.e. `|rsqrt x · √x - 1| < 0.002`. -/
theorem rsqrt_spec {x : Float} (x_normal : x.IsPosNormal) :
    2491 / 2500 - 1 / 2 ^ 48 ≤ x.toRat * (rsqrt x).toRat ^ 2 ∧
      x.toRat * (rsqrt x).toRat ^ 2 ≤ 1 + 1 / 2 ^ 48 := by
  rw [rsqrt_one]
  -- Let y = rsqrtGuess x. Then `x y² ∈ [233/250, 107/100]`.
  obtain ⟨xyy_lo, xyy_hi⟩ := rsqrtGuess_spec x_normal
  have y_normal := isPosNormal_rsqrtGuess x_normal
  generalize rsqrtGuess x = y at *
  -- One Newton step: `y₁ ≈[5ε] yd`, where `yd` is the ideal Newton step of `y`.
  obtain ⟨-, y₁_approx⟩ := rsqrtNewton_spec x_normal y_normal xyy_lo xyy_hi
  -- Since `y` was a good approximation of `1/√x`, `y₁` is an even better one:
  -- `x y₁² ∈ [(1 - 5ε)² · 2491/2500, (1 + 5ε)²]`.
  obtain ⟨h_lo, h_hi⟩ := newton_float_bounds (x_normal.toRat_pos).le
    (y_normal.toRat_pos).le xyy_lo xyy_hi y₁_approx (by linarith [eps_le])
  norm_num [eps] at h_lo h_hi ⊢
  constructor <;> linarith

/-! ### In plain terms: relative error of `1/√x`, over the reals

`x · y² ∈ [lo, hi]` says exactly that `y √x ∈ [√lo, √hi]` (`InvSqrt.abs_mul_sqrt_sub_one_lt`), so
the bounds above restate as relative-error bounds for `y` as an approximation of `1/√x`. -/

/-- **The fast inverse square root, in words.** For every positive normal `x`, the result of the
floating-point program `rsqrt x` (bit hack plus one Newton step, all five operations rounded)
has relative error below `0.2 %` as an approximation of `1/√x`: `|rsqrt x · √x - 1| < 1/500`. -/
theorem rsqrt_real_spec {x : Float} (x_normal : x.IsPosNormal) :
    |((rsqrt x).toRat : ℝ) * Real.sqrt (x.toRat : ℝ) - 1| < 1 / 500 := by
  obtain ⟨h_lo, h_hi⟩ := rsqrt_spec x_normal
  have r_normal : (rsqrt x).IsPosNormal := by
    rw [rsqrt_one]
    obtain ⟨t_lo, t_hi⟩ := rsqrtGuess_spec x_normal
    exact (rsqrtNewton_spec x_normal (isPosNormal_rsqrtGuess x_normal) t_lo t_hi).1
  have h := abs_mul_sqrt_sub_one_lt (c := 1 / 500) x_normal.toRat_pos.le r_normal.toRat_pos.le
    (by norm_num) (by norm_num) h_lo h_hi (by norm_num) (by norm_num)
  rwa [show ((1 / 500 : ℚ) : ℝ) = 1 / 500 by norm_num] at h

end Float
