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

/-- `rsqrt x` with the default single Newton step is `rsqrtNewton x (rsqrtGuess x)`. -/
theorem rsqrt_one (x : Float) : rsqrt x = rsqrtNewton x (rsqrtGuess x) := rfl

/-- **Fast inverse square root, end to end.** For every positive normal `x ≥ 2⁻¹⁰²¹`, the
floating-point program `rsqrt x = y₀ * (1.5 - 0.5 * x * y₀ * y₀)` with `y₀ = rsqrtGuess x`
satisfies `249/250 - 2⁻⁵⁰ ≤ x · (rsqrt x)² ≤ 1 + 2⁻⁵⁰`, i.e. `|rsqrt x · √x - 1| < 0.002`. -/
theorem rsqrt_spec {x : Float} (hx : x.IsPosNormal) :
    249 / 250 - 1 / 2 ^ 49 ≤ x.toRat * (rsqrt x).toRat ^ 2 ∧
      x.toRat * (rsqrt x).toRat ^ 2 ≤ 1 + 1 / 2 ^ 49 := by
  rw [rsqrt_one]
  -- the guess `y` and its bound `t = x y² ∈ [233/250, 107/100]`
  obtain ⟨ht_lo, ht_hi⟩ := rsqrtGuess_spec hx
  have hy := isPosNormal_rsqrtGuess hx
  generalize rsqrtGuess x = y at *
  have hx_pos := toRat_pos_of_isPosNormal hx
  have hy_pos := toRat_pos_of_isPosNormal hy
  have hx_lo := toRat_ge_of_isPosNormal hx
  have hx_hi := toRat_lt_of_isPosNormal hx
  -- magnitudes of `y` and `x y`, without square roots: `(x y)² = x t` and `y² x = t`
  have hxy_lo : 1 / 2 ^ 1020 ≤ x.toRat * y.toRat := by
    have h : (1 / 2 ^ 1020 : ℚ) ^ 2 ≤ (x.toRat * y.toRat) ^ 2 := by
      calc (1 / 2 ^ 1020 : ℚ) ^ 2 ≤ 1 / 2 ^ 1022 * (233 / 250) := by norm_num
        _ ≤ x.toRat * (x.toRat * y.toRat ^ 2) := by gcongr
        _ = (x.toRat * y.toRat) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h
  have hxy_hi : x.toRat * y.toRat < 2 ^ 1000 := by
    have h : (x.toRat * y.toRat) ^ 2 < (2 ^ 1000 : ℚ) ^ 2 := by
      calc (x.toRat * y.toRat) ^ 2 = x.toRat * (x.toRat * y.toRat ^ 2) := by ring
        _ ≤ x.toRat * (107 / 100) := by gcongr
        _ < 2 ^ 1024 * (107 / 100) := by gcongr
        _ ≤ (2 ^ 1000 : ℚ) ^ 2 := by norm_num
    exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h
  have hy_lo : 1 / 2 ^ 1020 ≤ y.toRat := by
    by_contra hlt
    have hlt := not_le.mp hlt
    have : y.toRat ^ 2 * x.toRat < (1 / 2 ^ 1020 : ℚ) ^ 2 * 2 ^ 1024 := by gcongr
    nlinarith
  have hy_hi : y.toRat < 2 ^ 1000 := by
    by_contra hle
    have hle := not_lt.mp hle
    have : (2 ^ 1000 : ℚ) ^ 2 * (1 / 2 ^ 1022) ≤ y.toRat ^ 2 * x.toRat := by gcongr
    nlinarith
  have hε0 : 0 ≤ 1 - eps := by norm_num [eps]
  have hε1 : 0 ≤ 1 + eps := by norm_num [eps]
  have hε2 : 0 ≤ 1 - 2 * eps := by norm_num [eps]
  -- Step 1: `a = 0.5 * x` (possibly subnormal)
  obtain ⟨ha_fin, ha⟩ := half_spec hx
  have ha_pos : 0 < (0.5 * x).toRat := ha_fin.toRat_pos
  -- Step 2: `b = a * y`
  obtain ⟨hb_norm, hb⟩ := mul_spec ha_fin hy
    (by nlinarith [ha.lo, mul_le_mul_of_nonneg_right ha.lo hy_pos.le])
    (by nlinarith [ha.hi, mul_le_mul_of_nonneg_right ha.hi hy_pos.le])
  have hb_pos : 0 < (0.5 * x * y).toRat := hb.pos (by norm_num [eps]) (by positivity)
  -- `b y ≈ t/2 ∈ [0.46, 0.54]`
  have hby_lo : 46 / 100 ≤ (0.5 * x * y).toRat * y.toRat := by
    calc (46 / 100 : ℚ) ≤ (1 - eps) * ((1 - 2 * eps) * (x.toRat / 2) * y.toRat) * y.toRat := by
          unfold eps at *; nlinarith
      _ ≤ (1 - eps) * ((0.5 * x).toRat * y.toRat) * y.toRat := by gcongr; exact ha.lo
      _ ≤ (0.5 * x * y).toRat * y.toRat := by gcongr; exact hb.lo
  have hby_hi : (0.5 * x * y).toRat * y.toRat ≤ 54 / 100 := by
    calc (0.5 * x * y).toRat * y.toRat ≤ (1 + eps) * ((0.5 * x).toRat * y.toRat) * y.toRat := by
          gcongr; exact hb.hi
      _ ≤ (1 + eps) * ((1 + 2 * eps) * (x.toRat / 2) * y.toRat) * y.toRat := by
          gcongr; exact ha.hi
      _ ≤ 54 / 100 := by unfold eps at *; nlinarith
  -- Step 3: `c = b * y`
  obtain ⟨hc_norm, hc⟩ := mul_spec hb_norm.isPosFinite hy (by nlinarith) (by nlinarith)
  have hc_lo : 45 / 100 ≤ (0.5 * x * y * y).toRat := by
    have := hc.lo; unfold eps at *; nlinarith
  have hc_hi : (0.5 * x * y * y).toRat ≤ 55 / 100 := by
    have := hc.hi; unfold eps at *; nlinarith
  -- Step 4: `d = 1.5 - c`
  obtain ⟨hd_norm, hd⟩ := sub_spec isPosNormal_threeHalves hc_norm
    (by rw [toRat_threeHalves]; nlinarith) (by rw [toRat_threeHalves]; nlinarith)
  rw [toRat_threeHalves] at hd
  have hd_lo : 9 / 10 ≤ (1.5 - 0.5 * x * y * y).toRat := by
    have := hd.lo; unfold eps at *; nlinarith
  have hd_hi : (1.5 - 0.5 * x * y * y).toRat ≤ 11 / 10 := by
    have := hd.hi; unfold eps at *; nlinarith
  -- Step 5: `y₁ = y * d`
  obtain ⟨-, hy₁⟩ := mul_spec hy.isPosFinite hd_norm (by nlinarith) (by nlinarith)
  exact newton_float_bounds hx_pos hy_pos ht_lo ht_hi ha hb hc hd hy₁

end Float
