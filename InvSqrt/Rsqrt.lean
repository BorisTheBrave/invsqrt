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

/-- `rsqrt x` with the default single Newton step is `rsqrtNewton x (rsqrtGuess x)`. -/
theorem rsqrt_one (x : Float) : rsqrt x = rsqrtNewton x (rsqrtGuess x) := rfl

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
  -- the guess `y` and its bound `t = x y² ∈ [233/250, 107/100]`
  obtain ⟨ht_lo, ht_hi⟩ := rsqrtGuess_spec hx
  have hy := isPosNormal_rsqrtGuess hx
  obtain ⟨⟨hxy_lo, hxy_hi⟩, hy_lo, hy_hi⟩ := rsqrtGuess_magnitude hx hy ht_lo ht_hi
  generalize rsqrtGuess x = y at *
  have hx_pos := toRat_pos_of_isPosNormal hx
  have hy_pos := toRat_pos_of_isPosNormal hy
  have hε := eps_nonneg
  have hε1 := eps_le_one
  -- Step 1: `a = 0.5 * x` (possibly subnormal), `a ≈ x/2`
  obtain ⟨ha_fin, ha⟩ := half_spec hx
  -- Step 2: `b = a * y`; `a y ≈ x y / 2 ∈ [2⁻¹⁰²¹, 2⁹⁹⁹]`
  have hay := ha.mul_const hy_pos.le
  obtain ⟨hb_norm, hb⟩ := mul_spec ha_fin hy
    (by have := hay.lo; unfold eps at *; nlinarith) (by have := hay.hi; unfold eps at *; nlinarith)
  -- Step 3: `c = b * y`; `b y ≈ t/2 ∈ [0.46, 0.54]`
  have hby : RelApprox (4 * eps) (x.toRat * y.toRat ^ 2 / 2) ((0.5 * x * y).toRat * y.toRat) :=
    (((hay.trans hb (by positivity) (by norm_num [eps]) (by norm_num [eps]) hε hε1).mul_const
      hy_pos.le).mono (by norm_num [eps]) (by positivity)).congr (by ring)
  obtain ⟨hc_norm, hc⟩ := mul_spec hb_norm.isPosFinite hy
    (by have := hby.lo; unfold eps at *; nlinarith) (by have := hby.hi; unfold eps at *; nlinarith)
  -- Step 4: `d = 1.5 - c`; `c ∈ [0.45, 0.55]`
  have hc_lo : 45 / 100 ≤ (0.5 * x * y * y).toRat := by
    have := hc.lo; have := hby.lo; unfold eps at *; nlinarith
  have hc_hi : (0.5 * x * y * y).toRat ≤ 55 / 100 := by
    have := hc.hi; have := hby.hi; unfold eps at *; nlinarith
  obtain ⟨hd_norm, hd⟩ := sub_spec isPosNormal_threeHalves hc_norm
    (by rw [toRat_threeHalves]; nlinarith) (by rw [toRat_threeHalves]; nlinarith)
  rw [toRat_threeHalves] at hd
  -- Step 5: `y₁ = y * d`; `y d ≈ y (3/2 - c) ∈ [2⁻¹⁰²¹, 2¹⁰⁰¹]`
  have hyd := hd.const_mul hy_pos.le
  obtain ⟨-, hy₁⟩ := mul_spec hy.isPosFinite hd_norm
    (by have := hyd.lo; unfold eps at *; nlinarith) (by have := hyd.hi; unfold eps at *; nlinarith)
  exact newton_float_bounds hx_pos hy_pos ht_lo ht_hi ha hb hc hd hy₁

end Float
