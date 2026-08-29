import Mathlib
import InvSqrt.Guess
import InvSqrt.Rounding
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

* `Float.mul_spec`, `Float.sub_spec`: one rounded operation on positive floats whose exact
  result is positive and in the normal range yields a positive normal float that is a `RelApprox`
  of the exact result.
* `Float.half_spec`: `0.5 * x` for positive normal `x`, including the subnormal case.
* `Float.rsqrt_spec`: the end-to-end bound.
-/

/- The magnitude bounds below involve numerals like `2^1024`; allow `norm_num` to evaluate them. -/
set_option exponentiation.threshold 4096

namespace Float

open Float.Model Float.Model.UnpackedFloat InvSqrt

/-! ### Recognizing positive normal floats from their unpacked form -/

/-- A float whose unpacked form is `finite positive m e` with `m` a 53-bit mantissa is positive
normal (the exponent field is then forced into `[1, 2046]`, since subnormals have `m < 2^52`). -/
theorem isPosNormal_of_unpack {x : Float} {m : ℕ} {e : ℤ} {h : 0 < m}
    (hx : x.toModel.unpack = .finite .positive m e h) (hm_lo : 2 ^ 52 ≤ m) (hm_hi : m < 2 ^ 53) :
    x.IsPosNormal := by
  rw [unpack_toModel] at hx
  have hlt := x.toBits.toBitVec.isLt
  have hE : expField x.toBits.toBitVec < 2 ^ 11 := Nat.mod_lt _ (by decide)
  -- the exponent field must be in `[1, 2046]`: otherwise `unpack` is not finite normal
  rcases Nat.lt_or_ge 0 (expField x.toBits.toBitVec) with hE1 | hE0
  · rcases Nat.lt_or_ge (expField x.toBits.toBitVec) 2047 with hE2 | hE3
    · rw [unpack_of_normal _ hE1 (by omega)] at hx
      obtain ⟨hs, hm, he⟩ := UnpackedFloat.finite.inj hx
      -- the sign bit is clear
      have hsign : signField x.toBits.toBitVec = 0 := by
        rw [← toNat_unpackSign]
        by_contra hne
        have : unpackSign (spec := Format.binary64) x.toBits.toBitVec ≠ 0#1 :=
          fun h0 => hne (by simp [h0])
        simp [Sign.ofBitVec, this] at hs
      apply isPosNormal_of_toNat_div <;>
        simp only [expField, signField, UInt64.toNat_toBitVec] at hE1 hE2 hsign ⊢ <;> omega
    · -- exponent field `2047`: `±∞` or `NaN`
      exfalso
      have hexp : unpackExponent (spec := Format.binary64) x.toBits.toBitVec = -1#11 := by
        rw [BitVec.toNat_eq, toNat_unpackExponent, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
        show _ = 2 ^ 11 - 1
        omega
      unfold UnpackedFloat.unpack at hx
      by_cases h0 : unpackMantissa (spec := Format.binary64) x.toBits.toBitVec = 0#52 <;>
        simp [hexp, h0] at hx
  · -- exponent field `0`: zero or subnormal, whose mantissa is `< 2^52`
    exfalso
    have hexp : unpackExponent (spec := Format.binary64) x.toBits.toBitVec = 0#11 := by
      rw [BitVec.toNat_eq, toNat_unpackExponent, BitVec.toNat_ofNat]
      show _ = 0 % 2 ^ 11
      omega
    unfold UnpackedFloat.unpack at hx
    by_cases h0 : unpackMantissa (spec := Format.binary64) x.toBits.toBitVec = 0#52
    · simp [hexp, h0] at hx
    · simp [hexp, h0] at hx
      have := (unpackMantissa (spec := Format.binary64) x.toBits.toBitVec).isLt
      omega

/-- A positive finite float (normal or subnormal), described by its unpacked form. -/
def IsPosFinite (x : Float) : Prop :=
  ∃ (m : ℕ) (e : ℤ) (h : 0 < m), x.toModel.unpack = .finite .positive m e h

theorem IsPosNormal.isPosFinite {x : Float} (h : x.IsPosNormal) : x.IsPosFinite :=
  ⟨_, _, _, isPosNormal_unpack h⟩

theorem IsPosFinite.toRat_pos {x : Float} (h : x.IsPosFinite) : 0 < x.toRat := by
  obtain ⟨m, e, hm, hx⟩ := h
  unfold Float.toRat Float.Model.toRat
  rw [hx, toRat_finite, Sign.apply_positive]
  positivity

/-! ### Magnitudes -/

/-- A positive normal float is `≥ 2^-1022`. -/
theorem toRat_ge_of_isPosNormal {x : Float} (h : x.IsPosNormal) : 1 / 2 ^ 1022 ≤ x.toRat := by
  obtain ⟨hE_lo, -⟩ := h.toNat_div
  rw [toRat_of_isPosNormal h]
  calc (1 / 2 ^ 1022 : ℚ) = 2 ^ 52 * 2 ^ (-1074 : ℤ) := by norm_num [zpow_neg]
    _ ≤ _ := mul_le_mul (by exact_mod_cast Nat.le_add_right _ _)
        (zpow_le_zpow_right₀ one_le_two (by omega)) (by positivity) (by positivity)

/-- A positive normal float is `< 2^1024`. -/
theorem toRat_lt_of_isPosNormal {x : Float} (h : x.IsPosNormal) : x.toRat < 2 ^ 1024 := by
  obtain ⟨h1, h2⟩ := h.toNat_div
  rw [toRat_of_isPosNormal h]
  have hX : ((2 ^ 52 + x.toBits.toNat % 2 ^ 52 : ℕ) : ℚ) < 2 ^ 53 := by
    have hm := Nat.mod_lt x.toBits.toNat (y := 2 ^ 52) (by decide)
    have : 2 ^ 52 + x.toBits.toNat % 2 ^ 52 < 2 ^ 53 := by omega
    exact_mod_cast this
  have hE : (2 : ℚ) ^ ((x.toBits.toNat / 2 ^ 52 : ℕ) - 1075 : ℤ) ≤ 2 ^ (971 : ℤ) :=
    zpow_le_zpow_right₀ one_le_two (by omega)
  calc _ < (2 : ℚ) ^ 53 * 2 ^ ((x.toBits.toNat / 2 ^ 52 : ℕ) - 1075 : ℤ) := by gcongr
    _ ≤ (2 : ℚ) ^ 53 * 2 ^ (971 : ℤ) := by gcongr
    _ = 2 ^ 1024 := by norm_num

/-! ### The constants `0.5` and `1.5` -/

theorem isPosNormal_half : (0.5 : Float).IsPosNormal := by decide
theorem isPosNormal_threeHalves : (1.5 : Float).IsPosNormal := by decide
theorem toRat_half : (0.5 : Float).toRat = 1 / 2 := by decide +kernel
theorem toRat_threeHalves : (1.5 : Float).toRat = 3 / 2 := by decide +kernel

/-! ### One rounded operation -/

/-- Membership of a positive rational in the normal range, in the form used by the rounding
lemmas. -/
theorem abs_mem_normalRange {q : ℚ} (h_lo : 1 / 2 ^ 1022 ≤ q) (h_hi : q < 2 ^ 1023) :
    (2 : ℚ) ^ (-1022 : ℤ) ≤ q.abs ∧ q.abs < 2 ^ (1023 : ℤ) := by
  have hq : 0 ≤ q := le_trans (by positivity) h_lo
  rw [Rat.abs_of_nonneg hq]
  constructor
  · simpa [zpow_neg, one_div] using h_lo
  · simpa using h_hi

/-- `RelApprox` from the rounding lemmas' `RelErr` (for positive exact values). -/
theorem relApprox_of_relErr {q r : ℚ} (hq : 0 < q) (h : RelErr q r) : RelApprox eps q r := by
  obtain ⟨h1, h2⟩ := RelErr.of_pos hq h
  exact ⟨by unfold eps; nlinarith, by unfold eps; nlinarith⟩

/-- **Rounded multiplication.** If `a` is positive (possibly subnormal), `b` is positive normal,
and the exact product lies in the normal range, then `a * b` is positive normal and a
`RelApprox` of the exact product. -/
theorem mul_spec {a b : Float} (ha : a.IsPosFinite) (hb : b.IsPosNormal)
    (h_lo : 1 / 2 ^ 1022 ≤ a.toRat * b.toRat) (h_hi : a.toRat * b.toRat < 2 ^ 1023) :
    (a * b).IsPosNormal ∧ RelApprox eps (a.toRat * b.toRat) (a * b).toRat := by
  obtain ⟨hr_lo, hr_hi⟩ := abs_mem_normalRange h_lo h_hi
  obtain ⟨m₁, e₁, h₁, ha⟩ := ha
  obtain ⟨m, e, h, hu, hR, hr⟩ := toRat_mul ha (isPosNormal_unpack hb)
    (le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ h₁)) hr_lo hr_hi
  refine ⟨isPosNormal_of_unpack hu hR.mant_lo hR.mant_hi, ?_⟩
  exact relApprox_of_relErr (lt_of_lt_of_le (by positivity) h_lo) hr

/-- **Halving.** For positive normal `x`, `0.5 * x` is positive (normal, or subnormal when `x` is
in the bottom binade) and within relative error `2ε = 2⁻⁵²` of `x / 2`. -/
theorem half_spec {x : Float} (hx : x.IsPosNormal) :
    (0.5 * x).IsPosFinite ∧ RelApprox (2 * eps) (x.toRat / 2) (0.5 * x).toRat := by
  have hx_pos := toRat_pos_of_isPosNormal hx
  have hx_lo := toRat_ge_of_isPosNormal hx
  rcases le_or_gt (1 / 2 ^ 1021) x.toRat with h_normal | h_bottom
  · -- `x ≥ 2⁻¹⁰²¹`: the product `x/2` is normal
    obtain ⟨h_norm, h⟩ := mul_spec isPosNormal_half.isPosFinite hx
      (by rw [toRat_half]; linarith) (by rw [toRat_half]; nlinarith [toRat_lt_of_isPosNormal hx])
    rw [toRat_half, one_div_mul_eq_div] at h
    exact ⟨h_norm.isPosFinite, h.mono (by norm_num [eps]) (by positivity)⟩
  · -- `x ∈ [2⁻¹⁰²², 2⁻¹⁰²¹)`: the product `x/2 ∈ [2⁻¹⁰²³, 2⁻¹⁰²²)` is subnormal
    have hprod_pos : 0 < (0.5 : Float).toRat * x.toRat := by rw [toRat_half]; positivity
    obtain ⟨m, e, h, hu, -, -, -, -, herr⟩ := toRat_mul_subnormal
      (isPosNormal_unpack isPosNormal_half) (isPosNormal_unpack hx)
      (le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega)))
      (by rw [Rat.abs_of_nonneg hprod_pos.le, toRat_half]; norm_num [zpow_neg]; linarith)
      (by rw [Rat.abs_of_nonneg hprod_pos.le, toRat_half]; norm_num [zpow_neg]; linarith)
    refine ⟨⟨m, e, h, hu⟩, ?_⟩
    -- `2^52 · |fl - x/2| ≤ x/2`, i.e. relative error `≤ 2⁻⁵² = 2ε`
    rw [toRat_half, one_div_mul_eq_div, ratAbs_eq_abs, ratAbs_eq_abs,
      abs_of_pos (by positivity : (0 : ℚ) < x.toRat / 2)] at herr
    have habs : |(0.5 * x).toRat - x.toRat / 2| ≤ x.toRat / 2 / 2 ^ 52 := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    obtain ⟨h1, h2⟩ := abs_le.mp habs
    exact ⟨by unfold eps; linarith, by unfold eps; linarith⟩

/-- **Rounded subtraction.** If `a, b` are positive normal and the exact difference is positive
and in the normal range, then `a - b` is positive normal and a `RelApprox` of the exact
difference. -/
theorem sub_spec {a b : Float} (ha : a.IsPosNormal) (hb : b.IsPosNormal)
    (h_lo : 1 / 2 ^ 1022 ≤ a.toRat - b.toRat) (h_hi : a.toRat - b.toRat < 2 ^ 1023) :
    (a - b).IsPosNormal ∧ RelApprox eps (a.toRat - b.toRat) (a - b).toRat := by
  obtain ⟨hr_lo, hr_hi⟩ := abs_mem_normalRange h_lo h_hi
  obtain ⟨s, m, e, h, hu, hR, hr⟩ :=
    toRat_sub (isPosNormal_unpack ha) (isPosNormal_unpack hb) hr_lo hr_hi
  have hpos : 0 < a.toRat - b.toRat := lt_of_lt_of_le (by positivity) h_lo
  -- the result is positive, so its sign is `positive`
  have hs : s = .positive := by
    obtain ⟨-, h2⟩ := RelErr.of_pos hpos hr
    have : 0 < (a - b).toRat := by nlinarith
    unfold Float.toRat Float.Model.toRat at this
    rw [hu, toRat_finite] at this
    cases s
    · exfalso
      have : (Sign.apply .negative (m : ℤ) : ℚ) * 2 ^ e ≤ 0 := by
        simp only [Sign.apply]; push_cast
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) (by positivity)
      linarith
    · rfl
  subst hs
  exact ⟨isPosNormal_of_unpack hu hR.mant_lo hR.mant_hi, relApprox_of_relErr hpos hr⟩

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
