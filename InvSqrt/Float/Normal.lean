import InvSqrt.Float.ToRat

/-!
# Positive finite and positive normal floats

* `Float.IsPosFinite x`: `x` is positive and finite, i.e. it unpacks to `finite positive m e`.
* `Float.IsPosNormal x`: `x` is positive and *normal*: positive, finite, and at least the smallest
  normal number `2⁻¹⁰²²` (IEEE 754: the numbers below that are subnormal).

In terms of the bit pattern, `IsPosNormal` says the sign bit is clear and the biased exponent field
lies in `[1, 2046]`; in terms of the canonical unpacked form, that the mantissa has all 53 bits,
`2^52 ≤ m < 2^53`. Both characterizations are proved here and used by the rest of the development.

## Main results

* `Float.isPosNormal_iff_toBits`: the bit-pattern characterization (also gives decidability).
* `Float.IsPosNormal.unpack_eq`, `Float.isPosNormal_of_unpack`: the unpacked characterization.
* `Float.IsPosNormal.toRat_eq`: the value in terms of the bit fields,
  `x = (2^52 + m) · 2^(E - 1075)`.
* `Float.IsPosNormal.toRat_pos`, `Float.IsPosNormal.toRat_ge`, `Float.IsPosNormal.toRat_lt`:
  `0 < x.toRat`, `2⁻¹⁰²² ≤ x.toRat < 2¹⁰²⁴`.
* `Float.isPosNormal_half`, `Float.toRat_half` (and `1.5`): the constants of the Newton step.
-/

/- The magnitude bounds involve numerals like `2^1024`; allow `norm_num` to evaluate them. -/
set_option exponentiation.threshold 4096

namespace Float

open Float.Model Float.Model.UnpackedFloat

/-- A positive finite float (normal or subnormal): it unpacks to `finite positive m e`. -/
def IsPosFinite (x : Float) : Prop :=
  ∃ (m : ℕ) (e : ℤ) (h : 0 < m), x.toModel.unpack = .finite .positive m e h

/-- A positive normal float: positive, finite, and at least the smallest normal `2⁻¹⁰²²`. -/
def IsPosNormal (x : Float) : Prop :=
  x.IsPosFinite ∧ (2 : ℚ) ^ (-1022 : ℤ) ≤ x.toRat

theorem IsPosNormal.isPosFinite {x : Float} (h : x.IsPosNormal) : x.IsPosFinite := h.1

/-! ### Values -/

theorem toRat_eq_of_unpack {x : Float} {m : ℕ} {e : ℤ} {h : 0 < m}
    (hx : x.toModel.unpack = .finite .positive m e h) : x.toRat = (m : ℚ) * 2 ^ e := by
  unfold Float.toRat Float.Model.toRat
  rw [hx, toRat_finite, Sign.apply_positive, Int.cast_natCast]

theorem IsPosFinite.toRat_pos {x : Float} (h : x.IsPosFinite) : 0 < x.toRat := by
  obtain ⟨m, e, hm, hx⟩ := h
  rw [toRat_eq_of_unpack hx]
  positivity

theorem IsPosNormal.toRat_pos {x : Float} (h : x.IsPosNormal) : 0 < x.toRat :=
  h.isPosFinite.toRat_pos

/-- A positive normal float is `≥ 2⁻¹⁰²²`. -/
theorem IsPosNormal.toRat_ge {x : Float} (h : x.IsPosNormal) : 1 / 2 ^ 1022 ≤ x.toRat := by
  simpa [zpow_neg, one_div] using h.2

/-! ### The unpacked characterization: a full 53-bit mantissa -/

/-- A float unpacking to `finite positive m e` with `2^52 ≤ m` and `-1074 ≤ e` (as every
canonical unpacked float has) is positive normal. -/
theorem isPosNormal_of_unpack {x : Float} {m : ℕ} {e : ℤ} {h : 0 < m}
    (hx : x.toModel.unpack = .finite .positive m e h) (hm_lo : 2 ^ 52 ≤ m) (he_lo : -1074 ≤ e) :
    x.IsPosNormal := by
  refine ⟨⟨m, e, h, hx⟩, ?_⟩
  rw [toRat_eq_of_unpack hx]
  calc (2 : ℚ) ^ (-1022 : ℤ) = 2 ^ 52 * 2 ^ (-1074 : ℤ) := by norm_num [zpow_neg]
    _ ≤ (m : ℚ) * 2 ^ e := mul_le_mul (by exact_mod_cast hm_lo)
        (zpow_le_zpow_right₀ one_le_two he_lo) (by positivity) (by positivity)

/-! ### The bit-pattern characterization: biased exponent field in `[1, 2046]` -/

/-- The three fields of a bit pattern whose biased exponent field (including the sign bit as the
top digit) lies in `[1, 2046]`. -/
theorem fields_of_toNat_div {x : Float} (hE_lo : 1 ≤ x.toBits.toNat / 2 ^ 52)
    (hE_hi : x.toBits.toNat / 2 ^ 52 ≤ 2046) :
    expField x.toBits.toBitVec = x.toBits.toNat / 2 ^ 52 ∧
      signField x.toBits.toBitVec = 0 ∧ manField x.toBits.toBitVec = x.toBits.toNat % 2 ^ 52 := by
  have := UInt64.toNat_lt x.toBits
  refine ⟨?_, ?_, ?_⟩ <;> simp only [expField, signField, manField, UInt64.toNat_toBitVec] <;> omega

/-- `unpack` of a bit pattern with biased exponent field in `[1, 2046]`. -/
theorem unpack_of_toNat_div {x : Float} (hE_lo : 1 ≤ x.toBits.toNat / 2 ^ 52)
    (hE_hi : x.toBits.toNat / 2 ^ 52 ≤ 2046) :
    x.toModel.unpack = .finite .positive (2 ^ 52 + x.toBits.toNat % 2 ^ 52)
      ((x.toBits.toNat / 2 ^ 52 : ℕ) - 1075 : ℤ) (by omega) := by
  obtain ⟨hE, hS, hM⟩ := fields_of_toNat_div hE_lo hE_hi
  rw [unpack_toModel, unpack_of_normal _ (by omega) (by omega),
    Sign.ofBitVec_eq_positive (by rw [toNat_unpackSign, hS])]
  simp only [hE, hM]

theorem isPosNormal_of_toNat_div {x : Float} (hE_lo : 1 ≤ x.toBits.toNat / 2 ^ 52)
    (hE_hi : x.toBits.toNat / 2 ^ 52 ≤ 2046) : x.IsPosNormal :=
  isPosNormal_of_unpack (unpack_of_toNat_div hE_lo hE_hi) (Nat.le_add_right _ _) (by omega)

/-- Conversely, a positive normal float has biased exponent field in `[1, 2046]`: the other
exponent fields give `±∞`/`NaN`, or zero/subnormal values below `2⁻¹⁰²²`. -/
theorem IsPosNormal.toNat_div {x : Float} (h : x.IsPosNormal) :
    1 ≤ x.toBits.toNat / 2 ^ 52 ∧ x.toBits.toNat / 2 ^ 52 ≤ 2046 := by
  obtain ⟨⟨m, e, hm, hx⟩, h_ge⟩ := h
  have hval := toRat_eq_of_unpack hx
  rw [unpack_toModel] at hx
  have hlt := x.toBits.toBitVec.isLt
  have hE : expField x.toBits.toBitVec < 2 ^ 11 := Nat.mod_lt _ (by decide)
  rcases Nat.lt_or_ge 0 (expField x.toBits.toBitVec) with hE1 | hE0
  · rcases Nat.lt_or_ge (expField x.toBits.toBitVec) 2047 with hE2 | hE3
    · -- normal exponent field; the sign bit is clear since the sign is `positive`
      rw [unpack_of_normal _ hE1 (by omega)] at hx
      obtain ⟨hs, -, -⟩ := UnpackedFloat.finite.inj hx
      have hsign : signField x.toBits.toBitVec = 0 := by
        rw [← toNat_unpackSign]
        by_contra hne
        have : unpackSign (spec := Format.binary64) x.toBits.toBitVec ≠ 0#1 :=
          fun h0 => hne (by simp [h0])
        simp [Sign.ofBitVec, this] at hs
      simp only [expField, signField, UInt64.toNat_toBitVec] at hE1 hE2 hsign ⊢
      omega
    · -- exponent field `2047`: `±∞` or `NaN`, not finite
      exfalso
      have hexp : unpackExponent (spec := Format.binary64) x.toBits.toBitVec = -1#11 := by
        rw [BitVec.toNat_eq, toNat_unpackExponent, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
        show _ = 2 ^ 11 - 1
        omega
      unfold UnpackedFloat.unpack at hx
      by_cases h0 : unpackMantissa (spec := Format.binary64) x.toBits.toBitVec = 0#52 <;>
        simp [hexp, h0] at hx
  · -- exponent field `0`: zero, or a subnormal `m · 2⁻¹⁰⁷⁴` with `m < 2^52`, below `2⁻¹⁰²²`
    exfalso
    have hexp : unpackExponent (spec := Format.binary64) x.toBits.toBitVec = 0#11 := by
      rw [BitVec.toNat_eq, toNat_unpackExponent, BitVec.toNat_ofNat]
      show _ = 0 % 2 ^ 11
      omega
    unfold UnpackedFloat.unpack at hx
    by_cases h0 : unpackMantissa (spec := Format.binary64) x.toBits.toBitVec = 0#52
    · simp [hexp, h0] at hx
    · simp [hexp, h0] at hx
      obtain ⟨-, hm_eq, he_eq⟩ := hx
      have hm_lt : m < 2 ^ 52 := by
        have := (unpackMantissa (spec := Format.binary64) x.toBits.toBitVec).isLt
        omega
      have he : e = -1074 := by
        have e1 : Format.binary64.exponentBias = 1023 := rfl
        simp [e1] at he_eq
        omega
      rw [hval, he] at h_ge
      have : (m : ℚ) * 2 ^ (-1074 : ℤ) < 2 ^ 52 * 2 ^ (-1074 : ℤ) :=
        mul_lt_mul_of_pos_right (by exact_mod_cast hm_lt) (by positivity)
      have h2 : (2 : ℚ) ^ 52 * 2 ^ (-1074 : ℤ) = 2 ^ (-1022 : ℤ) := by norm_num [zpow_neg]
      linarith

theorem isPosNormal_iff_toBits (x : Float) :
    x.IsPosNormal ↔ 1 ≤ x.toBits.toNat / 2 ^ 52 ∧ x.toBits.toNat / 2 ^ 52 ≤ 2046 :=
  ⟨IsPosNormal.toNat_div, fun h => isPosNormal_of_toNat_div h.1 h.2⟩

instance : DecidablePred IsPosNormal := fun x =>
  decidable_of_iff _ (isPosNormal_iff_toBits x).symm

/-- The fields of a positive normal float. -/
theorem IsPosNormal.fields {x : Float} (h : x.IsPosNormal) :
    expField x.toBits.toBitVec = x.toBits.toNat / 2 ^ 52 ∧
      signField x.toBits.toBitVec = 0 ∧ manField x.toBits.toBitVec = x.toBits.toNat % 2 ^ 52 :=
  fields_of_toNat_div h.toNat_div.1 h.toNat_div.2

/-- `unpack` of a positive normal float: mantissa `2^52 + m`, exponent `E - 1075`. -/
theorem IsPosNormal.unpack_eq {x : Float} (h : x.IsPosNormal) :
    x.toModel.unpack = .finite .positive (2 ^ 52 + x.toBits.toNat % 2 ^ 52)
      ((x.toBits.toNat / 2 ^ 52 : ℕ) - 1075 : ℤ) (by omega) :=
  unpack_of_toNat_div h.toNat_div.1 h.toNat_div.2

/-- The exact value of a positive normal float in terms of its exponent and mantissa fields:
`x = (2^52 + m) · 2^(E - 1075)`. -/
theorem IsPosNormal.toRat_eq {x : Float} (h : x.IsPosNormal) :
    x.toRat = ((2 ^ 52 + x.toBits.toNat % 2 ^ 52 : ℕ) : ℚ) *
      2 ^ ((x.toBits.toNat / 2 ^ 52 : ℕ) - 1075 : ℤ) :=
  toRat_eq_of_unpack h.unpack_eq

/-- A positive normal float is `< 2^1024`. -/
theorem IsPosNormal.toRat_lt {x : Float} (h : x.IsPosNormal) : x.toRat < 2 ^ 1024 := by
  obtain ⟨h1, h2⟩ := h.toNat_div
  rw [h.toRat_eq]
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

end Float
