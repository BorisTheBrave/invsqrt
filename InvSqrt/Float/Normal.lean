import InvSqrt.Float.ToRat

/-!
# Positive normal floats

`Float.IsPosNormal x` says that `x` is a positive normal `binary64` number: sign bit clear and
biased exponent field in `[1, 2046]`. Such an `x` unpacks to `finite positive (2^52 + m) (E - 1075)`
with `m < 2^52` and `E ∈ [1, 2046]`, so `x.toRat = (2^52 + m) · 2^(E - 1075) ∈ [2⁻¹⁰²², 2¹⁰²⁴)`.

`Float.IsPosFinite x` is the weaker "positive and finite (possibly subnormal)".

## Main results

* `Float.isPosNormal_unpack`, `Float.isPosNormal_of_unpack`: `IsPosNormal` in terms of `unpack`.
* `Float.toRat_of_isPosNormal`: the value in terms of the bit fields.
* `Float.toRat_pos_of_isPosNormal`, `Float.toRat_ge_of_isPosNormal`,
  `Float.toRat_lt_of_isPosNormal`: `0 < x.toRat`, `2⁻¹⁰²² ≤ x.toRat < 2¹⁰²⁴`.
* `Float.isPosNormal_half`, `Float.toRat_half` (and `1.5`): the constants of the Newton step.
-/

/- The magnitude bounds involve numerals like `2^1024`; allow `norm_num` to evaluate them. -/
set_option exponentiation.threshold 4096

namespace Float

open Float.Model Float.Model.UnpackedFloat

/-- A `Float` is a *positive normal* number if its sign bit is clear and its biased exponent
field lies in `[1, 2046]`, i.e. it is neither `±0`, subnormal, `±∞`, `NaN`, nor negative. -/
def IsPosNormal (x : Float) : Prop :=
  (1 : UInt64) ≤ x.toBits >>> 52 ∧ x.toBits >>> 52 ≤ (2046 : UInt64)

instance : DecidablePred IsPosNormal := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- A positive finite float (normal or subnormal), described by its unpacked form. -/
def IsPosFinite (x : Float) : Prop :=
  ∃ (m : ℕ) (e : ℤ) (h : 0 < m), x.toModel.unpack = .finite .positive m e h

/-! ### The bit fields -/

theorem IsPosNormal.toNat_div {x : Float} (h : x.IsPosNormal) :
    1 ≤ x.toBits.toNat / 2 ^ 52 ∧ x.toBits.toNat / 2 ^ 52 ≤ 2046 := by
  obtain ⟨h1, h2⟩ := h
  simp [UInt64.le_iff_toNat_le, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] at h1 h2
  omega

theorem isPosNormal_of_toNat_div {x : Float} (hE_lo : 1 ≤ x.toBits.toNat / 2 ^ 52)
    (hE_hi : x.toBits.toNat / 2 ^ 52 ≤ 2046) : x.IsPosNormal := by
  constructor <;>
    simp [UInt64.le_iff_toNat_le, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] <;> omega

/-- The three fields of the bit pattern of a positive normal float. -/
theorem IsPosNormal.fields {x : Float} (h : x.IsPosNormal) :
    expField x.toBits.toBitVec = x.toBits.toNat / 2 ^ 52 ∧
      signField x.toBits.toBitVec = 0 ∧ manField x.toBits.toBitVec = x.toBits.toNat % 2 ^ 52 := by
  obtain ⟨hE_lo, hE_hi⟩ := h.toNat_div
  have := UInt64.toNat_lt x.toBits
  refine ⟨?_, ?_, ?_⟩ <;> simp only [expField, signField, manField, UInt64.toNat_toBitVec] <;> omega

/-! ### `IsPosNormal` in terms of `unpack` -/

/-- `unpack` of a positive normal float: mantissa `2^52 + m`, exponent `E - 1075`. -/
theorem isPosNormal_unpack {x : Float} (h : x.IsPosNormal) :
    x.toModel.unpack = .finite .positive (2 ^ 52 + x.toBits.toNat % 2 ^ 52)
      ((x.toBits.toNat / 2 ^ 52 : ℕ) - 1075 : ℤ) (by omega) := by
  obtain ⟨hE_lo, hE_hi⟩ := h.toNat_div
  obtain ⟨hE, hS, hM⟩ := h.fields
  rw [unpack_toModel, unpack_of_normal _ (by omega) (by omega),
    Sign.ofBitVec_eq_positive (by rw [toNat_unpackSign, hS])]
  simp only [hE, hM]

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

theorem IsPosNormal.isPosFinite {x : Float} (h : x.IsPosNormal) : x.IsPosFinite :=
  ⟨_, _, _, isPosNormal_unpack h⟩

/-! ### The value -/

/-- The exact value of a positive normal float in terms of its exponent and mantissa fields:
`x = (2^52 + m) · 2^(E - 1075)`. -/
theorem toRat_of_isPosNormal {x : Float} (h : x.IsPosNormal) :
    x.toRat = ((2 ^ 52 + x.toBits.toNat % 2 ^ 52 : ℕ) : ℚ) *
      2 ^ ((x.toBits.toNat / 2 ^ 52 : ℕ) - 1075 : ℤ) := by
  unfold Float.toRat Float.Model.toRat
  rw [isPosNormal_unpack h, toRat_finite, Sign.apply_positive, Int.cast_natCast]

theorem IsPosFinite.toRat_pos {x : Float} (h : x.IsPosFinite) : 0 < x.toRat := by
  obtain ⟨m, e, hm, hx⟩ := h
  unfold Float.toRat Float.Model.toRat
  rw [hx, toRat_finite, Sign.apply_positive]
  positivity

theorem toRat_pos_of_isPosNormal {x : Float} (h : x.IsPosNormal) : 0 < x.toRat :=
  h.isPosFinite.toRat_pos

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

end Float
