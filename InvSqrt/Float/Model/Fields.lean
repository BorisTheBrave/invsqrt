import Init.Data.Float

/-!
# Normal `binary64` bit patterns in `Float.Model`

`Float.ofBits` is, in the logical model, `pack ∘ unpack`: it canonicalizes `NaN` payloads.
For the correctness proof of the fast inverse square root we need to know that on *normal*
bit patterns this round trip is the identity, and what `unpack` produces on them.

## Main results

* `Float.Model.unpack_of_normal`: `unpack` of a normal bit pattern `v` is
  `.finite (sign v) (2^52 + manField v) (expField v - 1075)`.
* `Float.Model.pack_unpack_of_normal`: `pack (unpack v) = v` for normal `v`.
-/

namespace Float.Model

open UnpackedFloat

/-- The biased exponent field of a `binary64` bit pattern, as a natural number. -/
abbrev expField (v : BitVec 64) : Nat := v.toNat / 2 ^ 52 % 2 ^ 11

/-- The mantissa (significand) field of a `binary64` bit pattern, as a natural number. -/
abbrev manField (v : BitVec 64) : Nat := v.toNat % 2 ^ 52

/-- The sign bit of a `binary64` bit pattern, as a natural number. -/
abbrev signField (v : BitVec 64) : Nat := v.toNat / 2 ^ 63

/-- `unpackExponent` reads the biased exponent field. -/
theorem toNat_unpackExponent (v : BitVec 64) :
    (unpackExponent (spec := Format.binary64) v).toNat = expField v := by
  simp [unpackExponent, Nat.shiftRight_eq_div_pow]

/-- `unpackMantissa` reads the mantissa field. -/
theorem toNat_unpackMantissa (v : BitVec 64) :
    (unpackMantissa (spec := Format.binary64) v).toNat = manField v := by
  simp [unpackMantissa]

/-- `unpackSign` reads the sign bit. -/
theorem toNat_unpackSign (v : BitVec 64) :
    (unpackSign (spec := Format.binary64) v).toNat = signField v := by
  simp [unpackSign, Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

/-- Prepending the implicit leading `1` bit to a 52-bit mantissa field adds `2^52`. -/
theorem toNat_one_append (v : BitVec 52) : (1#1 ++ v).toNat = 2 ^ 52 + v.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt v.isLt]
  simp

namespace UnpackedFloat.Sign

/-- `Sign.ofBitVec` is a right inverse of `Sign.toBitVec`. -/
theorem toBitVec_ofBitVec (b : BitVec 1) : (Sign.ofBitVec b).toBitVec = b := by
  revert b; decide

/-- A clear sign bit unpacks to `positive`. -/
theorem ofBitVec_eq_positive {b : BitVec 1} (h : b.toNat = 0) : Sign.ofBitVec b = .positive := by
  obtain rfl : b = 0#1 := BitVec.eq_of_toNat_eq (by simpa using h)
  rfl

@[simp] theorem apply_positive (n : Int) : Sign.apply .positive n = n := rfl

end UnpackedFloat.Sign

/-- `unpack` of a normal bit pattern (biased exponent field in `[1, 2046]`). -/
theorem unpack_of_normal (v : BitVec 64) (hE_lo : 1 ≤ expField v) (hE_hi : expField v ≤ 2046) :
    UnpackedFloat.unpack Format.binary64 v =
      .finite (Sign.ofBitVec (unpackSign (spec := Format.binary64) v)) (2 ^ 52 + manField v)
        ((expField v : Int) - 1075) (by omega) := by
  -- the exponent field is neither all ones (`±∞`, `NaN`) nor all zeros (`±0`, subnormal)
  have hE_ne_allOnes : unpackExponent (spec := Format.binary64) v ≠ -1#11 := by
    rw [Ne, BitVec.toNat_eq, toNat_unpackExponent, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
    show ¬ (_ = 2 ^ 11 - 1)
    omega
  have hE_ne_zero : unpackExponent (spec := Format.binary64) v ≠ 0#11 := by
    rw [Ne, BitVec.toNat_eq, toNat_unpackExponent, BitVec.toNat_ofNat]
    show ¬ (_ = 0 % 2 ^ 11)
    omega
  unfold UnpackedFloat.unpack
  simp only [hE_ne_allOnes, hE_ne_zero, ↓reduceIte, toNat_one_append, toNat_unpackMantissa,
    toNat_unpackExponent]
  rfl

/-- `pack` is a left inverse of `unpack` on normal bit patterns. -/
theorem pack_unpack_of_normal (v : BitVec 64) (hE_lo : 1 ≤ expField v)
    (hE_hi : expField v ≤ 2046) :
    UnpackedFloat.pack Format.binary64 (UnpackedFloat.unpack Format.binary64 v) = v := by
  rw [unpack_of_normal v hE_lo hE_hi]
  have hm_lt : manField v < 2 ^ 52 := Nat.mod_lt _ (by decide)
  -- the normalized mantissa `2^52 + m` has exactly 53 bits, so `pack` does not shift it
  have hlog : (2 ^ 52 + manField v).log2 = 52 := by
    rw [Nat.log2_eq_iff (by omega)]; omega
  unfold UnpackedFloat.pack
  simp only [hlog]
  -- the exponent is re-biased back to the original field
  have hbias : ((expField v : Int) - 1075 + ↑Format.binary64.exponentBias +
      ↑Format.binary64.mantissaBitsWithoutImplicit).toNat = expField v := by
    rw [show Format.binary64.exponentBias = 1023 from rfl,
      show Format.binary64.mantissaBitsWithoutImplicit = 52 from rfl]
    omega
  rw [hbias, if_neg (by simp; omega), if_pos (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [packComponents, BitVec.toNat_append, BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt (by exact (BitVec.ofNat 52 _).isLt),
    ← Nat.shiftLeft_add_eq_or_of_lt (by exact (BitVec.ofNat 11 _).isLt),
    Sign.toBitVec_ofBitVec, toNat_unpackSign, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.shiftLeft_eq]
  -- reassemble the three fields into `v.toNat`
  unfold expField manField signField at *
  have hv_lt := v.isLt
  omega

end Float.Model
