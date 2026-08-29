import InvSqrt.Float.Rounding.MulSub

/-!
# Lifting to `Float.Model`: packing canonical floats

`Float.Model` arithmetic is `pack ∘ (UnpackedFloat.op) ∘ unpack`. To read off the value of a
result we need `unpack ∘ pack = id` on the floats produced by rounding. These are *canonical*:
either normal (`2^52 ≤ m < 2^53`, `-1074 ≤ e ≤ 971`) or subnormal at the minimal exponent
(`m < 2^52`, `e = -1074`); `IsCanonical m e` names this condition and
`unpack_pack_of_canonical` is the round trip.

## Main results

* `Float.Model.unpack_pack_of_canonical`: `unpack (pack (finite s m e _)) = finite s m e _` for
  canonical `(m, e)`.
* `Float.Model.toRat_mul`, `Float.Model.toRat_sub`: rounding-error specifications of `*` and
  `-` on `Float.Model` in the normal range.
-/

namespace Float.Model

open UnpackedFloat

/-! ### Bit-level lemmas -/

/-- `Sign.ofBitVec` is a left inverse of `Sign.toBitVec`. -/
theorem Sign.ofBitVec_toBitVec (s : Sign) : Sign.ofBitVec s.toBitVec = s := by
  cases s <;> rfl

/-- The bit pattern assembled by `packComponents` from the sign `s`, the biased exponent field
`E` and the mantissa field `M`, as a natural number. -/
theorem toNat_packComponents (s : Sign) (E M : Nat) :
    (packComponents Format.binary64 s (BitVec.ofNat 11 E) (BitVec.ofNat 52 M)).toNat =
      s.toBitVec.toNat * 2 ^ 63 + E % 2 ^ 11 * 2 ^ 52 + M % 2 ^ 52 := by
  rw [packComponents, BitVec.toNat_append, BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.ofNat 52 M).isLt,
    ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.ofNat 11 E).isLt, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  simp only [Nat.shiftLeft_eq]
  ring

/-- Reading the three fields off a bit pattern `v = S · 2^63 + E · 2^52 + M`. -/
theorem fields_of_toNat {v : BitVec 64} {S E M : Nat} (hE : E < 2 ^ 11) (hM : M < 2 ^ 52)
    (hv : v.toNat = S * 2 ^ 63 + E * 2 ^ 52 + M) :
    signField v = S ∧ expField v = E ∧ manField v = M := by
  unfold signField expField manField; omega

/-- The sign field of `v` determines the sign read by `unpack`. -/
theorem sign_of_signField {v : BitVec 64} {s : Sign} (hS : signField v = s.toBitVec.toNat) :
    Sign.ofBitVec (unpackSign (spec := Format.binary64) v) = s := by
  rw [← Sign.ofBitVec_toBitVec s]
  congr 1
  exact BitVec.eq_of_toNat_eq (by rw [toNat_unpackSign, hS])

/-- `unpack` of a subnormal bit pattern (zero exponent field, nonzero mantissa field). -/
theorem unpack_of_subnormal (v : BitVec 64) (hE : expField v = 0) (hM : manField v ≠ 0) :
    UnpackedFloat.unpack Format.binary64 v =
      .finite (Sign.ofBitVec (unpackSign (spec := Format.binary64) v)) (manField v) (-1074)
        (Nat.pos_of_ne_zero hM) := by
  have hE_zero : unpackExponent (spec := Format.binary64) v = 0#11 := by
    rw [BitVec.toNat_eq, toNat_unpackExponent, BitVec.toNat_ofNat]; exact hE
  have hM_ne_zero : unpackMantissa (spec := Format.binary64) v ≠ 0#52 := by
    rw [Ne, BitVec.toNat_eq, toNat_unpackMantissa, BitVec.toNat_ofNat]; exact hM
  unfold UnpackedFloat.unpack
  simp only [hE_zero, hM_ne_zero, ↓reduceIte, ↓reduceDIte, toNat_unpackMantissa]
  exact finite_congr rfl (by decide) _

/-! ### `unpack ∘ pack` -/

/-- `(m, e)` is the canonical mantissa/exponent pair of a nonzero finite `binary64` value:
normal (`53`-bit mantissa, exponent in range) or subnormal (at the minimal exponent). -/
def IsCanonical (m : Nat) (e : Int) : Prop :=
  (2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ -1074 ≤ e ∧ e ≤ 971) ∨ (m < 2 ^ 52 ∧ e = -1074)

/-- A `RoundedNormal` result is canonical. -/
theorem _root_.Float.Model.UnpackedFloat.RoundedNormal.isCanonical {x : Rat} {m' : Nat} {e' : Int}
    (h : RoundedNormal x m' e') : IsCanonical m' e' :=
  Or.inl ⟨h.mant_lo, h.mant_hi, h.exp_lo, h.exp_hi⟩

/-- `unpack` is a left inverse of `pack` on canonical finite floats. -/
theorem unpack_pack_of_canonical (s : Sign) (m : Nat) (e : Int) (h : 0 < m)
    (hc : IsCanonical m e) :
    UnpackedFloat.unpack Format.binary64 (UnpackedFloat.pack Format.binary64 (.finite s m e h)) =
      .finite s m e h := by
  have hbias : (e + ↑Format.binary64.exponentBias +
      ↑Format.binary64.mantissaBitsWithoutImplicit).toNat = (e + 1075).toNat := by
    rw [show Format.binary64.exponentBias = 1023 from rfl,
      show Format.binary64.mantissaBitsWithoutImplicit = 52 from rfl]
    omega
  unfold UnpackedFloat.pack
  simp only [hbias, binary64_mantissaBits]
  rcases hc with ⟨hm_lo, hm_hi, he_lo, he_hi⟩ | ⟨hm_hi, rfl⟩
  · -- normal: the exponent field is `e + 1075 ∈ [1, 2046]`, the mantissa field drops the
    -- implicit bit
    have hlog : m.log2 = 52 := by rw [Nat.log2_eq_iff (by omega)]; omega
    rw [if_neg (by simp; omega), if_pos (by rw [hlog])]
    generalize hv : packComponents Format.binary64 s (BitVec.ofNat 11 (e + 1075).toNat)
      (BitVec.ofNat 52 m) = v
    obtain ⟨hS, hE, hM⟩ := fields_of_toNat (v := v) (S := s.toBitVec.toNat)
      (E := (e + 1075).toNat) (by omega) (M := m - 2 ^ 52) (by omega)
      (by rw [← hv, toNat_packComponents]; omega)
    rw [unpack_of_normal v (by omega) (by omega), sign_of_signField hS]
    exact finite_congr (by omega) (by omega) h
  · -- subnormal: the exponent field is `0`, the mantissa field is `m`
    have hlog : m.log2 < 52 := (Nat.log2_lt (by omega)).mpr hm_hi
    rw [if_neg (by decide), if_neg (by omega)]
    generalize hv : packComponents Format.binary64 s (0#11) (BitVec.ofNat 52 m) = v
    obtain ⟨hS, hE, hM⟩ := fields_of_toNat (v := v) (S := s.toBitVec.toNat) (E := 0) (by omega)
      (M := m) hm_hi (by rw [← hv, toNat_packComponents]; omega)
    rw [unpack_of_subnormal v hE (by omega), sign_of_signField hS]
    exact finite_congr hM rfl h

/-- `Float.Model.unpack ∘ Float.Model.pack` in terms of the `UnpackedFloat` functions. -/
theorem unpack_pack (f : UnpackedFloat) :
    (pack f).unpack =
      UnpackedFloat.unpack Format.binary64 (UnpackedFloat.pack Format.binary64 f) := by
  unfold Float.Model.unpack pack
  simp

/-- Packing then unpacking a canonical finite float is the identity. -/
theorem unpack_pack_finite {s : Sign} {m : Nat} {e : Int} {h : 0 < m} (hc : IsCanonical m e) :
    (pack (.finite s m e h)).unpack = .finite s m e h := by
  rw [unpack_pack]
  exact unpack_pack_of_canonical s m e h hc

/-! ### `Float.Model` multiplication and subtraction -/

/-- `Float.Model` multiplication unpacks, multiplies, packs. -/
theorem unpack_mul (a b : Float.Model) :
    (a * b).unpack = (pack (UnpackedFloat.mul Format.binary64 a.unpack b.unpack)).unpack := rfl

/-- `Float.Model` subtraction unpacks, subtracts, packs. -/
theorem unpack_sub (a b : Float.Model) :
    (a - b).unpack = (pack (UnpackedFloat.sub Format.binary64 a.unpack b.unpack)).unpack := rfl

/-- `Float.Model.toRat` is `toRat` of the unpacked float. -/
theorem toRat_eq (a : Float.Model) : a.toRat = a.unpack.toRat := rfl

/-- Rounding-error specification of `Float.Model` multiplication: if `a` and `b` are finite, the
exact product has a mantissa of at least 53 bits and lies in the normal range, then `a * b` is
normal and is within relative error `2^(-53)` of the exact product. -/
theorem toRat_mul {a b : Float.Model} {s₁ s₂ : Sign} {m₁ m₂ : Nat} {e₁ e₂ : Int}
    {h₁ : 0 < m₁} {h₂ : 0 < m₂}
    (ha : a.unpack = .finite s₁ m₁ e₁ h₁) (hb : b.unpack = .finite s₂ m₂ e₂ h₂)
    (hm : 2 ^ 52 ≤ m₁ * m₂)
    (hlo : (2 : Rat) ^ (-1022 : Int) ≤ (a.toRat * b.toRat).abs)
    (hhi : (a.toRat * b.toRat).abs < 2 ^ (1023 : Int)) :
    ∃ (m' : Nat) (e' : Int) (h : 0 < m'),
      (a * b).unpack = .finite (s₁ * s₂) m' e' h ∧
      RoundedNormal (a.toRat * b.toRat).abs m' e' ∧
      RelErr (a.toRat * b.toRat) (a * b).toRat := by
  rw [toRat_eq, toRat_eq, ha, hb] at hlo hhi ⊢
  obtain ⟨m', e', h, hres, hrn, hrel⟩ := mul_finite_spec hm hlo hhi
  have hu : (a * b).unpack = .finite (s₁ * s₂) m' e' h := by
    rw [unpack_mul, ha, hb, hres]; exact unpack_pack_finite hrn.isCanonical
  exact ⟨m', e', h, hu, hrn, by rw [toRat_eq, hu]; exact hrel⟩

/-- Rounding-error specification of `Float.Model` subtraction: if `a` and `b` are finite and
the exact difference lies in the normal range, then `a - b` is normal and is within relative
error `2^(-53)` of the exact difference. -/
theorem toRat_sub {a b : Float.Model} {s₁ s₂ : Sign} {m₁ m₂ : Nat} {e₁ e₂ : Int}
    {h₁ : 0 < m₁} {h₂ : 0 < m₂}
    (ha : a.unpack = .finite s₁ m₁ e₁ h₁) (hb : b.unpack = .finite s₂ m₂ e₂ h₂)
    (hlo : (2 : Rat) ^ (-1022 : Int) ≤ (a.toRat - b.toRat).abs)
    (hhi : (a.toRat - b.toRat).abs < 2 ^ (1023 : Int)) :
    ∃ (s : Sign) (m' : Nat) (e' : Int) (h : 0 < m'),
      (a - b).unpack = .finite s m' e' h ∧
      RoundedNormal (a.toRat - b.toRat).abs m' e' ∧
      RelErr (a.toRat - b.toRat) (a - b).toRat := by
  rw [toRat_eq, toRat_eq, ha, hb] at hlo hhi ⊢
  obtain ⟨s, m', e', h, hres, hrn, hrel⟩ := sub_finite_spec hlo hhi
  have hu : (a - b).unpack = .finite s m' e' h := by
    rw [unpack_sub, ha, hb, hres]; exact unpack_pack_finite hrn.isCanonical
  exact ⟨s, m', e', h, hu, hrn, by rw [toRat_eq, hu]; exact hrel⟩

end Float.Model
