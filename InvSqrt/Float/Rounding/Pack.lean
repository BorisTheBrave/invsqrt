import InvSqrt.Float.Rounding.MulSub

/-!
# Lifting to `Float.Model`: packing normal floats

`Float.Model` arithmetic is `pack ∘ (UnpackedFloat.op) ∘ unpack`. To read off the value of a
result we need `unpack ∘ pack = id` on normal floats, which is `unpack_pack_of_normal`.

## Main results

* `Float.Model.unpack_pack_of_normal`: `unpack (pack (finite s m e _)) = finite s m e _` for
  normal `m`, `e`.
* `Float.Model.toRat_mul`, `Float.Model.toRat_sub`: rounding-error specifications of `*` and
  `-` on `Float.Model` in the normal range.
-/

namespace Float.Model

open UnpackedFloat

/-- `Sign.ofBitVec` is a left inverse of `Sign.toBitVec`. -/
theorem Sign.ofBitVec_toBitVec (s : Sign) : Sign.ofBitVec s.toBitVec = s := by
  cases s <;> rfl

/-- The sign bit is `0` or `1`. -/
theorem toNat_toBitVec_le (s : Sign) : s.toBitVec.toNat ≤ 1 := by
  cases s <;> decide

/-- `unpack` is a left inverse of `pack` on normal floats. -/
theorem unpack_pack_of_normal (s : Sign) (m : Nat) (e : Int) (h : 0 < m)
    (hm_lo : 2 ^ 52 ≤ m) (hm_hi : m < 2 ^ 53) (he_lo : -1074 ≤ e) (he_hi : e ≤ 971) :
    UnpackedFloat.unpack Format.binary64 (UnpackedFloat.pack Format.binary64 (.finite s m e h)) =
      .finite s m e h := by
  have hlog : m.log2 = 52 := by rw [Nat.log2_eq_iff (by omega)]; omega
  -- the biased exponent field `B = e + 1075 ∈ [1, 2046]`
  obtain ⟨B, hB⟩ : ∃ B : Nat, (B : Int) = e + 1075 :=
    ⟨(e + 1075).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hbias : (e + ↑Format.binary64.exponentBias +
      ↑Format.binary64.mantissaBitsWithoutImplicit).toNat = B := by
    have e1 : Format.binary64.exponentBias = 1023 := rfl
    have e2 : Format.binary64.mantissaBitsWithoutImplicit = 52 := rfl
    rw [e1, e2]; omega
  unfold UnpackedFloat.pack
  simp only [hlog, hbias]
  rw [if_neg (by simp; omega), if_pos (by decide)]
  have hsign_le := toNat_toBitVec_le s
  -- the packed bit pattern, as a natural number
  have hv : (packComponents Format.binary64 s (BitVec.ofNat 11 B) (BitVec.ofNat 52 m)).toNat =
      s.toBitVec.toNat * 2 ^ 63 + B * 2 ^ 52 + (m - 2 ^ 52) := by
    rw [packComponents, BitVec.toNat_append, BitVec.toNat_append,
      ← Nat.shiftLeft_add_eq_or_of_lt (by exact (BitVec.ofNat 52 _).isLt),
      ← Nat.shiftLeft_add_eq_or_of_lt (by exact (BitVec.ofNat 11 _).isLt),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Nat.shiftLeft_eq]
    have : m % 2 ^ 52 = m - 2 ^ 52 := by omega
    have : B % 2 ^ 11 = B := Nat.mod_eq_of_lt (by omega)
    omega
  generalize packComponents Format.binary64 s (BitVec.ofNat 11 B) (BitVec.ofNat 52 m) = v at hv
  -- read the three fields back off `v`
  have hE : expField v = B := by unfold expField; omega
  have hM : manField v = m - 2 ^ 52 := by unfold manField; omega
  have hS : signField v = s.toBitVec.toNat := by unfold signField; omega
  rw [unpack_of_normal v (by omega) (by omega)]
  have hsign : Sign.ofBitVec (unpackSign (spec := Format.binary64) v) = s := by
    rw [← Sign.ofBitVec_toBitVec s]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [toNat_unpackSign, hS]
  rw [hsign]
  exact finite_congr (by omega) (by omega) h

/-- `Float.Model.unpack ∘ Float.Model.pack` in terms of the `UnpackedFloat` functions. -/
theorem unpack_pack (f : UnpackedFloat) :
    (pack f).unpack =
      UnpackedFloat.unpack Format.binary64 (UnpackedFloat.pack Format.binary64 f) := by
  unfold Float.Model.unpack pack
  simp

/-- Packing then unpacking a normal float (as certified by `RoundedNormal`) is the identity. -/
theorem unpack_pack_of_roundedNormal {x : Rat} {s : Sign} {m' : Nat} {e' : Int} {h : 0 < m'}
    (hrn : RoundedNormal x m' e') : (pack (.finite s m' e' h)).unpack = .finite s m' e' h := by
  rw [unpack_pack]
  exact unpack_pack_of_normal _ _ _ _ hrn.mant_lo hrn.mant_hi hrn.exp_lo hrn.exp_hi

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
    rw [unpack_mul, ha, hb, hres]; exact unpack_pack_of_roundedNormal hrn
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
    rw [unpack_sub, ha, hb, hres]; exact unpack_pack_of_roundedNormal hrn
  exact ⟨s, m', e', h, hu, hrn, by rw [toRat_eq, hu]; exact hrel⟩

end Float.Model
