import InvSqrt.Rounding.Pack

/-!
# Lifting to `Float`

`Float` arithmetic is, in the logical model, `Float.Model` arithmetic on `toModel`, so the
`Float.Model` specifications transfer verbatim. We also compute `unpack` of a positive normal
`Float` from its bit pattern.

## Main results

* `Float.toRat_mul`, `Float.toRat_sub`: rounding-error specifications of `*` and `-` on `Float`
  in the normal range.
* `Float.isPosNormal_unpack`: `unpack` of a positive normal `Float`, in terms of `toBits`.
-/

namespace Float

open Float.Model Float.Model.UnpackedFloat

/-- Rounding-error specification of `Float` multiplication (see `Float.Model.toRat_mul`). -/
theorem toRat_mul {a b : Float} {s₁ s₂ : Sign} {m₁ m₂ : Nat} {e₁ e₂ : Int}
    {h₁ : 0 < m₁} {h₂ : 0 < m₂}
    (ha : a.toModel.unpack = .finite s₁ m₁ e₁ h₁) (hb : b.toModel.unpack = .finite s₂ m₂ e₂ h₂)
    (hm : 2 ^ 52 ≤ m₁ * m₂)
    (hlo : (2 : Rat) ^ (-1022 : Int) ≤ (a.toRat * b.toRat).abs)
    (hhi : (a.toRat * b.toRat).abs < 2 ^ (1023 : Int)) :
    ∃ (m' : Nat) (e' : Int) (h : 0 < m'),
      (a * b).toModel.unpack = .finite (s₁ * s₂) m' e' h ∧
      RoundedNormal (a.toRat * b.toRat).abs m' e' ∧
      RelErr (a.toRat * b.toRat) (a * b).toRat :=
  Float.Model.toRat_mul ha hb hm hlo hhi

/-- Rounding-error specification of `Float` subtraction (see `Float.Model.toRat_sub`). -/
theorem toRat_sub {a b : Float} {s₁ s₂ : Sign} {m₁ m₂ : Nat} {e₁ e₂ : Int}
    {h₁ : 0 < m₁} {h₂ : 0 < m₂}
    (ha : a.toModel.unpack = .finite s₁ m₁ e₁ h₁) (hb : b.toModel.unpack = .finite s₂ m₂ e₂ h₂)
    (hlo : (2 : Rat) ^ (-1022 : Int) ≤ (a.toRat - b.toRat).abs)
    (hhi : (a.toRat - b.toRat).abs < 2 ^ (1023 : Int)) :
    ∃ (s : Sign) (m' : Nat) (e' : Int) (h : 0 < m'),
      (a - b).toModel.unpack = .finite s m' e' h ∧
      RoundedNormal (a.toRat - b.toRat).abs m' e' ∧
      RelErr (a.toRat - b.toRat) (a - b).toRat :=
  Float.Model.toRat_sub ha hb hlo hhi

/-- A positive normal `Float` unpacks to a normal finite float with the expected fields:
mantissa `2^52 + (bits % 2^52)` and exponent `bits / 2^52 - 1075`. -/
theorem isPosNormal_unpack {x : Float} (h : x.IsPosNormal) :
    x.toModel.unpack = .finite .positive (2 ^ 52 + x.toBits.toNat % 2 ^ 52)
      ((x.toBits.toNat / 2 ^ 52 : Nat) - 1075 : Int) (by omega) := by
  obtain ⟨hexp_lo, hexp_hi⟩ := h
  simp only [UInt64.le_iff_toNat_le, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hexp_lo hexp_hi
  have hbits_lt := UInt64.toNat_lt x.toBits
  -- the three fields of the bit pattern
  have hE : expField x.toBits.toBitVec = x.toBits.toNat / 2 ^ 52 := by
    unfold expField; simp only [UInt64.toNat_toBitVec]; omega
  have hS : signField x.toBits.toBitVec = 0 := by
    unfold signField; simp only [UInt64.toNat_toBitVec]; omega
  have hM : manField x.toBits.toBitVec = x.toBits.toNat % 2 ^ 52 := by
    unfold manField; simp only [UInt64.toNat_toBitVec]
  show UnpackedFloat.unpack Format.binary64 x.toBits.toBitVec = _
  rw [unpack_of_normal _ (by omega) (by omega)]
  have hsign :
      Sign.ofBitVec (unpackSign (spec := Format.binary64) x.toBits.toBitVec) = .positive := by
    have : unpackSign (spec := Format.binary64) x.toBits.toBitVec = 0#1 :=
      BitVec.eq_of_toNat_eq (by rw [toNat_unpackSign, hS]; rfl)
    rw [this]; rfl
  rw [hsign]
  exact finite_congr (by rw [hM]) (by rw [hE]) _

end Float
