import InvSqrt.Float.Rounding.Subnormal

/-!
# Lifting to `Float`

`Float` arithmetic is, in the logical model, `Float.Model` arithmetic on `toModel`, so the
`Float.Model` specifications transfer verbatim.

## Main results

* `Float.toRat_mul`, `Float.toRat_sub`: rounding-error specifications of `*` and `-` on `Float`
  in the normal range.
* `Float.toRat_mul_subnormal`: rounding-error specification of `*` on `Float` with exact product
  in the top subnormal binade `[2^(-1023), 2^(-1022))`.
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

/-- Rounding-error specification of `Float` multiplication into the top subnormal binade (see
`Float.Model.toRat_mul_subnormal`): the product unpacks to `finite (s₁ * s₂) m' (-1074) _` with
`2^51 ≤ m' ≤ 2^52`, is within half a subnormal ulp `2^(-1075)` of the exact product, and hence
within relative error `2^(-52)`. -/
theorem toRat_mul_subnormal {a b : Float} {s₁ s₂ : Sign} {m₁ m₂ : Nat} {e₁ e₂ : Int}
    {h₁ : 0 < m₁} {h₂ : 0 < m₂}
    (ha : a.toModel.unpack = .finite s₁ m₁ e₁ h₁) (hb : b.toModel.unpack = .finite s₂ m₂ e₂ h₂)
    (hm : 2 ^ 52 ≤ m₁ * m₂)
    (hlo : (2 : Rat) ^ (-1023 : Int) ≤ (a.toRat * b.toRat).abs)
    (hhi : (a.toRat * b.toRat).abs < 2 ^ (-1022 : Int)) :
    ∃ (m' : Nat) (e' : Int) (h : 0 < m'),
      (a * b).toModel.unpack = .finite (s₁ * s₂) m' e' h ∧
      e' = -1074 ∧ 2 ^ 51 ≤ m' ∧ m' ≤ 2 ^ 52 ∧
      2 * ((a * b).toRat - a.toRat * b.toRat).abs ≤ 2 ^ (-1074 : Int) ∧
      2 ^ 52 * ((a * b).toRat - a.toRat * b.toRat).abs ≤ (a.toRat * b.toRat).abs :=
  Float.Model.toRat_mul_subnormal ha hb hm hlo hhi

end Float
