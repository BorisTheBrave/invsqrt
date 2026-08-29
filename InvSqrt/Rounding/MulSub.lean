import InvSqrt.Rounding.ValueSpec

/-!
# `mul` and `sub` on finite unpacked floats

`UnpackedFloat.mul` multiplies mantissas, adds exponents and calls `roundWithAccuracy`;
`UnpackedFloat.sub` aligns the two mantissas to the smaller exponent, subtracts the signed
integers and calls `normalize`. Both are therefore round-to-nearest on the normal range.

## Main results

* `mul_finite_spec`: `mul` of normal finite floats whose exact product is in the normal range.
* `sub_finite_spec`: `sub` of finite floats whose exact difference is in the normal range.
-/

namespace Float.Model.UnpackedFloat

/-! ### `mul` -/

/-- `mul` on finite floats: multiply mantissas, add exponents, round. -/
theorem mul_finite_eq (spec : Format) (s₁ s₂ : Sign) (m₁ m₂ : Nat) (e₁ e₂ : Int)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    mul spec (.finite s₁ m₁ e₁ h₁) (.finite s₂ m₂ e₂ h₂) =
      roundWithAccuracy spec (s₁ * s₂) (m₁ * m₂) (e₁ + e₂) .exact := rfl

/-- The exact product of two finite floats as a signed mantissa times a power of two. -/
theorem toRat_finite_mul (s₁ s₂ : Sign) (m₁ m₂ : Nat) (e₁ e₂ : Int) (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    toRat (.finite s₁ m₁ e₁ h₁) * toRat (.finite s₂ m₂ e₂ h₂) =
      (((s₁ * s₂).apply (m₁ * m₂ : Nat) : Int) : Rat) * 2 ^ (e₁ + e₂) := by
  rw [toRat_finite, toRat_finite, two_zpow_add, intCast_sign_apply, intCast_sign_apply,
    intCast_sign_apply, Sign.toRat_mul]
  push_cast; ring

/-- Specification of `mul` on normal finite `binary64` floats whose exact product lies in the
normal range: the result is a normal finite float within relative error `2^(-53)`. -/
theorem mul_finite_spec {s₁ s₂ : Sign} {m₁ m₂ : Nat} {e₁ e₂ : Int} {h₁ : 0 < m₁} {h₂ : 0 < m₂}
    (hm₁_lo : 2 ^ 52 ≤ m₁)
    (hlo : (2 : Rat) ^ (-1022 : Int) ≤
      (toRat (.finite s₁ m₁ e₁ h₁) * toRat (.finite s₂ m₂ e₂ h₂)).abs)
    (hhi : (toRat (.finite s₁ m₁ e₁ h₁) * toRat (.finite s₂ m₂ e₂ h₂)).abs < 2 ^ (1023 : Int)) :
    ∃ (m' : Nat) (e' : Int) (h : 0 < m'),
      mul .binary64 (.finite s₁ m₁ e₁ h₁) (.finite s₂ m₂ e₂ h₂) = .finite (s₁ * s₂) m' e' h ∧
      RoundedNormal (toRat (.finite s₁ m₁ e₁ h₁) * toRat (.finite s₂ m₂ e₂ h₂)).abs m' e' ∧
      RelErr (toRat (.finite s₁ m₁ e₁ h₁) * toRat (.finite s₂ m₂ e₂ h₂))
        (toRat (.finite (s₁ * s₂) m' e' h)) := by
  rw [toRat_finite_mul] at *
  have habs : ((((s₁ * s₂).apply (m₁ * m₂ : Nat) : Int) : Rat) * 2 ^ (e₁ + e₂)).abs =
      ((m₁ * m₂ : Nat) : Rat) * 2 ^ (e₁ + e₂) := abs_apply_mul _ _ (two_zpow_pos _)
  rw [habs] at hlo hhi ⊢
  have hM_lo : 2 ^ 52 ≤ m₁ * m₂ := le_trans hm₁_lo (Nat.le_mul_of_pos_right _ h₂)
  obtain ⟨m', e', h, hres, hrn⟩ :=
    roundWithAccuracy_value_spec (s₁ * s₂) (m₁ * m₂) (e₁ + e₂) hM_lo hlo hhi
  exact ⟨m', e', h, hres, hrn, by rw [toRat_finite]; exact hrn.relErr_apply _⟩

/-! ### `sub` -/

/-- `sub` on finite floats: align to the smaller exponent, subtract, normalize. -/
theorem sub_finite_eq (spec : Format) (s₁ s₂ : Sign) (m₁ m₂ : Nat) (e₁ e₂ : Int)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    sub spec (.finite s₁ m₁ e₁ h₁) (.finite s₂ m₂ e₂ h₂) =
      normalize spec
        (s₁.apply (m₁ <<< (e₁ - min e₁ e₂).toNat) - s₂.apply (m₂ <<< (e₂ - min e₁ e₂).toNat))
        (min e₁ e₂) .positive := rfl

/-- The exact difference of two finite floats as a signed mantissa times a power of two. -/
theorem toRat_finite_sub (s₁ s₂ : Sign) (m₁ m₂ : Nat) (e₁ e₂ : Int) (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    toRat (.finite s₁ m₁ e₁ h₁) - toRat (.finite s₂ m₂ e₂ h₂) =
      ((s₁.apply (m₁ <<< (e₁ - min e₁ e₂).toNat) -
        s₂.apply (m₂ <<< (e₂ - min e₁ e₂).toNat) : Int) : Rat)
        * 2 ^ (min e₁ e₂) := by
  -- split each `2^eᵢ` as `2^(eᵢ - min e₁ e₂) · 2^(min e₁ e₂)`
  have hsplit₁ : (2 : Rat) ^ e₁ = 2 ^ ((e₁ - min e₁ e₂).toNat : Nat) * 2 ^ (min e₁ e₂) := by
    rw [← zpow_natCast, ← two_zpow_add]; congr 1; omega
  have hsplit₂ : (2 : Rat) ^ e₂ = 2 ^ ((e₂ - min e₁ e₂).toNat : Nat) * 2 ^ (min e₁ e₂) := by
    rw [← zpow_natCast, ← two_zpow_add]; congr 1; omega
  simp only [toRat_finite, Int.cast_sub, intCast_sign_apply, Nat.shiftLeft_eq]
  push_cast
  rw [hsplit₁, hsplit₂]; ring

/-- Specification of `sub` on finite `binary64` floats whose exact difference lies in the
normal range: the result is a normal finite float within relative error `2^(-53)`. -/
theorem sub_finite_spec {s₁ s₂ : Sign} {m₁ m₂ : Nat} {e₁ e₂ : Int} {h₁ : 0 < m₁} {h₂ : 0 < m₂}
    (hlo : (2 : Rat) ^ (-1022 : Int) ≤
      (toRat (.finite s₁ m₁ e₁ h₁) - toRat (.finite s₂ m₂ e₂ h₂)).abs)
    (hhi : (toRat (.finite s₁ m₁ e₁ h₁) - toRat (.finite s₂ m₂ e₂ h₂)).abs < 2 ^ (1023 : Int)) :
    ∃ (s : Sign) (m' : Nat) (e' : Int) (h : 0 < m'),
      sub .binary64 (.finite s₁ m₁ e₁ h₁) (.finite s₂ m₂ e₂ h₂) = .finite s m' e' h ∧
      RoundedNormal (toRat (.finite s₁ m₁ e₁ h₁) - toRat (.finite s₂ m₂ e₂ h₂)).abs m' e' ∧
      RelErr (toRat (.finite s₁ m₁ e₁ h₁) - toRat (.finite s₂ m₂ e₂ h₂))
        (toRat (.finite s m' e' h)) := by
  rw [toRat_finite_sub] at *
  rw [sub_finite_eq]
  generalize (s₁.apply (m₁ <<< (e₁ - min e₁ e₂).toNat) -
    s₂.apply (m₂ <<< (e₂ - min e₁ e₂).toNat) : Int) = D at *
  -- `D ≠ 0`, since otherwise the value would be `0 < 2^(-1022)`
  have hD : D ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, zero_mul, Rat.abs_zero] at hlo
    exact absurd hlo (not_le.mpr (two_zpow_pos _))
  exact normalize_value_spec D _ .positive hD hlo hhi

end Float.Model.UnpackedFloat
