import InvSqrt.Float.Rounding.Zpow

/-!
# Value-level rounding predicates: `RoundedNormal` and `RelErr`

The integer-level rounding specification is transported to rational values through two
predicates:

* `RoundedNormal x m' e'`: `m' · 2^e'` is a normal `binary64` value that is the round-to-nearest
  of the positive rational `x` — half-an-ulp absolute error and `2^(-53)` relative error;
* `RelErr x y`: `|y - x| ≤ 2^(-53) · |x|`, for signed `x`, `y`.

## Main results

* `RelErr.of_pos`: for `x > 0`, `RelErr x y` is the pair of linear bounds
  `2^53 (y - x) ≤ x` and `2^53 (x - y) ≤ x`.
* `RoundedNormal.relErr`, `RoundedNormal.relErr_apply`: `RoundedNormal` implies `RelErr`, also
  after applying a common sign to `x` and `m' · 2^e'`.
* `abs_apply_mul`, `abs_toRat_finite`: `|(±n) · A| = n · A`.
-/

namespace Float.Model.UnpackedFloat

/-! ### `RoundedNormal` -/

/-- `m' · 2^e'` is a normal `binary64` value that is the round-to-nearest of the positive
rational `x`: half-an-ulp absolute error (`ulp_*`) and `2^(-53)` relative error (`err_*`). -/
structure RoundedNormal (x : Rat) (m' : Nat) (e' : Int) : Prop where
  mant_lo : 2 ^ 52 ≤ m'
  mant_hi : m' < 2 ^ 53
  exp_lo : -1074 ≤ e'
  exp_hi : e' ≤ 971
  err_le : 2 ^ 53 * ((m' : Rat) * 2 ^ e' - x) ≤ x
  err_ge : 2 ^ 53 * (x - (m' : Rat) * 2 ^ e') ≤ x
  ulp_le : 2 * ((m' : Rat) * 2 ^ e' - x) ≤ 2 ^ e'
  ulp_ge : 2 * (x - (m' : Rat) * 2 ^ e') ≤ 2 ^ e'

/-! ### `RelErr` -/

/-- `y` approximates `x` with relative error at most `2^(-53)`: `|y - x| ≤ 2^(-53) · |x|`. -/
def RelErr (x y : Rat) : Prop := 2 ^ 53 * (y - x).abs ≤ x.abs

/-- The upper linear bound contained in `RelErr`. -/
theorem RelErr.le {x y : Rat} (h : RelErr x y) : 2 ^ 53 * (y - x) ≤ x.abs := by
  rw [RelErr, ratAbs_eq_abs, ratAbs_eq_abs] at h
  rw [ratAbs_eq_abs]
  linarith [le_abs_self (y - x)]

/-- The lower linear bound contained in `RelErr`. -/
theorem RelErr.ge {x y : Rat} (h : RelErr x y) : 2 ^ 53 * (x - y) ≤ x.abs := by
  rw [RelErr, ratAbs_eq_abs, ratAbs_eq_abs] at h
  rw [ratAbs_eq_abs]
  linarith [neg_abs_le (y - x)]

/-- `RelErr` from its two linear bounds. -/
theorem RelErr.of_le_of_ge {x y : Rat} (hle : 2 ^ 53 * (y - x) ≤ x.abs)
    (hge : 2 ^ 53 * (x - y) ≤ x.abs) : RelErr x y := by
  rw [RelErr, ratAbs_eq_abs, ratAbs_eq_abs]
  rw [ratAbs_eq_abs] at hle hge
  rcases abs_cases (y - x) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> rw [habs] <;> linarith

/-- For positive `x`, `RelErr x y` is the pair of linear bounds
`x(1 - 2^-53) ≤ y ≤ x(1 + 2^-53)`. -/
theorem RelErr.of_pos {x y : Rat} (hx : 0 < x) (h : RelErr x y) :
    2 ^ 53 * (y - x) ≤ x ∧ 2 ^ 53 * (x - y) ≤ x := by
  have hle := h.le
  have hge := h.ge
  rw [Rat.abs_of_nonneg hx.le] at hle hge
  exact ⟨hle, hge⟩

/-- `RelErr` is invariant under negating both values. -/
theorem RelErr.neg {x y : Rat} (h : RelErr x y) : RelErr (-x) (-y) := by
  unfold RelErr at *
  rw [show -y - -x = -(y - x) by ring, Rat.abs_neg, Rat.abs_neg]
  exact h

/-- A `RoundedNormal` approximation has relative error `2^(-53)`. -/
theorem RoundedNormal.relErr {x : Rat} {m' : Nat} {e' : Int} (h : RoundedNormal x m' e') :
    RelErr x ((m' : Rat) * 2 ^ e') := by
  have hy_nonneg : (0 : Rat) ≤ (m' : Rat) * 2 ^ e' := by positivity
  -- `x ≥ 0` follows from `err_le`: `2^53 (m' · 2^e') ≤ (2^53 + 1) x`
  have hx_nonneg : 0 ≤ x := by linarith [h.err_le]
  exact RelErr.of_le_of_ge (by rw [Rat.abs_of_nonneg hx_nonneg]; exact h.err_le)
    (by rw [Rat.abs_of_nonneg hx_nonneg]; exact h.err_ge)

/-! ### Signs -/

/-- Multiplication table of `Sign`. -/
@[simp] theorem Sign.neg_mul_neg : Sign.negative * Sign.negative = .positive := rfl
/-- Multiplication table of `Sign`. -/
@[simp] theorem Sign.neg_mul_pos : Sign.negative * Sign.positive = .negative := rfl
/-- Multiplication table of `Sign`. -/
@[simp] theorem Sign.pos_mul_neg : Sign.positive * Sign.negative = .negative := rfl
/-- Multiplication table of `Sign`. -/
@[simp] theorem Sign.pos_mul_pos : Sign.positive * Sign.positive = .positive := rfl

/-- The sign as a rational `±1`. -/
def Sign.toRat : Sign → Rat
  | .negative => -1
  | .positive => 1

/-- Applying a sign to an integer and casting to `ℚ` multiplies by `±1`. -/
theorem intCast_sign_apply (s : Sign) (n : Int) :
    ((s.apply n : Int) : Rat) = s.toRat * (n : Rat) := by
  cases s <;> simp [Sign.apply, Sign.toRat]

/-- `Sign.toRat` is multiplicative. -/
theorem Sign.toRat_mul (s₁ s₂ : Sign) : (s₁ * s₂).toRat = s₁.toRat * s₂.toRat := by
  cases s₁ <;> cases s₂ <;> simp [Sign.toRat]

/-- `|(±n) · A| = n · A` for `A > 0`. -/
theorem abs_apply_mul (s : Sign) (n : Nat) {A : Rat} (hA : 0 < A) :
    (((s.apply n : Int) : Rat) * A).abs = (n : Rat) * A := by
  rw [ratAbs_eq_abs, intCast_sign_apply, abs_mul, abs_mul, abs_of_pos hA]
  cases s <;> simp [Sign.toRat]

/-- The absolute value of a finite float is `m · 2^e`. -/
theorem abs_toRat_finite (s : Sign) (m : Nat) (e : Int) (h : 0 < m) :
    (toRat (.finite s m e h)).abs = (m : Rat) * 2 ^ e := by
  rw [toRat_finite]; exact abs_apply_mul s m (two_zpow_pos e)

/-- Applying a sign to both the exact value and the rounded value preserves the relative error. -/
theorem RoundedNormal.relErr_apply {M : Nat} {e : Int} {m' : Nat} {e' : Int}
    (h : RoundedNormal ((M : Rat) * 2 ^ e) m' e') (s : Sign) :
    RelErr (((s.apply M : Int) : Rat) * 2 ^ e) (((s.apply m' : Int) : Rat) * 2 ^ e') := by
  cases s
  · simpa [Sign.apply] using h.relErr.neg
  · simpa [Sign.apply] using h.relErr

end Float.Model.UnpackedFloat
