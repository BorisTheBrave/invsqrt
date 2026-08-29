import InvSqrt.Float.Rounding.Zpow

/-!
# Value-level rounding predicates: `RoundedNormal` and `RelErr`

The integer-level rounding specification is transported to rational values through two
predicates:

* `RoundedNormal x m' e'`: `m' · 2^e'` is a normal `binary64` value that is the round-to-nearest
  of the positive rational `x` — half-an-ulp absolute error and `2^(-53)` relative error;
* `RelErr x y`: `|y - x| ≤ 2^(-53) · |x|`, for signed `x`, `y`.

## Main results

* `relErr_iff`, `RelErr.of_pos`: `RelErr x y` is the pair of linear bounds
  `2^53 (y - x) ≤ |x|` and `2^53 (x - y) ≤ |x|`.
* `RoundedNormal.relErr`, `RoundedNormal.relErr_apply`: `RoundedNormal` implies `RelErr`, also
  after applying a common sign to `x` and `m' · 2^e'`.
* `abs_apply_mul`: `|(±n) · A| = n · A`.
-/

namespace Float.Model.UnpackedFloat

/-! ### `RoundedNormal` -/

/-- `m' · 2^e'` is a normal `binary64` value that is the round-to-nearest of the positive
rational `x`: half-an-ulp absolute error (`ulp_*`) and `2^(-53)` relative error (`err_*`). -/
structure RoundedNormal (x : Rat) (m' : Nat) (e' : Int) : Prop where
  /-- The mantissa has 53 bits. -/
  mant_lo : 2 ^ 52 ≤ m'
  /-- The mantissa has 53 bits. -/
  mant_hi : m' < 2 ^ 53
  /-- The exponent is at least the minimal exponent. -/
  exp_lo : -1074 ≤ e'
  /-- The exponent is at most the maximal exponent `1023 - 52`. -/
  exp_hi : e' ≤ 971
  /-- Upper relative error bound. -/
  err_le : 2 ^ 53 * ((m' : Rat) * 2 ^ e' - x) ≤ x
  /-- Lower relative error bound. -/
  err_ge : 2 ^ 53 * (x - (m' : Rat) * 2 ^ e') ≤ x
  /-- Upper half-ulp bound. -/
  ulp_le : 2 * ((m' : Rat) * 2 ^ e' - x) ≤ 2 ^ e'
  /-- Lower half-ulp bound. -/
  ulp_ge : 2 * (x - (m' : Rat) * 2 ^ e') ≤ 2 ^ e'

/-! ### `RelErr` -/

/-- `y` approximates `x` with relative error at most `2^(-53)`: `|y - x| ≤ 2^(-53) · |x|`. -/
def RelErr (x y : Rat) : Prop := 2 ^ 53 * (y - x).abs ≤ x.abs

/-- `RelErr` as a pair of linear bounds. -/
theorem relErr_iff {x y : Rat} : RelErr x y ↔ 2 ^ 53 * (y - x) ≤ |x| ∧ 2 ^ 53 * (x - y) ≤ |x| := by
  rw [RelErr, ratAbs_eq_abs, ratAbs_eq_abs]
  constructor
  · intro h
    exact ⟨by linarith [le_abs_self (y - x)], by linarith [neg_abs_le (y - x)]⟩
  · rintro ⟨hle, hge⟩
    rcases abs_cases (y - x) with ⟨habs, -⟩ | ⟨habs, -⟩ <;> rw [habs] <;> linarith

/-- For positive `x`, `RelErr x y` is the pair of linear bounds
`x(1 - 2^-53) ≤ y ≤ x(1 + 2^-53)`. -/
theorem RelErr.of_pos {x y : Rat} (hx : 0 < x) (h : RelErr x y) :
    2 ^ 53 * (y - x) ≤ x ∧ 2 ^ 53 * (x - y) ≤ x := by
  rwa [relErr_iff, abs_of_pos hx] at h

/-- `RelErr` is invariant under negating both values. -/
theorem RelErr.neg {x y : Rat} (h : RelErr x y) : RelErr (-x) (-y) := by
  unfold RelErr at *
  rwa [show -y - -x = -(y - x) by ring, Rat.abs_neg, Rat.abs_neg]

/-- A `RoundedNormal` approximation has relative error `2^(-53)`. -/
theorem RoundedNormal.relErr {x : Rat} {m' : Nat} {e' : Int} (h : RoundedNormal x m' e') :
    RelErr x ((m' : Rat) * 2 ^ e') := by
  have hy_nonneg : (0 : Rat) ≤ (m' : Rat) * 2 ^ e' := by positivity
  -- `x ≥ 0` follows from `err_le`: `2^53 (m' · 2^e') ≤ (2^53 + 1) x`
  have hx_nonneg : 0 ≤ x := by linarith [h.err_le]
  rw [relErr_iff, abs_of_nonneg hx_nonneg]
  exact ⟨h.err_le, h.err_ge⟩

/-! ### Signs -/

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

/-- Applying a sign to both the exact value and the rounded value preserves the relative error. -/
theorem RoundedNormal.relErr_apply {M : Nat} {e : Int} {m' : Nat} {e' : Int}
    (h : RoundedNormal ((M : Rat) * 2 ^ e) m' e') (s : Sign) :
    RelErr (((s.apply M : Int) : Rat) * 2 ^ e) (((s.apply m' : Int) : Rat) * 2 ^ e') := by
  cases s
  · simpa [Sign.apply] using h.relErr.neg
  · simpa [Sign.apply] using h.relErr

end Float.Model.UnpackedFloat
