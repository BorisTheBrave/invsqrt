import InvSqrt.Float.Rounding.Shift

/-!
# Integer-level specification of `roundWithAccuracy` for `binary64`

`roundWithAccuracy spec s m e acc` works in three steps:

1. shift `m` right by `k` bits to the *target exponent* `t = e + k` (dropping the bits into the
   round and sticky bits), and round to nearest even, giving `r`;
2. if rounding carried into `2^53`, shift once more (exactly), giving `2^52` at exponent `t + 1`;
3. assemble the `finite` float.

The target exponent is `t = max (log2 m + 1 + e - 53) (-1074)`: for a result in the normal range
it is `log2 m + e - 52` (so that the mantissa has 53 bits), and for a subnormal result it is the
minimal exponent `-1074`. The single lemma `roundWithAccuracy_exact_spec` covers both cases: it
takes the target exponent `e + k` as a hypothesis, and describes the result in terms of the
rounded mantissa `r` (`IsNearest m k r`).

## Main results

* `roundWithAccuracy_eq`: `roundWithAccuracy` unfolded into its shift amounts.
* `roundWithAccuracy_exact_spec`: on an exact input `m · 2^e` with target exponent `e + k` at or
  below the leading bit, `roundWithAccuracy .binary64 s m e .exact = .finite s m' e' _` where
  either `(m', e') = (r, e + k)` with `r < 2^53`, or `r = 2^53` and `(m', e') = (2^52, e + k + 1)`.
-/

namespace Float.Model.UnpackedFloat

open ExtendedMantissa

/-! ### `binary64` constants -/

/-- `binary64` has a 53-bit mantissa (including the implicit bit). -/
theorem binary64_mantissaBits : Format.binary64.mantissaBits = 53 := rfl

/-- The smallest (subnormal) exponent of `binary64`. -/
theorem binary64_minExponent : Format.binary64.minExponent = -1074 := by decide

/-- The target exponent of `binary64` for a value whose leading bit has exponent `t`. -/
theorem targetExponent_binary64 (t : Int) :
    Format.binary64.targetExponent t = max (t - 53) (-1074) := by
  rw [Format.targetExponent, binary64_mantissaBits, binary64_minExponent]; rfl

/-- Two `finite` floats with equal mantissas and exponents are equal (proof-irrelevant in the
positivity proof). -/
theorem finite_congr {s : Sign} {m₁ m₂ : Nat} {e₁ e₂ : Int} {h₁ : 0 < m₁} (hm : m₁ = m₂)
    (he : e₁ = e₂) (h₂ : 0 < m₂) : finite s m₁ e₁ h₁ = finite s m₂ e₂ h₂ := by
  subst hm he; rfl

/-! ### Unfolding `roundWithAccuracy` -/

/-- The shift amount used by `shiftToTargetExponent`: the distance from `e` up to the target
exponent (zero if the target exponent is below `e`). -/
def shiftAmt (spec : Format) (m : Nat) (e : Int) : Nat :=
  (spec.targetExponent (totalExponent m e) - e).toNat

/-- `roundWithAccuracy` unfolded: shift by `k`, round to `r`, shift again by `j`, assemble. -/
theorem roundWithAccuracy_eq (spec : Format) (s : Sign) (m : Nat) (e : Int) (acc : Accuracy) :
    roundWithAccuracy spec s m e acc =
      let k := shiftAmt spec m e
      let r := (ofMantissaAndAccuracy m acc >>> k).roundedMantissa
      let j := shiftAmt spec r (e + k)
      let m' := (ExtendedMantissa.mk r false false >>> j).mantissa
      if h : m' = 0 then .zero s else .finite s m' (e + k + j) (Nat.pos_of_ne_zero h) := rfl

/-- `roundWithAccuracy` with all intermediate quantities given: the result is `finite`. -/
theorem roundWithAccuracy_eq_finite {spec : Format} {s : Sign} {m : Nat} {e : Int}
    {acc : Accuracy} {k r j m' : Nat} (hk : shiftAmt spec m e = k)
    (hr : (ofMantissaAndAccuracy m acc >>> k).roundedMantissa = r)
    (hj : shiftAmt spec r (e + k) = j)
    (hm' : (ExtendedMantissa.mk r false false >>> j).mantissa = m') (h : 0 < m') :
    roundWithAccuracy spec s m e acc = .finite s m' (e + k + j) h := by
  rw [roundWithAccuracy_eq]
  simp only [hk, hr, hj, hm']
  exact dif_neg h.ne'

/-! ### The specification -/

/-- Specification of `roundWithAccuracy` (round to nearest even) for `binary64` on an exact input
`m · 2^e` whose target exponent `e + k` is at or below the leading bit of `m` (`2^k ≤ m`). The
result is `r · 2^(e + k)`, `r` a nearest integer to `m / 2^k`, re-normalized to
`2^52 · 2^(e + k + 1)` if the rounding carried into `2^53`. -/
theorem roundWithAccuracy_exact_spec (s : Sign) (m : Nat) (e : Int) (k : Nat)
    (hk : Format.binary64.targetExponent (totalExponent m e) = e + k) (hm_lo : 2 ^ k ≤ m) :
    ∃ (r m' : Nat) (e' : Int) (h : 0 < m'),
      roundWithAccuracy .binary64 s m e .exact = .finite s m' e' h ∧ IsNearest m k r ∧
      ((r < 2 ^ 53 ∧ m' = r ∧ e' = e + k) ∨ (r = 2 ^ 53 ∧ m' = 2 ^ 52 ∧ e' = e + k + 1)) := by
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [targetExponent_binary64, totalExponent] at hk
  -- first shift: by exactly `k` bits
  have hshift₁ : shiftAmt .binary64 m e = k := by
    rw [shiftAmt, targetExponent_binary64, totalExponent, hk]; omega
  -- first rounding: `r` is a nearest integer to `q = m / 2^k`, where `1 ≤ q < 2^53`
  obtain ⟨r, hr_def⟩ : ∃ r, (ofMantissaAndAccuracy m .exact >>> k).roundedMantissa = r :=
    ⟨_, rfl⟩
  have hr : IsNearest m k r := by
    rw [← hr_def]; exact roundedMantissa_spec (shiftSpec_shiftRight m k)
  have hq_pos : 1 ≤ m / 2 ^ k := (Nat.le_div_iff_mul_le hpow_pos).mpr (by simpa using hm_lo)
  have hq_hi : m / 2 ^ k < 2 ^ 53 := by
    -- `m < 2^(log2 m + 1) ≤ 2^(k + 53)` since the target exponent is `≥ log2 m + 1 + e - 53`
    rw [Nat.div_lt_iff_lt_mul hpow_pos, ← Nat.pow_add]
    exact lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
  have hr_pos : 0 < r := by rcases hr.eq_or_eq with h | h <;> omega
  have hr_hi : r ≤ 2 ^ 53 := by rcases hr.eq_or_eq with h | h <;> omega
  rcases Nat.lt_or_eq_of_le hr_hi with hr_lt | hr_eq
  · -- `r < 2^53`: at most 53 bits at exponent `e + k ≥ -1074`, so the second shift is `0`
    have hlog_r : r.log2 < 53 := (Nat.log2_lt hr_pos.ne').mpr hr_lt
    have hshift₂ : shiftAmt .binary64 r (e + k) = 0 := by
      rw [shiftAmt, targetExponent_binary64, totalExponent]; omega
    refine ⟨r, r, e + k + 0, hr_pos, ?_, hr, Or.inl ⟨hr_lt, rfl, by omega⟩⟩
    exact roundWithAccuracy_eq_finite hshift₁ hr_def hshift₂ rfl hr_pos
  · -- `r = 2^53`: rounding carried; the second shift moves one bit, exactly
    subst hr_eq
    have hshift₂ : shiftAmt .binary64 (2 ^ 53) (e + k) = 1 := by
      rw [shiftAmt, targetExponent_binary64, totalExponent, Nat.log2_two_pow]; omega
    refine ⟨2 ^ 53, 2 ^ 52, e + k + 1, by positivity, ?_, hr, Or.inr ⟨rfl, rfl, rfl⟩⟩
    exact roundWithAccuracy_eq_finite hshift₁ hr_def hshift₂
      (rfl : (ExtendedMantissa.mk (2 ^ 53) false false >>> 1).mantissa = 2 ^ 52)
      (Nat.two_pow_pos 52)

end Float.Model.UnpackedFloat
