import InvSqrt.Float.Rounding.Shift

/-!
# Integer-level specification of `roundWithAccuracy` for `binary64`

`roundWithAccuracy spec s m e acc` works in three steps:

1. shift `m` right to the target exponent (dropping `k = log2 m - 52` bits into the round and
   sticky bits), and round to nearest even, giving `r ∈ [2^52, 2^53]`;
2. if rounding carried into `2^53`, shift once more (exactly), giving `m' ∈ [2^52, 2^53)`;
3. assemble `finite s m' e'` where `e'` is `e` plus the total shift `j ∈ {k, k + 1}`.

We name the intermediate quantities (`shiftAmt`, `roundedM`, `finalM`, `finalE`) so that the
unfolding of `roundWithAccuracy` can be stated once (`roundWithAccuracy_eq`), and package the
outcome as the structure `ExactRounding`.

## Main results

* `second_shift_spec`: step 2 shifts by at most one bit and loses no information.
* `roundWithAccuracy_exact_spec`: on an exact input with `m ≥ 2^52` in the normal range,
  `roundWithAccuracy .binary64 s m e .exact = .finite s m' e' _` with `ExactRounding m e m' e' k j`.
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

/-- An exact mantissa has clear round and sticky bits. -/
theorem ofMantissaAndAccuracy_exact (m : Nat) :
    ofMantissaAndAccuracy m .exact = ⟨m, false, false⟩ := rfl

/-- Two `finite` floats with equal mantissas and exponents are equal (proof-irrelevant in the
positivity proof). -/
theorem finite_congr {s : Sign} {m₁ m₂ : Nat} {e₁ e₂ : Int} {h₁ : 0 < m₁} (hm : m₁ = m₂)
    (he : e₁ = e₂) (h₂ : 0 < m₂) : finite s m₁ e₁ h₁ = finite s m₂ e₂ h₂ := by
  subst hm he; rfl

/-! ### The second shift -/

/-- Outcome of the second shift in `roundWithAccuracy`: the rounded mantissa `r ∈ [2^52, 2^53]`
at exponent `e₁` is shifted right by `j ≤ 1` bits to a normal mantissa `m'`, exactly. -/
structure SecondShift (r : Nat) (e₁ : Int) (m' j : Nat) : Prop where
  shift_eq : (Format.binary64.targetExponent (totalExponent r e₁) - e₁).toNat = j
  mant_eq : (ExtendedMantissa.mk r false false >>> j).mantissa = m'
  shift_le : j ≤ 1
  mul_eq : m' * 2 ^ j = r
  mant_lo : 2 ^ 52 ≤ m'
  mant_hi : m' < 2 ^ 53

/-- With a rounded mantissa in `[2^52, 2^53]` and a normal-range exponent, the second shift in
`roundWithAccuracy` shifts by at most one bit, exactly. -/
theorem second_shift_spec (r : Nat) (e₁ : Int) (hr_lo : 2 ^ 52 ≤ r) (hr_hi : r ≤ 2 ^ 53)
    (he_lo : -1074 ≤ e₁) : ∃ m' j : Nat, SecondShift r e₁ m' j := by
  rcases Nat.lt_or_eq_of_le hr_hi with hr_hi | hr_hi
  · -- `r < 2^53`: already normal, no shift
    have hlog : r.log2 = 52 := by rw [Nat.log2_eq_iff (by omega)]; omega
    refine ⟨r, 0, ?_, rfl, Nat.zero_le _, by simp, hr_lo, hr_hi⟩
    rw [targetExponent_binary64, totalExponent, hlog]; omega
  · -- `r = 2^53`: rounding carried; shift by one bit to `2^52`
    subst hr_hi
    refine ⟨2 ^ 52, 1, ?_, rfl, Nat.le_refl _, by decide, Nat.le_refl _, by decide⟩
    rw [targetExponent_binary64, totalExponent, Nat.log2_two_pow]; omega

/-! ### Unfolding `roundWithAccuracy` -/

/-- The shift amount used by `shiftToTargetExponent`. -/
def shiftAmt (spec : Format) (m : Nat) (e : Int) : Nat :=
  (spec.targetExponent (totalExponent m e) - e).toNat

/-- The mantissa after the first shift and rounding in `roundWithAccuracy`. -/
def roundedM (spec : Format) (m : Nat) (e : Int) (acc : Accuracy) : Nat :=
  (ofMantissaAndAccuracy m acc >>> shiftAmt spec m e).roundedMantissa

/-- The final mantissa of `roundWithAccuracy` (after the second shift). -/
def finalM (spec : Format) (m : Nat) (e : Int) (acc : Accuracy) : Nat :=
  (ExtendedMantissa.mk (roundedM spec m e acc) false false >>>
    shiftAmt spec (roundedM spec m e acc) (e + shiftAmt spec m e)).mantissa

/-- The final exponent of `roundWithAccuracy`: `e` plus both shift amounts. -/
def finalE (spec : Format) (m : Nat) (e : Int) (acc : Accuracy) : Int :=
  e + shiftAmt spec m e + shiftAmt spec (roundedM spec m e acc) (e + shiftAmt spec m e)

/-- `roundWithAccuracy` in terms of `finalM` and `finalE`. -/
theorem roundWithAccuracy_eq (spec : Format) (s : Sign) (m : Nat) (e : Int) (acc : Accuracy) :
    roundWithAccuracy spec s m e acc =
      if h : finalM spec m e acc = 0 then .zero s
      else .finite s (finalM spec m e acc) (finalE spec m e acc) (Nat.pos_of_ne_zero h) := rfl

/-! ### The specification -/

/-- Integer-level description of rounding the exact value `m · 2^e` (with `m ≥ 2^52`) to the
normal `binary64` float `m' · 2^e'`: `k = log2 m - 52` bits are dropped, the exponent grows by
`j ∈ {k, k + 1}` (one extra when rounding carries into `2^53`), `m'` is a normal mantissa, and
the rounding error is at most half a unit of the dropped bits: `|m' · 2^j - m| ≤ 2^k / 2`. -/
structure ExactRounding (m : Nat) (e : Int) (m' : Nat) (e' : Int) (k j : Nat) : Prop where
  mant_lo : 2 ^ 52 ≤ m'
  mant_hi : m' < 2 ^ 53
  exp_eq : e' = e + j
  shift_lo : k ≤ j
  shift_hi : j ≤ k + 1
  log2_eq : m.log2 = 52 + k
  err_le : 2 * (m' * 2 ^ j) ≤ 2 * m + 2 ^ k
  err_ge : 2 * m ≤ 2 * (m' * 2 ^ j) + 2 ^ k

/-- Specification of `roundWithAccuracy` (round to nearest even) for `binary64` on an exact input
whose mantissa has at least 53 bits and whose value lies in the normal range: the result is a
normal finite float described by `ExactRounding`. -/
theorem roundWithAccuracy_exact_spec (s : Sign) (m : Nat) (e : Int) (hm_lo : 2 ^ 52 ≤ m)
    (he_lo : -1074 ≤ (m.log2 : Int) + e - 52) :
    ∃ (m' : Nat) (e' : Int) (h : 0 < m') (k j : Nat),
      roundWithAccuracy .binary64 s m e .exact = .finite s m' e' h ∧
      ExactRounding m e m' e' k j := by
  -- `k` is the number of dropped bits: `m ∈ [2^(52 + k), 2^(53 + k))`
  have hlog_lo := Nat.log2_self_le (n := m) (by omega)
  have hlog_hi := Nat.lt_log2_self (n := m)
  have hlog : m.log2 = 52 + (m.log2 - 52) := by
    have : 52 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr hm_lo
    omega
  generalize m.log2 - 52 = k at hlog
  rw [hlog] at hlog_lo hlog_hi he_lo
  -- first shift: by exactly `k` bits
  have hshift₁ : shiftAmt .binary64 m e = k := by
    rw [shiftAmt, targetExponent_binary64, totalExponent, hlog]; omega
  -- first rounding: `r ∈ [2^52, 2^53]`, within half a unit of `m / 2^k`
  obtain ⟨r, hr⟩ : ∃ r, roundedM .binary64 m e .exact = r := ⟨_, rfl⟩
  have hr' : (ExtendedMantissa.mk m false false >>> k).roundedMantissa = r := by
    rw [← hr, roundedM, hshift₁, ofMantissaAndAccuracy_exact]
  obtain ⟨hr_cases, hr_le, hr_ge⟩ := roundedMantissa_spec (shiftSpec_shiftRight m k)
  rw [hr'] at hr_cases hr_le hr_ge
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hq_lo : 2 ^ 52 ≤ m / 2 ^ k :=
    (Nat.le_div_iff_mul_le hpow_pos).mpr (by rw [← Nat.pow_add]; exact hlog_lo)
  have hq_hi : m / 2 ^ k < 2 ^ 53 :=
    (Nat.div_lt_iff_lt_mul hpow_pos).mpr
      (by rw [← Nat.pow_add, show 53 + k = 52 + k + 1 by omega]; exact hlog_hi)
  -- second shift: by `j₂ ≤ 1` bits, exactly
  obtain ⟨m', j₂, hshift₂⟩ :=
    second_shift_spec r (e + k) (by omega) (by omega) (by omega)
  have hm'_lo := hshift₂.mant_lo
  have hfinalM : finalM .binary64 m e .exact = m' := by
    rw [finalM, hr, hshift₁, shiftAmt, hshift₂.shift_eq, hshift₂.mant_eq]
  have hfinalE : finalE .binary64 m e .exact = e + k + j₂ := by
    rw [finalE, hr, hshift₁, shiftAmt, hshift₂.shift_eq]
  have hmul : m' * 2 ^ (k + j₂) = r * 2 ^ k := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ k), ← Nat.mul_assoc, hshift₂.mul_eq]
  refine ⟨m', e + k + j₂, by omega, k, k + j₂, ?_, ?_⟩
  · rw [roundWithAccuracy_eq, dif_neg (by rw [hfinalM]; omega)]
    exact finite_congr hfinalM hfinalE _
  · exact
      { mant_lo := hshift₂.mant_lo
        mant_hi := hshift₂.mant_hi
        exp_eq := by omega
        shift_lo := by omega
        shift_hi := by have := hshift₂.shift_le; omega
        log2_eq := hlog
        err_le := by rw [hmul]; exact hr_le
        err_ge := by rw [hmul]; exact hr_ge }

end Float.Model.UnpackedFloat
