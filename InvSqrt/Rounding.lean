import InvSqrt.Basic
import InvSqrt.Model

/-!
# Rounding-error bounds for the `binary64` model

We prove that `Float.Model`'s `roundWithAccuracy`, `round`, `normalize`, `mul` and `sub` are
round-to-nearest on the normal range, and derive the standard relative error bound

  `|fl(x) - x| ≤ 2^(-53) · |x|`

(stated as `RelErr x (fl x) := 2^53 · |fl x - x| ≤ |x|`), plus the half-ulp absolute bound, for
`Float.Model` and `Float` multiplication and subtraction whose exact result lies in the normal
range `[2^(-1022), 2^1023)`.

Main results:
* `Float.Model.UnpackedFloat.roundWithAccuracy_exact_spec` (integer-level spec of rounding),
* `Float.Model.UnpackedFloat.roundWithAccuracy_value_spec`, `round_value_spec`,
  `normalize_value_spec` (value-level, via `RoundedNormal`),
* `Float.Model.UnpackedFloat.mul_finite_spec`, `sub_finite_spec`,
* `Float.Model.unpack_pack_of_normal`, `Float.Model.toRat_mul`, `Float.Model.toRat_sub`,
* `Float.toRat_mul`, `Float.toRat_sub`, `Float.isPosNormal_unpack`.
-/

namespace Float.Model.UnpackedFloat
open ExtendedMantissa

/-- Semantics of `em >>> k` for an initially exact mantissa. -/
structure ShiftSpec (m k : Nat) (em : ExtendedMantissa) : Prop where
  mantissa : em.mantissa = m / 2 ^ k
  round : em.roundBit = true ↔ 2 ^ k ≤ 2 * (m % 2 ^ k)
  sticky : em.stickyBit = true ↔ (m % 2 ^ k ≠ 0 ∧ 2 * (m % 2 ^ k) ≠ 2 ^ k)

theorem hShiftRight_succ (em : ExtendedMantissa) (k : Nat) :
    em >>> (k + 1) = shiftRightOne (em >>> k) := rfl

theorem hShiftRight_zero (em : ExtendedMantissa) : em >>> 0 = em := rfl

theorem shiftSpec_shiftRight (m k : Nat) :
    ShiftSpec m k (ExtendedMantissa.mk m false false >>> k) := by
  induction k with
  | zero =>
    rw [hShiftRight_zero]
    exact ⟨by simp, by simp; omega, by simp; omega⟩
  | succ k ih =>
    rw [hShiftRight_succ]
    obtain ⟨h1, h2, h3⟩ := ih
    have hP : 0 < 2 ^ k := Nat.two_pow_pos k
    have hdiv : m / 2 ^ k / 2 = m / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    have hmod : m % 2 ^ (k + 1) = m % 2 ^ k + 2 ^ k * (m / 2 ^ k % 2) := by
      rw [Nat.pow_succ, Nat.mod_mul]
    have hlt : m % 2 ^ k < 2 ^ k := Nat.mod_lt _ hP
    have hq : m / 2 ^ k % 2 = 0 ∨ m / 2 ^ k % 2 = 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · simp [shiftRightOne, h1, hdiv]
    · simp only [shiftRightOne, h1, bne_iff_ne, ne_eq, hmod]
      rcases hq with hq | hq <;> simp [hq] <;> omega
    · simp only [shiftRightOne, h1, h2, h3, Bool.or_eq_true, ne_eq, hmod]
      rcases hq with hq | hq <;> simp [hq] <;> omega


/-- The rounded mantissa is the nearest integer to `m / 2^k` (ties to even). -/
theorem roundedMantissa_spec {m k : Nat} {em : ExtendedMantissa} (h : ShiftSpec m k em) :
    (em.roundedMantissa = m / 2 ^ k ∨ em.roundedMantissa = m / 2 ^ k + 1) ∧
    2 * (em.roundedMantissa * 2 ^ k) ≤ 2 * m + 2 ^ k ∧
    2 * m ≤ 2 * (em.roundedMantissa * 2 ^ k) + 2 ^ k := by
  obtain ⟨h1, h2, h3⟩ := h
  have hP : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdm : m / 2 ^ k * 2 ^ k + m % 2 ^ k = m := Nat.div_add_mod' m (2 ^ k)
  have hlt : m % 2 ^ k < 2 ^ k := Nat.mod_lt _ hP
  obtain ⟨M, rb, sb⟩ := em
  simp only at h1 h2 h3
  subst h1
  unfold roundedMantissa accuracy
  generalize m / 2 ^ k = q at *
  generalize m % 2 ^ k = rem at *
  generalize 2 ^ k = P at *

  have hq2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
  cases rb <;> cases sb <;> simp only [Accuracy.roundToNearestEven] <;>
    simp only [Bool.false_eq_true, false_iff, true_iff, ne_eq] at h2 h3
  · exact ⟨Or.inl trivial, by omega, by omega⟩
  · exact ⟨Or.inl trivial, by omega, by omega⟩
  · rcases hq2 with hq | hq <;> rw [hq]
    · rw [Nat.add_zero]; exact ⟨Or.inl rfl, by omega, by omega⟩
    · rw [Nat.add_mul, Nat.one_mul]; exact ⟨Or.inr rfl, by omega, by omega⟩
  · rw [Nat.add_mul, Nat.one_mul]; exact ⟨Or.inr trivial, by omega, by omega⟩


theorem binary64_mantissaBits : Format.binary64.mantissaBits = 53 := rfl
theorem binary64_minExponent : Format.binary64.minExponent = -1074 := by decide

theorem targetExponent_binary64 (t : Int) :
    Format.binary64.targetExponent t = max (t - 53) (-1074) := by
  rw [Format.targetExponent, binary64_mantissaBits, binary64_minExponent]; rfl

theorem ofMantissaAndAccuracy_exact (m : Nat) :
    ofMantissaAndAccuracy m .exact = ⟨m, false, false⟩ := rfl

/-- The second shift in `roundWithAccuracy`: with a rounded mantissa in `[2^52, 2^53]` and a
normal-range exponent, it shifts by at most one bit, exactly. -/
theorem second_shift_spec (r : Nat) (e₁ : Int) (h1 : 2 ^ 52 ≤ r) (h2 : r ≤ 2 ^ 53)
    (he : -1074 ≤ e₁) :
    ∃ (m' j : Nat),
      (Format.binary64.targetExponent (totalExponent r e₁) - e₁).toNat = j ∧
      (ExtendedMantissa.mk r false false >>> j).mantissa = m' ∧
      j ≤ 1 ∧ m' * 2 ^ j = r ∧ 2 ^ 52 ≤ m' ∧ m' < 2 ^ 53 := by
  rw [targetExponent_binary64, totalExponent]
  rcases Nat.lt_or_eq_of_le h2 with h2 | h2
  · have hlog : r.log2 = 52 := by rw [Nat.log2_eq_iff (by omega)]; omega
    refine ⟨r, 0, ?_, rfl, by omega, by simp, h1, h2⟩
    rw [hlog]; omega
  · subst h2
    have hlog : (2 ^ 53).log2 = 53 := Nat.log2_two_pow
    refine ⟨2 ^ 52, 1, ?_, ?_, by omega, by decide, Nat.le_refl _, by decide⟩
    · rw [hlog]; omega
    · rfl

theorem finite_congr {s : Sign} {m₁ m₂ : Nat} {e₁ e₂ : Int} {h₁ : 0 < m₁} (hm : m₁ = m₂)
    (he : e₁ = e₂) (h₂ : 0 < m₂) : finite s m₁ e₁ h₁ = finite s m₂ e₂ h₂ := by
  subst hm he; rfl

/-- The shift amount used by `shiftToTargetExponent`. -/
def shiftAmt (spec : Format) (m : Nat) (e : Int) : Nat :=
  (spec.targetExponent (totalExponent m e) - e).toNat

/-- The mantissa after the first shift and rounding in `roundWithAccuracy`. -/
def roundedM (spec : Format) (m : Nat) (e : Int) (acc : Accuracy) : Nat :=
  (ofMantissaAndAccuracy m acc >>> shiftAmt spec m e).roundedMantissa

/-- The final mantissa of `roundWithAccuracy`. -/
def finalM (spec : Format) (m : Nat) (e : Int) (acc : Accuracy) : Nat :=
  (ExtendedMantissa.mk (roundedM spec m e acc) false false >>>
    shiftAmt spec (roundedM spec m e acc) (e + shiftAmt spec m e)).mantissa

/-- The final exponent of `roundWithAccuracy`. -/
def finalE (spec : Format) (m : Nat) (e : Int) (acc : Accuracy) : Int :=
  e + shiftAmt spec m e + shiftAmt spec (roundedM spec m e acc) (e + shiftAmt spec m e)

theorem roundWithAccuracy_eq (spec : Format) (s : Sign) (m : Nat) (e : Int) (acc : Accuracy) :
    roundWithAccuracy spec s m e acc =
      if h : finalM spec m e acc = 0 then .zero s
      else .finite s (finalM spec m e acc) (finalE spec m e acc) (Nat.pos_of_ne_zero h) := rfl

/-- Specification of `roundWithAccuracy` (round to nearest even) for `binary64` on an exact input
whose mantissa has at least 53 bits and whose value lies in the normal range.

The result is a normal float `s · m' · 2^e'` with `e' = e + j`, and the rounding error satisfies
`|m'·2^j - m| ≤ 2^k / 2` where `k = log2 m - 52` is the number of bits dropped and
`j ∈ {k, k+1}`. -/
theorem roundWithAccuracy_exact_spec (s : Sign) (m : Nat) (e : Int) (hm : 2 ^ 52 ≤ m)
    (he : -1074 ≤ (m.log2 : Int) + e - 52) :
    ∃ (m' : Nat) (e' : Int) (h : 0 < m') (k j : Nat),
      roundWithAccuracy .binary64 s m e .exact = .finite s m' e' h ∧
      2 ^ 52 ≤ m' ∧ m' < 2 ^ 53 ∧
      e' = e + j ∧ k ≤ j ∧ j ≤ k + 1 ∧ m.log2 = 52 + k ∧
      2 * (m' * 2 ^ j) ≤ 2 * m + 2 ^ k ∧ 2 * m ≤ 2 * (m' * 2 ^ j) + 2 ^ k := by
  have hL1 := Nat.log2_self_le (n := m) (by omega)
  have hL2 := Nat.lt_log2_self (n := m)
  have hk : m.log2 = 52 + (m.log2 - 52) := by
    have : 52 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr hm
    omega
  generalize hkdef : m.log2 - 52 = k at hk
  rw [hk] at hL1 hL2 he
  have hT : Format.binary64.targetExponent (totalExponent m e) = e + k := by
    rw [targetExponent_binary64, totalExponent, hk]; omega
  have hk' : shiftAmt .binary64 m e = k := by
    rw [shiftAmt, hT]; omega
  obtain ⟨r, hR⟩ : ∃ r, roundedM .binary64 m e .exact = r := ⟨_, rfl⟩
  have hR' : (ExtendedMantissa.mk m false false >>> k).roundedMantissa = r := by
    rw [← hR, roundedM, hk', ofMantissaAndAccuracy_exact]
  obtain ⟨hr, hlo, hhi⟩ := roundedMantissa_spec (shiftSpec_shiftRight m k)
  rw [hR'] at hr hlo hhi
  have hpow : 2 ^ (52 + k) = 2 ^ 52 * 2 ^ k := Nat.pow_add 2 52 k
  have hpow' : 2 ^ (52 + k + 1) = 2 ^ 53 * 2 ^ k := by
    rw [show 52 + k + 1 = 53 + k by omega]; exact Nat.pow_add 2 53 k
  have hkpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hq1 : 2 ^ 52 ≤ m / 2 ^ k := (Nat.le_div_iff_mul_le hkpos).mpr (by rw [← hpow]; exact hL1)
  have hq2 : m / 2 ^ k < 2 ^ 53 := (Nat.div_lt_iff_lt_mul hkpos).mpr (by rw [← hpow']; exact hL2)
  have hr1 : 2 ^ 52 ≤ r := by omega
  have hr2 : r ≤ 2 ^ 53 := by omega
  obtain ⟨m', j, hj, hm', hj1, hmj, hm'1, hm'2⟩ := second_shift_spec r (e + k) hr1 hr2 (by omega)
  have hM : finalM .binary64 m e .exact = m' := by
    rw [finalM, hR, hk', shiftAmt, hj, hm']
  have hE : finalE .binary64 m e .exact = e + k + j := by
    rw [finalE, hR, hk', shiftAmt, hj]
  have hmul : m' * 2 ^ (k + j) = r * 2 ^ k := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ k), ← Nat.mul_assoc, hmj]
  refine ⟨m', e + k + j, by omega, k, k + j, ?_, hm'1, hm'2, by omega, by omega, by omega, hk,
    ?_, ?_⟩
  · rw [roundWithAccuracy_eq, dif_neg (by omega)]
    exact finite_congr hM hE _
  · rw [hmul]; exact hlo
  · rw [hmul]; exact hhi


/-! ### Rational helpers -/

theorem two_zpow_pos (a : Int) : (0 : Rat) < 2 ^ a := Rat.zpow_pos (by decide)
theorem two_zpow_add (a b : Int) : (2 : Rat) ^ (a + b) = 2 ^ a * 2 ^ b :=
  Rat.zpow_add (by decide) a b

theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by grind
theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by grind

theorem one_le_two_pow (n : Nat) : (1 : Rat) ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Rat.pow_succ]; grind

theorem two_zpow_le_two_zpow {a b : Int} (h : a ≤ b) : (2 : Rat) ^ a ≤ 2 ^ b := by
  have hb : b = a + ((b - a).toNat : Nat) := by omega
  rw [hb, two_zpow_add, Rat.zpow_natCast]
  have h1 := one_le_two_pow (b - a).toNat
  have h2 := Rat.le_of_lt (two_zpow_pos a)
  have := Rat.mul_le_mul_of_nonneg_left h1 h2
  rwa [Rat.mul_one] at this

theorem lt_of_two_zpow_lt {a b : Int} (h : (2 : Rat) ^ a < 2 ^ b) : a < b := by
  rcases Int.lt_or_le a b with h' | h'
  · exact h'
  · exact absurd h (Rat.not_lt.mpr (two_zpow_le_two_zpow h'))

theorem natCast_two_pow (n : Nat) : ((2 ^ n : Nat) : Rat) = (2 : Rat) ^ n := by
  rw [Rat.natCast_pow]; rfl

/-- `m'·2^e'` is a normal `binary64` value that is the round-to-nearest of the positive
rational `x`: half-an-ulp absolute error and `2^(-53)` relative error. -/
structure RoundedNormal (x : Rat) (m' : Nat) (e' : Int) : Prop where
  mant_lo : 2 ^ 52 ≤ m'
  mant_hi : m' < 2 ^ 53
  exp_lo : -1074 ≤ e'
  exp_hi : e' ≤ 971
  err_le : 2 ^ 53 * ((m' : Rat) * 2 ^ e' - x) ≤ x
  err_ge : 2 ^ 53 * (x - (m' : Rat) * 2 ^ e') ≤ x
  ulp_le : 2 * ((m' : Rat) * 2 ^ e' - x) ≤ 2 ^ e'
  ulp_ge : 2 * (x - (m' : Rat) * 2 ^ e') ≤ 2 ^ e'

/-- From `2^(-1022) ≤ M·2^e < 2^1023` (in `ℚ`) derive the exponent-range facts on `log2 M + e`. -/
theorem log2_add_bounds {M : Nat} {e : Int} (hM : 0 < M)
    (hlo : (2 : Rat) ^ (-1022 : Int) ≤ (M : Rat) * 2 ^ e)
    (hhi : (M : Rat) * 2 ^ e < 2 ^ (1023 : Int)) :
    -1022 ≤ (M.log2 : Int) + e ∧ (M.log2 : Int) + e ≤ 1022 := by
  have hL1 := Nat.log2_self_le (n := M) (by omega)
  have hL2 := Nat.lt_log2_self (n := M)
  have hA := two_zpow_pos e
  have c1 : ((2 ^ M.log2 : Nat) : Rat) ≤ M := Rat.natCast_le_natCast.mpr hL1
  have c2 : (M : Rat) < ((2 ^ (M.log2 + 1) : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hL2
  rw [natCast_two_pow] at c1 c2
  have d1 : (2 : Rat) ^ ((M.log2 : Int) + e) ≤ M * 2 ^ e := by
    rw [two_zpow_add, Rat.zpow_natCast]; exact Rat.mul_le_mul_of_nonneg_right c1 (Rat.le_of_lt hA)
  have d2 : (M : Rat) * 2 ^ e < 2 ^ (((M.log2 + 1 : Nat) : Int) + e) := by
    rw [two_zpow_add, Rat.zpow_natCast]; exact Rat.mul_lt_mul_of_pos_right c2 hA
  have f1 := lt_of_two_zpow_lt (rat_lt_of_le_of_lt hlo d2)
  have f2 := lt_of_two_zpow_lt (rat_lt_of_le_of_lt d1 hhi)
  omega

/-- The purely algebraic core of the error bounds: `A = 2^e`, `B = 2^j`, `K = 2^k`. -/
theorem error_bounds_core {A B K M' M : Rat} (hA : 0 ≤ A)
    (c0 : 2 ^ 52 * K ≤ M) (c1 : 2 * (M' * B) ≤ 2 * M + K) (c2 : 2 * M ≤ 2 * (M' * B) + K)
    (c3 : K ≤ B) :
    2 ^ 53 * (M' * (A * B) - M * A) ≤ M * A ∧ 2 ^ 53 * (M * A - M' * (A * B)) ≤ M * A ∧
    2 * (M' * (A * B) - M * A) ≤ A * B ∧ 2 * (M * A - M' * (A * B)) ≤ A * B := by
  have h1 : (2 : Rat) ^ 53 * (M' * B) - 2 ^ 53 * M ≤ M := by grind
  have h2 : (2 : Rat) ^ 53 * M - 2 ^ 53 * (M' * B) ≤ M := by grind
  have h3 : 2 * (M' * B) - 2 * M ≤ B := by grind
  have h4 : 2 * M - 2 * (M' * B) ≤ B := by grind
  have := Rat.mul_le_mul_of_nonneg_right h1 hA
  have := Rat.mul_le_mul_of_nonneg_right h2 hA
  have := Rat.mul_le_mul_of_nonneg_right h3 hA
  have := Rat.mul_le_mul_of_nonneg_right h4 hA
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Value-level specification of `roundWithAccuracy` on exact inputs with at least 53 bits of
mantissa and value in the normal range `[2^(-1022), 2^1023)`. -/
theorem roundWithAccuracy_value_spec (s : Sign) (M : Nat) (e : Int) (hM : 2 ^ 52 ≤ M)
    (hlo : (2 : Rat) ^ (-1022 : Int) ≤ (M : Rat) * 2 ^ e)
    (hhi : (M : Rat) * 2 ^ e < 2 ^ (1023 : Int)) :
    ∃ (m' : Nat) (e' : Int) (h : 0 < m'),
      roundWithAccuracy .binary64 s M e .exact = .finite s m' e' h ∧
      RoundedNormal ((M : Rat) * 2 ^ e) m' e' := by
  obtain ⟨hb1, hb2⟩ := log2_add_bounds (by omega) hlo hhi
  obtain ⟨m', e', h, k, j, hres, hm1, hm2, he', hkj, hjk, hL, n1, n2⟩ :=
    roundWithAccuracy_exact_spec s M e hM (by omega)
  have hL1 := Nat.log2_self_le (n := M) (by omega)
  rw [hL, Nat.pow_add] at hL1
  have c0 : ((2 ^ 52 * 2 ^ k : Nat) : Rat) ≤ M := Rat.natCast_le_natCast.mpr hL1
  have c1 : ((2 * (m' * 2 ^ j) : Nat) : Rat) ≤ ((2 * M + 2 ^ k : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr n1
  have c2 : ((2 * M : Nat) : Rat) ≤ ((2 * (m' * 2 ^ j) + 2 ^ k : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr n2
  have c3 : ((2 ^ k : Nat) : Rat) ≤ ((2 ^ j : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide) hkj)
  simp only [Rat.natCast_mul, Rat.natCast_add, natCast_two_pow, Rat.natCast_ofNat] at c0 c1 c2 c3
  have hA' := Rat.le_of_lt (two_zpow_pos e)
  obtain ⟨r1, r2, r3, r4⟩ := error_bounds_core hA' c0 c1 c2 c3
  refine ⟨m', e', h, hres, hm1, hm2, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
    rw [he', two_zpow_add, Rat.zpow_natCast]
  · exact r1
  · exact r2
  · exact r3
  · exact r4


/-! ### `round` and `normalize` -/

theorem round_eq (spec : Format) (s : Sign) (M : Nat) (e : Int) :
    round spec s M e =
      roundWithAccuracy spec s (M <<< (e - spec.targetExponent (totalExponent M e)).toNat)
        (e - ((e - spec.targetExponent (totalExponent M e)).toNat : Nat)) .exact := rfl

/-- Value-level specification of `round` for `binary64`: any positive `M·2^e` in the normal range
is rounded to nearest. -/
theorem round_value_spec (s : Sign) (M : Nat) (e : Int) (hM : 0 < M)
    (hlo : (2 : Rat) ^ (-1022 : Int) ≤ (M : Rat) * 2 ^ e)
    (hhi : (M : Rat) * 2 ^ e < 2 ^ (1023 : Int)) :
    ∃ (m' : Nat) (e' : Int) (h : 0 < m'),
      round .binary64 s M e = .finite s m' e' h ∧
      RoundedNormal ((M : Rat) * 2 ^ e) m' e' := by
  obtain ⟨hb1, hb2⟩ := log2_add_bounds hM hlo hhi
  have hL1 := Nat.log2_self_le (n := M) (by omega)
  have hT : Format.binary64.targetExponent (totalExponent M e) = M.log2 + e - 52 := by
    rw [targetExponent_binary64, totalExponent]; omega
  rw [round_eq, hT]
  have hd : (e - ((M.log2 : Int) + e - 52)).toNat = 52 - M.log2 := by omega
  rw [hd, Nat.shiftLeft_eq]
  have hval : ((M * 2 ^ (52 - M.log2) : Nat) : Rat) * 2 ^ (e - ((52 - M.log2 : Nat) : Int)) =
      (M : Rat) * 2 ^ e := by
    rw [Rat.natCast_mul, natCast_two_pow, Rat.mul_assoc, ← Rat.zpow_natCast, ← two_zpow_add]
    congr 2; omega
  have hM' : 2 ^ 52 ≤ M * 2 ^ (52 - M.log2) := by
    rcases Nat.lt_or_ge M.log2 52 with hl | hl
    · calc 2 ^ 52 = 2 ^ M.log2 * 2 ^ (52 - M.log2) := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ M * 2 ^ (52 - M.log2) := Nat.mul_le_mul_right _ hL1
    · rw [Nat.sub_eq_zero_of_le hl, Nat.pow_zero, Nat.mul_one]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hl) hL1
  rw [← hval] at hlo hhi ⊢
  exact roundWithAccuracy_value_spec s _ _ hM' hlo hhi

theorem normalize_eq_round_of_pos (spec : Format) (D e : Int) (z : Sign) (h : 0 < D) :
    normalize spec D e z = round spec .positive D.toNat e := by
  unfold normalize
  rw [Int.compare_eq_gt.mpr h]

theorem normalize_eq_round_of_neg (spec : Format) (D e : Int) (z : Sign) (h : D < 0) :
    normalize spec D e z = round spec .negative (-D).toNat e := by
  unfold normalize
  rw [Int.compare_eq_lt.mpr h]

/-! ### Signed values and relative error -/

/-- `y` approximates `x` with relative error at most `2^(-53)`: `|y - x| ≤ 2^(-53) · |x|`. -/
def RelErr (x y : Rat) : Prop := 2 ^ 53 * (y - x).abs ≤ x.abs

theorem RelErr.le {x y : Rat} (h : RelErr x y) : 2 ^ 53 * (y - x) ≤ x.abs := by
  unfold RelErr Rat.abs at h; unfold Rat.abs; split at h <;> split <;> grind

theorem RelErr.ge {x y : Rat} (h : RelErr x y) : 2 ^ 53 * (x - y) ≤ x.abs := by
  unfold RelErr Rat.abs at h; unfold Rat.abs; split at h <;> split <;> grind

theorem RelErr.of_le_of_ge {x y : Rat} (h1 : 2 ^ 53 * (y - x) ≤ x.abs)
    (h2 : 2 ^ 53 * (x - y) ≤ x.abs) : RelErr x y := by
  unfold RelErr Rat.abs at *; split at h1 <;> split <;> grind

/-- For positive `x`, `RelErr x y` is the pair of linear bounds
`x(1 - 2^-53) ≤ y ≤ x(1 + 2^-53)`. -/
theorem RelErr.of_pos {x y : Rat} (hx : 0 < x) (h : RelErr x y) :
    2 ^ 53 * (y - x) ≤ x ∧ 2 ^ 53 * (x - y) ≤ x := by
  have h1 := h.le
  have h2 := h.ge
  rw [Rat.abs_of_nonneg (Rat.le_of_lt hx)] at h1 h2
  exact ⟨h1, h2⟩

theorem RelErr.neg {x y : Rat} (h : RelErr x y) : RelErr (-x) (-y) := by
  unfold RelErr at *
  rw [show -y - -x = -(y - x) by grind, Rat.abs_neg, Rat.abs_neg]; exact h

theorem RoundedNormal.relErr {x : Rat} {m' : Nat} {e' : Int} (h : RoundedNormal x m' e') :
    RelErr x ((m' : Rat) * 2 ^ e') := by
  have h1 := h.err_le
  have h2 := h.err_ge
  have hx : 0 ≤ x := by
    have := Rat.natCast_nonneg (a := m')
    have := Rat.le_of_lt (two_zpow_pos e')
    have := Rat.mul_nonneg ‹0 ≤ (m' : Rat)› ‹0 ≤ (2 : Rat) ^ e'›
    generalize (m' : Rat) * 2 ^ e' = y at *
    grind
  exact RelErr.of_le_of_ge (by rw [Rat.abs_of_nonneg hx]; exact h1)
    (by rw [Rat.abs_of_nonneg hx]; exact h2)

theorem intCast_sign_apply (s : Sign) (n : Int) :
    ((s.apply n : Int) : Rat) = (s.apply 1 : Int) * (n : Rat) := by
  cases s <;> simp [Sign.apply] <;> grind

@[simp] theorem Sign.neg_mul_neg : Sign.negative * Sign.negative = .positive := rfl
@[simp] theorem Sign.neg_mul_pos : Sign.negative * Sign.positive = .negative := rfl
@[simp] theorem Sign.pos_mul_neg : Sign.positive * Sign.negative = .negative := rfl
@[simp] theorem Sign.pos_mul_pos : Sign.positive * Sign.positive = .positive := rfl

/-- Applying a sign to both the exact value and the rounded value preserves the relative error. -/
theorem RoundedNormal.relErr_apply {M : Nat} {e : Int} {m' : Nat} {e' : Int}
    (h : RoundedNormal ((M : Rat) * 2 ^ e) m' e') (s : Sign) :
    RelErr (((s.apply M : Int) : Rat) * 2 ^ e) (((s.apply m' : Int) : Rat) * 2 ^ e') := by
  have := h.relErr
  cases s
  · simp only [Sign.apply, Rat.intCast_neg, Rat.intCast_natCast, Rat.neg_mul]
    exact this.neg
  · simp only [Sign.apply, Rat.intCast_natCast]
    exact this

theorem abs_apply_mul (s : Sign) (n : Nat) {A : Rat} (hA : 0 < A) :
    (((s.apply n : Int) : Rat) * A).abs = (n : Rat) * A := by
  have hn := Rat.natCast_nonneg (a := n)
  have := Rat.mul_nonneg hn (Rat.le_of_lt hA)
  cases s
  · simp only [Sign.apply, Rat.intCast_neg, Rat.intCast_natCast, Rat.neg_mul, Rat.abs_neg]
    exact Rat.abs_of_nonneg this
  · simp only [Sign.apply, Rat.intCast_natCast]
    exact Rat.abs_of_nonneg this

theorem abs_toRat_finite (s : Sign) (m : Nat) (e : Int) (h : 0 < m) :
    (toRat (.finite s m e h)).abs = (m : Rat) * 2 ^ e := by
  rw [toRat_finite]; exact abs_apply_mul s m (two_zpow_pos e)

/-- Value-level specification of `normalize` for `binary64` on a nonzero signed mantissa
whose value lies in the normal range. -/
theorem normalize_value_spec (D e : Int) (z : Sign) (hD : D ≠ 0)
    (hlo : (2 : Rat) ^ (-1022 : Int) ≤ ((D : Rat) * 2 ^ e).abs)
    (hhi : ((D : Rat) * 2 ^ e).abs < 2 ^ (1023 : Int)) :
    ∃ (s : Sign) (m' : Nat) (e' : Int) (h : 0 < m'),
      normalize .binary64 D e z = .finite s m' e' h ∧
      RoundedNormal (((D : Rat) * 2 ^ e).abs) m' e' ∧
      RelErr ((D : Rat) * 2 ^ e) (toRat (.finite s m' e' h)) := by
  rcases Int.lt_or_lt_of_ne hD with hneg | hpos
  · obtain ⟨N, hN⟩ : ∃ N : Nat, (N : Int) = -D := ⟨(-D).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hD' : D = Sign.negative.apply N := by simp [Sign.apply, hN]
    have habs : ((D : Rat) * 2 ^ e).abs = (N : Rat) * 2 ^ e := by
      rw [hD']; exact abs_apply_mul _ _ (two_zpow_pos e)
    rw [habs] at hlo hhi
    have hNt : (-D).toNat = N := by omega
    rw [normalize_eq_round_of_neg _ _ _ _ hneg, hNt, habs]
    obtain ⟨m', e', h, hres, hrn⟩ := round_value_spec .negative N e (by omega) hlo hhi
    refine ⟨.negative, m', e', h, hres, hrn, ?_⟩
    rw [toRat_finite, hD']
    exact hrn.relErr_apply .negative
  · obtain ⟨N, hN⟩ : ∃ N : Nat, (N : Int) = D := ⟨D.toNat, Int.toNat_of_nonneg (by omega)⟩
    have hD' : D = Sign.positive.apply N := by simp [Sign.apply, hN]
    have habs : ((D : Rat) * 2 ^ e).abs = (N : Rat) * 2 ^ e := by
      rw [hD']; exact abs_apply_mul _ _ (two_zpow_pos e)
    rw [habs] at hlo hhi
    have hNt : D.toNat = N := by omega
    rw [normalize_eq_round_of_pos _ _ _ _ hpos, hNt, habs]
    obtain ⟨m', e', h, hres, hrn⟩ := round_value_spec .positive N e (by omega) hlo hhi
    refine ⟨.positive, m', e', h, hres, hrn, ?_⟩
    rw [toRat_finite, hD']
    exact hrn.relErr_apply .positive


/-! ### `mul` and `sub` on finite floats -/

/-- The sign as a rational `±1`. -/
def Sign.toRat : Sign → Rat
  | .negative => -1
  | .positive => 1

theorem intCast_sign_apply' (s : Sign) (n : Int) :
    ((s.apply n : Int) : Rat) = s.toRat * (n : Rat) := by
  cases s <;> simp [Sign.apply, Sign.toRat] <;> grind

theorem Sign.toRat_mul (s₁ s₂ : Sign) : (s₁ * s₂).toRat = s₁.toRat * s₂.toRat := by
  cases s₁ <;> cases s₂ <;> simp [Sign.toRat] <;> grind

theorem mul_finite_eq (spec : Format) (s₁ s₂ : Sign) (m₁ m₂ : Nat) (e₁ e₂ : Int)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    mul spec (.finite s₁ m₁ e₁ h₁) (.finite s₂ m₂ e₂ h₂) =
      roundWithAccuracy spec (s₁ * s₂) (m₁ * m₂) (e₁ + e₂) .exact := rfl

theorem toRat_finite_mul (s₁ s₂ : Sign) (m₁ m₂ : Nat) (e₁ e₂ : Int) (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    toRat (.finite s₁ m₁ e₁ h₁) * toRat (.finite s₂ m₂ e₂ h₂) =
      (((s₁ * s₂).apply (m₁ * m₂ : Nat) : Int) : Rat) * 2 ^ (e₁ + e₂) := by
  rw [toRat_finite, toRat_finite, two_zpow_add, intCast_sign_apply', intCast_sign_apply',
    intCast_sign_apply', Sign.toRat_mul, Rat.intCast_natCast, Rat.intCast_natCast,
    Rat.intCast_natCast, Rat.natCast_mul]
  grind

/-- Specification of `mul` on normal finite `binary64` floats whose exact product lies in the
normal range: the result is a normal finite float within relative error `2^(-53)`. -/
theorem mul_finite_spec {s₁ s₂ : Sign} {m₁ m₂ : Nat} {e₁ e₂ : Int} {h₁ : 0 < m₁} {h₂ : 0 < m₂}
    (hm₁ : 2 ^ 52 ≤ m₁)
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
  have hM : 2 ^ 52 ≤ m₁ * m₂ := Nat.le_trans hm₁ (Nat.le_mul_of_pos_right _ h₂)
  obtain ⟨m', e', h, hres, hrn⟩ :=
    roundWithAccuracy_value_spec (s₁ * s₂) (m₁ * m₂) (e₁ + e₂) hM hlo hhi
  refine ⟨m', e', h, hres, hrn, ?_⟩
  rw [toRat_finite]
  exact hrn.relErr_apply _

theorem sub_finite_eq (spec : Format) (s₁ s₂ : Sign) (m₁ m₂ : Nat) (e₁ e₂ : Int)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    sub spec (.finite s₁ m₁ e₁ h₁) (.finite s₂ m₂ e₂ h₂) =
      normalize spec
        (s₁.apply (m₁ <<< (e₁ - min e₁ e₂).toNat) - s₂.apply (m₂ <<< (e₂ - min e₁ e₂).toNat))
        (min e₁ e₂) .positive := rfl

theorem toRat_finite_sub (s₁ s₂ : Sign) (m₁ m₂ : Nat) (e₁ e₂ : Int) (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    toRat (.finite s₁ m₁ e₁ h₁) - toRat (.finite s₂ m₂ e₂ h₂) =
      ((s₁.apply (m₁ <<< (e₁ - min e₁ e₂).toNat) -
        s₂.apply (m₂ <<< (e₂ - min e₁ e₂).toNat) : Int) : Rat)
        * 2 ^ (min e₁ e₂) := by
  have k1 : (2 : Rat) ^ e₁ = 2 ^ ((e₁ - min e₁ e₂).toNat : Nat) * 2 ^ (min e₁ e₂) := by
    rw [← Rat.zpow_natCast, ← two_zpow_add]; congr 1; omega
  have k2 : (2 : Rat) ^ e₂ = 2 ^ ((e₂ - min e₁ e₂).toNat : Nat) * 2 ^ (min e₁ e₂) := by
    rw [← Rat.zpow_natCast, ← two_zpow_add]; congr 1; omega
  rw [toRat_finite, toRat_finite, Rat.intCast_sub, intCast_sign_apply', intCast_sign_apply',
    intCast_sign_apply', intCast_sign_apply', Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    Rat.intCast_natCast, Rat.intCast_natCast, Rat.intCast_natCast, Rat.intCast_natCast,
    Rat.natCast_mul, Rat.natCast_mul, natCast_two_pow, natCast_two_pow, k1, k2]
  grind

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
  have hD : D ≠ 0 := by
    rintro rfl
    rw [Rat.intCast_zero, Rat.zero_mul, Rat.abs_zero] at hlo
    exact absurd hlo (Rat.not_le.mpr (two_zpow_pos _))
  exact normalize_value_spec D _ .positive hD hlo hhi


end Float.Model.UnpackedFloat

/-! ### Packing normal floats -/

namespace Float.Model

open UnpackedFloat

theorem Sign.ofBitVec_toBitVec (s : Sign) : Sign.ofBitVec s.toBitVec = s := by
  cases s <;> rfl

theorem toNat_toBitVec_le (s : Sign) : s.toBitVec.toNat ≤ 1 := by
  cases s <;> decide

/-- `unpack` is a left inverse of `pack` on normal floats. -/
theorem unpack_pack_of_normal (s : Sign) (m : Nat) (e : Int) (h : 0 < m)
    (hm1 : 2 ^ 52 ≤ m) (hm2 : m < 2 ^ 53) (he1 : -1074 ≤ e) (he2 : e ≤ 971) :
    UnpackedFloat.unpack Format.binary64 (UnpackedFloat.pack Format.binary64 (.finite s m e h)) =
      .finite s m e h := by
  have hlog : m.log2 = 52 := by rw [Nat.log2_eq_iff (by omega)]; omega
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
  have hs := toNat_toBitVec_le s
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

theorem unpack_pack (f : UnpackedFloat) :
    (pack f).unpack =
      UnpackedFloat.unpack Format.binary64 (UnpackedFloat.pack Format.binary64 f) := by
  unfold Float.Model.unpack pack
  simp

theorem unpack_mul (a b : Float.Model) :
    (a * b).unpack = (pack (UnpackedFloat.mul Format.binary64 a.unpack b.unpack)).unpack := rfl

theorem unpack_sub (a b : Float.Model) :
    (a - b).unpack = (pack (UnpackedFloat.sub Format.binary64 a.unpack b.unpack)).unpack := rfl

theorem toRat_eq (a : Float.Model) : a.toRat = a.unpack.toRat := rfl

/-- Rounding-error specification of `Float.Model` multiplication: if `a` and `b` are normal and
the exact product lies in the normal range, then `a * b` is normal and is within relative error
`2^(-53)` of the exact product. -/
theorem toRat_mul {a b : Float.Model} {s₁ s₂ : Sign} {m₁ m₂ : Nat} {e₁ e₂ : Int}
    {h₁ : 0 < m₁} {h₂ : 0 < m₂}
    (ha : a.unpack = .finite s₁ m₁ e₁ h₁) (hb : b.unpack = .finite s₂ m₂ e₂ h₂)
    (hm₁ : 2 ^ 52 ≤ m₁)
    (hlo : (2 : Rat) ^ (-1022 : Int) ≤ (a.toRat * b.toRat).abs)
    (hhi : (a.toRat * b.toRat).abs < 2 ^ (1023 : Int)) :
    ∃ (m' : Nat) (e' : Int) (h : 0 < m'),
      (a * b).unpack = .finite (s₁ * s₂) m' e' h ∧
      RoundedNormal (a.toRat * b.toRat).abs m' e' ∧
      RelErr (a.toRat * b.toRat) (a * b).toRat := by
  rw [toRat_eq, toRat_eq, ha, hb] at hlo hhi ⊢
  obtain ⟨m', e', h, hres, hrn, hrel⟩ := mul_finite_spec hm₁ hlo hhi
  have hu : (a * b).unpack = .finite (s₁ * s₂) m' e' h := by
    rw [unpack_mul, ha, hb, hres, unpack_pack]
    exact unpack_pack_of_normal _ _ _ _ hrn.mant_lo hrn.mant_hi hrn.exp_lo hrn.exp_hi
  refine ⟨m', e', h, hu, hrn, ?_⟩
  rw [toRat_eq, hu]; exact hrel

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
    rw [unpack_sub, ha, hb, hres, unpack_pack]
    exact unpack_pack_of_normal _ _ _ _ hrn.mant_lo hrn.mant_hi hrn.exp_lo hrn.exp_hi
  refine ⟨s, m', e', h, hu, hrn, ?_⟩
  rw [toRat_eq, hu]; exact hrel

end Float.Model

namespace Float

open Float.Model Float.Model.UnpackedFloat

theorem toModel_mul (a b : Float) : (a * b).toModel = a.toModel * b.toModel := rfl
theorem toModel_sub (a b : Float) : (a - b).toModel = a.toModel - b.toModel := rfl
theorem toRat_eq_toModel (a : Float) : a.toRat = a.toModel.toRat := rfl

/-- Rounding-error specification of `Float` multiplication (see `Float.Model.toRat_mul`). -/
theorem toRat_mul {a b : Float} {s₁ s₂ : Sign} {m₁ m₂ : Nat} {e₁ e₂ : Int}
    {h₁ : 0 < m₁} {h₂ : 0 < m₂}
    (ha : a.toModel.unpack = .finite s₁ m₁ e₁ h₁) (hb : b.toModel.unpack = .finite s₂ m₂ e₂ h₂)
    (hm₁ : 2 ^ 52 ≤ m₁)
    (hlo : (2 : Rat) ^ (-1022 : Int) ≤ (a.toRat * b.toRat).abs)
    (hhi : (a.toRat * b.toRat).abs < 2 ^ (1023 : Int)) :
    ∃ (m' : Nat) (e' : Int) (h : 0 < m'),
      (a * b).toModel.unpack = .finite (s₁ * s₂) m' e' h ∧
      RoundedNormal (a.toRat * b.toRat).abs m' e' ∧
      RelErr (a.toRat * b.toRat) (a * b).toRat :=
  Float.Model.toRat_mul ha hb hm₁ hlo hhi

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


/-- A positive normal `Float` unpacks to a normal finite float with the expected fields. -/
theorem isPosNormal_unpack {x : Float} (h : x.IsPosNormal) :
    x.toModel.unpack = .finite .positive (2 ^ 52 + x.toBits.toNat % 2 ^ 52)
      ((x.toBits.toNat / 2 ^ 52 : Nat) - 1075 : Int) (by omega) := by
  obtain ⟨h1, h2⟩ := h
  simp only [UInt64.le_iff_toNat_le, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h1 h2
  have hlt := UInt64.toNat_lt x.toBits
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
