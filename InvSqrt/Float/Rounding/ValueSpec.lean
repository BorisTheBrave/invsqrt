import InvSqrt.Float.Rounding.RoundWithAccuracy
import InvSqrt.Float.Rounding.RelErr

/-!
# Value-level specification of `roundWithAccuracy`, `round` and `normalize`

We transport `roundWithAccuracy_exact_spec` (integer arithmetic) to statements about the
rational value `M · 2^e`, packaged as `RoundedNormal`, and extend them to `round` (which first
shifts `M` left so that it has at least 53 bits) and to `normalize` (which handles the sign of
an integer mantissa).

## Main results

* `roundWithAccuracy_value_spec`: `M ≥ 2^52`, `M · 2^e ∈ [2^(-1022), 2^1023)` — the result is
  `finite s m' e'` with `RoundedNormal (M · 2^e) m' e'`.
* `round_value_spec`: the same for any `M > 0`.
* `normalize_value_spec`: the same for a nonzero integer mantissa `D`, with `RelErr` for the
  signed value.
-/

namespace Float.Model.UnpackedFloat

/-! ### From integer bounds to rational bounds -/

/-- From `2^(-1022) ≤ M · 2^e < 2^1023` (in `ℚ`) derive the range of `log2 M + e`. -/
theorem log2_add_bounds {M : Nat} {e : Int} (hM_pos : 0 < M)
    (hlo : (2 : Rat) ^ (-1022 : Int) ≤ (M : Rat) * 2 ^ e)
    (hhi : (M : Rat) * 2 ^ e < 2 ^ (1023 : Int)) :
    -1022 ≤ (M.log2 : Int) + e ∧ (M.log2 : Int) + e ≤ 1022 := by
  have hlog_lo : ((2 ^ M.log2 : Nat) : Rat) ≤ M := by
    exact_mod_cast Nat.log2_self_le hM_pos.ne'
  have hlog_hi : (M : Rat) < ((2 ^ (M.log2 + 1) : Nat) : Rat) := by
    exact_mod_cast Nat.lt_log2_self
  rw [natCast_two_pow] at hlog_lo hlog_hi
  have hpow_pos := two_zpow_pos e
  -- `2^(log2 M + e) ≤ M · 2^e < 2^(log2 M + 1 + e)`
  have hval_lo : (2 : Rat) ^ ((M.log2 : Int) + e) ≤ M * 2 ^ e := by
    rw [two_zpow_add, zpow_natCast]; gcongr
  have hval_hi : (M : Rat) * 2 ^ e < 2 ^ (((M.log2 + 1 : Nat) : Int) + e) := by
    rw [two_zpow_add, zpow_natCast]; gcongr
  have h1 := lt_of_two_zpow_lt (lt_of_le_of_lt hlo hval_hi)
  have h2 := lt_of_two_zpow_lt (lt_of_le_of_lt hval_lo hhi)
  -- `-1022 < log2 M + 1 + e` and `log2 M + e < 1023`
  omega

/-- The algebraic core of the error bounds, with `A = 2^e`, `B = 2^j`, `K = 2^k`: from
`|M' B - M| ≤ K / 2`, `2^52 K ≤ M` and `K ≤ B`, derive the relative bound
`2^53 |M' A B - M A| ≤ M A` and the half-ulp bound `2 |M' A B - M A| ≤ A B`. -/
theorem error_bounds_core {A B K M' M : Rat} (hA : 0 ≤ A) (hM_lo : 2 ^ 52 * K ≤ M)
    (herr_le : 2 * (M' * B) ≤ 2 * M + K) (herr_ge : 2 * M ≤ 2 * (M' * B) + K) (hK_le : K ≤ B) :
    2 ^ 53 * (M' * (A * B) - M * A) ≤ M * A ∧ 2 ^ 53 * (M * A - M' * (A * B)) ≤ M * A ∧
    2 * (M' * (A * B) - M * A) ≤ A * B ∧ 2 * (M * A - M' * (A * B)) ≤ A * B := by
  -- the four bounds before multiplying through by `A ≥ 0`
  have h1 : 2 ^ 53 * (M' * B - M) ≤ M := by linarith
  have h2 : 2 ^ 53 * (M - M' * B) ≤ M := by linarith
  have h3 : 2 * (M' * B - M) ≤ B := by linarith
  have h4 : 2 * (M - M' * B) ≤ B := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right h1 hA]
  · linarith [mul_le_mul_of_nonneg_right h2 hA]
  · linarith [mul_le_mul_of_nonneg_right h3 hA]
  · linarith [mul_le_mul_of_nonneg_right h4 hA]

/-! ### `roundWithAccuracy` -/

/-- Value-level specification of `roundWithAccuracy` on exact inputs with at least 53 bits of
mantissa and value in the normal range `[2^(-1022), 2^1023)`. -/
theorem roundWithAccuracy_value_spec (s : Sign) (M : Nat) (e : Int) (hM_lo : 2 ^ 52 ≤ M)
    (hlo : (2 : Rat) ^ (-1022 : Int) ≤ (M : Rat) * 2 ^ e)
    (hhi : (M : Rat) * 2 ^ e < 2 ^ (1023 : Int)) :
    ∃ (m' : Nat) (e' : Int) (h : 0 < m'),
      roundWithAccuracy .binary64 s M e .exact = .finite s m' e' h ∧
      RoundedNormal ((M : Rat) * 2 ^ e) m' e' := by
  obtain ⟨hexp_lo, hexp_hi⟩ := log2_add_bounds (by omega) hlo hhi
  obtain ⟨m', e', h, k, j, hres, hspec⟩ := roundWithAccuracy_exact_spec s M e hM_lo (by omega)
  obtain ⟨hm'_lo, hm'_hi, he', hkj, hjk, hlog, herr_le, herr_ge⟩ := hspec
  -- cast the integer facts to `ℚ`
  have hM_lo' : (2 : Rat) ^ 52 * 2 ^ k ≤ M := by
    have := Nat.log2_self_le (n := M) (by omega)
    rw [hlog, Nat.pow_add] at this
    exact_mod_cast this
  have herr_le' : (2 : Rat) * (m' * 2 ^ j) ≤ 2 * M + 2 ^ k := by exact_mod_cast herr_le
  have herr_ge' : (2 : Rat) * M ≤ 2 * (m' * 2 ^ j) + 2 ^ k := by exact_mod_cast herr_ge
  have hkj' : (2 : Rat) ^ k ≤ 2 ^ j := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) hkj
  obtain ⟨r1, r2, r3, r4⟩ := error_bounds_core (two_zpow_pos e).le hM_lo' herr_le' herr_ge' hkj'
  -- exponent range: `e' = e + j` with `j ∈ {k, k + 1}` and `log2 M + e ∈ [-1022, 1022]`
  refine ⟨m', e', h, hres, hm'_lo, hm'_hi, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
    rw [he', two_zpow_add, zpow_natCast]
  · exact r1
  · exact r2
  · exact r3
  · exact r4

/-! ### `round` -/

/-- `round` shifts the mantissa left to the target exponent and then calls `roundWithAccuracy`. -/
theorem round_eq (spec : Format) (s : Sign) (M : Nat) (e : Int) :
    round spec s M e =
      roundWithAccuracy spec s (M <<< (e - spec.targetExponent (totalExponent M e)).toNat)
        (e - ((e - spec.targetExponent (totalExponent M e)).toNat : Nat)) .exact := rfl

/-- Value-level specification of `round` for `binary64`: any positive `M · 2^e` in the normal
range is rounded to nearest. -/
theorem round_value_spec (s : Sign) (M : Nat) (e : Int) (hM_pos : 0 < M)
    (hlo : (2 : Rat) ^ (-1022 : Int) ≤ (M : Rat) * 2 ^ e)
    (hhi : (M : Rat) * 2 ^ e < 2 ^ (1023 : Int)) :
    ∃ (m' : Nat) (e' : Int) (h : 0 < m'),
      round .binary64 s M e = .finite s m' e' h ∧
      RoundedNormal ((M : Rat) * 2 ^ e) m' e' := by
  obtain ⟨hexp_lo, hexp_hi⟩ := log2_add_bounds hM_pos hlo hhi
  have hlog_lo := Nat.log2_self_le (n := M) (by omega)
  -- the left shift is by `52 - log2 M` bits (zero if `M` already has 53 bits or more)
  have htarget : Format.binary64.targetExponent (totalExponent M e) = M.log2 + e - 52 := by
    rw [targetExponent_binary64, totalExponent]; omega
  have hshift : (e - ((M.log2 : Int) + e - 52)).toNat = 52 - M.log2 := by omega
  rw [round_eq, htarget, hshift, Nat.shiftLeft_eq]
  -- the shifted value is unchanged
  have hval : ((M * 2 ^ (52 - M.log2) : Nat) : Rat) * 2 ^ (e - ((52 - M.log2 : Nat) : Int)) =
      (M : Rat) * 2 ^ e := by
    push_cast
    rw [mul_assoc, ← zpow_natCast, ← two_zpow_add]
    congr 2; omega
  -- and it has at least 53 bits
  have hM_lo' : 2 ^ 52 ≤ M * 2 ^ (52 - M.log2) := by
    rcases Nat.lt_or_ge M.log2 52 with hlt | hge
    · calc 2 ^ 52 = 2 ^ M.log2 * 2 ^ (52 - M.log2) := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ M * 2 ^ (52 - M.log2) := Nat.mul_le_mul_right _ hlog_lo
    · rw [Nat.sub_eq_zero_of_le hge, Nat.pow_zero, Nat.mul_one]
      exact le_trans (Nat.pow_le_pow_right (by decide) hge) hlog_lo
  rw [← hval] at hlo hhi ⊢
  exact roundWithAccuracy_value_spec s _ _ hM_lo' hlo hhi

/-! ### `normalize` -/

/-- `normalize` on a nonzero integer mantissa `D` is `round` on `|D|` with the sign of `D`. -/
theorem normalize_eq_round (spec : Format) (D e : Int) (z : Sign) (hD : D ≠ 0) :
    ∃ (s : Sign) (N : Nat), 0 < N ∧ D = s.apply N ∧ normalize spec D e z = round spec s N e := by
  rcases lt_or_gt_of_ne hD with hneg | hpos
  · refine ⟨.negative, (-D).toNat, by omega, by simp [Sign.apply]; omega, ?_⟩
    unfold normalize; rw [Int.compare_eq_lt.mpr hneg]
  · refine ⟨.positive, D.toNat, by omega, by simp [Sign.apply]; omega, ?_⟩
    unfold normalize; rw [Int.compare_eq_gt.mpr hpos]

/-- Value-level specification of `normalize` for `binary64` on a nonzero signed mantissa
whose value lies in the normal range. -/
theorem normalize_value_spec (D e : Int) (z : Sign) (hD : D ≠ 0)
    (hlo : (2 : Rat) ^ (-1022 : Int) ≤ ((D : Rat) * 2 ^ e).abs)
    (hhi : ((D : Rat) * 2 ^ e).abs < 2 ^ (1023 : Int)) :
    ∃ (s : Sign) (m' : Nat) (e' : Int) (h : 0 < m'),
      normalize .binary64 D e z = .finite s m' e' h ∧
      RoundedNormal (((D : Rat) * 2 ^ e).abs) m' e' ∧
      RelErr ((D : Rat) * 2 ^ e) (toRat (.finite s m' e' h)) := by
  obtain ⟨s, N, hN_pos, hD_eq, hnorm⟩ := normalize_eq_round .binary64 D e z hD
  subst hD_eq
  have habs : (((s.apply N : Int) : Rat) * 2 ^ e).abs = (N : Rat) * 2 ^ e :=
    abs_apply_mul s N (two_zpow_pos e)
  rw [habs] at hlo hhi
  rw [hnorm, habs]
  obtain ⟨m', e', h, hres, hrn⟩ := round_value_spec s N e hN_pos hlo hhi
  exact ⟨s, m', e', h, hres, hrn, by rw [toRat_finite]; exact hrn.relErr_apply s⟩

end Float.Model.UnpackedFloat
