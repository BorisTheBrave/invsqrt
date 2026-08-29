import InvSqrt.Float.Rounding.RoundWithAccuracy
import InvSqrt.Float.Rounding.RelErr

/-!
# Value-level specification of `roundWithAccuracy`, `round` and `normalize`

We transport `roundWithAccuracy_exact_spec` (integer arithmetic) to statements about the
rational value `M · 2^e` in the normal range, packaged as `RoundedNormal`, and extend them to
`round` (which first shifts `M` left so that it has at least 53 bits) and to `normalize` (which
handles the sign of an integer mantissa).

## Main results

* `log2_add_bounds`, `IsNearest.half_ulp`: the two bridges from integers to rationals.
* `roundWithAccuracy_value_spec`: `M ≥ 2^52`, `M · 2^e ∈ [2^(-1022), 2^1023)` — the result is
  `finite s m' e'` with `RoundedNormal (M · 2^e) m' e'`.
* `round_value_spec`: the same for any `M > 0`.
* `normalize_value_spec`: the same for a nonzero integer mantissa `D`, with `RelErr` for the
  signed value.
-/

namespace Float.Model.UnpackedFloat

/-! ### From integer facts to rational facts -/

/-- From `2^a ≤ M · 2^e < 2^b` (in `ℚ`) derive `a ≤ log2 M + e < b`. -/
theorem log2_add_bounds {M : Nat} {e a b : Int} (hM_pos : 0 < M)
    (hlo : (2 : Rat) ^ a ≤ (M : Rat) * 2 ^ e) (hhi : (M : Rat) * 2 ^ e < 2 ^ b) :
    a ≤ (M.log2 : Int) + e ∧ (M.log2 : Int) + e < b := by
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
  -- `a < log2 M + 1 + e` and `log2 M + e < b`
  omega

/-- The half-unit bounds of `IsNearest m k r`, scaled by `2^e` in `ℚ`:
`|r · 2^(e + k) - m · 2^e| ≤ 2^(e + k) / 2`. -/
theorem IsNearest.half_ulp {m k r : Nat} (h : IsNearest m k r) (e : Int) :
    2 * ((r : Rat) * 2 ^ (e + k) - m * 2 ^ e) ≤ 2 ^ (e + k) ∧
    2 * ((m : Rat) * 2 ^ e - r * 2 ^ (e + k)) ≤ 2 ^ (e + k) := by
  have herr_le : (2 : Rat) * (r * 2 ^ k) ≤ 2 * m + 2 ^ k := by exact_mod_cast h.err_le
  have herr_ge : (2 : Rat) * m ≤ 2 * (r * 2 ^ k) + 2 ^ k := by exact_mod_cast h.err_ge
  have hA := (two_zpow_pos e).le
  rw [two_zpow_add_natCast]
  -- multiply the integer bounds through by `2^e ≥ 0`
  exact ⟨by linarith [mul_le_mul_of_nonneg_right herr_le hA],
    by linarith [mul_le_mul_of_nonneg_right herr_ge hA]⟩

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
  -- `k = log2 M - 52` bits are dropped: `M ∈ [2^(52 + k), 2^(53 + k))`
  obtain ⟨k, hlog⟩ : ∃ k, M.log2 = 52 + k :=
    ⟨M.log2 - 52, by have := (Nat.le_log2 (by omega)).mpr hM_lo; omega⟩
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hlog_lo : 2 ^ (52 + k) ≤ M := hlog ▸ Nat.log2_self_le (by omega)
  have hlog_hi : M < 2 ^ (52 + k + 1) := hlog ▸ Nat.lt_log2_self
  -- the target exponent is `e + k`, as the result is in the normal range
  have hk : Format.binary64.targetExponent (totalExponent M e) = e + k := by
    rw [targetExponent_binary64, totalExponent, hlog]; omega
  obtain ⟨r, m', e', h, hres, hr, hcases⟩ :=
    roundWithAccuracy_exact_spec s M e k hk
      (le_trans (Nat.pow_le_pow_right two_pos (by omega)) hlog_lo)
  -- `M / 2^k ∈ [2^52, 2^53)`, so `r ∈ [2^52, 2^53]`
  have hq_lo : 2 ^ 52 ≤ M / 2 ^ k :=
    (Nat.le_div_iff_mul_le hpow_pos).mpr (by rw [← Nat.pow_add]; exact hlog_lo)
  have hr_lo : 2 ^ 52 ≤ r := by rcases hr.eq_or_eq with h | h <;> omega
  -- in both cases `m' · 2^e' = r · 2^(e + k)`, `2^52 ≤ m' < 2^53` and `e + k ≤ e' ≤ e + k + 1`
  have hval : (m' : Rat) * 2 ^ e' = r * 2 ^ (e + k) := by
    rcases hcases with ⟨-, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rfl
    · rw [two_zpow_add (e + k) 1]; push_cast; ring
  have hm'_lo : 2 ^ 52 ≤ m' := by rcases hcases with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> omega
  have hm'_hi : m' < 2 ^ 53 := by rcases hcases with ⟨hlt, rfl, -⟩ | ⟨-, rfl, -⟩ <;> omega
  have he'_lo : e + k ≤ e' := by rcases hcases with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> omega
  have he'_hi : e' ≤ e + k + 1 := by rcases hcases with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> omega
  -- error bounds: half an ulp `2^(e + k) ≤ 2^e'`, and relative `2^(-53)` as `2^52 · 2^(e + k) ≤ x`
  obtain ⟨hulp_le, hulp_ge⟩ := hr.half_ulp e
  have hulp_mono : (2 : Rat) ^ (e + k) ≤ 2 ^ e' := two_zpow_le_two_zpow he'_lo
  have hx_lo : (2 : Rat) ^ 52 * 2 ^ (e + k) ≤ M * 2 ^ e := by
    have h52 : (2 : Rat) ^ 52 * 2 ^ k ≤ M := by exact_mod_cast Nat.pow_add 2 52 k ▸ hlog_lo
    calc (2 : Rat) ^ 52 * 2 ^ (e + k) = (2 : Rat) ^ 52 * 2 ^ k * 2 ^ e := by
          rw [two_zpow_add_natCast]; ring
      _ ≤ (M : Rat) * 2 ^ e := by gcongr
  refine ⟨m', e', h, hres, hm'_lo, hm'_hi, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;> rw [hval]
  -- `2^53 · err = 2^52 · (2 · err) ≤ 2^52 · 2^(e + k) ≤ x`
  · linarith
  · linarith
  · linarith
  · linarith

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
  have hM_lo : 2 ^ 52 ≤ M * 2 ^ (52 - M.log2) := by
    rcases Nat.lt_or_ge M.log2 52 with hlt | hge
    · calc 2 ^ 52 = 2 ^ M.log2 * 2 ^ (52 - M.log2) := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ M * 2 ^ (52 - M.log2) := Nat.mul_le_mul_right _ hlog_lo
    · rw [Nat.sub_eq_zero_of_le hge, Nat.pow_zero, Nat.mul_one]
      exact le_trans (Nat.pow_le_pow_right (by decide) hge) hlog_lo
  rw [← hval] at hlo hhi ⊢
  exact roundWithAccuracy_value_spec s _ _ hM_lo hlo hhi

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
