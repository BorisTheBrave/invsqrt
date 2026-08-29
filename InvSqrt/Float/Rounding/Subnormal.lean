import InvSqrt.Float.Rounding.Pack

/-!
# Rounding into the top subnormal binade

The rest of this development treats exact results in the normal range `[2^(-1022), 2^1023)`.
Here we treat exact values in `[2^(-1023), 2^(-1022))`, the binade just below the smallest
normal: `roundWithAccuracy` rounds them to a multiple of the subnormal ulp `2^(-1074)`, i.e. to
`m' · 2^(-1074)` with `2^51 ≤ m' ≤ 2^52` (the top value `2^52 · 2^(-1074) = 2^(-1022)` being the
smallest normal), with absolute error at most half a subnormal ulp, `2^(-1075)`.

Everything follows from the general `roundWithAccuracy_exact_spec` with target exponent `-1074`.

## Main results

* `roundWithAccuracy_subnormal_value_spec`: value-level specification (`RoundedSubnormal`).
* `mul_finite_subnormal_spec`: `mul` on `UnpackedFloat` with exact product in
  `[2^(-1023), 2^(-1022))`.
* `Float.Model.toRat_mul_subnormal`: the result of such a multiplication unpacks to
  `finite (s₁ * s₂) m' (-1074) _` with `2^51 ≤ m' ≤ 2^52`, and is within `2^(-1075)` of the
  exact product, hence within relative error `2^(-52)`.
-/

namespace Float.Model.UnpackedFloat

/-! ### `roundWithAccuracy` -/

/-- `m' · 2^(-1074)` is the round-to-nearest of the positive rational
`x ∈ [2^(-1023), 2^(-1022))`: `m' ∈ [2^51, 2^52]` and the absolute error is at most half a
subnormal ulp, `2^(-1075)`. -/
structure RoundedSubnormal (x : Rat) (m' : Nat) : Prop where
  /-- The mantissa has 52 bits (or is `2^52`, the smallest normal). -/
  mant_lo : 2 ^ 51 ≤ m'
  /-- The mantissa has 52 bits (or is `2^52`, the smallest normal). -/
  mant_hi : m' ≤ 2 ^ 52
  /-- Upper half-ulp bound. -/
  ulp_le : 2 * ((m' : Rat) * 2 ^ (-1074 : Int) - x) ≤ 2 ^ (-1074 : Int)
  /-- Lower half-ulp bound. -/
  ulp_ge : 2 * (x - (m' : Rat) * 2 ^ (-1074 : Int)) ≤ 2 ^ (-1074 : Int)

/-- Value-level specification of `roundWithAccuracy` on exact inputs with at least 53 bits of
mantissa and value in `[2^(-1023), 2^(-1022))`. -/
theorem roundWithAccuracy_subnormal_value_spec (s : Sign) (M : Nat) (e : Int)
    (hM_lo : 2 ^ 52 ≤ M)
    (hlo : (2 : Rat) ^ (-1023 : Int) ≤ (M : Rat) * 2 ^ e)
    (hhi : (M : Rat) * 2 ^ e < 2 ^ (-1022 : Int)) :
    ∃ (m' : Nat) (h : 0 < m'),
      roundWithAccuracy .binary64 s M e .exact = .finite s m' (-1074) h ∧
      RoundedSubnormal ((M : Rat) * 2 ^ e) m' := by
  -- `log2 M + e = -1023`
  obtain ⟨hexp_lo, hexp_hi⟩ := log2_add_bounds (by omega) hlo hhi
  -- `k = log2 M - 51` bits are dropped: `M ∈ [2^(51 + k), 2^(52 + k))` and `e + k = -1074`
  obtain ⟨k, hlog⟩ : ∃ k, M.log2 = 51 + k :=
    ⟨M.log2 - 51, by have := (Nat.le_log2 (by omega)).mpr hM_lo; omega⟩
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hlog_lo : 2 ^ (51 + k) ≤ M := hlog ▸ Nat.log2_self_le (by omega)
  have hlog_hi : M < 2 ^ (51 + k + 1) := hlog ▸ Nat.lt_log2_self
  have hek : e + k = -1074 := by omega
  -- the target exponent is the minimal exponent `-1074 = e + k`
  have hk : Format.binary64.targetExponent (totalExponent M e) = e + k := by
    rw [targetExponent_binary64, totalExponent, hlog]; omega
  obtain ⟨r, m', e', h, hres, hr, hcases⟩ :=
    roundWithAccuracy_exact_spec s M e k hk
      (le_trans (Nat.pow_le_pow_right two_pos (by omega)) hlog_lo)
  -- `M / 2^k ∈ [2^51, 2^52)`, so `r ∈ [2^51, 2^52]`: rounding cannot carry into `2^53`
  have hq_lo : 2 ^ 51 ≤ M / 2 ^ k :=
    (Nat.le_div_iff_mul_le hpow_pos).mpr (by rw [← Nat.pow_add]; exact hlog_lo)
  have hq_hi : M / 2 ^ k < 2 ^ 52 :=
    (Nat.div_lt_iff_lt_mul hpow_pos).mpr
      (by rw [← Nat.pow_add, show 52 + k = 51 + k + 1 by omega]; exact hlog_hi)
  have hr_lo : 2 ^ 51 ≤ r := by rcases hr.eq_or_eq with h | h <;> omega
  have hr_hi : r ≤ 2 ^ 52 := by rcases hr.eq_or_eq with h | h <;> omega
  obtain ⟨-, hm', he'⟩ : r < 2 ^ 53 ∧ m' = r ∧ e' = e + k := by
    rcases hcases with h | ⟨h, -⟩
    · exact h
    · omega
  rw [he', hek] at hres
  obtain ⟨hulp_le, hulp_ge⟩ := hr.half_ulp e
  rw [hek, ← hm'] at hulp_le hulp_ge
  exact ⟨m', h, hres, by omega, by omega, hulp_le, hulp_ge⟩

/-- A `RoundedSubnormal` result is canonical (subnormal, or the smallest normal `2^52`). -/
theorem RoundedSubnormal.isCanonical {x : Rat} {m' : Nat} (h : RoundedSubnormal x m') :
    IsCanonical m' (-1074) := by
  rcases Nat.lt_or_eq_of_le h.mant_hi with hlt | heq
  · exact Or.inr ⟨hlt, rfl⟩
  · exact Or.inl ⟨heq.ge, by omega, le_refl _, by omega⟩

/-! ### `mul` -/

/-- `|(±a) · A - (±b) · B| = |a · A - b · B|` for a common sign. -/
theorem abs_apply_sub (s : Sign) (a b : Int) (A B : Rat) :
    (((s.apply a : Int) : Rat) * A - ((s.apply b : Int) : Rat) * B).abs =
      ((a : Rat) * A - (b : Rat) * B).abs := by
  rw [ratAbs_eq_abs, ratAbs_eq_abs, intCast_sign_apply, intCast_sign_apply, mul_assoc, mul_assoc,
    ← mul_sub, abs_mul]
  cases s <;> simp [Sign.toRat]

/-- The signed half-ulp bound: `2 · |(±m') · 2^(-1074) - (±M) · 2^e| ≤ 2^(-1074)`. -/
theorem RoundedSubnormal.abs_sub_apply {M : Nat} {e : Int} {m' : Nat}
    (h : RoundedSubnormal ((M : Rat) * 2 ^ e) m') (s : Sign) :
    2 * (((s.apply m' : Int) : Rat) * 2 ^ (-1074 : Int) - ((s.apply M : Int) : Rat) * 2 ^ e).abs
      ≤ 2 ^ (-1074 : Int) := by
  rw [abs_apply_sub, ratAbs_eq_abs, Int.cast_natCast, Int.cast_natCast]
  have := h.ulp_le
  have := h.ulp_ge
  rcases abs_cases ((m' : Rat) * 2 ^ (-1074 : Int) - (M : Rat) * 2 ^ e) with ⟨habs, -⟩ | ⟨habs, -⟩
  · rw [habs]; linarith
  · rw [habs]; linarith

/-- Specification of `mul` on finite `binary64` floats whose exact product has a mantissa of at
least 53 bits and lies in `[2^(-1023), 2^(-1022))`: the result is `finite (s₁ * s₂) m' (-1074) _`
with `RoundedSubnormal`, within half a subnormal ulp of the exact product. -/
theorem mul_finite_subnormal_spec {s₁ s₂ : Sign} {m₁ m₂ : Nat} {e₁ e₂ : Int} {h₁ : 0 < m₁}
    {h₂ : 0 < m₂} (hm : 2 ^ 52 ≤ m₁ * m₂)
    (hlo : (2 : Rat) ^ (-1023 : Int) ≤
      (toRat (.finite s₁ m₁ e₁ h₁) * toRat (.finite s₂ m₂ e₂ h₂)).abs)
    (hhi : (toRat (.finite s₁ m₁ e₁ h₁) * toRat (.finite s₂ m₂ e₂ h₂)).abs <
      2 ^ (-1022 : Int)) :
    ∃ (m' : Nat) (h : 0 < m'),
      mul .binary64 (.finite s₁ m₁ e₁ h₁) (.finite s₂ m₂ e₂ h₂) =
        .finite (s₁ * s₂) m' (-1074) h ∧
      RoundedSubnormal (toRat (.finite s₁ m₁ e₁ h₁) * toRat (.finite s₂ m₂ e₂ h₂)).abs m' ∧
      2 * (toRat (.finite (s₁ * s₂) m' (-1074) h) -
        toRat (.finite s₁ m₁ e₁ h₁) * toRat (.finite s₂ m₂ e₂ h₂)).abs ≤ 2 ^ (-1074 : Int) := by
  rw [toRat_finite_mul, abs_apply_mul _ _ (two_zpow_pos _)] at *
  rw [mul_finite_eq]
  obtain ⟨m', h, hres, hrs⟩ :=
    roundWithAccuracy_subnormal_value_spec (s₁ * s₂) (m₁ * m₂) (e₁ + e₂) hm hlo hhi
  exact ⟨m', h, hres, hrs, by rw [toRat_finite]; exact hrs.abs_sub_apply _⟩

end Float.Model.UnpackedFloat

namespace Float.Model

open UnpackedFloat

/-- Rounding-error specification of `Float.Model` multiplication into the top subnormal binade:
if `a` and `b` are finite, the exact product has a mantissa of at least 53 bits and lies in
`[2^(-1023), 2^(-1022))`, then `a * b` unpacks to `finite (s₁ * s₂) m' (-1074) _` with
`2^51 ≤ m' ≤ 2^52`, is within half a subnormal ulp `2^(-1075)` of the exact product, and hence
within relative error `2^(-52)`. -/
theorem toRat_mul_subnormal {a b : Float.Model} {s₁ s₂ : Sign} {m₁ m₂ : Nat} {e₁ e₂ : Int}
    {h₁ : 0 < m₁} {h₂ : 0 < m₂}
    (ha : a.unpack = .finite s₁ m₁ e₁ h₁) (hb : b.unpack = .finite s₂ m₂ e₂ h₂)
    (hm : 2 ^ 52 ≤ m₁ * m₂)
    (hlo : (2 : Rat) ^ (-1023 : Int) ≤ (a.toRat * b.toRat).abs)
    (hhi : (a.toRat * b.toRat).abs < 2 ^ (-1022 : Int)) :
    ∃ (m' : Nat) (e' : Int) (h : 0 < m'),
      (a * b).unpack = .finite (s₁ * s₂) m' e' h ∧
      e' = -1074 ∧ 2 ^ 51 ≤ m' ∧ m' ≤ 2 ^ 52 ∧
      2 * ((a * b).toRat - a.toRat * b.toRat).abs ≤ 2 ^ (-1074 : Int) ∧
      2 ^ 52 * ((a * b).toRat - a.toRat * b.toRat).abs ≤ (a.toRat * b.toRat).abs := by
  rw [toRat_eq a, toRat_eq b, ha, hb] at hlo hhi ⊢
  obtain ⟨m', h, hres, hrs, hulp⟩ := mul_finite_subnormal_spec hm hlo hhi
  have hu : (a * b).unpack = .finite (s₁ * s₂) m' (-1074) h := by
    rw [unpack_mul, ha, hb, hres]; exact unpack_pack_finite hrs.isCanonical
  rw [toRat_eq (a * b), hu]
  refine ⟨m', -1074, h, rfl, rfl, hrs.mant_lo, hrs.mant_hi, hulp, ?_⟩
  -- `2^52 · |err| = 2^51 · (2 · |err|) ≤ 2^51 · 2^(-1074) = 2^(-1023) ≤ |x|`
  have hpow : (2 : Rat) ^ 51 * 2 ^ (-1074 : Int) = 2 ^ (-1023 : Int) := by
    rw [← zpow_natCast, ← two_zpow_add]; norm_num
  linarith [mul_le_mul_of_nonneg_left hulp (by positivity : (0 : Rat) ≤ 2 ^ 51)]

end Float.Model
