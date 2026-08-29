import InvSqrt.Float.Rounding.Pack

/-!
# Rounding into the top subnormal binade

The rest of this development treats exact results in the normal range `[2^(-1022), 2^1023)`.
Here we treat exact values in `[2^(-1023), 2^(-1022))`, the binade just below the smallest
normal: `roundWithAccuracy` rounds them to a multiple of the subnormal ulp `2^(-1074)`, i.e. to
`m' · 2^(-1074)` with `2^51 ≤ m' ≤ 2^52` (the top value `2^52 · 2^(-1074) = 2^(-1022)` being the
smallest normal), with absolute error at most half a subnormal ulp, `2^(-1075)`.

## Main results

* `roundWithAccuracy_subnormal_spec`: integer-level specification (`SubnormalRounding`).
* `roundWithAccuracy_subnormal_value_spec`: value-level specification (`RoundedSubnormal`).
* `mul_finite_subnormal_spec`: `mul` on `UnpackedFloat` with exact product in
  `[2^(-1023), 2^(-1022))`.
* `Float.Model.unpack_pack_of_subnormal`: `unpack ∘ pack` on `finite s m (-1074) _`, `m < 2^52`.
* `Float.Model.toRat_mul_subnormal`, `Float.toRat_mul_subnormal`: the result of such a
  multiplication unpacks to `finite (s₁ * s₂) m' (-1074) _` with `2^51 ≤ m' ≤ 2^52`, and is
  within `2^(-1075)` of the exact product, hence within relative error `2^(-52)`.
-/

namespace Float.Model.UnpackedFloat

/-! ### Integer level -/

/-- Integer-level description of rounding the exact value `m · 2^e` (with `m ≥ 2^52` and
`log2 m + e = -1023`) to the multiple `m' · 2^(-1074)` of the subnormal ulp: `k = log2 m - 51`
bits are dropped, `m' ∈ [2^51, 2^52]`, and `|m' · 2^k - m| ≤ 2^k / 2`. -/
structure SubnormalRounding (m : Nat) (e : Int) (m' k : Nat) : Prop where
  mant_lo : 2 ^ 51 ≤ m'
  mant_hi : m' ≤ 2 ^ 52
  log2_eq : m.log2 = 51 + k
  exp_eq : e = -1074 - k
  err_le : 2 * (m' * 2 ^ k) ≤ 2 * m + 2 ^ k
  err_ge : 2 * m ≤ 2 * (m' * 2 ^ k) + 2 ^ k

/-- Specification of `roundWithAccuracy` for `binary64` on an exact input with at least 53 bits
of mantissa whose value lies in `[2^(-1023), 2^(-1022))`: the result is
`finite s m' (-1074) _` with `SubnormalRounding`. -/
theorem roundWithAccuracy_subnormal_spec (s : Sign) (m : Nat) (e : Int) (hm_lo : 2 ^ 52 ≤ m)
    (he : (m.log2 : Int) + e = -1023) :
    ∃ (m' : Nat) (h : 0 < m') (k : Nat),
      roundWithAccuracy .binary64 s m e .exact = .finite s m' (-1074) h ∧
      SubnormalRounding m e m' k := by
  -- `k` is the number of dropped bits: `m ∈ [2^(51 + k), 2^(52 + k))`
  have hlog_lo := Nat.log2_self_le (n := m) (by omega)
  have hlog_hi := Nat.lt_log2_self (n := m)
  have hlog : m.log2 = 51 + (m.log2 - 51) := by
    have : 52 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr hm_lo
    omega
  generalize m.log2 - 51 = k at hlog
  rw [hlog] at hlog_lo hlog_hi he
  -- first shift: down to the minimal exponent `-1074`, i.e. by exactly `k` bits
  have hshift₁ : shiftAmt .binary64 m e = k := by
    rw [shiftAmt, targetExponent_binary64, totalExponent, hlog]; omega
  -- first rounding: `r ∈ [2^51, 2^52]`, within half a unit of `m / 2^k`
  obtain ⟨r, hr⟩ : ∃ r, roundedM .binary64 m e .exact = r := ⟨_, rfl⟩
  have hr' : (ExtendedMantissa.mk m false false >>> k).roundedMantissa = r := by
    rw [← hr, roundedM, hshift₁, ofMantissaAndAccuracy_exact]
  obtain ⟨hr_cases, hr_le, hr_ge⟩ := roundedMantissa_spec (shiftSpec_shiftRight m k)
  rw [hr'] at hr_cases hr_le hr_ge
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hq_lo : 2 ^ 51 ≤ m / 2 ^ k :=
    (Nat.le_div_iff_mul_le hpow_pos).mpr (by rw [← Nat.pow_add]; exact hlog_lo)
  have hq_hi : m / 2 ^ k < 2 ^ 52 :=
    (Nat.div_lt_iff_lt_mul hpow_pos).mpr
      (by rw [← Nat.pow_add, show 52 + k = 51 + k + 1 by omega]; exact hlog_hi)
  have hr_lo : 2 ^ 51 ≤ r := by omega
  have hr_hi : r ≤ 2 ^ 52 := by omega
  -- second shift: `r` has at most 53 bits at the minimal exponent, so nothing moves
  have hlog_r : r.log2 < 53 := (Nat.log2_lt (by omega)).mpr (by omega)
  have hshift₂ : shiftAmt .binary64 r (e + k) = 0 := by
    rw [shiftAmt, targetExponent_binary64, totalExponent]; omega
  have hfinalM : finalM .binary64 m e .exact = r := by
    rw [finalM, hr, hshift₁, hshift₂, shiftRight_zero]
  have hfinalE : finalE .binary64 m e .exact = -1074 := by
    rw [finalE, hr, hshift₁, hshift₂]; omega
  refine ⟨r, by omega, k, ?_, ?_⟩
  · rw [roundWithAccuracy_eq, dif_neg (by rw [hfinalM]; omega)]
    exact finite_congr hfinalM hfinalE _
  · exact
      { mant_lo := hr_lo
        mant_hi := hr_hi
        log2_eq := hlog
        exp_eq := by omega
        err_le := hr_le
        err_ge := hr_ge }

/-! ### Value level -/

/-- `m' · 2^(-1074)` is the round-to-nearest of the positive rational
`x ∈ [2^(-1023), 2^(-1022))`: `m' ∈ [2^51, 2^52]` and the absolute error is at most half a
subnormal ulp, `2^(-1075)`. -/
structure RoundedSubnormal (x : Rat) (m' : Nat) : Prop where
  mant_lo : 2 ^ 51 ≤ m'
  mant_hi : m' ≤ 2 ^ 52
  ulp_le : 2 * ((m' : Rat) * 2 ^ (-1074 : Int) - x) ≤ 2 ^ (-1074 : Int)
  ulp_ge : 2 * (x - (m' : Rat) * 2 ^ (-1074 : Int)) ≤ 2 ^ (-1074 : Int)

/-- From `2^a ≤ M · 2^e < 2^(a + 1)` (in `ℚ`) derive `log2 M + e = a`. -/
theorem log2_add_eq_of_bounds {M : Nat} {e a : Int} (hM_pos : 0 < M)
    (hlo : (2 : Rat) ^ a ≤ (M : Rat) * 2 ^ e) (hhi : (M : Rat) * 2 ^ e < 2 ^ (a + 1)) :
    (M.log2 : Int) + e = a := by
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
  omega

/-- Value-level specification of `roundWithAccuracy` on exact inputs with at least 53 bits of
mantissa and value in `[2^(-1023), 2^(-1022))`. -/
theorem roundWithAccuracy_subnormal_value_spec (s : Sign) (M : Nat) (e : Int)
    (hM_lo : 2 ^ 52 ≤ M)
    (hlo : (2 : Rat) ^ (-1023 : Int) ≤ (M : Rat) * 2 ^ e)
    (hhi : (M : Rat) * 2 ^ e < 2 ^ (-1022 : Int)) :
    ∃ (m' : Nat) (h : 0 < m'),
      roundWithAccuracy .binary64 s M e .exact = .finite s m' (-1074) h ∧
      RoundedSubnormal ((M : Rat) * 2 ^ e) m' := by
  have he := log2_add_eq_of_bounds (a := -1023) (by omega) hlo hhi
  obtain ⟨m', h, k, hres, hspec⟩ := roundWithAccuracy_subnormal_spec s M e hM_lo he
  obtain ⟨hm'_lo, hm'_hi, hlog, hexp, herr_le, herr_ge⟩ := hspec
  -- cast the integer facts to `ℚ`
  have herr_le' : (2 : Rat) * (m' * 2 ^ k) ≤ 2 * M + 2 ^ k := by exact_mod_cast herr_le
  have herr_ge' : (2 : Rat) * M ≤ 2 * (m' * 2 ^ k) + 2 ^ k := by exact_mod_cast herr_ge
  -- `2^(-1074) = 2^k · 2^e`
  have hulp : (2 : Rat) ^ (-1074 : Int) = 2 ^ k * 2 ^ e := by
    rw [← zpow_natCast, ← two_zpow_add]; congr 1; omega
  have hA := (two_zpow_pos e).le
  refine ⟨m', h, hres, hm'_lo, hm'_hi, ?_, ?_⟩ <;> rw [hulp]
  · linarith [mul_le_mul_of_nonneg_right herr_le' hA]
  · linarith [mul_le_mul_of_nonneg_right herr_ge' hA]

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
  rcases abs_cases ((m' : Rat) * 2 ^ (-1074 : Int) - (M : Rat) * 2 ^ e) with ⟨habs, _⟩ | ⟨habs, _⟩
  · rw [habs]; linarith
  · rw [habs]; linarith

/-! ### `mul` -/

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
  rw [toRat_finite_mul] at *
  have habs : ((((s₁ * s₂).apply (m₁ * m₂ : Nat) : Int) : Rat) * 2 ^ (e₁ + e₂)).abs =
      ((m₁ * m₂ : Nat) : Rat) * 2 ^ (e₁ + e₂) := abs_apply_mul _ _ (two_zpow_pos _)
  rw [habs] at hlo hhi ⊢
  obtain ⟨m', h, hres, hrs⟩ :=
    roundWithAccuracy_subnormal_value_spec (s₁ * s₂) (m₁ * m₂) (e₁ + e₂) hm hlo hhi
  exact ⟨m', h, hres, hrs, by rw [toRat_finite]; exact hrs.abs_sub_apply _⟩

end Float.Model.UnpackedFloat

namespace Float.Model

open UnpackedFloat

/-- `unpack` is a left inverse of `pack` on subnormal floats at the minimal exponent. -/
theorem unpack_pack_of_subnormal (s : Sign) (m : Nat) (h : 0 < m) (hm_hi : m < 2 ^ 52) :
    UnpackedFloat.unpack Format.binary64
        (UnpackedFloat.pack Format.binary64 (.finite s m (-1074) h)) =
      .finite s m (-1074) h := by
  have hlog : m.log2 < 52 := (Nat.log2_lt (by omega)).mpr hm_hi
  -- the biased exponent field would be `1`, but the mantissa has fewer than 53 bits
  have hbias : ((-1074 : Int) + ↑Format.binary64.exponentBias +
      ↑Format.binary64.mantissaBitsWithoutImplicit).toNat = 1 := by
    have e1 : Format.binary64.exponentBias = 1023 := rfl
    have e2 : Format.binary64.mantissaBitsWithoutImplicit = 52 := rfl
    rw [e1, e2]; rfl
  unfold UnpackedFloat.pack
  simp only [hbias]
  rw [if_neg (by decide), if_neg (by rw [binary64_mantissaBits]; omega)]
  have hsign_le := toNat_toBitVec_le s
  -- the packed bit pattern, as a natural number
  have hv : (packComponents Format.binary64 s (0#11) (BitVec.ofNat 52 m)).toNat =
      s.toBitVec.toNat * 2 ^ 63 + m := by
    rw [packComponents, BitVec.toNat_append, BitVec.toNat_append,
      ← Nat.shiftLeft_add_eq_or_of_lt (by exact (BitVec.ofNat 52 _).isLt),
      ← Nat.shiftLeft_add_eq_or_of_lt (by exact (0#11).isLt),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Nat.shiftLeft_eq]
    have : m % 2 ^ 52 = m := Nat.mod_eq_of_lt hm_hi
    omega
  generalize hv' : packComponents Format.binary64 s (0#11) (BitVec.ofNat 52 m) = v at hv
  -- read the three fields back off `v`
  have hM : manField v = m := by show v.toNat % 2 ^ 52 = m; omega
  have hS : signField v = s.toBitVec.toNat := by show v.toNat / 2 ^ 63 = _; omega
  have hE_zero : unpackExponent (spec := Format.binary64) v = 0#11 := by
    rw [BitVec.toNat_eq, toNat_unpackExponent, BitVec.toNat_ofNat]
    show _ = 0 % 2 ^ 11
    unfold expField; omega
  have hM_ne_zero : unpackMantissa (spec := Format.binary64) v ≠ 0#52 := by
    rw [Ne, BitVec.toNat_eq, toNat_unpackMantissa, BitVec.toNat_ofNat]
    show ¬ (_ = 0 % 2 ^ 52)
    unfold manField; omega
  have hsign : Sign.ofBitVec (unpackSign (spec := Format.binary64) v) = s := by
    rw [← Sign.ofBitVec_toBitVec s]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [toNat_unpackSign, hS]
  unfold UnpackedFloat.unpack
  simp only [hE_zero, hM_ne_zero, ↓reduceIte, ↓reduceDIte, toNat_unpackMantissa, hsign]
  exact finite_congr hM (by decide) h

/-- `unpack ∘ pack` on the results of `roundWithAccuracy_subnormal_spec`: the identity, whether
`m' < 2^52` (subnormal) or `m' = 2^52` (the smallest normal). -/
theorem unpack_pack_of_roundedSubnormal {x : Rat} {s : Sign} {m' : Nat} {h : 0 < m'}
    (hrs : RoundedSubnormal x m') :
    (pack (.finite s m' (-1074) h)).unpack = .finite s m' (-1074) h := by
  rw [unpack_pack]
  rcases Nat.lt_or_eq_of_le hrs.mant_hi with hlt | heq
  · exact unpack_pack_of_subnormal s m' h hlt
  · exact unpack_pack_of_normal s m' (-1074) h (by omega) (by omega) (by omega) (by omega)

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
    rw [unpack_mul, ha, hb, hres]; exact unpack_pack_of_roundedSubnormal hrs
  rw [toRat_eq (a * b), hu]
  refine ⟨m', -1074, h, rfl, rfl, hrs.mant_lo, hrs.mant_hi, hulp, ?_⟩
  -- `2^52 · |err| = 2^51 · (2 · |err|) ≤ 2^51 · 2^(-1074) = 2^(-1023) ≤ |x|`
  have hpow : (2 : Rat) ^ 51 * 2 ^ (-1074 : Int) = 2 ^ (-1023 : Int) := by
    rw [← zpow_natCast, ← two_zpow_add]; norm_num
  linarith [mul_le_mul_of_nonneg_left hulp (by positivity : (0 : Rat) ≤ 2 ^ 51)]

end Float.Model

namespace Float

open Float.Model Float.Model.UnpackedFloat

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
