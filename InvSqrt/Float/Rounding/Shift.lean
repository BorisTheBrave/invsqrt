import InvSqrt.Float.Rounding.Zpow

/-!
# Shifting an exact mantissa and rounding to nearest even

`Float.Model.UnpackedFloat.roundWithAccuracy` first shifts the exact mantissa `m` right by `k`
bits, recording the dropped bits in a *round bit* (the first dropped bit) and a *sticky bit*
(whether any later dropped bit is set), then rounds to nearest even using those two bits.
This file characterizes both steps arithmetically, in terms of `m / 2^k` and `m % 2^k`.

## Main results

* `shiftSpec_shiftRight`: `⟨m, false, false⟩ >>> k` satisfies `ShiftSpec m k`.
* `roundedMantissa_spec`: the rounded mantissa `r` satisfies `IsNearest m k r`: it is `m / 2^k`
  or `m / 2^k + 1`, and `|r · 2^k - m| ≤ 2^k / 2`.
-/

namespace Float.Model.UnpackedFloat

open ExtendedMantissa

/-- Semantics of `em = ⟨m, false, false⟩ >>> k`: the mantissa is `m / 2^k`, the round bit says
whether the dropped part `m % 2^k` is at least half of `2^k`, and the sticky bit says whether
it is nonzero and not exactly half. -/
structure ShiftSpec (m k : Nat) (em : ExtendedMantissa) : Prop where
  /-- The remaining mantissa. -/
  mantissa : em.mantissa = m / 2 ^ k
  /-- The round bit. -/
  round : em.roundBit = true ↔ 2 ^ k ≤ 2 * (m % 2 ^ k)
  /-- The sticky bit. -/
  sticky : em.stickyBit = true ↔ (m % 2 ^ k ≠ 0 ∧ 2 * (m % 2 ^ k) ≠ 2 ^ k)

/-- `r` is a nearest integer to `m / 2^k`: it is `m / 2^k` or `m / 2^k + 1`, and
`|r · 2^k - m| ≤ 2^k / 2` (stated as `2 · (r · 2^k) ≤ 2m + 2^k` and `2m ≤ 2 · (r · 2^k) + 2^k`). -/
structure IsNearest (m k r : Nat) : Prop where
  /-- `r` is the quotient, possibly rounded up. -/
  eq_or_eq : r = m / 2 ^ k ∨ r = m / 2 ^ k + 1
  /-- Upper half-unit bound. -/
  err_le : 2 * (r * 2 ^ k) ≤ 2 * m + 2 ^ k
  /-- Lower half-unit bound. -/
  err_ge : 2 * m ≤ 2 * (r * 2 ^ k) + 2 ^ k

/-- `>>> (k + 1)` is one more `shiftRightOne` after `>>> k`. -/
theorem shiftRight_succ (em : ExtendedMantissa) (k : Nat) :
    em >>> (k + 1) = shiftRightOne (em >>> k) := rfl

/-- `>>> 0` is the identity. -/
theorem shiftRight_zero (em : ExtendedMantissa) : em >>> 0 = em := rfl

/-- Shifting an exact mantissa right by `k` bits satisfies `ShiftSpec`. -/
theorem shiftSpec_shiftRight (m k : Nat) :
    ShiftSpec m k (ExtendedMantissa.mk m false false >>> k) := by
  induction k with
  | zero =>
    rw [shiftRight_zero]
    exact ⟨by simp, by simp; omega, by simp; omega⟩
  | succ k ih =>
    rw [shiftRight_succ]
    obtain ⟨hmant, hround, hsticky⟩ := ih
    have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hdiv : m / 2 ^ k / 2 = m / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    -- the dropped part after `k + 1` shifts is the previously dropped part plus the new bit
    have hmod : m % 2 ^ (k + 1) = m % 2 ^ k + 2 ^ k * (m / 2 ^ k % 2) := by
      rw [Nat.pow_succ, Nat.mod_mul]
    have hrem_lt : m % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpow_pos
    have hbit : m / 2 ^ k % 2 = 0 ∨ m / 2 ^ k % 2 = 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · simp [shiftRightOne, hmant, hdiv]
    · simp only [shiftRightOne, hmant, bne_iff_ne, ne_eq, hmod]
      rcases hbit with hbit | hbit <;> simp [hbit] <;> omega
    · simp only [shiftRightOne, hmant, hround, hsticky, Bool.or_eq_true, ne_eq, hmod]
      rcases hbit with hbit | hbit <;> simp [hbit] <;> omega

/-- The rounded mantissa is a nearest integer to `m / 2^k` (ties to even). -/
theorem roundedMantissa_spec {m k : Nat} {em : ExtendedMantissa} (h : ShiftSpec m k em) :
    IsNearest m k em.roundedMantissa := by
  suffices H : (em.roundedMantissa = m / 2 ^ k ∨ em.roundedMantissa = m / 2 ^ k + 1) ∧
      2 * (em.roundedMantissa * 2 ^ k) ≤ 2 * m + 2 ^ k ∧
      2 * m ≤ 2 * (em.roundedMantissa * 2 ^ k) + 2 ^ k from ⟨H.1, H.2.1, H.2.2⟩
  obtain ⟨hmant, hround, hsticky⟩ := h
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdiv_mod : m / 2 ^ k * 2 ^ k + m % 2 ^ k = m := Nat.div_add_mod' m (2 ^ k)
  have hrem_lt : m % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpow_pos
  obtain ⟨M, rb, sb⟩ := em
  simp only at hmant hround hsticky
  subst hmant
  unfold roundedMantissa accuracy
  generalize m / 2 ^ k = q at *
  generalize m % 2 ^ k = rem at *
  generalize 2 ^ k = P at *
  have hq_parity : q % 2 = 0 ∨ q % 2 = 1 := by omega
  -- Case split on the round and sticky bits; each case is linear arithmetic in `q`, `rem`, `P`.
  cases rb <;> cases sb <;> simp only [Accuracy.roundToNearestEven] <;>
    simp only [Bool.false_eq_true, false_iff, true_iff, ne_eq] at hround hsticky
  · exact ⟨Or.inl trivial, by omega, by omega⟩
  · exact ⟨Or.inl trivial, by omega, by omega⟩
  · -- exact tie: round to even
    rcases hq_parity with hq | hq <;> rw [hq]
    · rw [Nat.add_zero]; exact ⟨Or.inl rfl, by omega, by omega⟩
    · rw [Nat.add_mul, Nat.one_mul]; exact ⟨Or.inr rfl, by omega, by omega⟩
  · rw [Nat.add_mul, Nat.one_mul]; exact ⟨Or.inr trivial, by omega, by omega⟩

end Float.Model.UnpackedFloat
