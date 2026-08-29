import Mathlib.Tactic
import InvSqrt.Basic
import InvSqrt.Float.Normal
import InvSqrt.Algebra.Cubic

/-!
# Correctness of the fast inverse square root guess

For every positive normal `binary64` number `x`, the bit hack
`y₀ = rsqrtGuess x = ofBits (0x5FE6EB50C7B537A9 - (toBits x >>> 1))`
produces a positive normal number satisfying

  `233/250 ≤ x · y₀² ≤ 107/100`,

i.e. `|y₀ · √x - 1| < 0.035` (the true maximum relative error of this constant is `≈ 0.0344`).

## Main results

* `Float.toBits_rsqrtGuess`: the guess has exactly the bits computed by the hack (no `NaN`
  canonicalization interferes).
* `Float.isPosNormal_rsqrtGuess`: the guess is again positive normal.
* `Float.rsqrtGuess_spec`: the bound `233/250 ≤ x · y₀² ≤ 107/100`.

## Proof outline

Writing the input as `x = (2^52 + m) · 2^(E - 1075)` with biased exponent `E ∈ [1, 2046]` and
mantissa field `m < 2^52`, the guess's bit pattern is `0x5FE6EB50C7B537A9 - (E · 2^52 + m) / 2`,
whose fields are computed by `omega` in three cases (`E` even without/with borrow, `E` odd).
In each case `x · y₀² = X · Y² / 2^s` for the full mantissas `X`, `Y` and `s ∈ {157, 158, 159}`,
and `X · Y²` is a cubic in `m / 2` bounded in `InvSqrt.Algebra.Cubic`.
-/

namespace Float

open Float.Model Float.Model.UnpackedFloat InvSqrt

/-! ### The bit pattern of the guess -/

/-- The bits of the guess, as a natural number: `0x5FE6EB50C7B537A9 - toBits x / 2`. -/
theorem toNat_rsqrtGuessBits {x : Float} (h : x.IsPosNormal) :
    (rsqrtMagic - (x.toBits >>> 1)).toNat = 0x5FE6EB50C7B537A9 - x.toBits.toNat / 2 := by
  obtain ⟨_, hE_hi⟩ := h.toNat_div
  rw [UInt64.toNat_sub_of_le]
  · simp [rsqrtMagic, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  · simp [rsqrtMagic, UInt64.le_iff_toNat_le, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    omega

/-- The guess is not affected by `NaN` canonicalization in `Float.ofBits`: its bits are exactly
`rsqrtMagic - (toBits x >>> 1)`. -/
theorem toBits_rsqrtGuess {x : Float} (h : x.IsPosNormal) :
    (rsqrtGuess x).toBits = rsqrtMagic - (x.toBits >>> 1) := by
  obtain ⟨hE_lo, hE_hi⟩ := h.toNat_div
  have hw := toNat_rsqrtGuessBits h
  have hE : expField (rsqrtMagic - (x.toBits >>> 1)).toBitVec =
      (0x5FE6EB50C7B537A9 - x.toBits.toNat / 2) / 2 ^ 52 := by
    unfold expField; simp only [UInt64.toNat_toBitVec, hw]; omega
  show UInt64.ofBitVec (UnpackedFloat.pack Format.binary64
    (UnpackedFloat.unpack Format.binary64 (rsqrtMagic - (x.toBits >>> 1)).toBitVec)) = _
  rw [pack_unpack_of_normal _ (by omega) (by omega), UInt64.ofBitVec_toBitVec]

/-- The guess of a positive normal float is again positive normal (its biased exponent lies in
`[511, 1534]`). -/
theorem isPosNormal_rsqrtGuess {x : Float} (h : x.IsPosNormal) : (rsqrtGuess x).IsPosNormal := by
  obtain ⟨hE_lo, hE_hi⟩ := h.toNat_div
  apply isPosNormal_of_toNat_div <;> rw [toBits_rsqrtGuess h, toNat_rsqrtGuessBits h] <;> omega

/-! ### The main theorem -/

/-- `(X · 2^ex) · (Y · 2^ey)² = X · Y² / 2^s` when `ex + 2 ey = -s`. -/
theorem mul_two_zpow_sq (X Y : ℕ) {ex ey : ℤ} {s : ℕ} (hs : ex + 2 * ey = -(s : ℤ)) :
    (X : ℚ) * 2 ^ ex * ((Y : ℚ) * 2 ^ ey) ^ 2 = (X * Y ^ 2 : ℚ) / 2 ^ s := by
  have : (2 : ℚ) ^ ex * (2 ^ ey) ^ 2 = 1 / 2 ^ s := by
    rw [← zpow_ofNat, ← zpow_mul, ← zpow_add₀ two_ne_zero,
      show ex + ey * 2 = -(s : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
  linear_combination (X * Y ^ 2 : ℚ) * this

/-- **Fast inverse square root, initial guess.** For positive normal `x`, the guess
`y₀ = rsqrtGuess x` satisfies `233/250 ≤ x · y₀² ≤ 107/100`, i.e. `|y₀ · √x - 1| < 0.035`. -/
theorem rsqrtGuess_spec {x : Float} (hx : x.IsPosNormal) :
    233 / 250 ≤ x.toRat * (rsqrtGuess x).toRat ^ 2 ∧
      x.toRat * (rsqrtGuess x).toRat ^ 2 ≤ 107 / 100 := by
  have hy := isPosNormal_rsqrtGuess hx
  obtain ⟨hE_lo, hE_hi⟩ := hx.toNat_div
  rw [toRat_of_isPosNormal hx, toRat_of_isPosNormal hy, toBits_rsqrtGuess hx,
    toNat_rsqrtGuessBits hx]
  generalize hn : x.toBits.toNat = n at *
  have hm : n % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  -- split on the parity of the biased exponent `n / 2^52` and on the borrow
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ 52) with hpar | hpar
  · rcases Nat.lt_or_ge 0x6EB50C7B537A9 (n % 2 ^ 52 / 2) with hb | hb
    · -- Case B: even exponent, borrow; `x · y₀² = X · Y² / 2^159`
      rw [mul_two_zpow_sq _ _ (s := 159) (by omega)]
      exact caseB_bounds_nat hm hb rfl (by omega)
    · -- Case A: even exponent, no borrow; `x · y₀² = X · Y² / 2^157`
      rw [mul_two_zpow_sq _ _ (s := 157) (by omega)]
      exact caseA_bounds_nat hb rfl (by omega)
  · -- Case C: odd exponent; `x · y₀² = X · Y² / 2^158`
    rw [mul_two_zpow_sq _ _ (s := 158) (by omega)]
    exact caseC_bounds_nat hm rfl (by omega)

/-- `rsqrt x 0` is the bare guess. -/
@[simp] theorem rsqrt_zero (x : Float) : rsqrt x 0 = rsqrtGuess x := rfl

/-- `rsqrt x (n + 1)` is one Newton step applied to `rsqrt x n`. -/
theorem rsqrt_succ (x : Float) (n : Nat) : rsqrt x (n + 1) = rsqrtNewton x (rsqrt x n) := rfl

end Float
