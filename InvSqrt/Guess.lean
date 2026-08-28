import InvSqrt.Basic
import InvSqrt.Model
import InvSqrt.Cubic
import InvSqrt.Rat

/-!
# Correctness of the fast inverse square root guess

For every positive normal `binary64` number `x`, the bit hack
`y₀ = rsqrtGuess x = ofBits (0x5FE6EB50C7B537A9 - (toBits x >>> 1))`
produces a positive normal number satisfying

  `233/250 ≤ x · y₀² ≤ 107/100`,

i.e. `|y₀ · √x - 1| < 0.035` (the true maximum relative error of this constant is `≈ 0.0344`).

## Main results

* `Float.toRat_of_isPosNormal`: the value of a positive normal float in terms of its bit fields.
* `Float.toBits_rsqrtGuess`: the guess has exactly the bits computed by the hack (no `NaN`
  canonicalization interferes).
* `Float.isPosNormal_rsqrtGuess`: the guess is again positive normal.
* `Float.rsqrtGuess_spec`: the bound `233/250 ≤ x · y₀² ≤ 107/100`.

## Proof outline

Writing the input as `x = (2^52 + m) · 2^(E - 1075)` with biased exponent `E ∈ [1, 2046]` and
mantissa field `m < 2^52`, the guess's bit pattern is `0x5FE6EB50C7B537A9 - (E · 2^52 + m) / 2`,
whose fields are computed by `omega` in three cases (`E` even without/with borrow, `E` odd).
In each case `x · y₀² = X · Y² / 2^s` for the full mantissas `X`, `Y` and `s ∈ {157, 158, 159}`,
and `X · Y²` is a cubic in `m / 2` bounded in `InvSqrt.Cubic`.
-/

namespace Float

open Float.Model Float.Model.UnpackedFloat InvSqrt

/-! ### Positive normal floats -/

theorem IsPosNormal.toNat_div {x : Float} (h : x.IsPosNormal) :
    1 ≤ x.toBits.toNat / 2 ^ 52 ∧ x.toBits.toNat / 2 ^ 52 ≤ 2046 := by
  obtain ⟨h1, h2⟩ := h
  simp [UInt64.le_iff_toNat_le, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] at h1 h2
  omega

theorem isPosNormal_of_toNat_div {x : Float} (h1 : 1 ≤ x.toBits.toNat / 2 ^ 52)
    (h2 : x.toBits.toNat / 2 ^ 52 ≤ 2046) : x.IsPosNormal := by
  constructor <;>
    simp [UInt64.le_iff_toNat_le, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] <;> omega

theorem unpack_toModel (x : Float) :
    x.toModel.unpack = UnpackedFloat.unpack Format.binary64 x.toBits.toBitVec := rfl

/-- The exact value of a positive normal float in terms of its exponent and mantissa fields:
`x = (2^52 + m) · 2^(E - 1075)`. -/
theorem toRat_of_isPosNormal {x : Float} (h : x.IsPosNormal) :
    x.toRat = ((2 ^ 52 + x.toBits.toNat % 2 ^ 52 : Nat) : Rat) *
      2 ^ ((x.toBits.toNat / 2 ^ 52 : Nat) - 1075 : Int) := by
  obtain ⟨h1, h2⟩ := h.toNat_div
  have hlt := UInt64.toNat_lt x.toBits
  have hE : expField x.toBits.toBitVec = x.toBits.toNat / 2 ^ 52 := by
    unfold expField; simp only [UInt64.toNat_toBitVec]; omega
  have hS : signField x.toBits.toBitVec = 0 := by
    unfold signField; simp only [UInt64.toNat_toBitVec]; omega
  have hM : manField x.toBits.toBitVec = x.toBits.toNat % 2 ^ 52 := by
    unfold manField; simp only [UInt64.toNat_toBitVec]
  unfold Float.toRat Float.Model.toRat
  rw [unpack_toModel, unpack_of_normal _ (by omega) (by omega), toRat_finite,
    Sign.ofBitVec_eq_positive (by rw [toNat_unpackSign, hS]), hE, hM, Sign.apply_positive,
    Rat.intCast_natCast]

/-- A positive normal float has positive value. -/
theorem toRat_pos_of_isPosNormal {x : Float} (h : x.IsPosNormal) : 0 < x.toRat := by
  rw [toRat_of_isPosNormal h]
  exact Rat.mul_pos (Rat.natCast_pos.mpr (by omega)) (Rat.zpow_pos (by decide))

/-! ### The bit pattern of the guess -/

/-- The bits of the guess, as a natural number: `0x5FE6EB50C7B537A9 - toBits x / 2`. -/
theorem toNat_rsqrtGuessBits {x : Float} (h : x.IsPosNormal) :
    (rsqrtMagic - (x.toBits >>> 1)).toNat = 0x5FE6EB50C7B537A9 - x.toBits.toNat / 2 := by
  obtain ⟨_, h2⟩ := h.toNat_div
  rw [UInt64.toNat_sub_of_le]
  · simp [rsqrtMagic, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  · simp [rsqrtMagic, UInt64.le_iff_toNat_le, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    omega

/-- The guess is not affected by `NaN` canonicalization in `Float.ofBits`: its bits are exactly
`rsqrtMagic - (toBits x >>> 1)`. -/
theorem toBits_rsqrtGuess {x : Float} (h : x.IsPosNormal) :
    (rsqrtGuess x).toBits = rsqrtMagic - (x.toBits >>> 1) := by
  obtain ⟨h1, h2⟩ := h.toNat_div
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
  obtain ⟨h1, h2⟩ := h.toNat_div
  apply isPosNormal_of_toNat_div <;> rw [toBits_rsqrtGuess h, toNat_rsqrtGuessBits h] <;> omega

/-! ### The main theorem -/

/-- **Fast inverse square root, initial guess.** For positive normal `x`, the guess
`y₀ = rsqrtGuess x` satisfies `233/250 ≤ x · y₀² ≤ 107/100`, i.e. `|y₀ · √x - 1| < 0.035`. -/
theorem rsqrtGuess_spec {x : Float} (hx : x.IsPosNormal) :
    233 / 250 ≤ x.toRat * (rsqrtGuess x).toRat ^ 2 ∧
      x.toRat * (rsqrtGuess x).toRat ^ 2 ≤ 107 / 100 := by
  have hy := isPosNormal_rsqrtGuess hx
  obtain ⟨h1, h2⟩ := hx.toNat_div
  rw [toRat_of_isPosNormal hx, toRat_of_isPosNormal hy, toBits_rsqrtGuess hx,
    toNat_rsqrtGuessBits hx]
  generalize hn : x.toBits.toNat = n at *
  have hm : n % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have h466 : ((466 : Nat) : Rat) / ((500 : Nat) : Rat) = 233 / 250 := by decide +kernel
  have h535 : ((535 : Nat) : Rat) / ((500 : Nat) : Rat) = 107 / 100 := by decide +kernel
  rw [← h466, ← h535]
  -- split on the parity of the biased exponent `n / 2^52` and on the borrow
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ 52) with hpar | hpar
  · rcases Nat.lt_or_ge 0x6EB50C7B537A9 (n % 2 ^ 52 / 2) with hb | hb
    · -- Case B: even exponent, borrow; `x · y₀² = X · Y² / 2^159`
      refine bounds_of_nat_bounds (s := 159) (by decide) (by omega) ?_ ?_
      · have := (caseB_bounds_nat hm hb rfl (Y := 2 ^ 52 + (0x5FE6EB50C7B537A9 - n / 2) % 2 ^ 52)
          (by omega)).1
        omega
      · have := (caseB_bounds_nat hm hb rfl (Y := 2 ^ 52 + (0x5FE6EB50C7B537A9 - n / 2) % 2 ^ 52)
          (by omega)).2
        omega
    · -- Case A: even exponent, no borrow; `x · y₀² = X · Y² / 2^157`
      refine bounds_of_nat_bounds (s := 157) (by decide) (by omega) ?_ ?_
      · have := (caseA_bounds_nat hm hb rfl (Y := 2 ^ 52 + (0x5FE6EB50C7B537A9 - n / 2) % 2 ^ 52)
          (by omega)).1
        omega
      · have := (caseA_bounds_nat hm hb rfl (Y := 2 ^ 52 + (0x5FE6EB50C7B537A9 - n / 2) % 2 ^ 52)
          (by omega)).2
        omega
  · -- Case C: odd exponent; `x · y₀² = X · Y² / 2^158`
    refine bounds_of_nat_bounds (s := 158) (by decide) (by omega) ?_ ?_
    · have := (caseC_bounds_nat hm rfl (Y := 2 ^ 52 + (0x5FE6EB50C7B537A9 - n / 2) % 2 ^ 52)
        (by omega)).1
      omega
    · have := (caseC_bounds_nat hm rfl (Y := 2 ^ 52 + (0x5FE6EB50C7B537A9 - n / 2) % 2 ^ 52)
        (by omega)).2
      omega

theorem le_toRat_mul_rsqrtGuess_sq {x : Float} (hx : x.IsPosNormal) :
    233 / 250 ≤ x.toRat * (rsqrtGuess x).toRat ^ 2 :=
  (rsqrtGuess_spec hx).1

theorem toRat_mul_rsqrtGuess_sq_le {x : Float} (hx : x.IsPosNormal) :
    x.toRat * (rsqrtGuess x).toRat ^ 2 ≤ 107 / 100 :=
  (rsqrtGuess_spec hx).2

/-- `rsqrt x 0` is the bare guess. -/
@[simp] theorem rsqrt_zero (x : Float) : rsqrt x 0 = rsqrtGuess x := rfl

/-- `rsqrt x (n + 1)` is one Newton step applied to `rsqrt x n`. -/
theorem rsqrt_succ (x : Float) (n : Nat) : rsqrt x (n + 1) = rsqrtNewton x (rsqrt x n) := rfl

end Float
