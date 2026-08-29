import InvSqrt

/-!
# Tests

Axiom audits for the main theorems and a few concrete sanity checks.
-/

/-- info: 'Float.rsqrtGuess_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Float.rsqrtGuess_spec

/--
info: 'Float.isPosNormal_rsqrtGuess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Float.isPosNormal_rsqrtGuess

/--
info: 'Float.rsqrtGuess_newtonStep_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Float.rsqrtGuess_newtonStep_spec

/--
info: 'InvSqrt.newton_float_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms InvSqrt.newton_float_bounds

/-- info: 'Float.rsqrt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Float.rsqrt_spec

/-- info: 'Float.rsqrt_real_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Float.rsqrt_real_spec

/-- info: 'Float.toRat_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Float.toRat_mul

/-- info: 'Float.toRat_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Float.toRat_sub

/-- The guess for `x = 1.0` (bits `0x3FF0000000000000`) is
`0x5FE6EB50C7B537A9 - 0x1FF8000000000000 = 0x3FEEEB50C7B537A9 ≈ 0.966`. -/
example : (Float.rsqrtGuess 1.0).toBits = 0x3FEEEB50C7B537A9 := by native_decide

/-- The proven bounds hold on some concrete inputs. -/
example : (233 / 250 : Rat) ≤ (1.0 : Float).toRat * (Float.rsqrtGuess 1.0).toRat ^ 2 := by
  native_decide

example : (4.0 : Float).toRat * (Float.rsqrtGuess 4.0).toRat ^ 2 ≤ 107 / 100 := by native_decide

-- Sanity: `rsqrt 4 ≈ 0.5`; the error after `k` Newton steps is roughly `0.034^(2^k)`.
#guard (Float.rsqrt 4.0 0 - 0.5).abs < 0.5 * 0.035
#guard (Float.rsqrt 4.0 1 - 0.5).abs < 0.5 * 0.002
#guard (Float.rsqrt 4.0 4 - 0.5).abs < 1e-12

-- `IsPosNormal` is decidable.
#guard decide (1.0 : Float).IsPosNormal
#guard !decide (0.0 : Float).IsPosNormal
#guard !decide (-1.0 : Float).IsPosNormal
