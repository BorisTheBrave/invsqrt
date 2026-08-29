import Mathlib

/-!
# From bounds on `x y²` to the relative error of `y ≈ 1/√x`

The development bounds `x · y²` (a rational quantity) rather than `y √x`; this file translates such
a bound into a relative-error statement over the reals.
-/

namespace InvSqrt

/-- Reading a bound on `x y²` as a relative error of `y ≈ 1/√x`: if `x y² ∈ [lo, hi]` with
`(1 - c)² < lo` and `hi < (1 + c)²`, then `|y √x - 1| < c` (for `x, y ≥ 0`). -/
theorem abs_mul_sqrt_sub_one_lt {x y lo hi c : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < c)
    (hc1 : c < 1) (h_lo : lo ≤ x * y ^ 2) (h_hi : x * y ^ 2 ≤ hi) (hlo : (1 - c) ^ 2 < lo)
    (hhi : hi < (1 + c) ^ 2) : |(y : ℝ) * Real.sqrt (x : ℝ) - 1| < c := by
  -- move everything to `ℝ`
  have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hy' : (0 : ℝ) ≤ y := by exact_mod_cast hy
  have h_lo' : (lo : ℝ) ≤ (x : ℝ) * (y : ℝ) ^ 2 := by
    have := (Rat.cast_le (K := ℝ)).mpr h_lo; push_cast at this; exact this
  have h_hi' : (x : ℝ) * (y : ℝ) ^ 2 ≤ hi := by
    have := (Rat.cast_le (K := ℝ)).mpr h_hi; push_cast at this; exact this
  have hlo' : ((1 : ℝ) - c) ^ 2 < lo := by
    have := (Rat.cast_lt (K := ℝ)).mpr hlo; push_cast at this; exact this
  have hhi' : (hi : ℝ) < (1 + c) ^ 2 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hhi; push_cast at this; exact this
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hc1' : (c : ℝ) < 1 := by exact_mod_cast hc1
  -- `y √x = √(x y²)`, and `√` is monotone
  have key : (y : ℝ) * Real.sqrt x = Real.sqrt (x * y ^ 2) := by
    rw [Real.sqrt_mul hx', Real.sqrt_sq hy', mul_comm]
  rw [key, abs_sub_lt_iff]
  constructor
  · have : Real.sqrt ((x : ℝ) * y ^ 2) < 1 + c := by
      rw [Real.sqrt_lt' (by linarith)]; linarith
    linarith
  · have : (1 : ℝ) - c < Real.sqrt ((x : ℝ) * y ^ 2) := by
      rw [Real.lt_sqrt (by linarith)]; linarith
    linarith

end InvSqrt
