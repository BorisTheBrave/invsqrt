import Init.Data.Float

/-!
# The fast inverse square root: definitions

This file defines the "Carmack" (Quake III) fast inverse square root for IEEE `binary64`
(`Float`), using the 64-bit magic constant `0x5FE6EB50C7B537A9` [Robertson 2012].

## Main definitions

* `Float.rsqrtMagic`: the magic constant.
* `Float.rsqrtGuess x`: the bit hack `ofBits (rsqrtMagic - (toBits x >>> 1))`.
* `Float.rsqrtNewton x y`: one Newton–Raphson step `y * (1.5 - 0.5 * x * y * y)`.
* `Float.rsqrt x n`: the guess followed by `n` Newton steps (default `1`).

## References

* [Chris Lomont, *Fast Inverse Square Root*, 2003]
* [Matthew Robertson, *A Brief History of InvSqrt*, 2012] (source of the 64-bit constant)
-/

namespace Float

/-- The 64-bit magic constant for the fast inverse square root. -/
def rsqrtMagic : UInt64 := 0x5FE6EB50C7B537A9

/-- The initial guess of the fast inverse square root: the bit pattern of `x`, shifted right by
one, subtracted from `rsqrtMagic`, and reinterpreted as a `Float`. -/
def rsqrtGuess (x : Float) : Float :=
  Float.ofBits (rsqrtMagic - (x.toBits >>> 1))

/-- One Newton–Raphson step for `1/√x` starting from the approximation `y`:
`y * (3/2 - x/2 * y * y)`. -/
def rsqrtNewton (x y : Float) : Float :=
  y * (1.5 - 0.5 * x * y * y)

/-- The fast inverse square root: the bit-hack guess followed by `n` Newton steps
(one by default, as in Quake III). -/
def rsqrt (x : Float) (n : Nat := 1) : Float :=
  n.repeat (rsqrtNewton x) (rsqrtGuess x)

/-- `rsqrt x 0` is the bare guess. -/
@[simp] theorem rsqrt_zero (x : Float) : rsqrt x 0 = rsqrtGuess x := rfl

/-- `rsqrt x (n + 1)` is one Newton step applied to `rsqrt x n`. -/
theorem rsqrt_succ (x : Float) (n : Nat) : rsqrt x (n + 1) = rsqrtNewton x (rsqrt x n) := rfl

/-- `rsqrt x` with the default single Newton step is `rsqrtNewton x (rsqrtGuess x)`. -/
theorem rsqrt_one (x : Float) : rsqrt x = rsqrtNewton x (rsqrtGuess x) := rfl

end Float
