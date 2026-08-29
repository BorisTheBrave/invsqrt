# InvSqrt — the fast inverse square root, verified for `Float` in Lean 4

A formal proof in Lean 4 that the "Carmack" / Quake III fast inverse square
root is correct for IEEE `binary64` (`Float`) — bit hack *and* floating-point Newton step,
rounding errors included — using Lean's logical model of floating point, `Float.Model`
(Lean ≥ 4.33).

```lean
def Float.rsqrtMagic : UInt64 := 0x5FE6EB50C7B537A9

def Float.rsqrtGuess (x : Float) : Float :=
  Float.ofBits (rsqrtMagic - (x.toBits >>> 1))

def Float.rsqrtNewton (x y : Float) : Float :=
  y * (1.5 - 0.5 * x * y * y)

def Float.rsqrt (x : Float) (n : Nat := 1) : Float :=
  n.repeat (rsqrtNewton x) (rsqrtGuess x)
```

## What is proven

Let `x.toRat : Rat` be the exact value of a `Float` (defined through `Float.Model.unpack`), and
`x.IsPosNormal` mean that `x` is a positive normal number (sign bit clear, biased exponent in
`[1, 2046]`).

* **`Float.isPosNormal_rsqrtGuess`** — for positive normal `x`, `rsqrtGuess x` is again positive
  normal (in particular finite, nonzero and not `NaN`), and its bits are exactly
  `rsqrtMagic - (x.toBits >>> 1)` (`Float.toBits_rsqrtGuess`).

* **`Float.rsqrtGuess_spec`** — for positive normal `x`, with `y₀ = rsqrtGuess x`,

  ```
  233/250 ≤ x.toRat * y₀.toRat ^ 2 ≤ 107/100
  ```

  i.e. `|y₀·√x − 1| < 0.035` for **every one of the 2⁶³ − 2⁵³ positive normal doubles**.
  (The true maximum relative error of this constant is ≈ 0.0344, so the bound is nearly tight.)

* **`Float.rsqrtGuess_newtonStep_spec`** — after one Newton step in *exact* arithmetic,
  `y₁ = y₀ (3/2 − x/2 · y₀²)`, we have `249/250 ≤ x · y₁² ≤ 1`, i.e. `|y₁·√x − 1| < 0.002`.

All results depend only on the standard axioms `propext`, `Classical.choice`, `Quot.sound`
(checked in `Test.lean`; no `native_decide`/`ofReduceBool` in the proofs). The development uses
Mathlib for tactics (`nlinarith`, `positivity`, `gcongr`, `norm_num`) and basic order lemmas;
the floating-point semantics come entirely from core Lean's `Float.Model`.

* **`InvSqrt.newton_float_bounds`** — the floating-point Newton step: if the computed `y₁` lies
  in the relative range `[L, H]` of the exact step `y(3/2 − x y²/2)`, then
  `x · y₁² ∈ [L²·249/250, H²]`. The ranges of the five rounded operations (`[1−ε, 1+ε]` each,
  `[1−2ε, 1+2ε]` for the possibly subnormal `x/2`) multiply through to `L, H`, evaluated once at
  the end.

* **`Float.toRat_mul`, `Float.toRat_sub`** (`InvSqrt/Float/Rounding/`) — round-to-nearest lemmas
  for `Float`'s `*` and `-` derived from the `Float.Model` definitions: when the exact result lies
  in the normal range `[2⁻¹⁰²², 2¹⁰²³)`, the computed result is a normal float within relative
  error `2⁻⁵³` (and within half an ulp) of the exact value.

* **`Float.rsqrt_spec`** — the end-to-end theorem about the actual floating-point program: for
  every positive normal `x`,

  ```
  249/250 − 2⁻⁴⁸ ≤ x.toRat * (Float.rsqrt x).toRat ^ 2 ≤ 1 + 2⁻⁴⁸
  ```

  i.e. `|rsqrt x · √x − 1| < 0.002` for the default one-Newton-step `rsqrt`, rounding errors
  included. (For `x` in the bottom binade of normal numbers the intermediate `0.5 * x` is
  subnormal and may round with relative error `2⁻⁵²`; this is covered by a separate rounding
  lemma for subnormal results.)

### What is *not* proven

* Behaviour on subnormal, zero, negative, infinite or `NaN` inputs. The trick is not meant for
  them: on subnormal inputs the bit pattern is no longer an approximate `log₂ x` and the guess is
  `≈ 1.43·2⁵¹¹` regardless of `x`, so the relative error approaches −100% as `x → 0`.
* Bounds for two or more Newton steps (`rsqrt x n` with `n ≥ 2`); the same technique applies.

## Proof outline

1. **Bits → fields** (`Float/Model/Fields.lean`, `Float/Normal.lean`). `Float.ofBits` is, in the
   model, `pack ∘ unpack` (it canonicalizes `NaN`s). We show `unpack` of a normal bit pattern is
   `.finite sign (2^52 + m) (E − 1075)` and that `pack ∘ unpack` is the identity there, so the
   guess's bits are literally `magic − bits/2`, and `omega` computes its fields from the input's.
2. **Three cases** (`Guess.lean`). With biased exponent `E` and mantissa field `m = 2q + r`, the
   guess's bit pattern is `(1534 − E/2)·2^52 + Mm − q`, up to a borrow. Depending on the parity of
   `E` and the borrow, `x · y₀² = X · Y² / 2^s` with `s ∈ {157, 158, 159}`, where `X = 2^52 + m`
   and `Y = B − q` for a constant `B`.
3. **Cubic bounds** (`Algebra/Cubic.lean`). `X · Y²` is a cubic in `q`; it is bounded above via
   the stationary-point identity `27(a+2q)(B−q)² = (a+2B)³ − (3q − (B−a))²(8B + a − 6q)` and below
   via concavity (cubic minus chord `= (q−lo)(hi−q)(K−2q)`). These are polynomial identities
   checked by `ring`, with the numeric endpoint values checked by `decide` on 160-bit integers.
4. **Rounding lemmas** (`Float/Rounding/`). The model's `roundWithAccuracy` shifts the exact
   mantissa right (`ExtendedMantissa` with round/sticky bits) and rounds to nearest even; we prove
   the result is within half an ulp — hence within relative `2⁻⁵³` for normal results, and
   within `2⁻⁵²` for results in the top subnormal binade — and that `unpack ∘ pack` is the
   identity on such results, so the bounds lift from `UnpackedFloat.mul/sub` to `Float`'s `*`/`-`.
5. **Relative approximation** (`Analysis/RelApprox.lean`). `RelApprox δ a b` means
   `(1−δ)a ≤ b ≤ (1+δ)a`. Approximations compose multiplicatively (`trans`, `mul`, `sq`:
   `δ₁, δ₂ ↦ (1+δ₁)(1+δ₂)−1`), so rounding errors propagate through a computation with no
   second-order fudge terms; numeric weakening (`mono`, e.g. to `5ε`) happens only where a
   readable bound is wanted.
6. **Newton** (`Analysis/Newton.lean`). `t(3/2 − t/2)² = 1 − (t−1)²(3 − (t−1))/4` gives the
   exact step; `newton_float_bounds` turns a relative range for the computed `y₁` into bounds
   on `x·y₁²`. This file does not mention `eps` at all.
7. **The program** (`Float/Ops.lean`, `Rsqrt.lean`). `mul_approx`/`sub_const_approx` perform one
   rounded `Float` operation on *tracked* operands (each a `RelApprox` of its ideal value) and
   return the tracked result; `rsqrt_spec` applies them to the five operations of `rsqrtNewton`,
   ideal values `x/2, x/2·y, t/2, 3/2 − t/2, y(3/2 − t/2)`, and evaluates the final product of
   `(1 ± kε)` factors once with `norm_num`.

## Files

| File | Contents |
| --- | --- |
| `InvSqrt/Basic.lean` | The algorithm: magic constant, `rsqrtGuess`, `rsqrtNewton`, `rsqrt` |
| `InvSqrt/Algebra/Cubic.lean` | Algebraic bounds on `(2^52 + 2q + r)(B − q)²` |
| `InvSqrt/Analysis/RelApprox.lean` | Relative approximation `RelApprox δ a b` and its algebra |
| `InvSqrt/Analysis/Newton.lean` | The Newton step, exact and with a relative range on the result |
| `InvSqrt/Float/Model/Fields.lean` | Bit fields; `unpack`/`pack` on normal `binary64` patterns |
| `InvSqrt/Float/ToRat.lean` | `Float.toRat`, the exact value of a float |
| `InvSqrt/Float/Normal.lean` | `IsPosNormal`, `IsPosFinite`, values and magnitudes |
| `InvSqrt/Float/Rounding/*.lean` | Round-to-nearest lemmas for `Float.Model`'s `mul`/`sub`, normal and subnormal results |
| `InvSqrt/Float/Ops.lean` | Rounded operations on tracked values (`mul_approx`, `sub_const_approx`, `half_spec`) |
| `InvSqrt/Guess.lean` | The bit hack: `Float.rsqrtGuess_spec` |
| `InvSqrt/Rsqrt.lean` | End-to-end theorem `Float.rsqrt_spec` |
| `Test.lean` | Axiom audits and concrete sanity checks |
| `Main.lean` | Comparator executable |

## Building and running

Requires `elan`; the toolchain (`leanprover/lean4:v4.33.0`) and Mathlib (tag `v4.33.0`) are
pinned in `lean-toolchain` / `lake-manifest.json`.

```sh
lake exe cache get    # download the prebuilt Mathlib oleans (once)
lake build            # the library
lake build Test       # axiom audits + sanity checks
lake exe invsq 1000000  # comparator: sweeps random and structured inputs
```

The comparator compares `rsqrt x k` (for `k = 0, 1, 2, 3` Newton steps) against
`1 / Float.sqrt x`, reports the maximum relative error, and checks the proven exact bound
`233/250 ≤ x·y₀² ≤ 107/100` on a structured set of inputs using exact rational arithmetic.
Typical output:

```
0 Newton step(s): max rel. error 0.034365
1 Newton step(s): max rel. error 0.001751
2 Newton step(s): max rel. error 0.000005
3 Newton step(s): max rel. error 0.000000
```

## References

* Chris Lomont, *Fast Inverse Square Root* (2003).
* Matthew Robertson, *A Brief History of InvSqrt* (2012) — source of the 64-bit constant
  `0x5FE6EB50C7B537A9`.
