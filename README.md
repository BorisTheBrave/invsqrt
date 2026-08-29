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


We use float64 as the float32 version is extremely easy to prove - just iterate over all billion possible inputs and check!

## Headline results

```lean
theorem rsqrt_real_spec {x : Float} (x_normal : x.IsPosNormal) :
    |((rsqrt x).toRat : ℝ) * Real.sqrt (x.toRat : ℝ) - 1| < 1 / 500
```

Which states that if `x` is a positive normal float, then the relative error of `rsqrt` is `< 0.2%`.

(a normal floating point number is a finite number with a non-zero biased exponent, see the IEEE spec).

There's also
* `rsqrt_spec` - states the more accurate bounds in rational terms
* `rsqrtGuess_spec` - gives bounds on just the actual bit-trick, `i = 0x5FE6EB50C7B537A9 - (i >> 1)`
  on the 64-bit pattern `i`, reinterpreted from the float.


## Floating point operations

I couldn't find a good Lean floating point library, so most of this library is
just dealing with floating point accuracy. ([Flean](https://github.com/MinusGix/flean)
is on Lean 4.27,
[FloatSpec](https://github.com/Beneficial-AI-Foundation/FloatSpec) has 
`sorry`s; [TorchLean](https://github.com/lean-dojo/TorchLean) only covers Float32).

We make heavy use of `RelApprox`, written `b ≈[δ] a`

```lean
/-- `b` approximates `a` to within relative error `δ`: `(1 - δ) a ≤ b ≤ (1 + δ) a`. -/
structure RelApprox (δ a b : ℚ) : Prop where
  δ_nonneg : 0 ≤ δ
  lo : (1 - δ) * a ≤ b
  hi : b ≤ (1 + δ) * a
```

Other key definitions:

```lean
def IsPosFinite (x : Float) : Prop :=
  ∃ (m : ℕ) (e : ℤ) (h : 0 < m), x.toModel.unpack = .finite .positive m e h

def IsPosNormal (x : Float) : Prop :=
  x.IsPosFinite ∧ (2 : ℚ) ^ (-1022 : ℤ) ≤ x.toRat

/-- The exact rational value of an unpacked float, with junk value if not finite. -/
def toRat : UnpackedFloat → ℚ
  | .finite s m e _ => (s.apply m : ℚ) * 2 ^ e
  | _ => 0
def toRat (f : Float.Model) : ℚ := f.unpack.toRat
def toRat (x : Float) : ℚ := x.toModel.toRat
```

## Dependencies

Mathlib, and the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`; no
`native_decide`) — checked by `Test.lean`.

## What is *not* proven

* Behaviour on subnormal, zero, negative, infinite or `NaN` inputs. The latter are not relevant
  inputs; on subnormal inputs the bit trick doesn't work nearly as well, and isn't intended to.
* Bounds for two or more Newton steps (`rsqrt x n` with `n ≥ 2`), but this could be an easy
  extension.

## Proof outline

There are two parts to the proof:
* Establish that the bit-trick `rsqrtGuess x` has a given relative accuracy.
* Establish that the Newton-Raphson step `rsqrtNewton x y` improves the relative accuracy to a given value.

### rsqrtGuess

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

### rsqrtNewton

1. **Rounding lemmas** (`Float/Rounding/`). The model's `roundWithAccuracy` shifts the exact
   mantissa right (`ExtendedMantissa` with round/sticky bits) and rounds to nearest even; we prove
   the result is within half an ulp — hence within relative `2⁻⁵³` for normal results, and
   within `2⁻⁵²` for results in the top subnormal binade — and that `unpack ∘ pack` is the
   identity on such results, so the bounds lift from `UnpackedFloat.mul/sub` to `Float`'s `*`/`-`.
2. **Relative approximation** (`Analysis/RelApprox.lean`). Various theorems on `RelApprox`
   that allow us to do floating-point calculations and track the relative error vs the exact
   rational equivalents. 
3. **Newton** (`Analysis/Newton.lean`). `newton_poly_bounds` proves that the erational Newton step 
   improves the bounds, and then `newton_float_bounds` applies that to the floating point bounds
   from the previous step.

### Assembly

1. `Float/Ops.lean`: one rounded operation on tracked operands: from `a ≈[δ₁] A` and `b ≈[δ₂] B`
   get `a * b ≈[(1+δ₁)(1+δ₂)(1+ε) − 1] A·B` (and similarly for `1.5 - c` and `0.5 * x`).
2. `rsqrtNewton_spec`: apply this to the five operations of `rsqrtNewton`; the errors compose to
   `(rsqrtNewton x y).toRat ≈[5ε] y(3/2 − t/2)`, the exact Newton step.
3. `rsqrt_spec`: `rsqrtGuess_spec` bounds `t`, `newton_float_bounds` bounds the exact step, and
   `norm_num` evaluates the final constants. `rsqrt_real_spec` restates the result over `ℝ`.

## Files

| File | Contents |
| --- | --- |
| `InvSqrt/Basic.lean` | The algorithm: magic constant, `rsqrtGuess`, `rsqrtNewton`, `rsqrt` |
| `InvSqrt/Algebra/Cubic.lean` | Algebraic bounds on `(2^52 + 2q + r)(B − q)²` |
| `InvSqrt/Analysis/RelApprox.lean` | Relative approximation `RelApprox δ a b` and its algebra |
| `InvSqrt/Analysis/Newton.lean` | The Newton step, exact and with a `RelApprox` on the result |
| `InvSqrt/Analysis/Sqrt.lean` | From bounds on `x·y²` to `\|y√x − 1\| < c` over ℝ |
| `InvSqrt/Float/Model/Fields.lean` | Bit fields; `unpack`/`pack` on normal `binary64` patterns |
| `InvSqrt/Float/ToRat.lean` | `Float.toRat`, the exact value of a float |
| `InvSqrt/Float/Normal.lean` | `IsPosNormal`, `IsPosFinite`, values and magnitudes |
| `InvSqrt/Float/Rounding/*.lean` | Round-to-nearest lemmas for `Float.Model`'s `mul`/`sub`, normal and subnormal results |
| `InvSqrt/Float/Ops.lean` | Rounded operations on tracked values (`mul_approx`, `sub_const_approx`, `half_spec`) |
| `InvSqrt/Guess.lean` | The bit hack: `Float.rsqrtGuess_spec` |
| `InvSqrt/Rsqrt.lean` | `rsqrtNewton_spec`, the end-to-end `Float.rsqrt_spec`, and its real-valued restatement `rsqrt_real_spec` |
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

## AI

Largely vibe coded, I spent some time cleaning, adding abstractions and rewriting this README.