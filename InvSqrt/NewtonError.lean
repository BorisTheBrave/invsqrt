import Mathlib
import InvSqrt.Newton

/-!
# Error propagation through the floating-point Newton step

`Float.rsqrtNewton x y = y * (1.5 - 0.5 * x * y * y)` performs five rounded operations

  `a = fl(x/2)`, `b = fl(a·y)`, `c = fl(b·y)`, `d = fl(3/2 - c)`, `y₁ = fl(y·d)`.

Assuming only that each result is a `RelApprox` of its exact value — relative error `≤ ε = 2⁻⁵³`,
except for `a = fl(x/2)`, which may be subnormal and is allowed relative error `2ε` — and that
`t = x·y² ∈ [233/250, 107/100]` (the bound for the bit-hack guess), we show

  `249/250 - 2⁻⁴⁹ ≤ x·y₁² ≤ 1 + 2⁻⁴⁹`.

## Main definitions and results

* `InvSqrt.eps`: the unit roundoff `2⁻⁵³`.
* `InvSqrt.RelApprox δ a b`: `(1 - δ) a ≤ b ≤ (1 + δ) a`.
* `InvSqrt.newton_perturbed_bounds`: `t (3/2 - c)²` is close to `t (3/2 - t/2)²` when `c ≈ t/2`.
* `InvSqrt.newton_float_bounds`: the bound above.

This file is pure rational arithmetic; `InvSqrt/Rsqrt.lean` connects it to `Float.rsqrtNewton`.
-/

namespace InvSqrt

/-- The unit roundoff of `binary64`. -/
abbrev eps : ℚ := 1 / 2 ^ 53

theorem eps_pos : 0 < eps := by norm_num [eps]
theorem one_sub_eps_nonneg : 0 ≤ 1 - eps := by norm_num [eps]
theorem one_add_eps_nonneg : 0 ≤ 1 + eps := by norm_num [eps]

/-- `b` approximates `a` to within relative error `δ`: `(1 - δ) a ≤ b ≤ (1 + δ) a`.
This is what a correctly rounded operation guarantees about its (positive) exact result, with
`δ = eps` for normal results and `δ = 2 * eps` for subnormal ones. -/
structure RelApprox (δ a b : ℚ) : Prop where
  lo : (1 - δ) * a ≤ b
  hi : b ≤ (1 + δ) * a

namespace RelApprox

theorem pos {δ a b : ℚ} (h : RelApprox δ a b) (hδ : δ < 1) (ha : 0 < a) : 0 < b :=
  lt_of_lt_of_le (by nlinarith) h.lo

theorem nonneg {δ a b : ℚ} (h : RelApprox δ a b) (hδ : δ ≤ 1) (ha : 0 ≤ a) : 0 ≤ b :=
  le_trans (mul_nonneg (by linarith) ha) h.lo

/-- Weakening the error bound. -/
theorem mono {δ δ' a b : ℚ} (h : RelApprox δ a b) (hδ : δ ≤ δ') (ha : 0 ≤ a) :
    RelApprox δ' a b :=
  ⟨le_trans (by nlinarith) h.lo, le_trans h.hi (by nlinarith)⟩

/-- Scaling an approximation by a nonnegative constant. -/
theorem mul_left {δ a b : ℚ} (h : RelApprox δ a b) {c : ℚ} (hc : 0 ≤ c) :
    RelApprox δ (c * a) (c * b) :=
  ⟨by nlinarith [h.lo], by nlinarith [h.hi]⟩

end RelApprox

/-! ### The perturbed Newton polynomial

With `e = c - t/2` tiny, `t (3/2 - c)² = t (3/2 - t/2)² - 2 t (3/2 - t/2) e + t e²`. -/

/-- `t·(3/2 - c)²` is within `6 ε` of `t·(3/2 - t/2)² ∈ [249/250, 1]` when `c` is within
relative `5 ε` of `t/2`. -/
theorem newton_perturbed_bounds {t c : ℚ} (ht_lo : 233 / 250 ≤ t) (ht_hi : t ≤ 107 / 100)
    (hc_lo : (1 - 5 * eps) * (t / 2) ≤ c) (hc_hi : c ≤ (1 + 5 * eps) * (t / 2)) :
    249 / 250 - 6 * eps ≤ t * (3 / 2 - c) ^ 2 ∧ t * (3 / 2 - c) ^ 2 ≤ 1 + 6 * eps := by
  obtain ⟨hp_lo, hp_hi⟩ := newton_poly_bounds ht_lo ht_hi
  -- the perturbation `e = c - t/2` satisfies `|e| ≤ K := 5 ε · 107/200 ≈ 2.7 ε`
  set K : ℚ := 5 * eps * (107 / 200) with hK
  have he_hi : c - t / 2 ≤ K := by unfold eps at *; nlinarith
  have he_lo : -K ≤ c - t / 2 := by unfold eps at *; nlinarith
  -- `t g₀ = t (3/2 - t/2) ∈ [0, 1.08]`
  have hg_nonneg : 0 ≤ t * (3 / 2 - t / 2) := by nlinarith
  have hg_le : t * (3 / 2 - t / 2) ≤ 108 / 100 := by nlinarith
  -- products bounding the cross term `2 t g₀ e` and the square term `t e²`
  have hcross_hi : (c - t / 2) * (t * (3 / 2 - t / 2)) ≤ K * (108 / 100) := by
    nlinarith [mul_nonneg (sub_nonneg.2 he_hi) hg_nonneg]
  have hcross_lo : -(K * (108 / 100)) ≤ (c - t / 2) * (t * (3 / 2 - t / 2)) := by
    nlinarith [mul_nonneg (neg_le_iff_add_nonneg.1 he_lo) hg_nonneg]
  have hsq_nonneg : 0 ≤ t * (c - t / 2) ^ 2 := by positivity
  have hsq_le : t * (c - t / 2) ^ 2 ≤ 107 / 100 * K ^ 2 := by
    have : (c - t / 2) ^ 2 ≤ K ^ 2 := sq_le_sq' he_lo he_hi
    nlinarith [sq_nonneg (c - t / 2)]
  have hident : t * (3 / 2 - c) ^ 2 =
      t * (3 / 2 - t / 2) ^ 2 - 2 * ((c - t / 2) * (t * (3 / 2 - t / 2))) +
        t * (c - t / 2) ^ 2 := by
    ring
  rw [hident]
  have hK_num : K = 5 * (1 / 2 ^ 53) * (107 / 200) := by rw [hK, eps]
  rw [hK_num] at hcross_hi hcross_lo hsq_le
  unfold eps
  constructor <;> nlinarith

/-! ### Propagation through the five operations -/

/-- **Error propagation through one floating-point Newton step.** If `x, y > 0`,
`x·y² ∈ [233/250, 107/100]`, and `a, b, c, d, y₁` approximate `x/2, a·y, b·y, 3/2 - c, y·d`
to within relative error `ε` (`2ε` for `a`, which may be subnormal), then
`x·y₁² ∈ [249/250 - 2⁻⁴⁹, 1 + 2⁻⁴⁹]`. -/
theorem newton_float_bounds {x y a b c d y₁ : ℚ} (hx : 0 < x) (hy : 0 < y)
    (ht_lo : 233 / 250 ≤ x * y ^ 2) (ht_hi : x * y ^ 2 ≤ 107 / 100)
    (ha : RelApprox (2 * eps) (x / 2) a) (hb : RelApprox eps (a * y) b)
    (hc : RelApprox eps (b * y) c) (hd : RelApprox eps (3 / 2 - c) d)
    (hy₁ : RelApprox eps (y * d) y₁) :
    249 / 250 - 1 / 2 ^ 49 ≤ x * y₁ ^ 2 ∧ x * y₁ ^ 2 ≤ 1 + 1 / 2 ^ 49 := by
  have hε0 := one_sub_eps_nonneg
  have hε1 := one_add_eps_nonneg
  have hε2 : 0 ≤ 1 - 2 * eps := by norm_num [eps]
  have ha_pos : 0 < a := ha.pos (by norm_num [eps]) (by positivity)
  have hb_pos : 0 < b := hb.pos (by norm_num [eps]) (by positivity)
  -- `c ≈ t/2` with three roundings: `(1-2ε)(1-ε)² ≥ 1 - 5ε` and `(1+2ε)(1+ε)² ≤ 1 + 5ε`
  have hc_lo : (1 - 5 * eps) * (x * y ^ 2 / 2) ≤ c := by
    calc (1 - 5 * eps) * (x * y ^ 2 / 2)
        ≤ (1 - eps) * (((1 - eps) * ((1 - 2 * eps) * (x / 2)) * y) * y) := by
          unfold eps; nlinarith [mul_pos hx (pow_pos hy 2)]
      _ ≤ (1 - eps) * (((1 - eps) * a * y) * y) := by gcongr; exact ha.lo
      _ = (1 - eps) * (((1 - eps) * (a * y)) * y) := by ring
      _ ≤ (1 - eps) * (b * y) := by gcongr; exact hb.lo
      _ ≤ c := hc.lo
  have hc_hi : c ≤ (1 + 5 * eps) * (x * y ^ 2 / 2) := by
    calc c ≤ (1 + eps) * (b * y) := hc.hi
      _ ≤ (1 + eps) * (((1 + eps) * (a * y)) * y) := by gcongr; exact hb.hi
      _ = (1 + eps) * (((1 + eps) * a * y) * y) := by ring
      _ ≤ (1 + eps) * (((1 + eps) * ((1 + 2 * eps) * (x / 2)) * y) * y) := by
          gcongr; exact ha.hi
      _ ≤ (1 + 5 * eps) * (x * y ^ 2 / 2) := by
          unfold eps; nlinarith [mul_pos hx (pow_pos hy 2)]
  obtain ⟨hg_lo, hg_hi⟩ := newton_perturbed_bounds ht_lo ht_hi hc_lo hc_hi
  -- `g = 3/2 - c ≥ 0`, and `y₁ ≈ y g` with two roundings
  have hg_nonneg : 0 ≤ 3 / 2 - c := by unfold eps at *; nlinarith
  have hd_nonneg : 0 ≤ d := hd.nonneg (by norm_num [eps]) hg_nonneg
  have hy₁_lo : (1 - eps) ^ 2 * (y * (3 / 2 - c)) ≤ y₁ := by
    calc (1 - eps) ^ 2 * (y * (3 / 2 - c)) = (1 - eps) * (y * ((1 - eps) * (3 / 2 - c))) := by ring
      _ ≤ (1 - eps) * (y * d) := by gcongr; exact hd.lo
      _ ≤ y₁ := hy₁.lo
  have hy₁_hi : y₁ ≤ (1 + eps) ^ 2 * (y * (3 / 2 - c)) := by
    calc y₁ ≤ (1 + eps) * (y * d) := hy₁.hi
      _ ≤ (1 + eps) * (y * ((1 + eps) * (3 / 2 - c))) := by gcongr; exact hd.hi
      _ = (1 + eps) ^ 2 * (y * (3 / 2 - c)) := by ring
  have hy₁_nonneg : 0 ≤ y₁ := le_trans (by positivity) hy₁_lo
  -- hence `x y₁² ∈ [(1-ε)⁴, (1+ε)⁴] · t g²`
  have hf_lo : (1 - eps) ^ 4 * (x * y ^ 2 * (3 / 2 - c) ^ 2) ≤ x * y₁ ^ 2 := by
    calc (1 - eps) ^ 4 * (x * y ^ 2 * (3 / 2 - c) ^ 2)
        = x * ((1 - eps) ^ 2 * (y * (3 / 2 - c))) ^ 2 := by ring
      _ ≤ x * y₁ ^ 2 := by gcongr
  have hf_hi : x * y₁ ^ 2 ≤ (1 + eps) ^ 4 * (x * y ^ 2 * (3 / 2 - c) ^ 2) := by
    calc x * y₁ ^ 2 ≤ x * ((1 + eps) ^ 2 * (y * (3 / 2 - c))) ^ 2 := by gcongr
      _ = (1 + eps) ^ 4 * (x * y ^ 2 * (3 / 2 - c) ^ 2) := by ring
  unfold eps at *
  constructor <;> nlinarith

end InvSqrt
