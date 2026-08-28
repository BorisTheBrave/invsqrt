import InvSqrt.Newton

/-!
# Error propagation through the floating-point Newton step

`Float.rsqrtNewton x y = y * (1.5 - 0.5 * x * y * y)` performs five rounded operations:
`a = fl(x/2)`, `b = fl(a·y)`, `c = fl(b·y)`, `d = fl(3/2 - c)`, `y₁ = fl(y·d)`.
Assuming only that each is within relative error `ε = 2⁻⁵³` of its exact value, and that
`t = x·y² ∈ [233/250, 107/100]` (the bound for the bit-hack guess), we show

  `249/250 - 2⁻⁵⁰ ≤ x·y₁² ≤ 1 + 2⁻⁵⁰`.

This is pure rational arithmetic; connecting it to `Float.rsqrtNewton` requires the rounding
lemmas for `Float.Model`'s `mul` and `sub`.
-/

namespace InvSqrt

/-- The unit roundoff of `binary64`. -/
abbrev eps : Rat := 1 / 2 ^ 53

theorem Rat.mul_le_mul' {a b c d : Rat} (h₁ : a ≤ b) (h₂ : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h₁ hc) (Rat.mul_le_mul_of_nonneg_left h₂ hb)

/-- `t·(3/2 - c)²` is close to `t·(3/2 - t/2)²` when `c` is close to `t/2`. -/
theorem newton_perturbed_bounds {t c : Rat} (ht1 : 233 / 250 ≤ t) (ht2 : t ≤ 107 / 100)
    (hc1 : (1 - eps) ^ 3 * (t / 2) ≤ c) (hc2 : c ≤ (1 + eps) ^ 3 * (t / 2)) :
    249 / 250 - 7 / 2 * eps ≤ t * (3 / 2 - c) ^ 2 ∧ t * (3 / 2 - c) ^ 2 ≤ 1 + 7 / 2 * eps := by
  obtain ⟨hp1, hp2⟩ := newton_poly_bounds ht1 ht2
  -- `e = c - t/2` is tiny: `|e| ≤ K`
  have hK1 : c - t / 2 ≤ ((1 + eps) ^ 3 - 1) * (107 / 200) := by unfold eps at *; grind
  have hK2 : -(((1 + eps) ^ 3 - 1) * (107 / 200)) ≤ c - t / 2 := by unfold eps at *; grind
  -- `t g₀ = t (3/2 - t/2) ∈ [0, 1.08]`
  have hg0 : 0 ≤ t * (3 / 2 - t / 2) := Rat.mul_nonneg (by grind) (by grind)
  have hg1 : 0 ≤ (108 / 100 - t) * (2 - t) := Rat.mul_nonneg (by grind) (by grind)
  -- product hints for the cross term `-2 t g₀ e` and the square term `t e²`
  have hx1 : 0 ≤ (((1 + eps) ^ 3 - 1) * (107 / 200) - (c - t / 2)) * (t * (3 / 2 - t / 2)) :=
    Rat.mul_nonneg (by grind) hg0
  have hx2 : 0 ≤ ((c - t / 2) + ((1 + eps) ^ 3 - 1) * (107 / 200)) * (t * (3 / 2 - t / 2)) :=
    Rat.mul_nonneg (by grind) hg0
  have hsq : 0 ≤ (c - t / 2) ^ 2 := Lean.Grind.OrderedRing.sq_nonneg
  have he1 : 0 ≤ t * (c - t / 2) ^ 2 := Rat.mul_nonneg (by grind) hsq
  have he2 : 0 ≤ (107 / 100 - t) * (c - t / 2) ^ 2 := Rat.mul_nonneg (by grind) hsq
  have he3 : 0 ≤ (((1 + eps) ^ 3 - 1) * (107 / 200) - (c - t / 2)) *
      (((1 + eps) ^ 3 - 1) * (107 / 200) + (c - t / 2)) := Rat.mul_nonneg (by grind) (by grind)
  unfold eps at *
  constructor <;> grind

/-- **Error propagation through one floating-point Newton step.** If `x, y > 0`,
`x·y² ∈ [233/250, 107/100]`, and `a, b, c, d, y₁` are within relative error `ε` of
`x/2, a·y, b·y, 3/2 - c, y·d` respectively, then `x·y₁² ∈ [249/250 - 2⁻⁵⁰, 1 + 2⁻⁵⁰]`. -/
theorem newton_float_bounds {x y a b c d y₁ : Rat} (hx : 0 < x) (hy : 0 < y)
    (ht1 : 233 / 250 ≤ x * y ^ 2) (ht2 : x * y ^ 2 ≤ 107 / 100)
    (ha1 : (1 - eps) * (1 / 2 * x) ≤ a) (ha2 : a ≤ (1 + eps) * (1 / 2 * x))
    (hb1 : (1 - eps) * (a * y) ≤ b) (hb2 : b ≤ (1 + eps) * (a * y))
    (hc1 : (1 - eps) * (b * y) ≤ c) (hc2 : c ≤ (1 + eps) * (b * y))
    (hd1 : (1 - eps) * (3 / 2 - c) ≤ d) (hd2 : d ≤ (1 + eps) * (3 / 2 - c))
    (hy1 : (1 - eps) * (y * d) ≤ y₁) (hy2 : y₁ ≤ (1 + eps) * (y * d)) :
    249 / 250 - 1 / 2 ^ 50 ≤ x * y₁ ^ 2 ∧ x * y₁ ^ 2 ≤ 1 + 1 / 2 ^ 50 := by
  have hy0 : 0 ≤ y := Rat.le_of_lt hy
  have hx0 : 0 ≤ x := Rat.le_of_lt hx
  have hε0 : (0 : Rat) ≤ 1 - eps := by decide +kernel
  have hε1 : (0 : Rat) ≤ 1 + eps := by decide +kernel
  -- propagate the relative bounds forward to `c`
  have hay1 := Rat.mul_le_mul_of_nonneg_right ha1 hy0
  have hay2 := Rat.mul_le_mul_of_nonneg_right ha2 hy0
  have hb1' := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hay1 hε0) hb1
  have hb2' := Rat.le_trans hb2 (Rat.mul_le_mul_of_nonneg_left hay2 hε1)
  have hby1 := Rat.mul_le_mul_of_nonneg_right hb1' hy0
  have hby2 := Rat.mul_le_mul_of_nonneg_right hb2' hy0
  have hc1' := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hby1 hε0) hc1
  have hc2' := Rat.le_trans hc2 (Rat.mul_le_mul_of_nonneg_left hby2 hε1)
  have hcc1 : (1 - eps) ^ 3 * (x * y ^ 2 / 2) ≤ c := by unfold eps at *; grind
  have hcc2 : c ≤ (1 + eps) ^ 3 * (x * y ^ 2 / 2) := by unfold eps at *; grind
  obtain ⟨hg1, hg2⟩ := newton_perturbed_bounds ht1 ht2 hcc1 hcc2
  -- `g = 3/2 - c ≥ 0`
  have hg0 : 0 ≤ 3 / 2 - c := by unfold eps at *; grind
  -- propagate to `y₁`
  have hyd1 := Rat.mul_le_mul_of_nonneg_left hd1 hy0
  have hyd2 := Rat.mul_le_mul_of_nonneg_left hd2 hy0
  have hy1' := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hyd1 hε0) hy1
  have hy2' := Rat.le_trans hy2 (Rat.mul_le_mul_of_nonneg_left hyd2 hε1)
  have hL0 : 0 ≤ (1 - eps) * (y * ((1 - eps) * (3 / 2 - c))) :=
    Rat.mul_nonneg hε0 (Rat.mul_nonneg hy0 (Rat.mul_nonneg hε0 hg0))
  have hy₁0 : 0 ≤ y₁ := Rat.le_trans hL0 hy1'
  have hH0 : 0 ≤ (1 + eps) * (y * ((1 + eps) * (3 / 2 - c))) := Rat.le_trans hy₁0 hy2'
  have hsq1 := Rat.mul_le_mul' hy1' hy1' hL0 hy₁0
  have hsq2 := Rat.mul_le_mul' hy2' hy2' hy₁0 hH0
  have hxs1 := Rat.mul_le_mul_of_nonneg_left hsq1 hx0
  have hxs2 := Rat.mul_le_mul_of_nonneg_left hsq2 hx0
  -- `x y₁² ∈ [(1-ε)⁴ t g², (1+ε)⁴ t g²]` and `t g² ∈ [249/250 - 3.5ε, 1 + 3.5ε]`
  have hf1 : (1 - eps) ^ 4 * (x * y ^ 2 * (3 / 2 - c) ^ 2) ≤ x * y₁ ^ 2 := by grind
  have hf2 : x * y₁ ^ 2 ≤ (1 + eps) ^ 4 * (x * y ^ 2 * (3 / 2 - c) ^ 2) := by grind
  unfold eps at *
  constructor <;> grind

end InvSqrt
