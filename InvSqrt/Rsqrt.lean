import InvSqrt.Rounding
import InvSqrt.NewtonError

/-!
# End-to-end correctness of `Float.rsqrt`

Combining the bound on the bit-hack guess (`Float.rsqrtGuess_spec`), the round-to-nearest
lemmas for `Float.Model`'s `mul`/`sub` (`InvSqrt/Rounding.lean`) and the rounding-error
propagation lemma (`InvSqrt.newton_float_bounds`), we obtain a theorem about the actual
floating-point program `Float.rsqrt x = rsqrtNewton x (rsqrtGuess x)`:

  `249/250 - 2⁻⁵⁰ ≤ x · (rsqrt x)² ≤ 1 + 2⁻⁵⁰`, i.e. `|rsqrt x · √x - 1| < 0.002`,

for every positive normal `x ≥ 2⁻¹⁰²¹`. (The lower limit excludes only `x ∈ [2⁻¹⁰²², 2⁻¹⁰²¹)`,
where the intermediate `0.5 * x` is subnormal and the rounding lemmas do not apply.)
-/

namespace Float

open Float.Model.UnpackedFloat InvSqrt

/-! ### Square-root-free comparisons -/

theorem Rat.le_of_mul_self_le_mul_self {a b : Rat} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  refine Classical.byContradiction fun hab => ?_
  have hab := Rat.not_le.mp hab
  have h1 : b * b ≤ b * a := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hab) hb
  have h2 : b * a < a * a := Rat.mul_lt_mul_of_pos_right hab (by grind)
  grind

theorem Rat.lt_of_mul_self_lt_mul_self {a b : Rat} (hb : 0 ≤ b) (h : a * a < b * b) : a < b := by
  refine Classical.byContradiction fun hab => ?_
  have hab := Rat.not_lt.mp hab
  have h1 : b * b ≤ b * a := Rat.mul_le_mul_of_nonneg_left hab hb
  have h2 : b * a ≤ a * a := Rat.mul_le_mul_of_nonneg_right hab (Rat.le_trans hb hab)
  grind

/-! ### Magnitude bounds -/

/-- A positive normal float is `< 2^1024`. -/
theorem toRat_lt_of_isPosNormal {x : Float} (h : x.IsPosNormal) :
    x.toRat < (2 : Rat) ^ (1024 : Int) := by
  obtain ⟨h1, h2⟩ := h.toNat_div
  rw [toRat_of_isPosNormal h]
  have hX : ((2 ^ 52 + x.toBits.toNat % 2 ^ 52 : Nat) : Rat) < (2 : Rat) ^ (53 : Int) := by
    show _ < (2 : Rat) ^ (53 : Nat)
    rw [← natCast_two_pow]
    exact Rat.natCast_lt_natCast.mpr
      (by have := Nat.mod_lt x.toBits.toNat (y := 2 ^ 52) (by decide); omega)
  have hE : (2 : Rat) ^ ((x.toBits.toNat / 2 ^ 52 : Nat) - 1075 : Int) ≤ 2 ^ (971 : Int) :=
    two_zpow_le_two_zpow (by omega)
  have h1 := Rat.mul_lt_mul_of_pos_right hX (two_zpow_pos ((x.toBits.toNat / 2 ^ 52 : Nat) - 1075))
  have h2 := Rat.mul_le_mul_of_nonneg_left hE (Rat.le_of_lt (two_zpow_pos 53))
  have h3 : (2 : Rat) ^ (53 : Int) * 2 ^ (971 : Int) = 2 ^ (1024 : Int) := by
    rw [← two_zpow_add]; rfl
  grind

/-! ### The constants `0.5` and `1.5` -/

theorem isPosNormal_half : (0.5 : Float).IsPosNormal := by decide

theorem isPosNormal_threeHalves : (1.5 : Float).IsPosNormal := by decide

theorem toRat_half : (0.5 : Float).toRat = 1 / 2 := by decide +kernel

theorem toRat_threeHalves : (1.5 : Float).toRat = 3 / 2 := by decide +kernel

/-! ### The main theorem -/

/-- `rsqrt x` with the default single Newton step is `rsqrtNewton x (rsqrtGuess x)`. -/
theorem rsqrt_one (x : Float) : rsqrt x = rsqrtNewton x (rsqrtGuess x) := rfl

/-- **Fast inverse square root, end to end.** For every positive normal `x ≥ 2⁻¹⁰²¹`, the
floating-point program `rsqrt x = y₀ * (1.5 - 0.5 * x * y₀ * y₀)` with `y₀ = rsqrtGuess x`
satisfies `249/250 - 2⁻⁵⁰ ≤ x · (rsqrt x)² ≤ 1 + 2⁻⁵⁰`, i.e. `|rsqrt x · √x - 1| < 0.002`. -/
theorem rsqrt_spec {x : Float} (hx : x.IsPosNormal) (hx2 : (2 : Rat) ^ (-1021 : Int) ≤ x.toRat) :
    249 / 250 - 1 / 2 ^ 50 ≤ x.toRat * (rsqrt x).toRat ^ 2 ∧
      x.toRat * (rsqrt x).toRat ^ 2 ≤ 1 + 1 / 2 ^ 50 := by
  rw [rsqrt_one]
  obtain ⟨ht1, ht2⟩ := rsqrtGuess_spec hx
  have hy := isPosNormal_rsqrtGuess hx
  generalize rsqrtGuess x = y at *
  have hxpos := toRat_pos_of_isPosNormal hx
  have hypos := toRat_pos_of_isPosNormal hy
  have hxhi := toRat_lt_of_isPosNormal hx
  have hxu := isPosNormal_unpack hx
  have hyu := isPosNormal_unpack hy
  -- numerical facts about powers of two
  have z1 : (2 : Rat) ^ (1 : Int) = 2 := by decide +kernel
  have z2 : (2 : Rat) ^ (2 : Int) = 4 := by decide +kernel
  have zm1 : (2 : Rat) ^ (-1 : Int) = 1 / 2 := by decide +kernel
  have p1 : (2 : Rat) ^ (-1022 : Int) * 2 ^ (1 : Int) = 2 ^ (-1021 : Int) := by
    rw [← two_zpow_add]; rfl
  have p2 : (2 : Rat) ^ (-1022 : Int) * 2 ^ (2 : Int) = 2 ^ (-1020 : Int) := by
    rw [← two_zpow_add]; rfl
  have p3 : (2 : Rat) ^ (1000 : Int) * 2 ^ (23 : Int) = 2 ^ (1023 : Int) := by
    rw [← two_zpow_add]; rfl
  have p4 : (2 : Rat) ^ (-1020 : Int) * 2 ^ (-1020 : Int) =
      2 ^ (-1021 : Int) * 2 ^ (-1019 : Int) := by
    rw [← two_zpow_add, ← two_zpow_add]; rfl
  have p5 : (2 : Rat) ^ (1000 : Int) * 2 ^ (1000 : Int) = 2 ^ (1024 : Int) * 2 ^ (976 : Int) := by
    rw [← two_zpow_add, ← two_zpow_add]; rfl
  have p6 : (2 : Rat) ^ (-1019 : Int) ≤ 2 ^ (-1 : Int) := two_zpow_le_two_zpow (by decide)
  have p7 : (2 : Rat) ^ (1 : Int) ≤ 2 ^ (976 : Int) := two_zpow_le_two_zpow (by decide)
  have zm2 : (2 : Rat) ^ (-2 : Int) = 1 / 4 := by decide +kernel
  have p9 : (2 : Rat) ^ (-1022 : Int) ≤ 2 ^ (-2 : Int) := two_zpow_le_two_zpow (by decide)
  have q1 : (2 : Rat) ^ (1023 : Int) * 2 ^ (1 : Int) = 2 ^ (1024 : Int) := by
    rw [← two_zpow_add]; rfl
  have q2 : (2 : Rat) ^ (1000 : Int) ≤ 2 ^ (1023 : Int) := two_zpow_le_two_zpow (by decide)
  have q3 : (2 : Rat) ^ (1 : Int) ≤ 2 ^ (1023 : Int) := two_zpow_le_two_zpow (by decide)
  have q4 : (2 : Rat) ^ (1000 : Int) * 2 ^ (1 : Int) = 2 ^ (1001 : Int) := by
    rw [← two_zpow_add]; rfl
  have q5 : (2 : Rat) ^ (1001 : Int) ≤ 2 ^ (1023 : Int) := two_zpow_le_two_zpow (by decide)
  have hz1020 := two_zpow_pos (-1020 : Int)
  have hz1000 := two_zpow_pos (1000 : Int)
  have hz1022 := two_zpow_pos (-1022 : Int)
  have hz1023 := two_zpow_pos (1023 : Int)
  have hz1024 := two_zpow_pos (1024 : Int)
  -- magnitude bounds on `x * y` and `y` (square-root free)
  have hxy_lo : (2 : Rat) ^ (-1020 : Int) ≤ x.toRat * y.toRat := by
    apply Rat.le_of_mul_self_le_mul_self (Rat.mul_nonneg (Rat.le_of_lt hxpos) (Rat.le_of_lt hypos))
    have : (2 : Rat) ^ (-1021 : Int) * 2 ^ (-1019 : Int) ≤ x.toRat * (x.toRat * y.toRat ^ 2) :=
      Rat.mul_le_mul' hx2 ((by grind)) (Rat.le_of_lt (two_zpow_pos _)) (Rat.le_of_lt hxpos)
    grind
  have hxy_hi : x.toRat * y.toRat < (2 : Rat) ^ (1000 : Int) := by
    apply Rat.lt_of_mul_self_lt_mul_self (Rat.le_of_lt hz1000)
    have h1 := Rat.mul_lt_mul_of_pos_right hxhi (a := x.toRat) (c := x.toRat * y.toRat ^ 2)
      (by grind)
    have h2 : (2 : Rat) ^ (1024 : Int) * (x.toRat * y.toRat ^ 2) ≤
        2 ^ (1024 : Int) * 2 ^ (976 : Int) :=
      Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.le_of_lt hz1024)
    grind
  have hy_lo : (2 : Rat) ^ (-1020 : Int) ≤ y.toRat := by
    apply Rat.le_of_mul_self_le_mul_self (Rat.le_of_lt hypos)
    refine Classical.byContradiction fun hlt => ?_
    have hlt := Rat.not_le.mp hlt
    have h1 := Rat.mul_lt_mul_of_pos_right hlt hxpos
    have h2 := Rat.mul_lt_mul_of_pos_left hxhi (Rat.mul_pos hz1020 hz1020)
    have p11 : (2 : Rat) ^ (-1020 : Int) * 2 ^ (-1020 : Int) * 2 ^ (1024 : Int) =
        2 ^ (-1016 : Int) := by
      rw [← two_zpow_add, ← two_zpow_add]; rfl
    have p12 : (2 : Rat) ^ (-1016 : Int) ≤ 2 ^ (-1 : Int) := two_zpow_le_two_zpow (by decide)
    grind
  have hy_hi : y.toRat < (2 : Rat) ^ (1000 : Int) := by
    apply Rat.lt_of_mul_self_lt_mul_self (Rat.le_of_lt hz1000)
    refine Classical.byContradiction fun hle => ?_
    have hle := Rat.not_lt.mp hle
    have : 2 ^ (1000 : Int) * 2 ^ (1000 : Int) * 2 ^ (-1021 : Int) ≤ y.toRat * y.toRat * x.toRat :=
      Rat.mul_le_mul' hle hx2 (Rat.le_of_lt (two_zpow_pos _))
        (Rat.mul_nonneg (Rat.le_of_lt hypos) (Rat.le_of_lt hypos))
    have p13 : (2 : Rat) ^ (1000 : Int) * 2 ^ (1000 : Int) * 2 ^ (-1021 : Int) =
        2 ^ (979 : Int) := by
      rw [← two_zpow_add, ← two_zpow_add]; rfl
    have p14 : (2 : Rat) ^ (1 : Int) ≤ 2 ^ (979 : Int) := two_zpow_le_two_zpow (by decide)
    grind
  have hε0 : (0 : Rat) ≤ 1 - eps := by decide +kernel
  have hε1 : (0 : Rat) ≤ 1 + eps := by decide +kernel
  -- Step 1: `a = 0.5 * x`
  obtain ⟨m₁, e₁, h₁, hu₁, hR₁, hr₁⟩ := toRat_mul (isPosNormal_unpack isPosNormal_half) hxu
    (Nat.le_add_right _ _)
    (by rw [toRat_half, Rat.abs_of_nonneg (by grind)]; grind)
    (by rw [toRat_half, Rat.abs_of_nonneg (by grind)]; grind)
  rw [toRat_half] at hr₁
  obtain ⟨ha1, ha2⟩ := RelErr.of_pos (by grind) hr₁
  have ha1 : (1 - eps) * (1 / 2 * x.toRat) ≤ (0.5 * x).toRat := by unfold eps; grind
  have ha2 : (0.5 * x).toRat ≤ (1 + eps) * (1 / 2 * x.toRat) := by unfold eps; grind
  have hapos : 0 < (0.5 * x).toRat := by unfold eps at *; grind
  -- Step 2: `b = a * y`
  have hay1 := Rat.mul_le_mul_of_nonneg_right ha1 (Rat.le_of_lt hypos)
  have hay2 := Rat.mul_le_mul_of_nonneg_right ha2 (Rat.le_of_lt hypos)
  obtain ⟨m₂, e₂, h₂, hu₂, hR₂, hr₂⟩ := toRat_mul hu₁ hyu hR₁.mant_lo
    (by rw [Rat.abs_of_nonneg (Rat.mul_nonneg (Rat.le_of_lt hapos) (Rat.le_of_lt hypos))]
        unfold eps at *; grind)
    (by rw [Rat.abs_of_nonneg (Rat.mul_nonneg (Rat.le_of_lt hapos) (Rat.le_of_lt hypos))]
        unfold eps at *; grind)
  obtain ⟨hb1, hb2⟩ := RelErr.of_pos (Rat.mul_pos hapos hypos) hr₂
  have hb1 : (1 - eps) * ((0.5 * x).toRat * y.toRat) ≤ (0.5 * x * y).toRat := by unfold eps; grind
  have hb2 : (0.5 * x * y).toRat ≤ (1 + eps) * ((0.5 * x).toRat * y.toRat) := by unfold eps; grind
  have hbpos : 0 < (0.5 * x * y).toRat := by unfold eps at *; grind
  -- Step 3: `c = b * y`
  have hb1' := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hay1 hε0) hb1
  have hb2' := Rat.le_trans hb2 (Rat.mul_le_mul_of_nonneg_left hay2 hε1)
  have hby1 := Rat.mul_le_mul_of_nonneg_right hb1' (Rat.le_of_lt hypos)
  have hby2 := Rat.mul_le_mul_of_nonneg_right hb2' (Rat.le_of_lt hypos)
  have hby_lo : (2 : Rat) ^ (-1022 : Int) ≤ (0.5 * x * y).toRat * y.toRat := by
    unfold eps at *; grind
  have hby_hi : (0.5 * x * y).toRat * y.toRat < 2 ^ (1023 : Int) := by unfold eps at *; grind
  obtain ⟨m₃, e₃, h₃, hu₃, hR₃, hr₃⟩ := toRat_mul hu₂ hyu hR₂.mant_lo
    (by rw [Rat.abs_of_nonneg (Rat.mul_nonneg (Rat.le_of_lt hbpos) (Rat.le_of_lt hypos))]
        exact hby_lo)
    (by rw [Rat.abs_of_nonneg (Rat.mul_nonneg (Rat.le_of_lt hbpos) (Rat.le_of_lt hypos))]
        exact hby_hi)
  obtain ⟨hc1, hc2⟩ := RelErr.of_pos (Rat.mul_pos hbpos hypos) hr₃
  have hc1 : (1 - eps) * ((0.5 * x * y).toRat * y.toRat) ≤ (0.5 * x * y * y).toRat := by
    unfold eps; grind
  have hc2 : (0.5 * x * y * y).toRat ≤ (1 + eps) * ((0.5 * x * y).toRat * y.toRat) := by
    unfold eps; grind
  -- `c ≈ t/2 ∈ [0.46, 0.54]`
  have hc_lo : (46 : Rat) / 100 ≤ (0.5 * x * y * y).toRat := by unfold eps at *; grind
  have hc_hi : (0.5 * x * y * y).toRat ≤ 54 / 100 := by unfold eps at *; grind
  -- Step 4: `d = 1.5 - c`
  obtain ⟨s₄, m₄, e₄, h₄, hu₄, hR₄, hr₄⟩ :=
    toRat_sub (isPosNormal_unpack isPosNormal_threeHalves) hu₃
    (by rw [toRat_threeHalves, Rat.abs_of_nonneg (by grind)]; grind)
    (by rw [toRat_threeHalves, Rat.abs_of_nonneg (by grind)]; grind)
  rw [toRat_threeHalves] at hr₄
  obtain ⟨hd1, hd2⟩ := RelErr.of_pos (by grind) hr₄
  have hd1 : (1 - eps) * (3 / 2 - (0.5 * x * y * y).toRat) ≤ (1.5 - 0.5 * x * y * y).toRat := by
    unfold eps; grind
  have hd2 : (1.5 - 0.5 * x * y * y).toRat ≤ (1 + eps) * (3 / 2 - (0.5 * x * y * y).toRat) := by
    unfold eps; grind
  have hdpos : 0 < (1.5 - 0.5 * x * y * y).toRat := by unfold eps at *; grind
  -- Step 5: `y₁ = y * d`
  have hyd1 := Rat.mul_le_mul_of_nonneg_left hd1 (Rat.le_of_lt hypos)
  have hyd2 := Rat.mul_le_mul_of_nonneg_left hd2 (Rat.le_of_lt hypos)
  have hg_lo : (9 : Rat) / 10 ≤ 3 / 2 - (0.5 * x * y * y).toRat := by grind
  have hg_hi : 3 / 2 - (0.5 * x * y * y).toRat ≤ 11 / 10 := by grind
  have hyg_lo : (2 : Rat) ^ (-1020 : Int) * (9 / 10) ≤
      y.toRat * (3 / 2 - (0.5 * x * y * y).toRat) :=
    Rat.mul_le_mul' hy_lo hg_lo (by decide +kernel) (Rat.le_of_lt hypos)
  have hyg_hi : y.toRat * (3 / 2 - (0.5 * x * y * y).toRat) ≤ 2 ^ (1000 : Int) * (11 / 10) :=
    Rat.mul_le_mul' (Rat.le_of_lt hy_hi) hg_hi (by grind) (Rat.le_of_lt hz1000)
  have hyd_lo : (2 : Rat) ^ (-1022 : Int) ≤ y.toRat * (1.5 - 0.5 * x * y * y).toRat := by
    unfold eps at *; grind
  have hyd_hi : y.toRat * (1.5 - 0.5 * x * y * y).toRat < 2 ^ (1023 : Int) := by
    unfold eps at *; grind
  obtain ⟨m₅, e₅, h₅, hu₅, hR₅, hr₅⟩ := toRat_mul hyu hu₄ (Nat.le_add_right _ _)
    (by rw [Rat.abs_of_nonneg (Rat.mul_nonneg (Rat.le_of_lt hypos) (Rat.le_of_lt hdpos))]
        exact hyd_lo)
    (by rw [Rat.abs_of_nonneg (Rat.mul_nonneg (Rat.le_of_lt hypos) (Rat.le_of_lt hdpos))]
        exact hyd_hi)
  obtain ⟨hy1, hy2⟩ := RelErr.of_pos (Rat.mul_pos hypos hdpos) hr₅
  have hy1 : (1 - eps) * (y.toRat * (1.5 - 0.5 * x * y * y).toRat) ≤
      (y * (1.5 - 0.5 * x * y * y)).toRat := by unfold eps; grind
  have hy2 : (y * (1.5 - 0.5 * x * y * y)).toRat ≤
      (1 + eps) * (y.toRat * (1.5 - 0.5 * x * y * y).toRat) := by unfold eps; grind
  exact newton_float_bounds hxpos hypos ht1 ht2 ha1 ha2 hb1 hb2 hc1 hc2 hd1 hd2 hy1 hy2

end Float
