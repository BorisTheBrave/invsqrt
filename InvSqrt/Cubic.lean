import Init.Data.Int
import Init.Grind

/-!
# Bounds on the cubics `(a + 2q + r)(B - q)²`

In each of the three parity/borrow cases, the exact value `x · y₀²` of the fast inverse
square root guess is `X · Y² / 2^s`, where `X = 2^52 + 2q + r` is the mantissa of the input
(`q` its upper 51 bits, `r ∈ {0, 1}` its lowest bit) and `Y = B - q` is the mantissa of the guess.
This file bounds such cubics on an interval of `q` by purely algebraic certificates:

* `cubic_le`: the *upper* bound uses the identity
  `27 (a + 2q)(B - q)² = (a + 2B)³ - (3q - (B - a))² (8B + a - 6q)`,
  i.e. the cubic is maximized at its stationary point `q = (B - a)/3`;
* `le_cubic`: the *lower* bound uses concavity on the interval: the cubic minus its chord between
  `lo` and `hi` is `(q - lo)(hi - q)(K - 2q)` with `K = 4B - a - 2(lo + hi)`, so the minimum is
  attained at an endpoint.

The concrete instances `caseA_bounds_nat`, `caseB_bounds_nat`, `caseC_bounds_nat` are the
bounds `233/250 ≤ X·Y²/2^s ≤ 107/100` for the three cases, over `ℕ`.
-/

namespace InvSqrt

/-! ### Generic certificates -/

theorem cubic_le {D a B q U : Int} (hD : 0 ≤ D) (h6 : 6 * q ≤ 8 * B + a)
    (hU : D * (a + 2 * B) ^ 3 ≤ 27 * U) :
    D * ((a + 2 * q) * (B - q) ^ 2) ≤ U := by
  have h1 : 0 ≤ D * ((3 * q - (B - a)) ^ 2 * (8 * B + a - 6 * q)) :=
    Int.mul_nonneg hD (Int.mul_nonneg (Int.sq_nonneg _) (by omega))
  grind

theorem le_cubic {D a B q lo hi L : Int} (hD : 0 ≤ D) (hlo : lo ≤ q) (hhi : q ≤ hi)
    (hlt : lo < hi) (hK : 2 * q ≤ 4 * B - a - 2 * (lo + hi))
    (hPlo : L ≤ D * ((a + 2 * lo) * (B - lo) ^ 2))
    (hPhi : L ≤ D * ((a + 2 * hi) * (B - hi) ^ 2)) :
    L ≤ D * ((a + 2 * q) * (B - q) ^ 2) := by
  have h1 : 0 ≤ D * ((q - lo) * (hi - q) * (4 * B - a - 2 * (lo + hi) - 2 * q)) :=
    Int.mul_nonneg hD (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
  have h2 : 0 ≤ (D * ((a + 2 * lo) * (B - lo) ^ 2) - L) * (hi - q) :=
    Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (D * ((a + 2 * hi) * (B - hi) ^ 2) - L) * (q - lo) :=
    Int.mul_nonneg (by omega) (by omega)
  -- the cubic minus its chord, scaled by `hi - lo`
  have hid : (hi - lo) * (D * ((a + 2 * q) * (B - q) ^ 2)) - (hi - lo) * L =
      D * ((q - lo) * (hi - q) * (4 * B - a - 2 * (lo + hi) - 2 * q)) * (hi - lo) +
        (D * ((a + 2 * lo) * (B - lo) ^ 2) - L) * (hi - q) +
        (D * ((a + 2 * hi) * (B - hi) ^ 2) - L) * (q - lo) := by
    clear hlo hhi hlt hK hPlo hPhi h1 h2 h3
    grind
  have h1' : 0 ≤ D * ((q - lo) * (hi - q) * (4 * B - a - 2 * (lo + hi) - 2 * q)) * (hi - lo) :=
    Int.mul_nonneg h1 (by omega)
  have key : (hi - lo) * L ≤ (hi - lo) * (D * ((a + 2 * q) * (B - q) ^ 2)) := by omega
  exact Int.le_of_mul_le_mul_left key (by omega)

/-- Absorb the residual bit `r ∈ {0, 1}` into an upper bound. -/
theorem cubic_r_le {D a B q r U : Int} (hD : 0 ≤ D) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (h : D * ((a + 1 + 2 * q) * (B - q) ^ 2) ≤ U) :
    D * ((a + 2 * q + r) * (B - q) ^ 2) ≤ U := by
  have : 0 ≤ D * ((1 - r) * (B - q) ^ 2) :=
    Int.mul_nonneg hD (Int.mul_nonneg (by omega) (Int.sq_nonneg _))
  grind

/-- Absorb the residual bit `r ≥ 0` into a lower bound. -/
theorem le_cubic_r {D a B q r L : Int} (hD : 0 ≤ D) (hr0 : 0 ≤ r)
    (h : L ≤ D * ((a + 2 * q) * (B - q) ^ 2)) :
    L ≤ D * ((a + 2 * q + r) * (B - q) ^ 2) := by
  have : 0 ≤ D * (r * (B - q) ^ 2) := Int.mul_nonneg hD (Int.mul_nonneg hr0 (Int.sq_nonneg _))
  grind

/-! ### The three cases

Write the biased exponent of the input as `E` and its mantissa field as `m = 2q + r`.
The guess has bit pattern `0x5FE6EB50C7B537A9 - (E·2^52 + m) / 2 = (1534 - E/2)·2^52 + Mm - q`
up to a borrow, where `Mm = magicMan` is the low 52 bits of the magic constant.

* Case A: `E` even, `q ≤ Mm` (no borrow): `Y = 2^52 + Mm - q`, `x·y₀² = X·Y²/2^157`.
* Case B: `E` even, `q > Mm` (borrow): `Y = 2^53 + Mm - q`, `x·y₀² = X·Y²/2^159`.
* Case C: `E` odd: `Y = 2^52 + 2^51 + Mm - q`, `x·y₀² = X·Y²/2^158`.
-/

/-- The low 52 bits of the magic constant `0x5FE6EB50C7B537A9`. -/
abbrev magicMan : Int := 0x6EB50C7B537A9

theorem caseA_bounds {q r : Int} (hq0 : 0 ≤ q) (hq1 : q ≤ magicMan) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    233 * 2 ^ 157 ≤ 250 * ((2 ^ 52 + 2 * q + r) * (2 ^ 52 + magicMan - q) ^ 2) ∧
      100 * ((2 ^ 52 + 2 * q + r) * (2 ^ 52 + magicMan - q) ^ 2) ≤ 107 * 2 ^ 157 := by
  constructor
  · exact le_cubic_r (by decide) hr0
      (le_cubic (lo := 0) (hi := magicMan) (by decide) hq0 hq1 (by decide)
        (by unfold magicMan at *; omega) (by decide) (by decide))
  · exact cubic_r_le (by decide) hr0 hr1
      (cubic_le (by decide) (by unfold magicMan at *; omega) (by decide))

theorem caseB_bounds {q r : Int} (hq0 : magicMan + 1 ≤ q) (hq1 : q ≤ 2 ^ 51 - 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    233 * 2 ^ 159 ≤ 250 * ((2 ^ 52 + 2 * q + r) * (2 ^ 53 + magicMan - q) ^ 2) ∧
      100 * ((2 ^ 52 + 2 * q + r) * (2 ^ 53 + magicMan - q) ^ 2) ≤ 107 * 2 ^ 159 := by
  constructor
  · exact le_cubic_r (by decide) hr0
      (le_cubic (lo := magicMan + 1) (hi := 2 ^ 51 - 1) (by decide) hq0 hq1 (by decide)
        (by unfold magicMan at *; omega) (by decide) (by decide))
  · exact cubic_r_le (by decide) hr0 hr1
      (cubic_le (by decide) (by unfold magicMan at *; omega) (by decide))

theorem caseC_bounds {q r : Int} (hq0 : 0 ≤ q) (hq1 : q ≤ 2 ^ 51 - 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    233 * 2 ^ 158 ≤ 250 * ((2 ^ 52 + 2 * q + r) * (2 ^ 52 + 2 ^ 51 + magicMan - q) ^ 2) ∧
      100 * ((2 ^ 52 + 2 * q + r) * (2 ^ 52 + 2 ^ 51 + magicMan - q) ^ 2) ≤ 107 * 2 ^ 158 := by
  constructor
  · exact le_cubic_r (by decide) hr0
      (le_cubic (lo := 0) (hi := 2 ^ 51 - 1) (by decide) hq0 hq1 (by decide)
        (by unfold magicMan at *; omega) (by decide) (by decide))
  · exact cubic_r_le (by decide) hr0 hr1
      (cubic_le (by decide) (by unfold magicMan at *; omega) (by decide))

/-! ### Natural-number versions

Here `X = 2^52 + m` is the full mantissa of the input (`m < 2^52` its mantissa field) and `Y` the
full mantissa of the guess, given by `Y + m / 2 = 2^52 + Mm` etc. -/

theorem caseA_bounds_nat {X Y m : Nat} (hm : m < 2 ^ 52) (hq : m / 2 ≤ 0x6EB50C7B537A9)
    (hX : X = 2 ^ 52 + m) (hY : Y + m / 2 = 2 ^ 52 + 0x6EB50C7B537A9) :
    233 * 2 ^ 157 ≤ 250 * (X * Y ^ 2) ∧ 100 * (X * Y ^ 2) ≤ 107 * 2 ^ 157 := by
  have h := caseA_bounds (q := ((m / 2 : Nat) : Int)) (r := ((m % 2 : Nat) : Int))
    (by omega) (by unfold magicMan; omega) (by omega) (by omega)
  have hX' : (X : Int) = 2 ^ 52 + 2 * ((m / 2 : Nat) : Int) + ((m % 2 : Nat) : Int) := by omega
  have hY' : (Y : Int) = 2 ^ 52 + magicMan - ((m / 2 : Nat) : Int) := by unfold magicMan; omega
  rw [← hX', ← hY'] at h
  have hc : ((X * Y ^ 2 : Nat) : Int) = (X : Int) * (Y : Int) ^ 2 := by
    simp only [Int.natCast_mul, Int.natCast_pow]
  omega

theorem caseB_bounds_nat {X Y m : Nat} (hm : m < 2 ^ 52) (hq : 0x6EB50C7B537A9 < m / 2)
    (hX : X = 2 ^ 52 + m) (hY : Y + m / 2 = 2 ^ 53 + 0x6EB50C7B537A9) :
    233 * 2 ^ 159 ≤ 250 * (X * Y ^ 2) ∧ 100 * (X * Y ^ 2) ≤ 107 * 2 ^ 159 := by
  have h := caseB_bounds (q := ((m / 2 : Nat) : Int)) (r := ((m % 2 : Nat) : Int))
    (by unfold magicMan; omega) (by omega) (by omega) (by omega)
  have hX' : (X : Int) = 2 ^ 52 + 2 * ((m / 2 : Nat) : Int) + ((m % 2 : Nat) : Int) := by omega
  have hY' : (Y : Int) = 2 ^ 53 + magicMan - ((m / 2 : Nat) : Int) := by unfold magicMan; omega
  rw [← hX', ← hY'] at h
  have hc : ((X * Y ^ 2 : Nat) : Int) = (X : Int) * (Y : Int) ^ 2 := by
    simp only [Int.natCast_mul, Int.natCast_pow]
  omega

theorem caseC_bounds_nat {X Y m : Nat} (hm : m < 2 ^ 52)
    (hX : X = 2 ^ 52 + m) (hY : Y + m / 2 = 2 ^ 52 + 2 ^ 51 + 0x6EB50C7B537A9) :
    233 * 2 ^ 158 ≤ 250 * (X * Y ^ 2) ∧ 100 * (X * Y ^ 2) ≤ 107 * 2 ^ 158 := by
  have h := caseC_bounds (q := ((m / 2 : Nat) : Int)) (r := ((m % 2 : Nat) : Int))
    (by omega) (by omega) (by omega) (by omega)
  have hX' : (X : Int) = 2 ^ 52 + 2 * ((m / 2 : Nat) : Int) + ((m % 2 : Nat) : Int) := by omega
  have hY' : (Y : Int) = 2 ^ 52 + 2 ^ 51 + magicMan - ((m / 2 : Nat) : Int) := by
    unfold magicMan; omega
  rw [← hX', ← hY'] at h
  have hc : ((X * Y ^ 2 : Nat) : Int) = (X : Int) * (Y : Int) ^ 2 := by
    simp only [Int.natCast_mul, Int.natCast_pow]
  omega

end InvSqrt
