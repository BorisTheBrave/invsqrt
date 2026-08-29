import Mathlib.Tactic

/-!
# Bounds on the cubics `(2^52 + 2q + r)(B - q)²`

In each of the three parity/borrow cases, the exact value `x · y₀²` of the fast inverse square
root guess is `X · Y² / 2^s`, where `X = 2^52 + 2q + r` is the mantissa of the input (`q` its
upper 51 bits, `r ∈ {0, 1}` its lowest bit) and `Y = B - q` is the mantissa of the guess.
This file proves `233/250 ≤ X · Y² / 2^s ≤ 107/100` on the relevant range of `q`.

The polynomial `P(q) = (a + 2q)(B - q)²` is bounded by two algebraic identities:

* `cubic_stationary_identity`: `27 P(q) = (a + 2B)³ - (3q - (B - a))² (8B + a - 6q)`, so `P` is
  maximized at its stationary point `q = (B - a)/3`;
* `cubic_chord_identity`: `P` minus its chord over `[lo, hi]` is `(q - lo)(hi - q)(K - 2q)` with
  `K = 4B - a - 2(lo + hi)`, so on an interval where `P` is concave its minimum is at an endpoint.

## Main results

* `InvSqrt.cubic_case_bounds`: the generic bound, with all numeric side conditions as hypotheses.
* `InvSqrt.caseA_bounds_nat`, `caseB_bounds_nat`, `caseC_bounds_nat`: the three instances, stated
  over `ℚ` in the form needed by `Float.rsqrtGuess_spec`.
-/

namespace InvSqrt

/-! ### Generic certificates -/

theorem cubic_stationary_identity (a B q : ℤ) :
    27 * ((a + 2 * q) * (B - q) ^ 2) =
      (a + 2 * B) ^ 3 - (3 * q - (B - a)) ^ 2 * (8 * B + a - 6 * q) := by
  ring

theorem cubic_chord_identity (a B q lo hi : ℤ) :
    (hi - lo) * ((a + 2 * q) * (B - q) ^ 2) =
      (q - lo) * (hi - q) * (4 * B - a - 2 * (lo + hi) - 2 * q) * (hi - lo) +
        (a + 2 * lo) * (B - lo) ^ 2 * (hi - q) + (a + 2 * hi) * (B - hi) ^ 2 * (q - lo) := by
  ring

/-- Upper bound via the stationary point: `(a + 2q)(B - q)² ≤ (a + 2B)³ / 27` for
`6q ≤ 8B + a`. -/
theorem cubic_le {a B q : ℤ} (h6 : 6 * q ≤ 8 * B + a) :
    27 * ((a + 2 * q) * (B - q) ^ 2) ≤ (a + 2 * B) ^ 3 := by
  have := mul_nonneg (sq_nonneg (3 * q - (B - a))) (by omega : 0 ≤ 8 * B + a - 6 * q)
  linarith [cubic_stationary_identity a B q]

/-- Lower bound via concavity: on `[lo, hi]` with `2 hi ≤ 4B - a - 2(lo + hi)`, the cubic is at
least the smaller of its two endpoint values. -/
theorem le_cubic {D a B q lo hi L : ℤ} (hD : 0 ≤ D) (hlo : lo ≤ q) (hhi : q ≤ hi) (hlt : lo < hi)
    (hK : 2 * hi ≤ 4 * B - a - 2 * (lo + hi))
    (hPlo : L ≤ D * ((a + 2 * lo) * (B - lo) ^ 2)) (hPhi : L ≤ D * ((a + 2 * hi) * (B - hi) ^ 2)) :
    L ≤ D * ((a + 2 * q) * (B - q) ^ 2) := by
  have hchord := mul_nonneg hD (mul_nonneg (mul_nonneg (mul_nonneg (by omega : 0 ≤ q - lo)
    (by omega : 0 ≤ hi - q)) (by omega : 0 ≤ 4 * B - a - 2 * (lo + hi) - 2 * q))
    (by omega : 0 ≤ hi - lo))
  have h1 := mul_nonneg (sub_nonneg.2 hPlo) (by omega : 0 ≤ hi - q)
  have h2 := mul_nonneg (sub_nonneg.2 hPhi) (by omega : 0 ≤ q - lo)
  have : (hi - lo) * L ≤ (hi - lo) * (D * ((a + 2 * q) * (B - q) ^ 2)) := by
    nlinarith [cubic_chord_identity a B q lo hi]
  exact le_of_mul_le_mul_left this (by omega)

/-- **Generic case bound.** For `q ∈ [lo, hi]`, `r ∈ {0, 1}`, `X = 2^52 + 2q + r`, `Y = B - q`:
`233/250 ≤ X · Y² / 2^s ≤ 107/100`, given the numeric side conditions (concavity of the cubic on
the interval, its two endpoint values, and its value at the stationary point). -/
theorem cubic_case_bounds {B lo hi : ℤ} {s : ℕ} {q r : ℤ} (hq_lo : lo ≤ q) (hq_hi : q ≤ hi)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h_lt : lo < hi)
    (h_conc : 2 * hi ≤ 4 * B - 2 ^ 52 - 2 * (lo + hi)) (h_stat : 6 * hi ≤ 8 * B + 2 ^ 52 + 1)
    (h_end_lo : 233 * 2 ^ s ≤ 250 * ((2 ^ 52 + 2 * lo) * (B - lo) ^ 2))
    (h_end_hi : 233 * 2 ^ s ≤ 250 * ((2 ^ 52 + 2 * hi) * (B - hi) ^ 2))
    (h_max : 100 * (2 ^ 52 + 1 + 2 * B) ^ 3 ≤ 27 * (107 * 2 ^ s)) :
    233 * 2 ^ s ≤ 250 * ((2 ^ 52 + 2 * q + r) * (B - q) ^ 2) ∧
      100 * ((2 ^ 52 + 2 * q + r) * (B - q) ^ 2) ≤ 107 * 2 ^ s := by
  have hsq : 0 ≤ (B - q) ^ 2 := sq_nonneg _
  constructor
  · -- drop `r ≥ 0`, then use concavity
    have := le_cubic (D := 250) (a := 2 ^ 52) (by norm_num) hq_lo hq_hi h_lt h_conc h_end_lo
      h_end_hi
    nlinarith [mul_nonneg hr0 hsq]
  · -- bound `r ≤ 1`, then use the stationary point
    have := cubic_le (a := 2 ^ 52 + 1) (B := B) (q := q) (by omega)
    nlinarith [mul_nonneg (sub_nonneg.2 hr1) hsq]

/-! ### The three cases

Write the biased exponent of the input as `E` and its mantissa field as `m = 2q + r`.
The guess has bit pattern `0x5FE6EB50C7B537A9 - (E·2^52 + m) / 2 = (1534 - E/2)·2^52 + Mm - q`
up to a borrow, where `Mm = 0x6EB50C7B537A9` is the low 52 bits of the magic constant.

* Case A: `E` even, `q ≤ Mm` (no borrow): `Y = 2^52 + Mm - q`, `x·y₀² = X·Y²/2^157`.
* Case B: `E` even, `q > Mm` (borrow): `Y = 2^53 + Mm - q`, `x·y₀² = X·Y²/2^159`.
* Case C: `E` odd: `Y = 2^52 + 2^51 + Mm - q`, `x·y₀² = X·Y²/2^158`.

The natural-number statements take `X = 2^52 + m` (with `m < 2^52` the mantissa field) and
`Y + m / 2 = B`, and conclude over `ℚ`. -/

/-- Transport `cubic_case_bounds` from `ℤ` (with `q = m / 2`, `r = m % 2`) to a rational bound. -/
theorem cubic_case_bounds_nat {B : ℤ} {lo hi : ℤ} {s : ℕ} {X Y m : ℕ}
    (hq_lo : lo ≤ ((m / 2 : ℕ) : ℤ)) (hq_hi : ((m / 2 : ℕ) : ℤ) ≤ hi)
    (hX : X = 2 ^ 52 + m) (hY : (Y : ℤ) + ((m / 2 : ℕ) : ℤ) = B) (h_lt : lo < hi)
    (h_conc : 2 * hi ≤ 4 * B - 2 ^ 52 - 2 * (lo + hi)) (h_stat : 6 * hi ≤ 8 * B + 2 ^ 52 + 1)
    (h_end_lo : 233 * 2 ^ s ≤ 250 * ((2 ^ 52 + 2 * lo) * (B - lo) ^ 2))
    (h_end_hi : 233 * 2 ^ s ≤ 250 * ((2 ^ 52 + 2 * hi) * (B - hi) ^ 2))
    (h_max : 100 * (2 ^ 52 + 1 + 2 * B) ^ 3 ≤ 27 * (107 * 2 ^ s)) :
    (233 / 250 : ℚ) ≤ (X * Y ^ 2 : ℚ) / 2 ^ s ∧ (X * Y ^ 2 : ℚ) / 2 ^ s ≤ 107 / 100 := by
  have hX' : (X : ℤ) = 2 ^ 52 + 2 * ((m / 2 : ℕ) : ℤ) + ((m % 2 : ℕ) : ℤ) := by omega
  have hY' : (Y : ℤ) = B - ((m / 2 : ℕ) : ℤ) := by omega
  have h := cubic_case_bounds (r := ((m % 2 : ℕ) : ℤ)) hq_lo hq_hi (by omega) (by omega) h_lt
    h_conc h_stat h_end_lo h_end_hi h_max
  rw [← hX', ← hY'] at h
  obtain ⟨hlo, hhi⟩ := h
  have hlo' : (233 * 2 ^ s : ℚ) ≤ 250 * (X * Y ^ 2) := by exact_mod_cast hlo
  have hhi' : (100 * (X * Y ^ 2) : ℚ) ≤ 107 * 2 ^ s := by exact_mod_cast hhi
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- Case A (`E` even, no borrow). -/
theorem caseA_bounds_nat {X Y m : ℕ} (hq : m / 2 ≤ 0x6EB50C7B537A9)
    (hX : X = 2 ^ 52 + m) (hY : Y + m / 2 = 2 ^ 52 + 0x6EB50C7B537A9) :
    (233 / 250 : ℚ) ≤ (X * Y ^ 2 : ℚ) / 2 ^ 157 ∧ (X * Y ^ 2 : ℚ) / 2 ^ 157 ≤ 107 / 100 :=
  cubic_case_bounds_nat (B := 2 ^ 52 + 0x6EB50C7B537A9) (lo := 0) (hi := 0x6EB50C7B537A9)
    (by omega) (by omega) hX (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Case B (`E` even, borrow). -/
theorem caseB_bounds_nat {X Y m : ℕ} (hm : m < 2 ^ 52) (hq : 0x6EB50C7B537A9 < m / 2)
    (hX : X = 2 ^ 52 + m) (hY : Y + m / 2 = 2 ^ 53 + 0x6EB50C7B537A9) :
    (233 / 250 : ℚ) ≤ (X * Y ^ 2 : ℚ) / 2 ^ 159 ∧ (X * Y ^ 2 : ℚ) / 2 ^ 159 ≤ 107 / 100 :=
  cubic_case_bounds_nat (B := 2 ^ 53 + 0x6EB50C7B537A9) (lo := 0x6EB50C7B537A9 + 1)
    (hi := 2 ^ 51 - 1) (by omega) (by omega) hX (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Case C (`E` odd). -/
theorem caseC_bounds_nat {X Y m : ℕ} (hm : m < 2 ^ 52)
    (hX : X = 2 ^ 52 + m) (hY : Y + m / 2 = 2 ^ 52 + 2 ^ 51 + 0x6EB50C7B537A9) :
    (233 / 250 : ℚ) ≤ (X * Y ^ 2 : ℚ) / 2 ^ 158 ∧ (X * Y ^ 2 : ℚ) / 2 ^ 158 ≤ 107 / 100 :=
  cubic_case_bounds_nat (B := 2 ^ 52 + 2 ^ 51 + 0x6EB50C7B537A9) (lo := 0) (hi := 2 ^ 51 - 1)
    (by omega) (by omega) hX (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end InvSqrt
