import InvSqrt

/-!
# Comparator

Compares the fast inverse square root (guess, and after 1, 2, 3 Newton steps) against the
reference `1 / Float.sqrt x`, reporting the maximum relative error over a sweep of inputs,
and checks the proven bounds on the exact rational values.
-/

open Float

structure Stats where
  maxRelErr : Float := 0
  argmax : Float := 0
  count : Nat := 0
deriving Inhabited

def Stats.update (s : Stats) (x err : Float) : Stats :=
  if err > s.maxRelErr then { s with maxRelErr := err, argmax := x, count := s.count + 1 }
  else { s with count := s.count + 1 }

/-- Print a float compactly as `m·2^e` with `m ∈ [1, 2)`, plus its bit pattern. -/
def fmt (x : Float) : String :=
  let (m, e) := x.frExp
  let hex := String.ofList (Nat.toDigits 16 x.toBits.toNat)
  s!"{m * 2}·2^{e - 1} (0x{hex})"

def relErr (x y : Float) : Float :=
  let ref := 1.0 / x.sqrt
  ((y - ref) / ref).abs

/-- A simple xorshift64* generator for reproducible random bit patterns. -/
def xorshift (s : UInt64) : UInt64 :=
  let s := s ^^^ (s >>> 12)
  let s := s ^^^ (s <<< 25)
  let s := s ^^^ (s >>> 27)
  s * 0x2545F4914F6CDD1D

/-- Random positive normal doubles across the whole exponent range. -/
def randomPosNormal (seed : UInt64) : Float :=
  let bits := xorshift seed
  let exp := (bits >>> 52) % 2046 + 1     -- biased exponent in [1, 2046]
  let man := bits &&& 0xFFFFFFFFFFFFF
  Float.ofBits ((exp <<< 52) ||| man)

def sweep (n : Nat) : Array Stats := Id.run do
  let mut st : Array Stats := #[{}, {}, {}, {}]
  let mut seed : UInt64 := 0x9E3779B97F4A7C15
  for _ in [0:n] do
    seed := xorshift seed
    let x := randomPosNormal seed
    for k in [0:4] do
      st := st.set! k ((st[k]!).update x (relErr x (rsqrt x k)))
  return st

/-- Structured inputs: powers of two, their neighbours, and evenly spaced mantissas. -/
def structured : Array Float := Id.run do
  let mut xs : Array Float := #[]
  for e in [1:2046] do
    let base : UInt64 := (e.toUInt64 <<< 52)
    xs := xs.push (Float.ofBits base)
    xs := xs.push (Float.ofBits (base + 1))
    xs := xs.push (Float.ofBits (base + 0xFFFFFFFFFFFFF))
    xs := xs.push (Float.ofBits (base + 0x8000000000000))
  return xs

def checkExactBounds (x : Float) : Bool :=
  let y := (rsqrtGuess x).toRat
  let t := x.toRat * y ^ 2
  (233 / 250 : Rat) ≤ t && t ≤ 107 / 100

def main (args : List String) : IO UInt32 := do
  let n := (args.head? >>= String.toNat?).getD 1000000
  let magicHex := String.ofList (Nat.toDigits 16 rsqrtMagic.toNat)
  IO.println s!"fast inverse square root (binary64, magic 0x{magicHex})"
  IO.println s!"reference: 1 / Float.sqrt x; relative error |y/ref - 1|"
  IO.println s!"random sweep over {n} positive normal doubles:"
  let st := sweep n
  for k in [0:4] do
    let s := st[k]!
    IO.println s!"  {k} Newton step(s): max rel. error {s.maxRelErr}  (at x = {fmt s.argmax})"
  IO.println s!"structured sweep over {structured.size} inputs:"
  let mut st2 : Array Stats := #[{}, {}, {}, {}]
  let mut allOk := true
  for x in structured do
    for k in [0:4] do
      st2 := st2.set! k ((st2[k]!).update x (relErr x (rsqrt x k)))
    if !checkExactBounds x then
      allOk := false
      IO.println s!"  exact-bound check FAILED at x = {fmt x}"
  for k in [0:4] do
    let s := st2[k]!
    IO.println s!"  {k} Newton step(s): max rel. error {s.maxRelErr}  (at x = {fmt s.argmax})"
  IO.println s!"exact rational bound 233/250 ≤ x·y₀² ≤ 107/100 on structured inputs: \
    {if allOk then "ok" else "FAILED"}"
  IO.println "proven (Float.rsqrtGuess_spec): |y₀·√x - 1| < 0.035 for all positive normal x"
  IO.println "proven (Float.rsqrt_spec): |rsqrt x·√x - 1| < 0.002 for all positive normal x ≥ 2^-1021"
  return if allOk then 0 else 1
