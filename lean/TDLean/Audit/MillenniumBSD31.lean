/-
  TDLean.Audit.MillenniumBSD31 -- axiom guards for the **composite twists `E_{pq} : y² = x³ − (pq)²x`**
  (`p ≠ q` primes `≡ 3 mod 8`):
  * `Millennium/BSDnGenocchi`: Genocchi's theorem for `pq` (no right triangle of area `pq·□`, so the
    rational points of `E_{pq}` are the 2-torsion points; `triPQ`, `curve_pointsPQ`), by descent, mod 8
    and the nonresidues `(−1/p) = (2/p) = −1`;
  * `Millennium/BSDnBirchSum`: Birch's sum `S_{pq} = Σ (a/pq) κ(4a/pq)` and the kernel check
    `S_{pq} ≡ 16 (mod 32)` (so `S_{pq} ≠ 0`) for every such `pq < 1000`.
-/
import TDLean.Millennium.BSDnGenocchi
import TDLean.Millennium.BSDnBirchSum

/-- info: 'TDLean.Millennium.BSD.CF.pq_mod8PQ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.pq_mod8PQ

/-- info: 'TDLean.Millennium.BSD.CF.kill8PQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.kill8PQ

/-- info: 'TDLean.Millennium.BSD.CF.nonresPQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.nonresPQ

/-- info: 'TDLean.Millennium.BSD.CF.sum_sqPQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sum_sqPQ

/-- info: 'TDLean.Millennium.BSD.CF.two_sqPQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.two_sqPQ

/-- info: 'TDLean.Millennium.BSD.CF.split4PQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.split4PQ

/-- info: 'TDLean.Millennium.BSD.CF.sq4_dvdPQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sq4_dvdPQ

/-- info: 'TDLean.Millennium.BSD.CF.sq_dvd_twoPQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sq_dvd_twoPQ

/-- info: 'TDLean.Millennium.BSD.CF.primPQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.primPQ

/-- info: 'TDLean.Millennium.BSD.CF.triPQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.triPQ

/-- info: 'TDLean.Millennium.BSD.CF.curve_Y_zeroPQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.curve_Y_zeroPQ

/-- info: 'TDLean.Millennium.BSD.CF.curve_pointsPQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.curve_pointsPQ

/-- info: 'TDLean.Millennium.BSD.KN.SN_samples' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.KN.SN_samples

/-- info: 'TDLean.Millennium.BSD.KN.SN_ok32_lt1000' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.KN.SN_ok32_lt1000

/-- info: 'TDLean.Millennium.BSD.KN.SN_ne_lt1000' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.KN.SN_ne_lt1000
