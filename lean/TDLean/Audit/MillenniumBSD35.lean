/-
  TDLean.Audit.MillenniumBSD35 -- axiom guards for **Iskra's theorem** (choice-free descent):
  * `Millennium/BSDkRecip`: quadratic reciprocity `(q/p) = −(p/q)` for distinct primes
    `p ≡ q ≡ 3 (mod 4)` (`legP_recip3`), by the Gauss sum in `ℤ[C_q]` and Frobenius;
  * `Millennium/BSDkGenocchi`: for `Iskra ps` (primes `≡ 3 mod 8`, `(p_j/p_i) = −1` for `j < i`),
    no right triangle has area `∏ ps · □` (`triK`), and the integer projective points of
    `Y²Z = X³ − n²XZ²`, `n = ∏ ps`, are the 2-torsion points (`curve_pointsK`).
-/
import TDLean.Millennium.BSDkGenocchi

/-- info: 'TDLean.Millennium.BSD.CF.legP_recip3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.legP_recip3

/-- info: 'TDLean.Millennium.BSD.CF.powP_leg3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.powP_leg3

/-- info: 'TDLean.Millennium.BSD.CF.pow_GP3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.pow_GP3

/-- info: 'TDLean.Millennium.BSD.CF.up_of_iskra' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.up_of_iskra

/-- info: 'TDLean.Millennium.BSD.CF.nodup_of_iskra' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.nodup_of_iskra

/-- info: 'TDLean.Millennium.BSD.CF.legK_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.legK_one

/-- info: 'TDLean.Millennium.BSD.CF.sq_dvd_twoK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sq_dvd_twoK

/-- info: 'TDLean.Millennium.BSD.CF.pivotK' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.pivotK

/-- info: 'TDLean.Millennium.BSD.CF.split4K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.split4K

/-- info: 'TDLean.Millennium.BSD.CF.primK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.primK

/-- info: 'TDLean.Millennium.BSD.CF.triK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.triK

/-- info: 'TDLean.Millennium.BSD.CF.curve_Y_zeroK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.curve_Y_zeroK

/-- info: 'TDLean.Millennium.BSD.CF.curve_pointsK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.curve_pointsK
