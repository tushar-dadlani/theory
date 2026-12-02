/-
  TDLean.Audit.MillenniumV2 -- axiom guards for **the class-number side of `v₂(S_p) = 4`** (`Millennium/ClassNoBC1-4`:
  `h(−4p)` by reduced forms, its parity for every prime `p ≡ 1 (4)`, Barrucand–Cohn for `p < 20000` by kernel check)
  and **the conditional chain** `C1 ⟹ v₂(S_p) = 4 ⟹ Λ_p(1) ≠ 0` (`Millennium/BSDpV2Chain`).
-/
import TDLean.Millennium.BSDpV2Chain

/-- info: 'TDLean.Millennium.ClassNo.classNo_four_p_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.classNo_four_p_even

/-- info: 'TDLean.Millennium.ClassNo.bc_of_chk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.bc_of_chk

/-- info: 'TDLean.Millennium.ClassNo.rangeOk_20000' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.rangeOk_20000

/-- info: 'TDLean.Millennium.ClassNo.bc_lt_20000' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.bc_lt_20000

/-- info: 'TDLean.Millennium.ClassNo.four_dvd_lt_20000' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.four_dvd_lt_20000

/-- info: 'TDLean.Millennium.BSD.V2.S_mod32_of_C1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.V2.S_mod32_of_C1

/-- info: 'TDLean.Millennium.BSD.V2.LamP_one_ne_of_C1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.V2.LamP_one_ne_of_C1

/-- info: 'TDLean.Millennium.BSD.V2.LamP_one_ne_of_C1_lt20000' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.V2.LamP_one_ne_of_C1_lt20000
