/-
  TDLean.Audit.CxSplitHWave2 -- axiom guards for C3-3 (route C), part 2: the theta transformation at a real
  shift (CxThetaShift: `Cx.theta_shift`), `∂̄Hs = −π` and the holomorphy of `ζ_H = Hs + πz̄` off the lattice
  (CxSplitH3: `Cx.hsB_eq`, `Cx.zH_hasDeriv`), and the symmetries of `Hs`, `ζ_H` (CxSplitHSym) --
  exactly `[propext, Quot.sound]`.

  A separate module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSplitHSym

/-! Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.tsS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsS

/-- info: 'TDLean.Constructive.Cx.tsD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsD

/-- info: 'TDLean.Constructive.Cx.theta_shift_rat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_shift_rat

/-- info: 'TDLean.Constructive.Cx.tsS_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsS_lip

/-- info: 'TDLean.Constructive.Cx.tsD_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsD_lip

/-- info: 'TDLean.Constructive.Cx.theta_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_shift

/-- info: 'TDLean.Constructive.Cx.cgs_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cgs_split

/-- info: 'TDLean.Constructive.Cx.bzs_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bzs_single

/-- info: 'TDLean.Constructive.Cx.ls2_prod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ls2_prod

/-- info: 'TDLean.Constructive.Cx.gsBs_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gsBs_eq

/-- info: 'TDLean.Constructive.Cx.duBs_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.duBs_eq

/-- info: 'TDLean.Constructive.Cx.hsB_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hsB_eq

/-- info: 'TDLean.Constructive.Cx.zH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zH

/-- info: 'TDLean.Constructive.Cx.zH_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zH_rem

/-- info: 'TDLean.Constructive.Cx.hd_of_rem2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hd_of_rem2

/-- info: 'TDLean.Constructive.Cx.zH_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zH_hasDeriv

/-- info: 'TDLean.Constructive.Cx.ls2_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ls2_shift

/-- info: 'TDLean.Constructive.Cx.ls2_negidx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ls2_negidx

/-- info: 'TDLean.Constructive.Cx.ls2_rot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ls2_rot

/-- info: 'TDLean.Constructive.Cx.la_add1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.la_add1

/-- info: 'TDLean.Constructive.Cx.la_addI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.la_addI

/-- info: 'TDLean.Constructive.Cx.la_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.la_neg

/-- info: 'TDLean.Constructive.Cx.la_mulI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.la_mulI

/-- info: 'TDLean.Constructive.Cx.Hs_add1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hs_add1

/-- info: 'TDLean.Constructive.Cx.Hs_addI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hs_addI

/-- info: 'TDLean.Constructive.Cx.Hs_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hs_neg

/-- info: 'TDLean.Constructive.Cx.Hs_mulI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hs_mulI

/-- info: 'TDLean.Constructive.Cx.zH_add1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zH_add1

/-- info: 'TDLean.Constructive.Cx.zH_addI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zH_addI

/-- info: 'TDLean.Constructive.Cx.zH_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zH_neg

/-- info: 'TDLean.Constructive.Cx.zH_mulI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zH_mulI
