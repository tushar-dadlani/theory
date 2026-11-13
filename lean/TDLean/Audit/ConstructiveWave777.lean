/-
  TDLean.Audit.ConstructiveWave777 -- axiom guards for: The derivative of `(s − 1) ζ(s)` on a rectangle, from the Taylor expansion of a tile (W760). `‖G − P‖ ≤ ztErr4`
  for the Taylor polynomial `P` with exact coefficients (`Cx.ztile_err4`), the coefficients in the boxes of the
  expansion (`Cx.g4cf_box`); Horner's rule for `P′` on boxes (`Cx.hornDB_spec`); Cauchy's estimate for the total
  `G` (`Cx.Gz_deriv_err`); **`G′(x) ∈ hornDB + errB` on a rectangle** (`Cx.ztileD_box`); the error bound from the
  rectangle check in the upper half plane and, for a real centre, across the real axis by reflection
  (`Cx.gz_err_up`, `Cx.gz_err_sym`, `Cx.g4cf_real`); **`ζ′/ζ = G′/G − 1/(s − 1)`** (`Cx.zlogd_split`).
  Tools: no expansion is instantiated and no value of `ζ′/ζ` is certified here; `RQ515` and `TQ515` of W775 are
  still hypotheses; not progress on the Riemann hypothesis

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaTileD

/-! ### W777

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.err_of_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.err_of_split

/-- info: 'TDLean.Constructive.Cx.zetaG_err4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaG_err4

/-- info: 'TDLean.Constructive.Cx.ztile_err4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztile_err4

/-- info: 'TDLean.Constructive.Cx.g4cf_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g4cf_box

/-- info: 'TDLean.Constructive.Cx.plist' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plist

/-- info: 'TDLean.Constructive.Cx.peval_plist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_plist

/-- info: 'TDLean.Constructive.Cx.hornDB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hornDB

/-- info: 'TDLean.Constructive.Cx.inZB_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inZB_zero

/-- info: 'TDLean.Constructive.Cx.hornDB_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hornDB_spec

/-- info: 'TDLean.Constructive.Cx.dbR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbR

/-- info: 'TDLean.Constructive.Cx.dbR_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbR_nonneg

/-- info: 'TDLean.Constructive.Cx.db_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.db_near

/-- info: 'TDLean.Constructive.Cx.near_rect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.near_rect

/-- info: 'TDLean.Constructive.Cx.reg_of_rect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.reg_of_rect

/-- info: 'TDLean.Constructive.Cx.apart1_of_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.apart1_of_re

/-- info: 'TDLean.Constructive.Cx.apart1_of_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.apart1_of_im

/-- info: 'TDLean.Constructive.Cx.cqc_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cqc_real

/-- info: 'TDLean.Constructive.Cx.mulc_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mulc_real

/-- info: 'TDLean.Constructive.Cx.tcf_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tcf_real

/-- info: 'TDLean.Constructive.Cx.hcf_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hcf_real

/-- info: 'TDLean.Constructive.Cx.qsh_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsh_real

/-- info: 'TDLean.Constructive.Cx.qcf_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qcf_real

/-- info: 'TDLean.Constructive.Cx.gcf_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gcf_real

/-- info: 'TDLean.Constructive.Cx.t2cf_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.t2cf_real

/-- info: 'TDLean.Constructive.Cx.t3cf_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.t3cf_real

/-- info: 'TDLean.Constructive.Cx.g4cf_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g4cf_real

/-- info: 'TDLean.Constructive.Cx.ztile_err4_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztile_err4_low

/-- info: 'TDLean.Constructive.Cx.Gz_deriv_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gz_deriv_err

/-- info: 'TDLean.Constructive.Cx.gz_err_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gz_err_up

/-- info: 'TDLean.Constructive.Cx.gz_err_sym' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gz_err_sym

/-- info: 'TDLean.Constructive.Cx.ztileD_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztileD_box

/-- info: 'TDLean.Constructive.Cx.zl_inv_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zl_inv_alg

/-- info: 'TDLean.Constructive.Cx.zl_main_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zl_main_alg

/-- info: 'TDLean.Constructive.Cx.zl_clean_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zl_clean_alg

/-- info: 'TDLean.Constructive.Cx.zlogd_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zlogd_split
