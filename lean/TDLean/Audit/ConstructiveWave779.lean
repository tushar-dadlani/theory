/-
  TDLean.Audit.ConstructiveWave779 -- axiom guards for: The logarithmic derivative of `ξ` on a box, from one expansion of `(s − 1) ζ(s)`: with `G(s) = (s − 1) ζ(s)`,
  `ξ′/ξ(w) = 1/w + 1/(w − 1/2) − log π + ψ(w) + 2·(G′/G(2w) − 1/(2w − 1))` (`Cx.xi_logd_G`); a "root"
  (`Cx.XRoot`: one expansion with its term and coefficient checks and its error bound on a rectangle,
  `Cx.xroot_re`, `Cx.xroot_im`, `Cx.xroot_sym`), boxes of `G` and `G′` on a sub-rectangle (`Cx.xlG_spec`,
  `Cx.xlD_spec`), and the leaf criteria **`Cx.xi_leaf_re`** (`Re ξ′/ξ(w) ≥ 1/(e+1)` on a box under the rational
  check `Cx.xlReOK`) and **`Cx.xi_leaf_im`** (`Im ξ′/ξ(w) ≥ 1/(e+1)` under `Cx.xlImOK`); segments merge without
  a case split (`Cx.seg_merge`, `Cx.ldRe_leaf`, `Cx.ldIm_leaf`).
  Tools only: no instance here; `RQ515` and `TQ515` of W775 are still hypotheses; not progress on the Riemann
  hypothesis

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiLogdBox

/-! ### W779

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.half_pole_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.half_pole_alg

/-- info: 'TDLean.Constructive.Cx.pinv_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pinv_half

/-- info: 'TDLean.Constructive.Cx.xg5_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xg5_alg

/-- info: 'TDLean.Constructive.Cx.aZ_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.aZ_of

/-- info: 'TDLean.Constructive.Cx.xi_logd_G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_logd_G

/-- info: 'TDLean.Constructive.Cx.xlB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xlB

/-- info: 'TDLean.Constructive.Cx.xl_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xl_box

/-- info: 'TDLean.Constructive.Cx.xi_logd_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_logd_re

/-- info: 'TDLean.Constructive.Cx.xi_logd_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_logd_im

/-- info: 'TDLean.Constructive.Cx.le_add_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_add_q

/-- info: 'TDLean.Constructive.Cx.fd_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fd_re

/-- info: 'TDLean.Constructive.Cx.fd_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fd_im

/-- info: 'TDLean.Constructive.Cx.fd_re_sh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fd_re_sh

/-- info: 'TDLean.Constructive.Cx.fd_im_sh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fd_im_sh

/-- info: 'TDLean.Constructive.Cx.PsiRe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PsiRe

/-- info: 'TDLean.Constructive.Cx.PsiIm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PsiIm

/-- info: 'TDLean.Constructive.Cx.psiRe_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiRe_of

/-- info: 'TDLean.Constructive.Cx.psiIm_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiIm_of

/-- info: 'TDLean.Constructive.Cx.psiReOK_y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiReOK_y

/-- info: 'TDLean.Constructive.Cx.psiRe_y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiRe_y

/-- info: 'TDLean.Constructive.Cx.XRoot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.XRoot

/-- info: 'TDLean.Constructive.Cx.xrOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xrOK

/-- info: 'TDLean.Constructive.Cx.xrSymOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xrSymOK

/-- info: 'TDLean.Constructive.Cx.xroot_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xroot_re

/-- info: 'TDLean.Constructive.Cx.xroot_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xroot_im

/-- info: 'TDLean.Constructive.Cx.xroot_sym' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xroot_sym

/-- info: 'TDLean.Constructive.Cx.zbWide' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zbWide

/-- info: 'TDLean.Constructive.Cx.xlG' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xlG

/-- info: 'TDLean.Constructive.Cx.xlD' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xlD

/-- info: 'TDLean.Constructive.Cx.xlG_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xlG_spec

/-- info: 'TDLean.Constructive.Cx.xlD_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xlD_spec

/-- info: 'TDLean.Constructive.Cx.xlReOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xlReOK

/-- info: 'TDLean.Constructive.Cx.xlImOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xlImOK

/-- info: 'TDLean.Constructive.Cx.xi_leaf_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_leaf_re

/-- info: 'TDLean.Constructive.Cx.xi_leaf_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_leaf_im

/-- info: 'TDLean.Constructive.Cx.LdRe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LdRe

/-- info: 'TDLean.Constructive.Cx.LdIm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LdIm

/-- info: 'TDLean.Constructive.Cx.ldRe_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ldRe_stable

/-- info: 'TDLean.Constructive.Cx.ldIm_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ldIm_stable

/-- info: 'TDLean.Constructive.Cx.seg_merge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.seg_merge

/-- info: 'TDLean.Constructive.Cx.ldRe_leaf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ldRe_leaf

/-- info: 'TDLean.Constructive.Cx.ldIm_leaf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ldIm_leaf
