/-
  TDLean.Audit.ConstructiveWave863 -- axiom guards for: the pointwise split of ξ′/ξ on the right edge into pole, log π, digamma and −2ζ′/ζ terms (xi_split, wFh_split); Move 7 stage 3

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilSplit

/-! ### W863

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ws_XiP_bds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ws_XiP_bds

/-- info: 'TDLean.Constructive.Cx.ws_Xid_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ws_Xid_strip

/-- info: 'TDLean.Constructive.Cx.ws1_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ws1_alg

/-- info: 'TDLean.Constructive.Cx.ws2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ws2_alg

/-- info: 'TDLean.Constructive.Cx.ws3_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ws3_alg

/-- info: 'TDLean.Constructive.Cx.ws4_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ws4_alg

/-- info: 'TDLean.Constructive.Cx.ws_xi_inv_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ws_xi_inv_strip

/-- info: 'TDLean.Constructive.Cx.ws_xi_logd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ws_xi_logd

/-- info: 'TDLean.Constructive.Cx.ws_aZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ws_aZ

/-- info: 'TDLean.Constructive.Cx.wsz1_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsz1_alg

/-- info: 'TDLean.Constructive.Cx.wsz2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsz2_alg

/-- info: 'TDLean.Constructive.Cx.wsz3_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsz3_alg

/-- info: 'TDLean.Constructive.Cx.ws_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ws_div

/-- info: 'TDLean.Constructive.Cx.zlogd_lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zlogd_lam

/-- info: 'TDLean.Constructive.Cx.SE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SE

/-- info: 'TDLean.Constructive.Cx.ws_le_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ws_le_add

/-- info: 'TDLean.Constructive.Cx.norm_ofQ_le1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_ofQ_le1

/-- info: 'TDLean.Constructive.Cx.rE_fdq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rE_fdq

/-- info: 'TDLean.Constructive.Cx.rE_eq0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rE_eq0

/-- info: 'TDLean.Constructive.Cx.rE_fd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rE_fd

/-- info: 'TDLean.Constructive.Cx.rE_sh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rE_sh

/-- info: 'TDLean.Constructive.Cx.polE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.polE

/-- info: 'TDLean.Constructive.Cx.psiRE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiRE

/-- info: 'TDLean.Constructive.Cx.psiRE_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiRE_eqv

/-- info: 'TDLean.Constructive.Cx.lamE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamE

/-- info: 'TDLean.Constructive.Cx.splitE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.splitE

/-- info: 'TDLean.Constructive.Cx.wss_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wss_alg

/-- info: 'TDLean.Constructive.Cx.xi_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_split

/-- info: 'TDLean.Constructive.Cx.wFh_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wFh_split
