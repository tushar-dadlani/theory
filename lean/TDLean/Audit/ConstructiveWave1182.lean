/-
  TDLean.Audit.ConstructiveWave1182 -- axiom guards for: a zero-free half-plane from the absence of zeros right of σ (wcz_zfhpU); Move 18 Θ converse

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWinConvA

/-! ### W1182

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.WcNZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WcNZ

/-- info: 'TDLean.Constructive.Cx.wcz_local' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcz_local

/-- info: 'TDLean.Constructive.Cx.wcz_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcz_near

/-- info: 'TDLean.Constructive.Cx.wcz_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcz_row

/-- info: 'TDLean.Constructive.Cx.wcz_zfhpU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcz_zfhpU

/-- info: 'TDLean.Constructive.Cx.wcz_inv_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcz_inv_alg

/-- info: 'TDLean.Constructive.Cx.wcz_main_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcz_main_alg

/-- info: 'TDLean.Constructive.Cx.wcz_clean_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcz_clean_alg

/-- info: 'TDLean.Constructive.Cx.wc_zlogd_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_zlogd_split

/-- info: 'TDLean.Constructive.Cx.wc_half_pole_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_half_pole_alg

/-- info: 'TDLean.Constructive.Cx.wc_pinv_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_pinv_half

/-- info: 'TDLean.Constructive.Cx.wc_xg5_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_xg5_alg

/-- info: 'TDLean.Constructive.Cx.wc_aZ_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_aZ_of

/-- info: 'TDLean.Constructive.Cx.wc_xi_logd_G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_xi_logd_G
