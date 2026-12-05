/-
  TDLean.Audit.EllWpGuards -- axiom guards for C3-5, `℘ = ϖ_θ²·X` with `κ = 0` (`CxEllWp`).
-/
import TDLean.Constructive.CxEllWp

open TDLean.Constructive

/-- info: 'TDLean.Constructive.Cx.ewp_hsA_rate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ewp_hsA_rate

/-- info: 'TDLean.Constructive.Cx.ewp_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ewp_unique

/-- info: 'TDLean.Constructive.Cx.ewp_link' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ewp_link

/-- info: 'TDLean.Constructive.Cx.ewp_dlink' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ewp_dlink

/-- info: 'TDLean.Constructive.Cx.ewp_Z1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ewp_Z1

/-- info: 'TDLean.Constructive.Cx.ewp_wp_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ewp_wp_alg

/-- info: 'TDLean.Constructive.Cx.ell_wp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ell_wp

/-- info: 'TDLean.Constructive.Cx.ell_wp_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ell_wp_val
