/-
  TDLean.Audit.ConstructiveWave931 -- axiom guards for: the spectral weights equal the hat weight and its cosine multiple at every point (ent_div4, spH_S0_eq, spH_S1_eq, admF_eq); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSpecHatDiv

/-! ### W931

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.shDich' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shDich

/-- info: 'TDLean.Constructive.Cx.sh_apart_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sh_apart_mul

/-- info: 'TDLean.Constructive.Cx.sh_apart4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sh_apart4

/-- info: 'TDLean.Constructive.Cx.shB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shB

/-- info: 'TDLean.Constructive.Cx.shC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shC

/-- info: 'TDLean.Constructive.Cx.shQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shQ

/-- info: 'TDLean.Constructive.Cx.sh_dnorm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sh_dnorm

/-- info: 'TDLean.Constructive.Cx.sh_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sh_half

/-- info: 'TDLean.Constructive.Cx.sh_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sh_off

/-- info: 'TDLean.Constructive.Cx.sh_ball0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sh_ball0

/-- info: 'TDLean.Constructive.Cx.sh_ball1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sh_ball1

/-- info: 'TDLean.Constructive.Cx.sh_dist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sh_dist

/-- info: 'TDLean.Constructive.Cx.sh_tri' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sh_tri

/-- info: 'TDLean.Constructive.Cx.ent_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ent_ext

/-- info: 'TDLean.Constructive.Cx.ent_div4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ent_div4

/-- info: 'TDLean.Constructive.Cx.cosP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cosP

/-- info: 'TDLean.Constructive.Cx.cosEnt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cosEnt

/-- info: 'TDLean.Constructive.Cx.sh_paE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sh_paE

/-- info: 'TDLean.Constructive.Cx.cosP_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cosP_eqv

/-- info: 'TDLean.Constructive.Cx.cosHEnt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cosHEnt

/-- info: 'TDLean.Constructive.Cx.sh_z4_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sh_z4_alg

/-- info: 'TDLean.Constructive.Cx.spH_S1_cos4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spH_S1_cos4

/-- info: 'TDLean.Constructive.Cx.spH_S0_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spH_S0_div

/-- info: 'TDLean.Constructive.Cx.spH_S1_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spH_S1_div

/-- info: 'TDLean.Constructive.Cx.spH_S0_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spH_S0_eq

/-- info: 'TDLean.Constructive.Cx.spH_S1_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spH_S1_eq

/-- info: 'TDLean.Constructive.Cx.sh_lin_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sh_lin_alg

/-- info: 'TDLean.Constructive.Cx.admF_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.admF_eq

/-- info: 'TDLean.Constructive.Cx.admF_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.admF_div

/-- info: 'TDLean.Constructive.Cx.adW_admF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.adW_admF

/-- info: 'TDLean.Constructive.Cx.sumW_cong' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumW_cong
