/-
  TDLean.Audit.ConstructiveWave915 -- axiom guards for: the digamma term split for any admissible weight (gwPsi_split); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGWPsi

/-! ### W915

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gwsF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwsF

/-- info: 'TDLean.Constructive.Cx.gwsF_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwsF_loc

/-- info: 'TDLean.Constructive.Cx.gws_tpb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gws_tpb

/-- info: 'TDLean.Constructive.Cx.gws_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gws_sum

/-- info: 'TDLean.Constructive.Cx.gpsi_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gpsi_swap

/-- info: 'TDLean.Constructive.Cx.gpsiD_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gpsiD_loc

/-- info: 'TDLean.Constructive.Cx.gpsiD_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gpsiD_dec

/-- info: 'TDLean.Constructive.Cx.gpsi_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gpsi_pt

/-- info: 'TDLean.Constructive.Cx.gwPsi_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwPsi_split
