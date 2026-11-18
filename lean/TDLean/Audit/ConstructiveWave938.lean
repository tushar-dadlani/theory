/-
  TDLean.Audit.ConstructiveWave938 -- axiom guards for: the dual-certificate form of Weil s functional (wb_main, wb_pos); Move 11

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilFourierB

/-! ### W938

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.WbX' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WbX

/-- info: 'TDLean.Constructive.Cx.wb_absp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wb_absp

/-- info: 'TDLean.Constructive.Cx.wb_hb' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wb_hb

/-- info: 'TDLean.Constructive.Cx.wbT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbT

/-- info: 'TDLean.Constructive.Cx.wbT_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbT_loc

/-- info: 'TDLean.Constructive.Cx.wbT_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbT_dec

/-- info: 'TDLean.Constructive.Cx.wbT_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbT_int

/-- info: 'TDLean.Constructive.Cx.wbW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbW

/-- info: 'TDLean.Constructive.Cx.wbW_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbW_loc

/-- info: 'TDLean.Constructive.Cx.wbW_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbW_dec

/-- info: 'TDLean.Constructive.Cx.wbW_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbW_int

/-- info: 'TDLean.Constructive.Cx.wb_absh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wb_absh

/-- info: 'TDLean.Constructive.Cx.wb_farh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wb_farh

/-- info: 'TDLean.Constructive.Cx.wbP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbP

/-- info: 'TDLean.Constructive.Cx.wbP_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbP_loc

/-- info: 'TDLean.Constructive.Cx.wbP_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbP_dec

/-- info: 'TDLean.Constructive.Cx.wbP_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbP_int

/-- info: 'TDLean.Constructive.Cx.wbXa' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbXa

/-- info: 'TDLean.Constructive.Cx.wbXa_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbXa_loc

/-- info: 'TDLean.Constructive.Cx.wbXa_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbXa_dec

/-- info: 'TDLean.Constructive.Cx.wbXa_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbXa_int

/-- info: 'TDLean.Constructive.Cx.wbX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbX

/-- info: 'TDLean.Constructive.Cx.wbX_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbX_loc

/-- info: 'TDLean.Constructive.Cx.wbX_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbX_dec

/-- info: 'TDLean.Constructive.Cx.wbX_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbX_int

/-- info: 'TDLean.Constructive.Cx.wbc0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbc0

/-- info: 'TDLean.Constructive.Cx.wbF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbF

/-- info: 'TDLean.Constructive.Cx.wbF_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbF_loc

/-- info: 'TDLean.Constructive.Cx.wbF_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbF_dec

/-- info: 'TDLean.Constructive.Cx.wbF_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbF_int

/-- info: 'TDLean.Constructive.Cx.wb_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wb_main

/-- info: 'TDLean.Constructive.Cx.wtW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wtW

/-- info: 'TDLean.Constructive.Cx.wtX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wtX

/-- info: 'TDLean.Constructive.Cx.wbWt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbWt

/-- info: 'TDLean.Constructive.Cx.wtW_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wtW_pt

/-- info: 'TDLean.Constructive.Cx.wtX_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wtX_pt

/-- info: 'TDLean.Constructive.Cx.wbF_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbF_pt

/-- info: 'TDLean.Constructive.Cx.wb_hpt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wb_hpt

/-- info: 'TDLean.Constructive.Cx.wb_int_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wb_int_gen

/-- info: 'TDLean.Constructive.Cx.wb_int_eps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wb_int_eps

/-- info: 'TDLean.Constructive.Cx.wb_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wb_pos
