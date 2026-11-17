/-
  TDLean.Audit.ConstructiveWave846 -- axiom guards for: Laplace determinants of polynomial matrices; adjacency, darts and the non-backtracking matrix of a graph (zpDet, gBm, charPoly, ibDet, iBDet); Move 9

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZDet

/-! ### W846

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ldRow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ldRow

/-- info: 'TDLean.Constructive.Cx.ldet' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ldet

/-- info: 'TDLean.Constructive.Cx.zpDet' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpDet

/-- info: 'TDLean.Constructive.Cx.zdC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zdC

/-- info: 'TDLean.Constructive.Cx.zdL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zdL

/-- info: 'TDLean.Constructive.Cx.gAdj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gAdj

/-- info: 'TDLean.Constructive.Cx.gDarts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gDarts

/-- info: 'TDLean.Constructive.Cx.gBm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gBm

/-- info: 'TDLean.Constructive.Cx.charM' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.charM

/-- info: 'TDLean.Constructive.Cx.ibM' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ibM

/-- info: 'TDLean.Constructive.Cx.iBM' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.iBM

/-- info: 'TDLean.Constructive.Cx.charPoly' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.charPoly

/-- info: 'TDLean.Constructive.Cx.ibDet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ibDet

/-- info: 'TDLean.Constructive.Cx.iBDet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.iBDet

/-- info: 'TDLean.Constructive.Cx.gK4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gK4

/-- info: 'TDLean.Constructive.Cx.k4_char' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_char
