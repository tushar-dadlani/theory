/-
  TDLean.Audit.HeckeC3CxWGuards -- axiom guards for route C step C3-8, world W (`HeckeC3CxW`: `ℤ[i]`-periodicity
  of `H`, `OrbShape` from C3-6's `ell_ORB` at the torsion labels). Separate file: `CxEllID4b` (imports
  `CxEllWr`, `CxEllCM`) cannot be imported next to `HeckeC3Norm` or `CxEllOrbit`.
-/
import TDLean.Millennium.HeckeC3CxW

open TDLean.Millennium.HeckeC3Cx

/-- info: 'TDLean.Millennium.HeckeC3Cx.lgm_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lgm_eqv

/-- info: 'TDLean.Millennium.HeckeC3Cx.la_lat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms la_lat

/-- info: 'TDLean.Millennium.HeckeC3Cx.Hs_shiftR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hs_shiftR

/-- info: 'TDLean.Millennium.HeckeC3Cx.Hs_shiftI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hs_shiftI

/-- info: 'TDLean.Millennium.HeckeC3Cx.Hs_shiftR'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hs_shiftR'

/-- info: 'TDLean.Millennium.HeckeC3Cx.Hs_shiftI'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hs_shiftI'

/-- info: 'TDLean.Millennium.HeckeC3Cx.Hs_lat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hs_lat

/-- info: 'TDLean.Millennium.HeckeC3Cx.XD_inv_mulI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XD_inv_mulI

/-- info: 'TDLean.Millennium.HeckeC3Cx.z2_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms z2_shift

/-- info: 'TDLean.Millennium.HeckeC3Cx.HvW_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HvW_eq

/-- info: 'TDLean.Millennium.HeckeC3Cx.orbShape_W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms orbShape_W
