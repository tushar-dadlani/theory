/-
  TDLean.Audit.HeckeC3CxEllGuards -- axiom guards for route C step C3-8, world O (`HeckeC3CxEll`: C3-7's
  orbits at the torsion labels, `TorData`, unconditional `hXσ`). Separate file: `CxEllOrbit` (imports
  `CxEllCM`, `CxEllDup`) cannot be imported next to `HeckeC3Norm` or `CxEllID4b`.
-/
import TDLean.Millennium.HeckeC3CxEll

open TDLean.Millennium.HeckeC3Cx

/-- info: 'TDLean.Millennium.HeckeC3Cx.ellX_sig_v_uncond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ellX_sig_v_uncond

/-- info: 'TDLean.Millennium.HeckeC3Cx.hXsig_of_tor_uncond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hXsig_of_tor_uncond

/-- info: 'TDLean.Millennium.HeckeC3Cx.ofCxInv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ofCxInv

/-- info: 'TDLean.Millennium.HeckeC3Cx.mk_apq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mk_apq

/-- info: 'TDLean.Millennium.HeckeC3Cx.wpt_apz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wpt_apz

/-- info: 'TDLean.Millennium.HeckeC3Cx.lab_ndvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lab_ndvd

/-- info: 'TDLean.Millennium.HeckeC3Cx.ndvd_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ndvd_one

/-- info: 'TDLean.Millennium.HeckeC3Cx.torOrbit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms torOrbit

/-- info: 'TDLean.Millennium.HeckeC3Cx.torDX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms torDX

/-- info: 'TDLean.Millennium.HeckeC3Cx.torData' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms torData

/-- info: 'TDLean.Millennium.HeckeC3Cx.hXsig_torOrbit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hXsig_torOrbit
