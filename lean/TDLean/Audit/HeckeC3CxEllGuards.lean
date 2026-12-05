/-
  TDLean.Audit.HeckeC3CxEllGuards -- axiom guards for route C step C3-8, unconditional `X(σv) = −X(v)`
  (`HeckeC3CxEll`, with `Cx.ellCM`). Separate from `HeckeC3CxGuards`: `CxEllCM` and `HeckeC3Norm` cannot be
  imported together (`Cx.cmW` clash).
-/
import TDLean.Millennium.HeckeC3CxEll

open TDLean.Millennium.HeckeC3Cx

/-- info: 'TDLean.Millennium.HeckeC3Cx.ellX_sig_v_uncond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ellX_sig_v_uncond

/-- info: 'TDLean.Millennium.HeckeC3Cx.hXsig_of_ell_uncond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hXsig_of_ell_uncond
