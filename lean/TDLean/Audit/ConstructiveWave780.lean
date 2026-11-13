/-
  TDLean.Audit.ConstructiveWave780 -- axiom guards for: The two conditions `RQ515` and `TQ515` of W775 proved from certificates, and `N′ = 21` for `ξ′` at height
  51.5 without hypotheses: `Cx.ldRe_515` (`Re ξ′/ξ(1 + iy) ≥ 1/64` for `0 ≤ y ≤ 103/4`, 35 merged segments),
  `Cx.ldIm_515` (`Im ξ′/ξ(x + 103i/4) ≥ 1/64` for `1/4 ≤ x ≤ 1`, 2 merged segments), **`Cx.rq515`**,
  **`Cx.tq515`**, **`Cx.bdqd515`** (the Rolle box conditions for `ξ` on `r₅₁₅`: the first instance of the
  hypothesis of `Cx.rolle_box`), **`Cx.xid_count515U`** (the winding number of `ξ′` round `∂r₅₁₅` is `2πi·21`,
  `N′ = N + 1`), `Cx.cdXid515U` (count data for `ξ′`), `Cx.rolle_515U`, `Cx.xid_deficit515U` (deficit 2).
  Certificates: 37 expansions of `(s − 1) ζ(s)`, 110 leaves, about 3029 kernel calls (generated modules
  `CxZExpDL_*`, `CxZExpL_*`, `CxXiLd_*`, guarded here through `Cx.ldRe_515` and `Cx.ldIm_515`).
  One rectangle of bounded height, containing zeros of `ξ` already known to be on the line (W581); nothing above
  51.5, nothing about `ζ′` left of the line; not progress on the Riemann hypothesis

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRolle515U

/-! ### W780

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ldRe_515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ldRe_515

/-- info: 'TDLean.Constructive.Cx.ldIm_515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ldIm_515

/-- info: 'TDLean.Constructive.Cx.rq515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rq515

/-- info: 'TDLean.Constructive.Cx.tq515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tq515

/-- info: 'TDLean.Constructive.Cx.bdqd515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bdqd515

/-- info: 'TDLean.Constructive.Cx.xid_count515U' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid_count515U

/-- info: 'TDLean.Constructive.Cx.cdXid515U' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cdXid515U

/-- info: 'TDLean.Constructive.Cx.rolle_515U' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rolle_515U

/-- info: 'TDLean.Constructive.Cx.xid_deficit515U' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid_deficit515U
