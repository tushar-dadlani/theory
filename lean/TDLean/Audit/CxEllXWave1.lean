/-
  TDLean.Audit.CxEllXWave1 -- axiom guards for C3-5 (`CxEllX`, `CxEllX2`, `CxEllX3`, `CxEllDup`): the
  lemniscatic function `X = (θ₃/θ₁)²(π·)` as numerator/denominator, the theta squares, the strong
  duplication law, periodicity/evenness, `X(v₀) = 0`, `ε = 1`, ID2/ID3 (from the explicit θ-side
  hypotheses `Cx.EllCM`, `Cx.EllDist`), the homogeneous doubling recursion and the orbit closure
  `Φ_k(X(w)) = 0` -- exactly `[propext, Quot.sound]`.

  A separate module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEllX3
import TDLean.Constructive.CxEllDup

/-! Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ellXN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellXN

/-- info: 'TDLean.Constructive.Cx.ellXD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellXD

/-- info: 'TDLean.Constructive.Cx.EllCM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EllCM

/-- info: 'TDLean.Constructive.Cx.EllDist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EllDist

/-- info: 'TDLean.Constructive.Cx.ellHN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellHN

/-- info: 'TDLean.Constructive.Cx.ellHD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellHD

/-- info: 'TDLean.Constructive.Cx.ellTq3_hRR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellTq3_hRR

/-- info: 'TDLean.Constructive.Cx.ellTq2_hRR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellTq2_hRR

/-- info: 'TDLean.Constructive.Cx.elx_sq2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.elx_sq2

/-- info: 'TDLean.Constructive.Cx.elx_sq4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.elx_sq4

/-- info: 'TDLean.Constructive.Cx.elx_d3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.elx_d3

/-- info: 'TDLean.Constructive.Cx.elx_d2'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.elx_d2'

/-- info: 'TDLean.Constructive.Cx.elx_G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.elx_G

/-- info: 'TDLean.Constructive.Cx.elx_eps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.elx_eps

/-- info: 'TDLean.Constructive.Cx.elx_SQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.elx_SQ

/-- info: 'TDLean.Constructive.Cx.elx_c34' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.elx_c34

/-- info: 'TDLean.Constructive.Cx.elx_dupN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.elx_dupN

/-- info: 'TDLean.Constructive.Cx.elx_dupD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.elx_dupD

/-- info: 'TDLean.Constructive.Cx.ellX_dupN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellX_dupN

/-- info: 'TDLean.Constructive.Cx.ellX_dupD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellX_dupD

/-- info: 'TDLean.Constructive.Cx.ellX_dup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellX_dup

/-- info: 'TDLean.Constructive.Cx.ellXEq_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellXEq_symm

/-- info: 'TDLean.Constructive.Cx.ellXEq_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellXEq_trans

/-- info: 'TDLean.Constructive.Cx.ellXEq_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellXEq_neg

/-- info: 'TDLean.Constructive.Cx.ellXEq_add1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellXEq_add1

/-- info: 'TDLean.Constructive.Cx.ellXEq_addI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellXEq_addI

/-- info: 'TDLean.Constructive.Cx.ellXEq_lat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellXEq_lat

/-- info: 'TDLean.Constructive.Cx.ellX2pow_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellX2pow_eq

/-- info: 'TDLean.Constructive.Cx.ellX_close_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellX_close_pos

/-- info: 'TDLean.Constructive.Cx.ellX_close_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellX_close_neg

/-- info: 'TDLean.Constructive.Cx.ellX_v0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellX_v0

/-- info: 'TDLean.Constructive.Cx.ellX_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellX_half

/-- info: 'TDLean.Constructive.Cx.ellX_v0law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellX_v0law

/-- info: 'TDLean.Constructive.Cx.ellX_ID2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellX_ID2

/-- info: 'TDLean.Constructive.Cx.ellX_ID2m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellX_ID2m

/-- info: 'TDLean.Constructive.Cx.ellX_ID2v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellX_ID2v

/-- info: 'TDLean.Constructive.Cx.ellX_ID3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellX_ID3

/-- info: 'TDLean.Constructive.Cx.ellX_ID3m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellX_ID3m

/-- info: 'TDLean.Constructive.Cx.ellX_ID3v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellX_ID3v

/-- info: 'TDLean.Constructive.Cx.ellX_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellX_rec

/-- info: 'TDLean.Constructive.Cx.ellPhi_hom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellPhi_hom

/-- info: 'TDLean.Constructive.Cx.ellHND_hom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellHND_hom

/-- info: 'TDLean.Constructive.Cx.ellPhi_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellPhi_val

/-- info: 'TDLean.Constructive.Cx.ellPhi_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellPhi_zero

/-- info: 'TDLean.Constructive.Cx.ellPhi_rev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellPhi_rev

/-- info: 'TDLean.Constructive.Cx.ellX_orbit_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellX_orbit_v

/-- info: 'TDLean.Constructive.Cx.ellX_step_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellX_step_v

/-- info: 'TDLean.Constructive.Cx.ellX_per_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellX_per_v
