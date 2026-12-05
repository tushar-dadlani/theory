/-
  TDLean.Audit.HeckeC3CxBGuards -- axiom guards for route C, heH′ step S5 (docs/heH_scoping.md §5): the
  corrected torsion points `wB` (`HeckeC3CxB`), `TorDataB`/`orbShapeB_W` at `wB` (`HeckeC3CxBW`), and the
  conditional assembly `sixteen_dvd_birch_heH` (heH′ ⇒ `16 ∣ S_p`, `HeckeC3CxBFinal`).
-/
import TDLean.Millennium.HeckeC3CxBFinal

open TDLean.Millennium.HeckeC3Cx

/-- info: 'TDLean.Millennium.HeckeC3Cx.wbA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms wbA

/-- info: 'TDLean.Millennium.HeckeC3Cx.wbB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms wbB

/-- info: 'TDLean.Millennium.HeckeC3Cx.wB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wB

/-- info: 'TDLean.Millennium.HeckeC3Cx.dlB1_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dlB1_eq

/-- info: 'TDLean.Millennium.HeckeC3Cx.dlB2_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dlB2_eq

/-- info: 'TDLean.Millennium.HeckeC3Cx.wbA_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wbA_mul

/-- info: 'TDLean.Millennium.HeckeC3Cx.wbB_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wbB_mul

/-- info: 'TDLean.Millennium.HeckeC3Cx.wbA_mod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wbA_mod

/-- info: 'TDLean.Millennium.HeckeC3Cx.wbB_mod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wbB_mod

/-- info: 'TDLean.Millennium.HeckeC3Cx.dvd_of_dvd_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dvd_of_dvd_four

/-- info: 'TDLean.Millennium.HeckeC3Cx.wB_sig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wB_sig

/-- info: 'TDLean.Millennium.HeckeC3Cx.wB_sig2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wB_sig2

/-- info: 'TDLean.Millennium.HeckeC3Cx.wB_sig3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wB_sig3

/-- info: 'TDLean.Millennium.HeckeC3Cx.eqv_mulI_of_negI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eqv_mulI_of_negI

/-- info: 'TDLean.Millennium.HeckeC3Cx.wB_sig'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wB_sig'

/-- info: 'TDLean.Millennium.HeckeC3Cx.mk_quarter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mk_quarter

/-- info: 'TDLean.Millennium.HeckeC3Cx.wB_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wB_conj

/-- info: 'TDLean.Millennium.HeckeC3Cx.wB_apz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wB_apz

/-- info: 'TDLean.Millennium.HeckeC3Cx.wB_ndvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wB_ndvd

/-- info: 'TDLean.Millennium.HeckeC3Cx.TorDataB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TorDataB

/-- info: 'TDLean.Millennium.HeckeC3Cx.torOrbitB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms torOrbitB

/-- info: 'TDLean.Millennium.HeckeC3Cx.torDXB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms torDXB

/-- info: 'TDLean.Millennium.HeckeC3Cx.torOrbitB_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms torOrbitB_eq

/-- info: 'TDLean.Millennium.HeckeC3Cx.torDataB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms torDataB

/-- info: 'TDLean.Millennium.HeckeC3Cx.hXsigB_of_tor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hXsigB_of_tor

/-- info: 'TDLean.Millennium.HeckeC3Cx.hXsig_torOrbitB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hXsig_torOrbitB

/-- info: 'TDLean.Millennium.HeckeC3Cx.viB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms viB

/-- info: 'TDLean.Millennium.HeckeC3Cx.HvB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HvB

/-- info: 'TDLean.Millennium.HeckeC3Cx.HvB_wB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HvB_wB

/-- info: 'TDLean.Millennium.HeckeC3Cx.z2_lat_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms z2_lat_of

/-- info: 'TDLean.Millennium.HeckeC3Cx.orbShapeB_W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms orbShapeB_W

/-- info: 'TDLean.Millennium.HeckeC3Cx.viW_eqv_viB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms viW_eqv_viB

/-- info: 'TDLean.Millennium.HeckeC3Cx.heH_of_heHB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms heH_of_heHB

/-- info: 'TDLean.Millennium.HeckeC3Cx.per2_of_cast' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms per2_of_cast

/-- info: 'TDLean.Millennium.HeckeC3Cx.sixteen_dvd_birch_heH_per' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sixteen_dvd_birch_heH_per

/-- info: 'TDLean.Millennium.HeckeC3Cx.two_pow_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_pow_half

/-- info: 'TDLean.Millennium.HeckeC3Cx.two_pow_half_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_pow_half_eq

/-- info: 'TDLean.Millennium.HeckeC3Cx.sixteen_dvd_birch_heH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sixteen_dvd_birch_heH

/-- info: 'TDLean.Millennium.HeckeC3Cx.sixteen_dvd_birch_heH'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sixteen_dvd_birch_heH'
