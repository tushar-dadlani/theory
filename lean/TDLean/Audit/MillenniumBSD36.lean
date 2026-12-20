/-
  TDLean.Audit.MillenniumBSD36 -- axiom guards for **BSD (rank part) for the even non-congruent families
  `E_{2p} : y² = x³ − (2p)²x` (`p ≡ 5 mod 8`) and `E_{2pq}` (`p ≠ q ≡ 5 mod 8`)**, choice-free layer:
  * `Millennium/BSDeGenocchi`, `BSDeGenocchiPQ`: the descents (Genocchi, Bastien): `curve_points2P`, `curve_points2PQ`;
  * `Millennium/BSDeCoeff`: `aₙ(W_{2m}) = χ₈(n)χ_m(n) aₙ(32a2)` (`aN_W2m`, `c2P_eq_aN`, `c2PQ_eq_aN`);
  * `Millennium/BSDeMellin1–3`: the continuation at a general scale `ScaleE` (`LamP_continuationE`);
  * `Constructive/CxBSDeFour1`, `Millennium/BSDeTheta1–2`: the self-dual lattice table `P2E`, the Poisson transform
    `LatG2N_transform`, the theta transformation at the scale `log M + (1/2) log 2` (`Phi2_feq`), and the entire
    continuation and functional equation of `L(E_{2p}, s)`, `L(E_{2pq}, s)` (`L_W2p_cf`, `L_W2pq_cf`);
  * `Millennium/BSDeZeroCx2`, `BSDeBirch1–2`: `I(1) = P(0)`, the twist identity mod `8m` (`gauss8m_xy`), Birch's formula
    with a shifted fold (`birchGs`), `birch2P`, `birch2PQ`, `LamE2P_one_apart`, `LamE2PQ_one_apart`;
  * `Millennium/BSDeCheck`: `S2P p ≡ 16 (mod 32)` and `S2PQ p q ≡ 64 (mod 128)` below the bound (kernel checks).
-/
import TDLean.Millennium.BSDeGenocchiPQ
import TDLean.Millennium.BSDeCheck2
import TDLean.Millennium.BSDeCheck3

/-- info: 'TDLean.Millennium.BSD.CF.curve_points2P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.curve_points2P

/-- info: 'TDLean.Millennium.BSD.CF.tri2P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.tri2P

/-- info: 'TDLean.Millennium.BSD.CF.triE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.triE

/-- info: 'TDLean.Millennium.BSD.CF.factorsE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.factorsE

/-- info: 'TDLean.Millennium.BSD.CF.descentE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.descentE

/-- info: 'TDLean.Millennium.BSD.CF.prim2P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.prim2P

/-- info: 'TDLean.Millennium.BSD.CF.curve_points2PQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.curve_points2PQ

/-- info: 'TDLean.Millennium.BSD.CF.tri2PQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.tri2PQ

/-- info: 'TDLean.Millennium.BSD.CF.prim2PQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.prim2PQ

/-- info: 'TDLean.Millennium.BSD.CF.quartE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.quartE

/-- info: 'TDLean.Millennium.BSD.CF.quartCaseE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.quartCaseE

/-- info: 'TDLean.Millennium.BSD.CF.aN_W2m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.aN_W2m

/-- info: 'TDLean.Millennium.BSD.CF.aN_W2p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.aN_W2p

/-- info: 'TDLean.Millennium.BSD.CF.aN_W2pq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.aN_W2pq

/-- info: 'TDLean.Millennium.BSD.CF.c2P_eq_aN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.c2P_eq_aN

/-- info: 'TDLean.Millennium.BSD.CF.c2PQ_eq_aN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.c2PQ_eq_aN

/-- info: 'TDLean.Millennium.BSD.CF.chi8_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.chi8_mul

/-- info: 'TDLean.Millennium.BSD.CF.leg_two_chi8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.leg_two_chi8

/-- info: 'TDLean.Millennium.BSD.MCx.LamP_continuationE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamP_continuationE

/-- info: 'TDLean.Millennium.BSD.MCx.mellinPE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.mellinPE

/-- info: 'TDLean.Millennium.BSD.MCx.foldPE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.foldPE

/-- info: 'TDLean.Millennium.BSD.MCx.IvCP_holoE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvCP_holoE

/-- info: 'TDLean.Millennium.BSD.MCx.Phi2_feq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Phi2_feq

/-- info: 'TDLean.Millennium.BSD.MCx.LatDual2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LatDual2

/-- info: 'TDLean.Millennium.BSD.MCx.Phi_lat2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Phi_lat2

/-- info: 'TDLean.Millennium.BSD.MCx.feq_const2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.feq_const2

/-- info: 'TDLean.Millennium.BSD.MCx.c2P_eq_L' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.c2P_eq_L

/-- info: 'TDLean.Millennium.BSD.MCx.c2PQ_eq_L' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.c2PQ_eq_L

/-- info: 'TDLean.Millennium.BSD.MCx.LatPoisson2P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LatPoisson2P

/-- info: 'TDLean.Millennium.BSD.MCx.LatPoisson2PQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LatPoisson2PQ

/-- info: 'TDLean.Millennium.BSD.MCx.ThetaFE2P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.ThetaFE2P

/-- info: 'TDLean.Millennium.BSD.MCx.ThetaFE2PQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.ThetaFE2PQ

/-- info: 'TDLean.Millennium.BSD.MCx.L_W2p_cf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.L_W2p_cf

/-- info: 'TDLean.Millennium.BSD.MCx.L_W2pq_cf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.L_W2pq_cf

/-- info: 'TDLean.Millennium.BSD.MCx.IvCP_one_PZE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvCP_one_PZE

/-- info: 'TDLean.Millennium.BSD.MCx.PZ_smallPE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.PZ_smallPE

/-- info: 'TDLean.Millennium.BSD.MCx.gauss8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.gauss8

/-- info: 'TDLean.Millennium.BSD.MCx.crt8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.crt8

/-- info: 'TDLean.Millennium.BSD.MCx.gauss8m_xy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.gauss8m_xy

/-- info: 'TDLean.Millennium.BSD.MCx.PZ41_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.PZ41_shift

/-- info: 'TDLean.Millennium.BSD.MCx.birchGs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.birchGs

/-- info: 'TDLean.Millennium.BSD.MCx.birch2Gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.birch2Gen

/-- info: 'TDLean.Millennium.BSD.MCx.gauss2P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.gauss2P

/-- info: 'TDLean.Millennium.BSD.MCx.gauss2PQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.gauss2PQ

/-- info: 'TDLean.Millennium.BSD.MCx.birch2P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.birch2P

/-- info: 'TDLean.Millennium.BSD.MCx.birch2PQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.birch2PQ

/-- info: 'TDLean.Millennium.BSD.MCx.LamE2P_one_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamE2P_one_apart

/-- info: 'TDLean.Millennium.BSD.MCx.LamE2PQ_one_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamE2PQ_one_apart

/-- info: 'TDLean.Millennium.BSD.MCx.S2P_5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.S2P_5

/-- info: 'TDLean.Millennium.BSD.MCx.ok2P_461' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.ok2P_461

/-- info: 'TDLean.Millennium.BSD.MCx.ok2PQ_13_37' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.ok2PQ_13_37

/-- info: 'TDLean.Constructive.Cx.LatG2N_transform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LatG2N_transform

/-- info: 'TDLean.Constructive.Cx.fourier2N' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fourier2N

/-- info: 'TDLean.Constructive.Cx.ptab2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ptab2
