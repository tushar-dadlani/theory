# Plan: RH to height 308 on PureReal (no axioms)

Target: pure counterparts of `Cx.rh_upto_308T`, `Cx.count_exact_W308` (Constructive/CxRH308).

## How the closure was computed (2026-11-07)
Importing the whole CxRH308 closure maps more than 8 GB of oleans, so `import` fails under the cap.
`plan/rd.lean` reads each of the 1,736 closure oleans with `readModuleData`, writes every TDLean constant and the
TDLean constants it uses (`plan/edges.txt`, 520,600 constants, 99 s), and frees each region. `plan/new308.txt` lists
every declaration in the closure of the two 308 theorems that is not in the closure of `rh_upto_15`/`rho15_simple`
(the closure already ported to PureReal, H1–H145).

- Closure of the 308 theorems: 364,888 declarations. RH-15 closure: 22,690. Shared: 4,811. **New: 360,077.**
- New declarations sit in 914 modules: **656 certificate modules (353,925 decls)** and **258 analytic modules
  (6,152 decls)**. List in dependency order, with new/total counts and a P when PureReal already ports part of the
  module: `plan/ana308.txt`.

## Analytic stages (in order; sizes are new declarations)
1. **Argument and winding core, ~1,250.** Arctan/ArctanTan, CxXiSym, CxArgMul/ArgPrin/ArgRatio, CxExpLog (P),
   CxPoly/CxRoot, the Kneser selection (CxKnSel, CxKnDesc, CxKnData, CxKneser), CxFTA/FTA2/Factor, CxWinding,
   CxRectCIF, CxWindPt/WindVal/WindPoly, root bounds/separation, CxWindF, Rouché, Jensen, CxArgSeg.
2. **Right half-plane ζ and EM sharp, ~650.** CxXiGamma, CxRightHalf/RightRegion, CxZetaRight, CxEMTaylor, EMBound,
   EMTerm*, EMTail, EMAgree, EMSharp, EMTay, CxZetaBox, CxZetaCert, CxZetaSeg. The pure tower already has its own EM ζ and
   piece checker (F1–F11, ZCert/ZCertN); port the Constructive statements onto it rather than duplicating it.
3. **Stirling, phase and Z-sign certificates, ~400.** CxStirSharp, CxStirAll, CxStirPhase, CxPhaseCert, CxHardyFin,
   CxZSign, CxGamAll, CxStirConst(1000).
4. **Counting by winding of ξ, ~450.** CxCountLog/Sides/515, CxWindNonneg, CxDivZero, CxWindLin/Iter/Moment,
   CxMomentZero/Exact, CxXiFirst, CxCountSym, CxTuringList, CxCritClose, CxPolyMoment.
5. **Riemann–Siegel, ~850.** CxRSBox, CxRSRotate, CxThetaCx, CxRSTheta(Holo), CxRSRot, CxIdentThm, CxThetaCFE,
   CxZPtGen, CxThetaArc, CxRSVert, CxRSGam(Rot), CxRSSeries, CxRSTerm, CxThetaRS, CxRSTail, CxRSDisk, CxRSCert,
   CxRSAngle, CxRadiusDeriv.
6. **Turing bound, ~1,700.** CxDerivIQ, digamma and EF bits, CxZetaFarDecay, CxQuadEnc, CxXiLowWide, CxGamFac,
   CxXiSplit, CxGamRight/Left/Bot/Mom, CxSideLog/IBP, CxRgtWeight(L)/Fold, CxThetaIBP, CxMomSand/Partial,
   CxTuringFarN/Alg/Inst/Partial/Cert/Dom/Gam/UC, CxTuringZRe(308/344), **CxSide308 (359), CxSide344 (345),
   CxFar308 (124), CxFar344 (123)**.
7. **Assembly, ~1,400.** Zero lists CxZeroList50/100/200/235/308 (112/225/568/235/68, semi-generated from the
   certificates), CxRH51, CxZeroT100/235/344, CxTheta344, CxTuring100, CxRH308.

## Certificate families to regenerate (pure generators, Z-pair numerators, blocks of about 200 checks)
| Family | Modules | Decls | What it certifies | Pure status |
|---|---|---|---|---|
| CxZetaSeg308P* | 54 | 68,327 | Re ζ(σ+308i) ≥ ½ on [½, 33/16] (bottom side) | **done** (ZE308P0–53, PZLine308, F11) |
| CxZetaSeg308fP* | 10 | 12,645 | the same on [33/16, 37/16] | to do (F11 generator) |
| CxZetaSeg344P* | 52 | 73,652 | Re ζ(σ+344i) ≥ ½ (top side) | to do (F11 generator at t = 344) |
| CxZetaSeg344fP* | 10 | 14,084 | the same, σ ≥ 33/16 | to do |
| CxZetaHalf* | 198 | 116,040 | ζ(½+it) boxes at the listed heights (zero lists up to 235) | to do; needs the stage-2/3 checkers |
| CxPhaseHalf* | 198 | 1,920 | phase brackets at the same heights | to do |
| CxRSH* | 132 | 67,253 | Riemann–Siegel sign of Ξ at heights in [235, 344] | to do; needs stage 5 |

## Risks
- **Kernel time.** A pure EM piece at 308 took about 7 minutes (F11), so the 72 remaining EM pieces are about 8–9 h.
  The CxZetaHalf/CxRSH families are about 183k checks; at 0.5–3 s per check, about 25–150 h serial. Feasible only as a
  multi-day background loop (one compile at a time).
- **8 GB cap.** CxSide308/344 and CxFar308/344 carry the constant-ledger constants (Kz ≈ 3.3·10¹⁸ and others); closed
  R.bound constants must become `@[irreducible] def` plus equation lemmas. CxDivZero (132) and CxWindNonneg (65) use
  heavy real algebra (pring timeouts are likely: use generic lemmas). Every big `decide +kernel` must be split per item
  (lesson from tabC0_ok).
- **Duplicated EM machinery.** Stage 2 must bridge Constructive's CxZetaBox/CxZetaCert interface onto pure ZCertN
  rather than port a second EM.
- **Scale.** About 6,150 analytic declarations is roughly the size of the whole RH-15 port (6,261).

## Status (2026-11-13)

Committed through H249 (`b9b8a77`, 2026-11-09); the port is paused. About 121 of the 258 analytic modules (3,420 of
6,152 declarations) are ported. The `PZH*` certificate family (200 files) is generated and compiles, but is not yet
committed or guarded. Stage-by-stage status and the proposed order of the remaining work: `docs/rh_status.md`,
section 8 and move 3 of section 10. The progress notes below stop at H148.

## Progress (2026-11-07, porting agent)
- H146 `CTrig308` (W186): sin/cos shifted by π, period 2π, `C.cis`, Euler, `C.cexp_I_mul`. 8 decls, 5 s.
- H147 `CHoloBase308` (W187): `C.bk3`, `C.neg_abs_le`, `C.uci_mul`, `C.deriv_lip_dep`. 7 decls, 7 s.
- H148 `CWindKern` (W188): the truncated kernel of CxWinding (`C.dsq`, `C.wK`, `C.kern`, `C.kern_mul`,
  `C.kern_eq_inv` via `invA`, `C.PBox`, `C.wK_bd`, `C.sq_sub_le`, `C.wK_lip`, `C.prod_lip`, `C.kL`, `C.kern_lip`,
  `C.kern_ucs`, `R.invC0_respects`). 22 decls, 9 s.
- Next in order: rest of CxWinding (sides of the square, arcF, winding_square, two_arctan_one), then CxRectCIF,
  CxWindF (HoloR, windI_int — needs a rounding `Q.rnd` without Int division lemmas, and the cos lower bounds behind
  `exp_one_int`), CxWindPt/WindVal/WindPoly, Rouché.
- Pitfall: an `RE.eqvQ` whose right side must unify with a projection like `(z + -w).re` inside a larger term timed out
  at 2,000,000 heartbeats; stating it as a `have` with the explicit type fixes it (8 s).
- Pitfall: `QP.qcheck` does not handle `.abs`; use `RE.eqv [] … fun _ => (show Q.Eqv (Q.abs 0) 0 by decide)`.
- Pure names differ: `R.ofQ_mulE` (not `R.ofQ_mul`), `C.R.neg_neg_eqv` (in namespace C), `Q.ofNat_mul_invSucc_le`,
  `invA`/`mul_invA` for the constructive `inv … ⟨c, h⟩`, `R.mul_invC` for `R.mul_invC0`.
