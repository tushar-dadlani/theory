/-
  TDLean.Audit -- the enforced axiom roll-call.

  Each block below asserts, at build time, that a headline theorem sits at tier L1:
  axioms exactly `[propext, Classical.choice, Quot.sound]`, and in particular NOT
  `sorryAx`. `#guard_msgs` turns `#print axioms` from a printout into an assertion --
  strictly stronger than the Coq side's trailing `Print Assumptions`, which only prints.

  Because TDLean.lean imports this file last, a green `lake build TDLean` IS the audit.

  Add one block per headline as bricks land. See LEDGER.md section 2 for the tier table,
  and in particular for why tier L1 -- not "axiom-free" -- is the honest bar in Lean.
-/
import TDLean.Basic
import TDLean.MonoidAlgebra.ZMod.PrimeIsWithZero
import TDLean.MonoidAlgebra.Sym.SignType
import TDLean.MonoidAlgebra.PrimorialLimit
import TDLean.Newman.Region
import TDLean.Newman.Kernel
import TDLean.Newman.Contour
import TDLean.Newman.Winding
import TDLean.Newman.StarPrimitive
import TDLean.Newman.TruncCauchy
import TDLean.Newman.Laplace
import TDLean.Newman.Split
import TDLean.Newman.LeftLimit
import TDLean.Zeta.Basic
import TDLean.Zeta.Continuation
import TDLean.Zeta.Holo
import TDLean.Zeta.Telescope
import TDLean.Zeta.LogDeriv
import TDLean.Zeta.DirichletMul
import TDLean.Zeta.VonMangoldt
import TDLean.Zeta.Identity
import TDLean.Zeta.RayIdentity
import TDLean.Zeta.Conj
import TDLean.Zeta.CriticalLine
import TDLean.Zeta.Mertens
import TDLean.Zeta.LogDerivOrder
import TDLean.Zeta.NonVanishing
import TDLean.Zeta.PhiHolo
import TDLean.PNT.Chebyshev
import TDLean.PNT.Mellin
import TDLean.PNT.Substitution
import TDLean.PNT.NewmanInput
import TDLean.PNT.GNewman
import TDLean.PNT.Region
import TDLean.PNT.Tauberian
import TDLean.PNT.Squeeze
import TDLean.PNT.Transfer
import TDLean.PNT.PiCount
import TDLean.PNT.PrimeCountingAsymp
import TDLean.FE.Theta.Transform
import TDLean.FE.Mellin.Term
import TDLean.FE.Mellin.Completed
import TDLean.Operator.Ell2C
import TDLean.Operator.Number
import TDLean.Operator.Isometry
import TDLean.Operator.BCAlgebra
import TDLean.Operator.QModZ
import TDLean.Operator.Rep
import TDLean.Operator.RootSum
import TDLean.Newman.Tauberian
import TDLean.FE.Mellin.Split
import TDLean.FE.Mellin.FunctionalEquation
import TDLean.FE.Strip
import TDLean.FE.Holo
import TDLean.FE.Transfer
import TDLean.FE.Continuation
import TDLean.FE.Classical
import TDLean.FE.CriticalValue
import TDLean.FE.Xi
import TDLean.FE.Growth
import TDLean.FE.CriticalFormula
import TDLean.Numeric.Quadrature
-- Number theory -- the Rocq `number-theory/` directory, ported
import TDLean.NumberTheory.Symbols
import TDLean.NumberTheory.TwoFactorsAndAHalf
import TDLean.NumberTheory.PAdelicRing
import TDLean.NumberTheory.AdelicPadic
import TDLean.NumberTheory.ThreePadicSuff
import TDLean.NumberTheory.ArithGeometry
import TDLean.NumberTheory.AdelicCompleteness
import TDLean.NumberTheory.ExplainableAdelic
import TDLean.NumberTheory.AdelicFrobenius
import TDLean.NumberTheory.KroneckerBridge
import TDLean.NumberTheory.AxialPrimalityConjecture
import TDLean.NumberTheory.DiagonalPrimalityConjecture
import TDLean.NumberTheory.PrimeSelection
import TDLean.NumberTheory.DirectedAdic
import TDLean.NumberTheory.OddPadic
import TDLean.NumberTheory.PadicCollapse
import TDLean.NumberTheory.TriadicPrimes
import TDLean.NumberTheory.GaussianPrimesCorollary
-- Spectral theory -- `spectral-theory/` ported (first wave)
import TDLean.Spectral.AbelSummation
import TDLean.Spectral.BaselTrig
import TDLean.Spectral.BaselZeta12Poly
import TDLean.Spectral.BaselZeta14Poly
import TDLean.Spectral.BaselZeta16Poly
import TDLean.Spectral.BaselZeta18Poly
import TDLean.Spectral.BaselZeta20Poly
import TDLean.Spectral.BiView
import TDLean.Spectral.BitDensity
import TDLean.Spectral.CDeriv
import TDLean.Spectral.CDerivLine
import TDLean.Spectral.CDyadicBracket
import TDLean.Spectral.CGeomCauchy
import TDLean.Spectral.CHoloCalculus
import TDLean.Spectral.CImproperIntegral
import TDLean.Spectral.CIntegral2
import TDLean.Spectral.CPathIntegral
import TDLean.Spectral.CRealCv
import TDLean.Spectral.CSegCoV
import TDLean.Spectral.CSegInt
import TDLean.Spectral.CSeries
import TDLean.Spectral.CentralBinomialBound
import TDLean.Spectral.CertifiedPi
import TDLean.Spectral.CexpFull
import TDLean.Spectral.ChangeOfVariables
import TDLean.Spectral.CichonPoset
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.ComplexField
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.CoqReals
import TDLean.Spectral.DiracDiagonal
import TDLean.Spectral.DiracOnCategory
import TDLean.Spectral.DominatingModulus
import TDLean.Spectral.EigenSystem
import TDLean.Spectral.Ell2
import TDLean.Spectral.EulerFactorR
import TDLean.Spectral.EulerFormula
import TDLean.Spectral.ExpEnclosure
import TDLean.Spectral.FEInvolution
import TDLean.Spectral.FanoSelfAdjoint
import TDLean.Spectral.FordCircles
import TDLean.Spectral.FourierRL
import TDLean.Spectral.FourierSincCore
import TDLean.Spectral.FredholmDirac
import TDLean.Spectral.FreeDivMeet
import TDLean.Spectral.GammaFunction
import TDLean.Spectral.GammaGaussBounds
import TDLean.Spectral.GaussImproper
import TDLean.Spectral.GaussSqueeze
import TDLean.Spectral.GaussTaylor
import TDLean.Spectral.GaussianIntegers
import TDLean.Spectral.HagedornTransition
import TDLean.Spectral.Holomorphic
import TDLean.Spectral.HopfGroupAlgebra
import TDLean.Spectral.HopfGroupAlgebraGen
import TDLean.Spectral.HopfGroupTensor
import TDLean.Spectral.HyperbolaSplit
import TDLean.Spectral.ImproperCv1
import TDLean.Spectral.IntPoly
import TDLean.Spectral.IntervalArith
import TDLean.Spectral.JacobiTheta
import TDLean.Spectral.KappaInvariant
import TDLean.Spectral.KroneckerSelfAdjoint
import TDLean.Spectral.LadderDerivR
import TDLean.Spectral.LandauerBound
import TDLean.Spectral.LandauerBoundL
import TDLean.Spectral.LimSup
import TDLean.Spectral.LipCalc
import TDLean.Spectral.LnSeries
import TDLean.Spectral.LocalCoV
import TDLean.Spectral.NewmanTauber
import TDLean.Spectral.ObserverTriad
import TDLean.Spectral.PadicIntegers
import TDLean.Spectral.PolyRootsFp
import TDLean.Spectral.PrimonGas
import TDLean.Spectral.PrimorialSpectralTheory
import TDLean.Spectral.ProductFormula
import TDLean.Spectral.ProfiniteCRT
import TDLean.Spectral.ProfiniteInteger
import TDLean.Spectral.QPoly
import TDLean.Spectral.RAbelSum
import TDLean.Spectral.RLogPower
import TDLean.Spectral.RiemannInt
import TDLean.Spectral.RootsOfUnity
import TDLean.Spectral.RpowerZero
import TDLean.Spectral.SieveDensity
import TDLean.Spectral.SpectralAlgebra
import TDLean.Spectral.SpectralEvent
import TDLean.Spectral.SpectralPrism
import TDLean.Spectral.SpectralTripleRH
import TDLean.Spectral.SpectralTripleRH_closed
import TDLean.Spectral.StandingWave
import TDLean.Spectral.Totient
import TDLean.Spectral.TriadicSpectral
import TDLean.Spectral.UniformIntegralSwap
import TDLean.Spectral.VonMangoldtGlobal
import TDLean.Spectral.WallisIntegral
import TDLean.Spectral.WalshHadamard
import TDLean.Spectral.WalshHadamardHilbertQ
import TDLean.Spectral.WeylTerm
import TDLean.Spectral.ZetaConverge
-- Spectral theory -- wave 2 of `spectral-theory/` (files whose imports were all in wave 1)
import TDLean.Spectral.AlgebraicOrthogonality
import TDLean.Spectral.BaselCotPoly
import TDLean.Spectral.BerryKeating
import TDLean.Spectral.BiViewProduct
import TDLean.Spectral.BitCountContrast
import TDLean.Spectral.CAbelSummation
import TDLean.Spectral.CAbelTail
import TDLean.Spectral.CArgSeed
import TDLean.Spectral.CConjIntegral
import TDLean.Spectral.CContBounded
import TDLean.Spectral.CCutoff
import TDLean.Spectral.CDerivUnique
import TDLean.Spectral.CDyadicSum
import TDLean.Spectral.CExpKernel
import TDLean.Spectral.CGoodRadius
import TDLean.Spectral.CHorizMVT
import TDLean.Spectral.CHyperIter
import TDLean.Spectral.CInfProd
import TDLean.Spectral.CIntegral
import TDLean.Spectral.CNewmanKernel
import TDLean.Spectral.COmega
import TDLean.Spectral.CPathFTC
import TDLean.Spectral.CPolarDir
import TDLean.Spectral.CPowBase
import TDLean.Spectral.CPowMul
import TDLean.Spectral.CSeriesLin
import TDLean.Spectral.CSine
import TDLean.Spectral.CTriangle
import TDLean.Spectral.CWinding
import TDLean.Spectral.CZetaRegular2
import TDLean.Spectral.CZetaRegular4
import TDLean.Spectral.CexpRemainder
import TDLean.Spectral.Chebyshev
import TDLean.Spectral.ChebyshevPoly
import TDLean.Spectral.DirichletConv
import TDLean.Spectral.DirichletVonMangoldt
import TDLean.Spectral.Ell2Operator
import TDLean.Spectral.EulerProductR
import TDLean.Spectral.ExpBridge
import TDLean.Spectral.FourierRLcos
import TDLean.Spectral.FreeDivMeetIso
import TDLean.Spectral.GaussPeriodization
import TDLean.Spectral.GaussSubst
import TDLean.Spectral.GaussianDivision
import TDLean.Spectral.GroupLike
import TDLean.Spectral.HeatFlow
import TDLean.Spectral.HeatFlowQ
import TDLean.Spectral.ImproperCv0
import TDLean.Spectral.IntPolyDeriv
import TDLean.Spectral.IntervalArithFun
import TDLean.Spectral.IntervalAtan
import TDLean.Spectral.InvolutionQ
import TDLean.Spectral.JensenOrthogonality
import TDLean.Spectral.LadderOps
import TDLean.Spectral.LimInf
import TDLean.Spectral.LnConstants
import TDLean.Spectral.MidpointQuad
import TDLean.Spectral.MobiusReciprocal
import TDLean.Spectral.MobiusReciprocalR
import TDLean.Spectral.MonoidAlgebraZero
import TDLean.Spectral.NewmanArcML
import TDLean.Spectral.NewmanBlock
import TDLean.Spectral.NxnZero
import TDLean.Spectral.Padic
import TDLean.Spectral.PadicRing
import TDLean.Spectral.PadicUncountable
import TDLean.Spectral.PeriodShift
import TDLean.Spectral.PerronBound
import TDLean.Spectral.PoissonLHS
import TDLean.Spectral.PolyDiv
import TDLean.Spectral.PosetTopology
import TDLean.Spectral.PrimorialMonoidAlgebra
import TDLean.Spectral.PrimorialRiemann
import TDLean.Spectral.PrimorialTensorGen
import TDLean.Spectral.QPolyDeg
import TDLean.Spectral.QPolyDiv
import TDLean.Spectral.RSubQuad
import TDLean.Spectral.RecipSquareBound
import TDLean.Spectral.SqrtSumAsym
import TDLean.Spectral.StandingWaveSpectrum
import TDLean.Spectral.VonMangoldtR
import TDLean.Spectral.WallisProduct
import TDLean.Spectral.WalshSampling
import TDLean.Spectral.WalshUncertainty
import TDLean.Spectral.XSpaceIntegral
import TDLean.Spectral.ZetaConstructive
import TDLean.Spectral.ZetaContinuation
import TDLean.Spectral.ZmodPStar
-- Spectral theory -- wave 3 of `spectral-theory/`
import TDLean.Spectral.AdjProduct
import TDLean.Spectral.AdjRatioBreak
import TDLean.Spectral.BaselVieta
import TDLean.Spectral.BerryKeatingFree
import TDLean.Spectral.BerryKeatingM2
import TDLean.Spectral.CBaseDeriv
import TDLean.Spectral.CCircleBound
import TDLean.Spectral.CDescription
import TDLean.Spectral.CDyadicSum2
import TDLean.Spectral.CEisenstein
import TDLean.Spectral.CGoursatFTC
import TDLean.Spectral.CGoursatLin
import TDLean.Spectral.CGoursatML
import TDLean.Spectral.CInfProdUnif
import TDLean.Spectral.CMeanValue
import TDLean.Spectral.CPathLift
import TDLean.Spectral.CPolarPath
import TDLean.Spectral.CPower
import TDLean.Spectral.CPtcontPath
import TDLean.Spectral.CStripBound
import TDLean.Spectral.CTruncWind
import TDLean.Spectral.CWeierFactor
import TDLean.Spectral.CWindingCenter
import TDLean.Spectral.CZetaTerm
import TDLean.Spectral.CexpfDeriv
import TDLean.Spectral.ChainTower
import TDLean.Spectral.ChebyshevBound
import TDLean.Spectral.CompositeQuad
import TDLean.Spectral.ConstructivePi
import TDLean.Spectral.CycIndex
import TDLean.Spectral.Ell2Basis
import TDLean.Spectral.FiniteTopology
import TDLean.Spectral.GaussPeriodCoeff
import TDLean.Spectral.GaussPeriodicity
import TDLean.Spectral.GaussWallis
import TDLean.Spectral.GaussianGCD
import TDLean.Spectral.HopfPoly
import TDLean.Spectral.INFMonoid
import TDLean.Spectral.ImproperIntegral
import TDLean.Spectral.IntervalCos
import TDLean.Spectral.IntervalLn
import TDLean.Spectral.IntervalLnSeries
import TDLean.Spectral.LandauerQ
import TDLean.Spectral.LogBaseChange
import TDLean.Spectral.MassGapQ
import TDLean.Spectral.MellinElem
import TDLean.Spectral.PadicMetric
import TDLean.Spectral.PadicRingOpp
import TDLean.Spectral.PolyDivComp
import TDLean.Spectral.PolyMonic
import TDLean.Spectral.PrimeFactorizationN
import TDLean.Spectral.PrimorialEuler
import TDLean.Spectral.QPolyGcd
import TDLean.Spectral.QPolyMul
import TDLean.Spectral.RealMobius
import TDLean.Spectral.RiemannSumGeneral
import TDLean.Spectral.VonMangoldt
import TDLean.Spectral.WallisAsymptotics
import TDLean.Spectral.WalshHadamardHilbert
import TDLean.Spectral.Xn1Bezout
import TDLean.Spectral.ZmodMultCounterex
import TDLean.Spectral.ZmodMultMonoid
import TDLean.Spectral.ZmodOrder
-- Spectral theory -- wave 4 of `spectral-theory/`
import TDLean.Spectral.AdjBoolINF
import TDLean.Spectral.ArakelovDegree
import TDLean.Spectral.BaselZeta
import TDLean.Spectral.BaselZeta4
import TDLean.Spectral.BerryKeatingH
import TDLean.Spectral.CArgPath
import TDLean.Spectral.CBaseDeriv2
import TDLean.Spectral.CBaseDeriv3
import TDLean.Spectral.CDeriv2
import TDLean.Spectral.CEisensteinUnits
import TDLean.Spectral.CExpQuot
import TDLean.Spectral.CFTC
import TDLean.Spectral.CGoursatGeom
import TDLean.Spectral.CLeibniz
import TDLean.Spectral.CListSum
import TDLean.Spectral.CTaylor
import TDLean.Spectral.CZetaDeriv
import TDLean.Spectral.CZetaRegular
import TDLean.Spectral.ChebyshevPsiR
import TDLean.Spectral.ConstructiveSqrtPi
import TDLean.Spectral.Ell2Parseval
import TDLean.Spectral.EulerMaclaurin
import TDLean.Spectral.EulerReindex
import TDLean.Spectral.FusionKernel
import TDLean.Spectral.GaussChasles
import TDLean.Spectral.GaussPeriodSum
import TDLean.Spectral.GaussPeriodTotal
import TDLean.Spectral.GaussSqrtStep
import TDLean.Spectral.GaussUpperSubst
import TDLean.Spectral.GaussianIrreducible
import TDLean.Spectral.HarmonicSum
import TDLean.Spectral.HopfGrouplike
import TDLean.Spectral.INFProduct
import TDLean.Spectral.IntervalTrig
import TDLean.Spectral.InvLimit
import TDLean.Spectral.Involution
import TDLean.Spectral.LogHarmonic
import TDLean.Spectral.MellinTailBound
import TDLean.Spectral.MertensSecond
import TDLean.Spectral.MertensVonMangoldt
import TDLean.Spectral.MuLog
import TDLean.Spectral.ObserverSwap
import TDLean.Spectral.PolyDivQuot
import TDLean.Spectral.PosetMobiusFTC
import TDLean.Spectral.PrimeFactorizationExists
import TDLean.Spectral.PrimitiveRoot
import TDLean.Spectral.PrimorialEulerBound
import TDLean.Spectral.QPolyCoprime
import TDLean.Spectral.QPolyRoot
import TDLean.Spectral.RPowerTail
import TDLean.Spectral.RectWinding
import TDLean.Spectral.SelbergEndgame
import TDLean.Spectral.SimpsonQuad
import TDLean.Spectral.StirlingSharp
import TDLean.Spectral.Xn1Gcd
-- Spectral theory -- wave 5 of `spectral-theory/`
import TDLean.Spectral.BaselMaster
import TDLean.Spectral.BaselZeta6
import TDLean.Spectral.BerryKeatingRep
import TDLean.Spectral.CArgPathInt
import TDLean.Spectral.CEisensteinDiv
import TDLean.Spectral.CExpEntire
import TDLean.Spectral.CLaplace
import TDLean.Spectral.CTurnLock
import TDLean.Spectral.CWindingOffCenter
import TDLean.Spectral.CZetaRegular3
import TDLean.Spectral.CZetaTerm2
import TDLean.Spectral.Cyclotomic
import TDLean.Spectral.DirichletPeel
import TDLean.Spectral.Ell2Reconstruct
import TDLean.Spectral.Ell2VonMangoldt
import TDLean.Spectral.Ell2Zeta
import TDLean.Spectral.EuclidPrimes
import TDLean.Spectral.EulerMascheroni
import TDLean.Spectral.EulerProductZetaBound
import TDLean.Spectral.FEResidue
import TDLean.Spectral.FusionIntegral
import TDLean.Spectral.GaussPeriodInt
import TDLean.Spectral.GaussValue
import TDLean.Spectral.GaussianCoprime
import TDLean.Spectral.GaussianFactorization
import TDLean.Spectral.Landauer
import TDLean.Spectral.MertensTail
import TDLean.Spectral.ObserverSpectral
import TDLean.Spectral.PadicValuation
import TDLean.Spectral.PerronSeriesInt
import TDLean.Spectral.PiecewiseTransform
import TDLean.Spectral.PrimorialZeta
import TDLean.Spectral.ProductFTC
import TDLean.Spectral.ProductFormulaQ
import TDLean.Spectral.PsiRIntegrable
import TDLean.Spectral.QPolyPIT
import TDLean.Spectral.RemSpike
import TDLean.Spectral.SelbergSymmetry
import TDLean.Spectral.SumTwoSquares
import TDLean.Spectral.ZetaClosureBridge
import TDLean.Spectral.ZetaTrap
import TDLean.Spectral.ZmodUnitsCyclic
-- Spectral theory -- wave 6 of `spectral-theory/`
import TDLean.Spectral.ArchimedeanTower
import TDLean.Spectral.BandlimitedInterp
import TDLean.Spectral.BaselZeta8
import TDLean.Spectral.CCauchyAnalytic
import TDLean.Spectral.CCauchyCont
import TDLean.Spectral.CDerivCoeff
import TDLean.Spectral.CEisensteinGcd
import TDLean.Spectral.CIntegralD
import TDLean.Spectral.CLWeightAnti
import TDLean.Spectral.CZetaDeriv2
import TDLean.Spectral.CZetaDeriv4
import TDLean.Spectral.CZetaRegular5
import TDLean.Spectral.CellAdditivity
import TDLean.Spectral.DirichletVexpCoprime
import TDLean.Spectral.Ell2Fock
import TDLean.Spectral.Ell2MellinVM
import TDLean.Spectral.Ell2Primes
import TDLean.Spectral.Ell2Spectral
import TDLean.Spectral.Ell2ZetaConverge
import TDLean.Spectral.EulerProductZeta
import TDLean.Spectral.EulerReindexR
import TDLean.Spectral.FermatTwoSquares
import TDLean.Spectral.GammaConst
import TDLean.Spectral.GaussFull
import TDLean.Spectral.LegendreSymbol
import TDLean.Spectral.LocalGlobalCompat
import TDLean.Spectral.PrimorialWaveSieve
import TDLean.Spectral.ProductMobius
import TDLean.Spectral.ProfiniteBridge
import TDLean.Spectral.QPolyCoeffPIT
import TDLean.Spectral.SelbergRForm
import TDLean.Spectral.SelbergSum
import TDLean.Spectral.TauberianBlock
-- Spectral theory -- wave 7 of `spectral-theory/` (Selberg symmetry formula)
import TDLean.Spectral.ArchimedeanCompletion
import TDLean.Spectral.BaselZeta10
import TDLean.Spectral.CClampCont
import TDLean.Spectral.CDerivCoeffDom
import TDLean.Spectral.CEisensteinInert
import TDLean.Spectral.CEisensteinSplit
import TDLean.Spectral.CEisensteinUFD
import TDLean.Spectral.CGoursatAffine
import TDLean.Spectral.CHyperbolaSwap
import TDLean.Spectral.CIntegralDLin
import TDLean.Spectral.CZetaDeriv3
import TDLean.Spectral.CZetaDeriv5
import TDLean.Spectral.Ell2Basel
import TDLean.Spectral.Ell2Partition
import TDLean.Spectral.Ell2ZetaCont
import TDLean.Spectral.GaussLemma
import TDLean.Spectral.GaussPiValue
import TDLean.Spectral.LegendreMonoidHom
import TDLean.Spectral.MobiusMertens
import TDLean.Spectral.OrderPrimeMod
import TDLean.Spectral.PrimorialInfinity
import TDLean.Spectral.ProfiniteLimits
import TDLean.Spectral.QPolyDeriv
import TDLean.Spectral.ReciprocityCount
import TDLean.Spectral.Slog2Swap
import TDLean.Spectral.SumLogSq
import TDLean.Spectral.SumTwoSquaresConverse
import TDLean.Spectral.SymHyperbola
import TDLean.Spectral.WaveSieveSpectral
-- Spectral theory -- wave 8 of `spectral-theory/`
import TDLean.Spectral.ArchimedeanConcrete
import TDLean.Spectral.BaselZeta12
import TDLean.Spectral.CD3sGCKnot
import TDLean.Spectral.CEisensteinResidue
import TDLean.Spectral.CEisensteinUnique
import TDLean.Spectral.CFEChainCont
import TDLean.Spectral.CGoursat
import TDLean.Spectral.CZeta
import TDLean.Spectral.DirichletMod4
import TDLean.Spectral.EisensteinLemma
import TDLean.Spectral.Ell2Euler
import TDLean.Spectral.Ell2SpectralTriple
import TDLean.Spectral.EulerProductZetaCont
import TDLean.Spectral.GaussCauchy
import TDLean.Spectral.GaussDeriv
import TDLean.Spectral.GaussFourier
import TDLean.Spectral.JacobiMonoidHom
import TDLean.Spectral.LeibnizInterval
import TDLean.Spectral.QPolyEmbed
import TDLean.Spectral.QPolySqfree
import TDLean.Spectral.TwoSquaresFull
import TDLean.Spectral.WsumEval
-- Spectral theory -- wave 9 of `spectral-theory/`
import TDLean.Spectral.BaselZeta14
import TDLean.Spectral.CDirichlet
import TDLean.Spectral.CEisensteinFermat
import TDLean.Spectral.CEisensteinPrimary
import TDLean.Spectral.CGoursatConv
import TDLean.Spectral.CPrimitive
import TDLean.Spectral.CZetaHolo
import TDLean.Spectral.CZetaTerm3
import TDLean.Spectral.CauchyRectangle
import TDLean.Spectral.Ell2Symmetry
import TDLean.Spectral.FourierSincC1
import TDLean.Spectral.GaussDerivValue
import TDLean.Spectral.GaussPeriodDeriv
import TDLean.Spectral.GaussTransform
import TDLean.Spectral.GaussianPrimes
import TDLean.Spectral.LnPiPrimes
import TDLean.Spectral.QPolyTransfer
import TDLean.Spectral.QProd
import TDLean.Spectral.QuadraticReciprocity
import TDLean.Spectral.R2Count
import TDLean.Spectral.ZetaEM
import TDLean.Spectral.ZetaStripBound
-- Spectral theory -- wave 10 of `spectral-theory/` (Jacobi two-squares)
import TDLean.Spectral.BaselZeta16
import TDLean.Spectral.CCauchyFormula
import TDLean.Spectral.CEisensteinCubicMul
import TDLean.Spectral.CEisensteinRamified
import TDLean.Spectral.CPrimConv
import TDLean.Spectral.CZetaHolo2
import TDLean.Spectral.Ell2Chi4
import TDLean.Spectral.GaussLeibniz
import TDLean.Spectral.GaussPeriodDeriv2
import TDLean.Spectral.GaussScaledTail
import TDLean.Spectral.GaussianNormCount
import TDLean.Spectral.GaussianPrimePowerCount
import TDLean.Spectral.JacobiRHS
import TDLean.Spectral.QPolyProdDvd
import TDLean.Spectral.ZetaFn
import TDLean.Spectral.ZetaResidue
-- Spectral theory -- wave 11 of `spectral-theory/`
import TDLean.Spectral.BaselZeta18
import TDLean.Spectral.CDerivConst
import TDLean.Spectral.CEisensteinCubicSupp
import TDLean.Spectral.CGoursatExcept
import TDLean.Spectral.CSegFTCDisk
import TDLean.Spectral.CTruncDisk
import TDLean.Spectral.CUnifCont
import TDLean.Spectral.CZetaRegular6
import TDLean.Spectral.CyclotomicProd
import TDLean.Spectral.DirichletMult
import TDLean.Spectral.DirichletVexpSem
import TDLean.Spectral.GaussLeibnizCVU
import TDLean.Spectral.GaussPeriodLip
import TDLean.Spectral.R2PrimePower
import TDLean.Spectral.ZetaDeriv
import TDLean.Spectral.ZetaEMExt
import TDLean.Spectral.ZetaLogBound
import TDLean.Spectral.ZetaSquareConstructive
-- Spectral theory -- wave 12 of `spectral-theory/`
import TDLean.Spectral.BaselZeta20
import TDLean.Spectral.CCauchyInterior
import TDLean.Spectral.CEisensteinCubicConv
import TDLean.Spectral.CEisensteinCubicFun
import TDLean.Spectral.CHoloCcontC
import TDLean.Spectral.CPrimitiveDisk
import TDLean.Spectral.CTruncCauchy
import TDLean.Spectral.DirichletDivisor
import TDLean.Spectral.DirichletVonMangoldtGen
import TDLean.Spectral.FourierHadamard
import TDLean.Spectral.GaussSelfDual
import TDLean.Spectral.IntPolyDerivResp
import TDLean.Spectral.MobiusBound
import TDLean.Spectral.QPolyQuot
import TDLean.Spectral.R2PrimePowerSplit
import TDLean.Spectral.RPowerLogTail
import TDLean.Spectral.ZetaDerivBound
import TDLean.Spectral.ZetaMasterConstructive
-- Spectral theory -- wave 13 of `spectral-theory/`
import TDLean.Spectral.CEisensteinSum
import TDLean.Spectral.CGcutCont
import TDLean.Spectral.CIntfLinear
import TDLean.Spectral.CLogFExp
import TDLean.Spectral.CMeanValueDisk
import TDLean.Spectral.CPrimitiveEntire
import TDLean.Spectral.CycloOrthogonality
import TDLean.Spectral.DirichletPPow
import TDLean.Spectral.EulerProductConstructive
import TDLean.Spectral.FourierLocalizeGauss
import TDLean.Spectral.GaussScaledTransform
import TDLean.Spectral.MobiusOverD
import TDLean.Spectral.PrimeDivisorPhi
import TDLean.Spectral.R2Multiplicative
import TDLean.Spectral.RectWindingGen
import TDLean.Spectral.VonMangoldtReal
import TDLean.Spectral.ZetaDerivBoundExt
import TDLean.Spectral.ZetaLogBoundExt
import TDLean.Spectral.ZetaSquareAnalytic
-- Spectral theory -- wave 14 of `spectral-theory/`
import TDLean.Spectral.CArcWeight
import TDLean.Spectral.CDirichletExhaustion
import TDLean.Spectral.CDirichletTail
import TDLean.Spectral.CLogFExpEntire
import TDLean.Spectral.CRectWindingExt
import TDLean.Spectral.DFTInversion
import TDLean.Spectral.DirichletAP
import TDLean.Spectral.DirichletMaster
import TDLean.Spectral.DirichletZetaSquare
import TDLean.Spectral.GaussCoeffValue
import TDLean.Spectral.LambdaConv
import TDLean.Spectral.LiouvilleSign
import TDLean.Spectral.MajorantSum
import TDLean.Spectral.MobiusINFSeam
import TDLean.Spectral.PrimorialTowerConstructive
import TDLean.Spectral.R2Jacobi
import TDLean.Spectral.SelbergIterate
import TDLean.Spectral.SmoothingLemma
import TDLean.Spectral.ZetaMaster
-- Spectral theory -- wave 15 of `spectral-theory/`
import TDLean.Spectral.CDirichletProduct
import TDLean.Spectral.COmegaOrth
import TDLean.Spectral.COrderOne
import TDLean.Spectral.CharactersModN
import TDLean.Spectral.DFTConvolution
import TDLean.Spectral.DirichletKernel
import TDLean.Spectral.LiouvilleConcrete
import TDLean.Spectral.Parseval
import TDLean.Spectral.PartB
import TDLean.Spectral.PrimePowerReindex
import TDLean.Spectral.ZeroFreeMVP
import TDLean.Spectral.ZetaArcConstructive
-- Spectral theory -- wave 16 of `spectral-theory/`
import TDLean.Spectral.CConjHalf
import TDLean.Spectral.CVonMangoldtSeries
import TDLean.Spectral.CZetaMod3
import TDLean.Spectral.ChebyshevPrime
import TDLean.Spectral.DirichletIntegral
import TDLean.Spectral.DirichletModP
import TDLean.Spectral.FinitePoisson
import TDLean.Spectral.FourierRsum
import TDLean.Spectral.LiouvilleMobius
import TDLean.Spectral.MertensTailAnalytic
-- Spectral theory -- wave 17 of `spectral-theory/`
import TDLean.Spectral.CVonMangoldtAbel
import TDLean.Spectral.CZetaDerivDirichlet
import TDLean.Spectral.CharModulus
import TDLean.Spectral.DirichletLEuler
import TDLean.Spectral.Ell2VMPartition
import TDLean.Spectral.FourierPartialSum
import TDLean.Spectral.FpField
import TDLean.Spectral.LnLimits
import TDLean.Spectral.MertensPrime
import TDLean.Spectral.PiUpperSplit
import TDLean.Spectral.PrimorialChebyshev
import TDLean.Spectral.PsiThetaTail
import TDLean.Spectral.SumLogSqRatio
import TDLean.Spectral.ThetaPiBound

/-! ### Cluster B -- monoid algebra of prime length -/

/-- info: 'TDLean.MonoidAlgebra.card_withZero_units' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.MonoidAlgebra.card_withZero_units

/-- info: 'TDLean.MonoidAlgebra.card_units_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.MonoidAlgebra.card_units_eq

/-- info: 'TDLean.MonoidAlgebra.symVal_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.MonoidAlgebra.symVal_injective

/-- info: 'TDLean.MonoidAlgebra.symVal_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.MonoidAlgebra.symVal_mul

/-- info: 'TDLean.MonoidAlgebra.card_signType' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.MonoidAlgebra.card_signType

/-! ### Cluster C -- Newman contour route -/

/-- info: 'TDLean.Newman.convex_truncDisk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.convex_truncDisk

/-- info: 'TDLean.Newman.isOpen_truncDisk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.isOpen_truncDisk

/-- info: 'TDLean.Newman.newmanKernel_of_norm_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.newmanKernel_of_norm_eq

/-- info: 'TDLean.Newman.norm_newmanKernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.norm_newmanKernel

/-- info: 'TDLean.Newman.truncContour_eq_zero_of_primitive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.truncContour_eq_zero_of_primitive

/-- info: 'TDLean.Newman.arcIntegral_eq_sub' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.arcIntegral_eq_sub

/-- info: 'TDLean.Newman.chordIntegral_eq_sub' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.chordIntegral_eq_sub

/-- info: 'TDLean.Newman.hasDerivAt_comp_ofReal_path' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.hasDerivAt_comp_ofReal_path

/-- info: 'TDLean.Newman.trunc_winding' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.trunc_winding

/-- info: 'TDLean.Newman.arcIntegral_inv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.arcIntegral_inv

/-- info: 'TDLean.Newman.chordIntegral_inv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.chordIntegral_inv

/-- info: 'TDLean.Newman.hasDerivAt_logNeg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.hasDerivAt_logNeg

/-- info: 'TDLean.Newman.hasDerivAt_radialIntegrand' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.hasDerivAt_radialIntegrand

/-- info: 'TDLean.Newman.hasDerivAt_radialAntiderivative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.hasDerivAt_radialAntiderivative

/-- info: 'TDLean.Newman.radialCone_subset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.radialCone_subset

/-- info: 'TDLean.Newman.hasDerivAt_radialPrimitive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.hasDerivAt_radialPrimitive

/-- info: 'TDLean.Newman.truncContour_eq_zero_of_starAboutZero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.truncContour_eq_zero_of_starAboutZero

/-- info: 'TDLean.Newman.starAboutZero_truncDisk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.starAboutZero_truncDisk

/-- info: 'TDLean.Newman.trunc_cauchy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.trunc_cauchy

/-- info: 'TDLean.Newman.div_eq_dslope_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.div_eq_dslope_add

/-- info: 'TDLean.Newman.truncContour_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.truncContour_add

/-- info: 'TDLean.Newman.truncContour_const_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.truncContour_const_mul

/-- info: 'TDLean.Newman.hasDerivAt_gT' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.hasDerivAt_gT

/-- info: 'TDLean.Newman.differentiable_gT' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.differentiable_gT

/-- info: 'TDLean.Newman.norm_laplaceTail_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.norm_laplaceTail_le

/-- info: 'TDLean.Newman.newman_contour_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.newman_contour_identity

/-- info: 'TDLean.Newman.truncContour_kernelPoly_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.truncContour_kernelPoly_eq_zero

/-- info: 'TDLean.Newman.norm_newman_integrand_right' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.norm_newman_integrand_right

/-- info: 'TDLean.Newman.norm_arcIntegral_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.norm_arcIntegral_le

/-- info: 'TDLean.Newman.norm_chordIntegral_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.norm_chordIntegral_le

/-- info: 'TDLean.Newman.truncContour_split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.truncContour_split

/-- info: 'TDLean.Newman.leftPart_eq_of_truncContour_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.leftPart_eq_of_truncContour_eq

/-- info: 'TDLean.Newman.leftPart_kernel_deform' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.leftPart_kernel_deform

/-- info: 'TDLean.Newman.norm_arcIntegralOn_le_of_ae' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.norm_arcIntegralOn_le_of_ae

/-- info: 'TDLean.Newman.norm_newman_integrand_left' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.norm_newman_integrand_left

/-- info: 'TDLean.Newman.norm_gT_le_of_re_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.norm_gT_le_of_re_neg

/-- info: 'TDLean.Newman.integral_exp_mul_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.integral_exp_mul_zero

/-- info: 'TDLean.Newman.norm_rightSemi_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.norm_rightSemi_le

/-- info: 'TDLean.Newman.norm_leftArc_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.norm_leftArc_le

/-- info: 'TDLean.Newman.newman_tauberian' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.newman_tauberian

/-- info: 'TDLean.Newman.newman_inequality' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.newman_inequality

/-- info: 'TDLean.Newman.tendsto_leftPart_g_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.tendsto_leftPart_g_zero

/-- info: 'TDLean.Newman.norm_leftPart_pi_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.norm_leftPart_pi_le

/-- info: 'TDLean.Newman.leftPart_sub' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.leftPart_sub

/-- info: 'TDLean.Newman.sub_gT_eq_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.sub_gT_eq_tail

/-- info: 'TDLean.MonoidAlgebra.squarefree_prod_primes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.MonoidAlgebra.squarefree_prod_primes

/-- info: 'TDLean.MonoidAlgebra.toZMod_not_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.MonoidAlgebra.toZMod_not_injective

/-- info: 'TDLean.MonoidAlgebra.pairwise_coprime_primes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.MonoidAlgebra.pairwise_coprime_primes

/-- info: 'TDLean.MonoidAlgebra.primorial_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.MonoidAlgebra.primorial_nonvacuous

/-! ### Cluster C9 -- zeta from scratch -/

/-- info: 'TDLean.Zeta.norm_cpow_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.norm_cpow_sub_le

/-- info: 'TDLean.Zeta.summable_zetaTerm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.summable_zetaTerm

/-- info: 'TDLean.Zeta.hasDerivAt_cpow_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.hasDerivAt_cpow_neg

/-- info: 'TDLean.Zeta.norm_zetaDiff_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.norm_zetaDiff_le

/-- info: 'TDLean.Zeta.summable_zetaDiff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.summable_zetaDiff

/-- info: 'TDLean.Zeta.zetaDiff_eq_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.zetaDiff_eq_integral

/-- info: 'TDLean.Zeta.differentiableOn_zetaDiffSum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.differentiableOn_zetaDiffSum

/-- info: 'TDLean.Zeta.differentiableAt_zetaDiff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.differentiableAt_zetaDiff

/-- info: 'TDLean.Zeta.hasDerivAt_intCpow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.hasDerivAt_intCpow

/-- info: 'TDLean.Zeta.zetaCont_eq_zetaSeries' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.zetaCont_eq_zetaSeries

/-- info: 'TDLean.Zeta.differentiableAt_zetaCont' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.differentiableAt_zetaCont

/-- info: 'TDLean.Zeta.zetaDiffSum_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.zetaDiffSum_eq

/-- info: 'TDLean.Zeta.intCpow_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.intCpow_eq

/-- info: 'TDLean.Zeta.hasSum_deriv_zetaSeries' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.hasSum_deriv_zetaSeries

/-- info: 'TDLean.Zeta.hasDerivAt_zetaTerm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.hasDerivAt_zetaTerm

/-- info: 'TDLean.Zeta.LS_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.LS_mul

/-- info: 'TDLean.Zeta.term_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.term_mul

/-- info: 'TDLean.Zeta.dconv_muC_zetaC' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.dconv_muC_zetaC

/-- info: 'TDLean.Zeta.LS_eq_tsum_nat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.LS_eq_tsum_nat

/-- info: 'TDLean.Zeta.LS_one_eq_zetaSeries' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.LS_one_eq_zetaSeries

/-- info: 'TDLean.Zeta.LS_delta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.LS_delta

/-- info: 'TDLean.Zeta.eqOn_halfplane_of_eqOn_subhalfplane' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.eqOn_halfplane_of_eqOn_subhalfplane

/-- info: 'TDLean.Zeta.zetaDiffSum_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.zetaDiffSum_unique

/-- info: 'TDLean.Zeta.deriv_zetaCont_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.deriv_zetaCont_eq

/-- info: 'TDLean.Zeta.eqOn_of_eventuallyEq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.eqOn_of_eventuallyEq

/-- info: 'TDLean.Zeta.LS_vonMangoldt_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.LS_vonMangoldt_eq

/-- info: 'TDLean.Zeta.LS_vonMangoldt_mul_zeta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.LS_vonMangoldt_mul_zeta

/-- info: 'TDLean.Zeta.zetaSeries_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.zetaSeries_ne_zero

/-- info: 'TDLean.Zeta.dconv_LamC_zetaC' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.dconv_LamC_zetaC

/-- info: 'TDLean.Zeta.summable_log_rpow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.summable_log_rpow

/-! ### Non-vacuity witnesses

    These must be audited too. A `sorry` here is exactly as fatal as a `sorry` in a
    headline -- an unproved non-vacuity witness means the headline may be quantifying
    over an empty set, which `#print axioms` on the headline alone would not reveal.
    (Found by testing the gate: a `sorry` injected into an unlisted witness passed the
    build. See LEDGER.md section 2, item 2.) -/

/-- info: 'TDLean.MonoidAlgebra.zmodPrimeEquiv_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.MonoidAlgebra.zmodPrimeEquiv_nonvacuous

/-- info: 'TDLean.MonoidAlgebra.symVal_values' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.MonoidAlgebra.symVal_values

/-- info: 'TDLean.Newman.truncDisk_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.truncDisk_nonvacuous

/-- info: 'TDLean.Newman.zero_mem_truncDisk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.zero_mem_truncDisk

/-- info: 'TDLean.Newman.newmanKernel_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.newmanKernel_nonvacuous

/-- info: 'TDLean.Newman.contourSet_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.contourSet_nonempty

/-- info: 'TDLean.Newman.trunc_winding_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.trunc_winding_nonvacuous

/-- info: 'TDLean.Newman.newman_tauberian_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.newman_tauberian_nonvacuous

/-- info: 'TDLean.Newman.norm_newman_integrand_right_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Newman.norm_newman_integrand_right_nonvacuous

/-! ### C9 item 3, phase 1: Mertens' inequality -/

/-- info: 'TDLean.Zeta.three_add_four_cos_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.three_add_four_cos_nonneg

/-- info: 'TDLean.Zeta.cpow_neg_re' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.cpow_neg_re

/-- info: 'TDLean.Zeta.re_LS_LamC' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.re_LS_LamC

/-- info: 'TDLean.Zeta.summable_mertensTerm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.summable_mertensTerm

/-- info: 'TDLean.Zeta.mertens_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.mertens_nonneg

/-- info: 'TDLean.Zeta.summable_mertensTerm_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.summable_mertensTerm_nonvacuous

/-! ### C9 item 3, phase 2: logarithmic derivative at a zero (absent from mathlib) -/

/-- info: 'TDLean.Zeta.logDeriv_sub_pow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.logDeriv_sub_pow

/-- info: 'TDLean.Zeta.logDeriv_eventuallyEq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.logDeriv_eventuallyEq

/-- info: 'TDLean.Zeta.logDeriv_eq_order_div_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.logDeriv_eq_order_div_add

/-- info: 'TDLean.Zeta.tendsto_sub_mul_logDeriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.tendsto_sub_mul_logDeriv

/-- info: 'TDLean.Zeta.logDeriv_sub_pow_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.logDeriv_sub_pow_nonvacuous

/-! ### C9 item 3: zeta has no zero on the line `Re s = 1` -/

/-- info: 'TDLean.Zeta.analyticAt_zetaCont' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.analyticAt_zetaCont

/-- info: 'TDLean.Zeta.zetaCont_eq_poleFactor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.zetaCont_eq_poleFactor

/-- info: 'TDLean.Zeta.analyticOrderAt_zetaCont_ne_top' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.analyticOrderAt_zetaCont_ne_top

/-- info: 'TDLean.Zeta.LS_LamC_eq_neg_logDeriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.LS_LamC_eq_neg_logDeriv

/-- info: 'TDLean.Zeta.tendsto_mertensW' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.tendsto_mertensW

/-- info: 'TDLean.Zeta.tendsto_mertensW_pole' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.tendsto_mertensW_pole

/-- info: 'TDLean.Zeta.tendsto_mertensW_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.tendsto_mertensW_zero

/-- info: 'TDLean.Zeta.zetaCont_ne_zero_of_re_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.zetaCont_ne_zero_of_re_eq_one

/-- info: 'TDLean.Zeta.zetaCont_ne_zero_of_one_le_re' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.zetaCont_ne_zero_of_one_le_re

/-- info: 'TDLean.Zeta.zetaCont_ne_zero_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.zetaCont_ne_zero_nonvacuous

/-! ### C9 item 4: the pole-subtracted logarithmic derivative -/

/-- info: 'TDLean.Zeta.zetaPoleFactor_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.zetaPoleFactor_ne_zero

/-- info: 'TDLean.Zeta.logDeriv_zetaCont_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.logDeriv_zetaCont_eq

/-- info: 'TDLean.Zeta.PhiMinus_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.PhiMinus_eq

/-- info: 'TDLean.Zeta.isOpen_phiRegion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.isOpen_phiRegion

/-- info: 'TDLean.Zeta.halfplane_subset_phiRegion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.halfplane_subset_phiRegion

/-- info: 'TDLean.Zeta.differentiableOn_PhiMinus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.differentiableOn_PhiMinus

/-- info: 'TDLean.Zeta.PhiMinus_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.PhiMinus_nonvacuous

/-! ### C10 part 1: Chebyshev theta (from scratch; mathlib's Chebyshev.lean is gate-banned) -/

/-- info: 'TDLean.PNT.theta_eq_log_primorial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.theta_eq_log_primorial

/-- info: 'TDLean.PNT.theta_le_mul_log4' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.theta_le_mul_log4

/-- info: 'TDLean.PNT.theta_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.theta_nonneg

/-- info: 'TDLean.PNT.psi_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.psi_nonneg

/-- info: 'TDLean.PNT.psi_eq_theta_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.psi_eq_theta_add

/-- info: 'TDLean.PNT.card_ppSet_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.card_ppSet_le

/-- info: 'TDLean.PNT.psiErr_le_card_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.psiErr_le_card_mul

/-- info: 'TDLean.PNT.log_le_four_mul_sqrt_sqrt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.log_le_four_mul_sqrt_sqrt

/-- info: 'TDLean.PNT.psiErr_mul_log2_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.psiErr_mul_log2_le

/-- info: 'TDLean.PNT.psi_le_const_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.psi_le_const_mul

/-! ### C10 part 2: Abel summation -/

/-- info: 'TDLean.PNT.sum_LamC_eq_psi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.sum_LamC_eq_psi

/-- info: 'TDLean.PNT.deriv_kernel_eqOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.deriv_kernel_eqOn

/-- info: 'TDLean.PNT.abel_finite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.abel_finite

/-- info: 'TDLean.PNT.psi_mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.psi_mono

/-- info: 'TDLean.PNT.Ccheb_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.Ccheb_nonneg

/-- info: 'TDLean.PNT.integrableOn_mellin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.integrableOn_mellin

/-- info: 'TDLean.PNT.tendsto_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.tendsto_boundary

/-- info: 'TDLean.PNT.summable_LamC_nat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.summable_LamC_nat

/-- info: 'TDLean.PNT.tendsto_partial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.tendsto_partial

/-- info: 'TDLean.PNT.LS_LamC_eq_mellin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.LS_LamC_eq_mellin

/-- info: 'TDLean.PNT.exp_image_Ioi_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.exp_image_Ioi_zero

/-- info: 'TDLean.PNT.ofReal_exp_cpow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.ofReal_exp_cpow

/-- info: 'TDLean.PNT.mellin_change_of_variable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.mellin_change_of_variable

/-- info: 'TDLean.PNT.norm_fNewmanC_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.norm_fNewmanC_le

/-- info: 'TDLean.PNT.intervalIntegrable_fNewmanC' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.intervalIntegrable_fNewmanC

/-- info: 'TDLean.PNT.psi_exp_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.psi_exp_eq

/-- info: 'TDLean.PNT.integral_cexp_neg_interval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.integral_cexp_neg_interval

/-- info: 'TDLean.PNT.integrableOn_cexp_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.integrableOn_cexp_neg

/-- info: 'TDLean.PNT.integral_cexp_neg_Ioi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.integral_cexp_neg_Ioi

/-- info: 'TDLean.PNT.integrableOn_fNewman_exp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.integrableOn_fNewman_exp

/-- info: 'TDLean.PNT.mellin_eq_laplace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.mellin_eq_laplace

/-- info: 'TDLean.PNT.gNewman_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.gNewman_eq

/-- info: 'TDLean.PNT.isOpen_gRegion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.isOpen_gRegion

/-- info: 'TDLean.PNT.differentiableOn_gNewman' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.differentiableOn_gNewman

/-- info: 'TDLean.PNT.rightHalfplane_subset_gRegion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.rightHalfplane_subset_gRegion

/-- info: 'TDLean.PNT.contourSet_subset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.contourSet_subset

/-- info: 'TDLean.PNT.hregion_gNewman' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.hregion_gNewman

/-- info: 'TDLean.PNT.tendsto_integral_fNewman' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.tendsto_integral_fNewman

/-- info: 'TDLean.PNT.gT_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.gT_zero

/-- info: 'TDLean.PNT.tendsto_integral_fNewman'' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.tendsto_integral_fNewman'

/-! ### The identity theorem in real-ray form (LEDGER finding #1's actual tool) -/

/-- info: 'TDLean.Zeta.eqOn_of_eqOn_seq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.eqOn_of_eqOn_seq

/-- info: 'TDLean.Zeta.tendsto_realApproach' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.tendsto_realApproach

/-- info: 'TDLean.Zeta.eqOn_of_eqOn_realRay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.eqOn_of_eqOn_realRay

/-- info: 'TDLean.Zeta.eqOn_realRay_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.eqOn_realRay_nonvacuous

/-! ### Complex ell-2 with an adjoint (the Rocq Ell2 line is over R) -/

/-- info: 'TDLean.Operator.summable_ip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.summable_ip

/-- info: 'TDLean.Operator.ell2_diag' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.ell2_diag

/-- info: 'TDLean.Operator.ip_diag_adjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.ip_diag_adjoint

/-- info: 'TDLean.Operator.ip_diag_selfadjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.ip_diag_selfadjoint

/-- info: 'TDLean.Operator.ip_delta_diag' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.ip_delta_diag

/-- info: 'TDLean.Operator.eigenvalue_real_of_selfadjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.eigenvalue_real_of_selfadjoint

/-- info: 'TDLean.Operator.trace_zetaKernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.trace_zetaKernel

/-- info: 'TDLean.Operator.isHermitian_zetaKernel_of_real' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.isHermitian_zetaKernel_of_real

/-! ### The number operator and the partition function -/

/-- info: 'TDLean.Operator.numberOp_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.numberOp_mul

/-- info: 'TDLean.Operator.numberOp_pow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.numberOp_pow

/-- info: 'TDLean.Operator.numberOp_eq_sum_vonMangoldt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.numberOp_eq_sum_vonMangoldt

/-- info: 'TDLean.Operator.isHermitian_numberOp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.isHermitian_numberOp

/-- info: 'TDLean.Operator.gibbs_eq_zetaKernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.gibbs_eq_zetaKernel

/-- info: 'TDLean.Operator.partitionFunction_eq_zeta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.partitionFunction_eq_zeta

/-- info: 'TDLean.Operator.partitionFunction_diverges' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.partitionFunction_diverges

/-! ### The prime-shift isometries: S*S = 1 but SS* /= 1 -/

/-- info: 'TDLean.Operator.coshift_shift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.coshift_shift

/-- info: 'TDLean.Operator.ell2_shift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.ell2_shift

/-- info: 'TDLean.Operator.ip_shift_adjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.ip_shift_adjoint

/-- info: 'TDLean.Operator.shift_coshift_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.shift_coshift_apply

/-- info: 'TDLean.Operator.shift_coshift_ne_id' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.shift_coshift_ne_id

/-- info: 'TDLean.Operator.coshift_coshift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.coshift_coshift

/-- info: 'TDLean.Operator.numberOp_covariance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.numberOp_covariance

/-- info: 'TDLean.Operator.numberOp_commutator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.numberOp_commutator

/-! ### The Bost-Connes relations as an algebra presentation -/

/-- info: 'TDLean.Operator.shift_shift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.shift_shift

/-- info: 'TDLean.Operator.shift_coshift_comm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.shift_coshift_comm

/-- info: 'TDLean.Operator.not_comm_of_not_coprime' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.not_comm_of_not_coprime

/-- info: 'TDLean.Operator.ip_coshift_adjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.ip_coshift_adjoint

/-- info: 'TDLean.Operator.bc_isometry' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.bc_isometry

/-- info: 'TDLean.Operator.bc_semigroup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.bc_semigroup

/-- info: 'TDLean.Operator.bc_coprime' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.bc_coprime

/-- info: 'TDLean.Operator.bc_not_unitary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.bc_not_unitary

/-- info: 'TDLean.Operator.Sop_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.Sop_mem

/-- info: 'TDLean.Operator.Sadj_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.Sadj_mem

/-! ### Q/Z, its group algebra, and the BC coupling relation -/

/-- info: 'TDLean.Operator.exists_nsmul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.exists_nsmul_eq

/-- info: 'TDLean.Operator.torsionEmb_torsion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.torsionEmb_torsion

/-- info: 'TDLean.Operator.torsionEmb_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.torsionEmb_injective

/-- info: 'TDLean.Operator.torsionEmb_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.torsionEmb_surjective

/-- info: 'TDLean.Operator.nsmul_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.nsmul_eq_iff

/-- info: 'TDLean.Operator.egen_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.egen_mul

/-- info: 'TDLean.Operator.egen_mul_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.egen_mul_neg

/-- info: 'TDLean.Operator.couple_indexes_fibre' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.couple_indexes_fibre

/-! ### The Bost-Connes representation on ell-2 -/

/-- info: 'TDLean.Operator.chi_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.chi_add

/-- info: 'TDLean.Operator.chi_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.chi_zero

/-- info: 'TDLean.Operator.norm_chi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.norm_chi

/-- info: 'TDLean.Operator.chi_conj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.chi_conj

/-- info: 'TDLean.Operator.Eop_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.Eop_mul

/-- info: 'TDLean.Operator.Eop_mul_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.Eop_mul_neg

/-- info: 'TDLean.Operator.ip_Eop_adjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.ip_Eop_adjoint

/-- info: 'TDLean.Operator.conj_Eop_apply_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.conj_Eop_apply_mul

/-- info: 'TDLean.Operator.conj_Eop_apply_of_not_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.conj_Eop_apply_of_not_dvd

/-! ### Root-of-unity sum and the BC coupling relation -/

/-- info: 'TDLean.Operator.isPrimitiveRoot_zetaRoot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.isPrimitiveRoot_zetaRoot

/-- info: 'TDLean.Operator.chi_torsionEmb_nsmul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.chi_torsionEmb_nsmul

/-- info: 'TDLean.Operator.zetaRoot_pow_eq_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.zetaRoot_pow_eq_one_iff

/-- info: 'TDLean.Operator.sum_chi_torsion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.sum_chi_torsion

/-- info: 'TDLean.Operator.bc_coupling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Operator.bc_coupling

/-! ### C10 part 10: the squeeze machinery -/

/-- info: 'TDLean.PNT.cauchy_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.cauchy_tail

/-- info: 'TDLean.PNT.overshoot_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.overshoot_pos

/-- info: 'TDLean.PNT.undershoot_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.undershoot_neg

/-- info: 'TDLean.PNT.integral_model' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.integral_model

/-- info: 'TDLean.PNT.fNewman_ge_model' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.fNewman_ge_model

/-- info: 'TDLean.PNT.integral_ge_overshoot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.integral_ge_overshoot

/-- info: 'TDLean.PNT.integral_le_undershoot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.integral_le_undershoot

/-- info: 'TDLean.PNT.no_overshoot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.no_overshoot

/-- info: 'TDLean.PNT.no_undershoot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.no_undershoot

/-- info: 'TDLean.PNT.tendsto_psi_exp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.tendsto_psi_exp

/-- info: 'TDLean.PNT.tendsto_psi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.tendsto_psi

/-! ### C10 part 11: psi ~ x implies theta ~ x -/

/-- info: 'TDLean.PNT.psiErr_mul_log2_le'' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.psiErr_mul_log2_le'

/-- info: 'TDLean.PNT.psiErr_le_rpow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.psiErr_le_rpow

/-- info: 'TDLean.PNT.psiErr_div_tendsto_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.psiErr_div_tendsto_zero

/-- info: 'TDLean.PNT.tendsto_theta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.tendsto_theta

/-! ### C10 part 12: the prime-counting function -/

/-- info: 'TDLean.PNT.theta_le_piCount_mul_log' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.theta_le_piCount_mul_log

/-- info: 'TDLean.PNT.card_small_primes_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.card_small_primes_le

/-- info: 'TDLean.PNT.piCount_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.piCount_le

/-! ### C10 part 13: the Prime Number Theorem -/

/-- info: 'TDLean.PNT.tendsto_rpow_mul_log_div' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.tendsto_rpow_mul_log_div

/-- info: 'TDLean.PNT.tendsto_piCount' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.PNT.tendsto_piCount

/-! ### Cluster A1: Gaussian decay (rebuilt; the banned file has these) -/

/-- info: 'TDLean.FE.gaussian_isLittleO_atTop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.gaussian_isLittleO_atTop

/-- info: 'TDLean.FE.gaussian_isLittleO_cocompact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.gaussian_isLittleO_cocompact

/-- info: 'TDLean.FE.tsum_gaussian_transform' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.tsum_gaussian_transform

/-! ### Cluster A3: the single-term Mellin integral -/

/-- info: 'TDLean.FE.cpow_pos_eq_exp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.cpow_pos_eq_exp

/-- info: 'TDLean.FE.scale_factor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.scale_factor

/-- info: 'TDLean.FE.mellin_gaussian_term' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.mellin_gaussian_term

/-- info: 'TDLean.FE.integrableOn_gaussian_term' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.integrableOn_gaussian_term

/-- info: 'TDLean.FE.norm_gaussian_term' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.norm_gaussian_term

/-! ### Conjugation symmetry and the critical line -/

/-- info: 'TDLean.Zeta.conj_cpow_ofReal_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.conj_cpow_ofReal_pos

/-- info: 'TDLean.Zeta.conj_intervalIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.conj_intervalIntegral

/-- info: 'TDLean.Zeta.zetaDiff_conj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.zetaDiff_conj

/-- info: 'TDLean.Zeta.zetaDiffSum_conj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.zetaDiffSum_conj

/-- info: 'TDLean.Zeta.zetaCont_conj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.zetaCont_conj

/-- info: 'TDLean.Zeta.zetaCont_eq_zero_conj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.zetaCont_eq_zero_conj

/-- info: 'TDLean.Zeta.refl_involutive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.refl_involutive

/-- info: 'TDLean.Zeta.refl_fixed_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.refl_fixed_iff

/-- info: 'TDLean.Zeta.fixedPoints_refl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.fixedPoints_refl

/-- info: 'TDLean.Zeta.RH_iff_zeros_refl_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.RH_iff_zeros_refl_fixed

/-- info: 'TDLean.Zeta.zeros_conj_invariant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.zeros_conj_invariant

/-- info: 'TDLean.Zeta.zeros_refl_invariant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.zeros_refl_invariant

/-- info: 'TDLean.Zeta.criticalLine_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.criticalLine_nonvacuous

/-! ### The critical strip (right edge) and the interchange bound -/

/-- info: 'TDLean.Zeta.zetaCont_zero_re_lt_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.zetaCont_zero_re_lt_one

/-- info: 'TDLean.Zeta.zetaCont_zeros_in_strip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.zetaCont_zeros_in_strip

/-- info: 'TDLean.Zeta.strip_conj_closed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Zeta.strip_conj_closed

/-- info: 'TDLean.FE.integrableOn_real_term' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.integrableOn_real_term

/-- info: 'TDLean.FE.integral_norm_term' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.integral_norm_term

/-- info: 'TDLean.FE.lintegral_norm_summable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.lintegral_norm_summable

/-- info: 'TDLean.FE.mellin_psiTheta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.mellin_psiTheta

/-! ### Cluster A6: Gaussian summability and the theta-to-psi bridge -/

/-- info: 'TDLean.FE.norm_gaussian' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.norm_gaussian

/-- info: 'TDLean.FE.summable_gaussian_nat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.summable_gaussian_nat

/-- info: 'TDLean.FE.summable_gaussian_int' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.summable_gaussian_int

/-- info: 'TDLean.FE.summable_psiNat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.summable_psiNat

/-- info: 'TDLean.FE.tsum_gaussian_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.tsum_gaussian_eq

/-! ### Cluster A7: psi's transformation law -/

/-- info: 'TDLean.FE.cpow_half_eq_sqrt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.cpow_half_eq_sqrt

/-- info: 'TDLean.FE.psiNat_transform' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.psiNat_transform

/-- info: 'TDLean.FE.psiTheta_eq_psiNat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.psiTheta_eq_psiNat

/-- info: 'TDLean.FE.psiTheta_transform' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.psiTheta_transform

/-! ### Cluster A8: the elementary pole terms -/

/-- info: 'TDLean.FE.sqrt_eq_cpow_half' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.sqrt_eq_cpow_half

/-- info: 'TDLean.FE.pole_integrand_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.pole_integrand_eq

/-- info: 'TDLean.FE.integral_pole_terms' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.integral_pole_terms

/-! ### Cluster A9: the change of variable `t ↦ 1/u` -/

/-- info: 'TDLean.FE.inv_image_Ioi_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.inv_image_Ioi_one

/-- info: 'TDLean.FE.inv_cpow_ofReal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.inv_cpow_ofReal

/-- info: 'TDLean.FE.ofReal_sq_inv_eq_cpow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.ofReal_sq_inv_eq_cpow

/-- info: 'TDLean.FE.integral_Ioo_eq_integral_Ioi_inv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.integral_Ioo_eq_integral_Ioi_inv

/-! ### Cluster A10-A12: decay, integrability, and the functional equation -/

/-- info: 'TDLean.FE.norm_psiNat_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.norm_psiNat_le

/-- info: 'TDLean.FE.norm_psiTheta_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.norm_psiTheta_le

/-- info: 'TDLean.FE.aestronglyMeasurable_psiTheta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.aestronglyMeasurable_psiTheta

/-- info: 'TDLean.FE.integrableOn_rpow_mul_exp_neg_pi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.integrableOn_rpow_mul_exp_neg_pi

/-- info: 'TDLean.FE.integrableOn_cpow_mul_psiTheta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.integrableOn_cpow_mul_psiTheta

/-- info: 'TDLean.FE.folded_integrand_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.folded_integrand_eq

/-- info: 'TDLean.FE.integrableOn_folded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.integrableOn_folded

/-- info: 'TDLean.FE.integrableOn_mellin_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.integrableOn_mellin_Ioo

/-- info: 'TDLean.FE.completedZeta_symm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.completedZeta_symm

/-- info: 'TDLean.FE.mellin_eq_completedZeta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.mellin_eq_completedZeta

/-- info: 'TDLean.FE.completedZeta_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.completedZeta_eq

/-! ### Cluster A13: the critical strip, trivial zeros, and the Klein four-group -/

/-- info: 'TDLean.FE.completedZeta_ne_zero_of_one_lt_re' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.completedZeta_ne_zero_of_one_lt_re

/-- info: 'TDLean.FE.completedZeta_ne_zero_of_re_lt_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.completedZeta_ne_zero_of_re_lt_zero

/-- info: 'TDLean.FE.completedZeta_zeros_in_strip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.completedZeta_zeros_in_strip

/-- info: 'TDLean.FE.completedZeta_ne_zero_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.completedZeta_ne_zero_nonvacuous

/-- info: 'TDLean.FE.zetaFE_eq_zetaSeries' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.zetaFE_eq_zetaSeries

/-- info: 'TDLean.FE.zetaFE_trivial_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.zetaFE_trivial_zero

/-- info: 'TDLean.FE.completedZeta_ne_zero_at_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.completedZeta_ne_zero_at_trivial

/-- info: 'TDLean.FE.conj_psiTheta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.conj_psiTheta

/-- info: 'TDLean.FE.completedZeta_conj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.completedZeta_conj

/-- info: 'TDLean.FE.completedZeta_zero_quadruple' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.completedZeta_zero_quadruple

/-- info: 'TDLean.FE.completedZeta_zeros_refl_invariant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.completedZeta_zeros_refl_invariant

/-! ### Cluster A14: holomorphy of the tail transform and of Lambda -/

/-- info: 'TDLean.FE.integrableOn_log_mul_rpow_mul_exp_neg_pi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.integrableOn_log_mul_rpow_mul_exp_neg_pi

/-- info: 'TDLean.FE.integrableOn_log_mul_cpow_mul_psiTheta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.integrableOn_log_mul_cpow_mul_psiTheta

/-- info: 'TDLean.FE.hasDerivAt_mellinTail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.hasDerivAt_mellinTail

/-- info: 'TDLean.FE.differentiable_mellinTail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.differentiable_mellinTail

/-- info: 'TDLean.FE.completedZeta_eq_mellinTail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.completedZeta_eq_mellinTail

/-- info: 'TDLean.FE.differentiableAt_completedZeta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.differentiableAt_completedZeta

/-! ### Cluster A15: the identity transferred into the strip -/

/-- info: 'TDLean.FE.poleFreeL_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.poleFreeL_eq

/-- info: 'TDLean.FE.poleFreeR_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.poleFreeR_eq

/-- info: 'TDLean.FE.differentiableOn_poleFreeL' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.differentiableOn_poleFreeL

/-- info: 'TDLean.FE.differentiableOn_poleFreeR' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.differentiableOn_poleFreeR

/-- info: 'TDLean.FE.eqOn_poleFree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.eqOn_poleFree

/-- info: 'TDLean.FE.completedZeta_eq_zetaCont' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.completedZeta_eq_zetaCont

/-- info: 'TDLean.FE.completedZeta_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.completedZeta_eq_zero_iff

/-- info: 'TDLean.FE.zetaCont_zero_refl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.zetaCont_zero_refl

/-- info: 'TDLean.FE.zetaCont_zero_quadruple' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.zetaCont_zero_quadruple

/-! ### Cluster A16: the full continuation and the genuine trivial zeros -/

/-- info: 'TDLean.FE.differentiable_inv_Gamma_half' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.differentiable_inv_Gamma_half

/-- info: 'TDLean.FE.differentiableAt_zetaFE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.differentiableAt_zetaFE

/-- info: 'TDLean.FE.zetaFE_eq_zetaCont' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.zetaFE_eq_zetaCont

/-- info: 'TDLean.FE.zetaFE_trivial_zero_genuine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.zetaFE_trivial_zero_genuine

/-- info: 'TDLean.FE.zetaFE_eq_zero_iff_of_re_lt_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.zetaFE_eq_zero_iff_of_re_lt_zero

/-! ### Cluster A17: the classical functional equation -/

/-- info: 'TDLean.FE.gamma_half_sub_eq_zero_of_cos_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.gamma_half_sub_eq_zero_of_cos_eq_zero

/-- info: 'TDLean.FE.inv_Gamma_half_sub' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.inv_Gamma_half_sub

/-- info: 'TDLean.FE.gamma_ratio' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.gamma_ratio

/-- info: 'TDLean.FE.pi_power_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.pi_power_collapse

/-- info: 'TDLean.FE.two_pi_cpow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.two_pi_cpow

/-- info: 'TDLean.FE.zetaFE_functional_equation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.zetaFE_functional_equation

/-- info: 'TDLean.FE.zetaFE_trivial_zero_via_cos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.zetaFE_trivial_zero_via_cos

/-! ### Cluster A18: Lambda real on the critical line, and Lambda(1/2) < 0 -/

/-- info: 'TDLean.FE.completedZeta_refl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.completedZeta_refl

/-- info: 'TDLean.FE.completedZeta_conj_eq_self' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.completedZeta_conj_eq_self

/-- info: 'TDLean.FE.completedZeta_im_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.completedZeta_im_eq_zero

/-- info: 'TDLean.FE.psiBound_le_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.psiBound_le_two

/-- info: 'TDLean.FE.norm_integral_half_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.norm_integral_half_le

/-- info: 'TDLean.FE.completedZeta_half_re_lt_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.completedZeta_half_re_lt_zero

/-! ### Cluster A19: Riemann's xi, entire -/

/-- info: 'TDLean.FE.differentiable_xi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.differentiable_xi

/-- info: 'TDLean.FE.xi_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.xi_eq

/-- info: 'TDLean.FE.xi_symm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.xi_symm

/-- info: 'TDLean.FE.xi_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.xi_zero

/-- info: 'TDLean.FE.xi_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.xi_one

/-- info: 'TDLean.FE.xi_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.xi_eq_zero_iff

/-- info: 'TDLean.FE.xi_zeros_in_strip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.xi_zeros_in_strip

/-- info: 'TDLean.FE.xi_conj_eq_self' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.xi_conj_eq_self

/-- info: 'TDLean.FE.xi_im_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.xi_im_eq_zero

/-- info: 'TDLean.FE.xi_half_re_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.xi_half_re_pos

/-! ### Cluster A20: growth bounds (the Hadamard-route input) -/

/-- info: 'TDLean.FE.integral_rpow_mul_exp_neg_pi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.integral_rpow_mul_exp_neg_pi

/-- info: 'TDLean.FE.norm_mellinTail_le_gamma' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.norm_mellinTail_le_gamma

/-- info: 'TDLean.FE.norm_mellinTail_le_of_nonpos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.norm_mellinTail_le_of_nonpos

/-- info: 'TDLean.FE.norm_xi_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.norm_xi_le

/-! ### Cluster A21: the critical line as one real function -/

/-- info: 'TDLean.FE.mellinTail_conj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.mellinTail_conj

/-- info: 'TDLean.FE.xi_critical_formula' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.xi_critical_formula

/-- info: 'TDLean.FE.xi_critical_formula_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.xi_critical_formula_zero

/-- info: 'TDLean.FE.Zline_zero_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.Zline_zero_pos

/-- info: 'TDLean.FE.xi_eq_zero_of_Zline_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.FE.xi_eq_zero_of_Zline_eq_zero

/-! ### Numeric: rigorous quadrature with explicit error bounds -/

/-- info: 'TDLean.Numeric.norm_integral_sub_smul_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Numeric.norm_integral_sub_smul_le

/-- info: 'TDLean.Numeric.norm_integral_sub_smul_le_of_lipschitz' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Numeric.norm_integral_sub_smul_le_of_lipschitz

/-- info: 'TDLean.Numeric.norm_integral_sub_midpointSum_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Numeric.norm_integral_sub_midpointSum_le

/-- info: 'TDLean.Numeric.norm_integral_Ioi_tail_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Numeric.norm_integral_Ioi_tail_le

/-! ### Number theory -- `number-theory/` ported (17 Rocq files)

Headlines of each module, including the negations proved for the four false `Admitted`
statements. Whitespace-lax so that the guard does not depend on line wrapping. -/

/-- info: 'TDLean.NumberTheory.Sym3.mulEquiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.Sym3.mulEquiv

/-- info: 'TDLean.NumberTheory.Sym3Dir.mulEquiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.Sym3Dir.mulEquiv

/-- info: 'TDLean.NumberTheory.Sym2.law_eq_nor' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.Sym2.law_eq_nor

/-- info: 'TDLean.NumberTheory.Sym2.law_not_assoc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.Sym2.law_not_assoc

/-- info: 'TDLean.NumberTheory.Sym2.law_no_identity' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.Sym2.law_no_identity

/-- info: 'TDLean.NumberTheory.TwoFactorsAndAHalf.two_factors_and_a_half_step' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TwoFactorsAndAHalf.two_factors_and_a_half_step

/-- info: 'TDLean.NumberTheory.TwoFactorsAndAHalf.twoFactorsEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TwoFactorsAndAHalf.twoFactorsEquiv_apply

/-- info: 'TDLean.NumberTheory.TwoFactorsAndAHalf.encoding_injective' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TwoFactorsAndAHalf.encoding_injective

/-- info: 'TDLean.NumberTheory.TwoFactorsAndAHalf.decode_doubled_eq' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TwoFactorsAndAHalf.decode_doubled_eq

/-- info: 'TDLean.NumberTheory.PAdelicRing.ADELIC_REPLACES_WEIGHTS_LOSSLESSLY' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.PAdelicRing.ADELIC_REPLACES_WEIGHTS_LOSSLESSLY

/-- info: 'TDLean.NumberTheory.PAdelicRing.adelic_encode_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.PAdelicRing.adelic_encode_eq

/-- info: 'TDLean.NumberTheory.PAdelicRing.adelic_decode_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.PAdelicRing.adelic_decode_eq

/-- info: 'TDLean.NumberTheory.PAdelicRing.adelic_encode_not_injective' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.PAdelicRing.adelic_encode_not_injective

/-- info: 'TDLean.NumberTheory.PAdelicRing.adelic_encoding_injective_coprime' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.PAdelicRing.adelic_encoding_injective_coprime

/-- info: 'TDLean.NumberTheory.AdelicPadic.ADELIC_PADIC_DUALITY' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.AdelicPadic.ADELIC_PADIC_DUALITY

/-- info: 'TDLean.NumberTheory.AdelicPadic.crt_adelic_iso_honest' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.AdelicPadic.crt_adelic_iso_honest

/-- info: 'TDLean.NumberTheory.AdelicPadic.field_full_eq_crt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.AdelicPadic.field_full_eq_crt

/-- info: 'TDLean.NumberTheory.AdelicPadic.padic_inverse_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.AdelicPadic.padic_inverse_iff

/-- info: 'TDLean.NumberTheory.AdelicPadic.field_full_not_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.AdelicPadic.field_full_not_mul

/-- info: 'TDLean.NumberTheory.ThreePadicSuff.THREE_PADIC_NECESSARY_AND_SUFFICIENT' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ThreePadicSuff.THREE_PADIC_NECESSARY_AND_SUFFICIENT

/-- info: 'TDLean.NumberTheory.ThreePadicSuff.field_full_surjective' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ThreePadicSuff.field_full_surjective

/-- info: 'TDLean.NumberTheory.ThreePadicSuff.field_full_periodic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ThreePadicSuff.field_full_periodic

/-- info: 'TDLean.NumberTheory.ThreePadicSuff.field_full_not_periodic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ThreePadicSuff.field_full_not_periodic

/-- info: 'TDLean.NumberTheory.ThreePadicSuff.adelic_op_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ThreePadicSuff.adelic_op_eq

/-- info: 'TDLean.NumberTheory.ArithGeometry.same_law_at_every_level' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ArithGeometry.same_law_at_every_level

/-- info: 'TDLean.NumberTheory.ArithGeometry.meta_law_eq_nor' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ArithGeometry.meta_law_eq_nor

/-- info: 'TDLean.NumberTheory.ArithGeometry.meta_law_no_identity' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ArithGeometry.meta_law_no_identity

/-- info: 'TDLean.NumberTheory.ArithGeometry.meta_law_not_assoc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ArithGeometry.meta_law_not_assoc

/-- info: 'TDLean.NumberTheory.ArithGeometry.swap_not_automorphism' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ArithGeometry.swap_not_automorphism

/-- info: 'TDLean.NumberTheory.AdelicCompleteness.ADELIC_IS_COMPLETE' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.AdelicCompleteness.ADELIC_IS_COMPLETE

/-- info: 'TDLean.NumberTheory.AdelicCompleteness.decode_train' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.AdelicCompleteness.decode_train

/-- info: 'TDLean.NumberTheory.AdelicCompleteness.encoding_injective_honest' depends on axioms:
[Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.AdelicCompleteness.encoding_injective_honest

/-- info: 'TDLean.NumberTheory.AdelicCompleteness.coords_logarithmic_honest' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.AdelicCompleteness.coords_logarithmic_honest

/-- info: 'TDLean.NumberTheory.ExplainableAdelic.ADELIC_IS_EXPLAINABLE' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ExplainableAdelic.ADELIC_IS_EXPLAINABLE

/-- info: 'TDLean.NumberTheory.ExplainableAdelic.crt_reconstruct_eq_crt_symm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ExplainableAdelic.crt_reconstruct_eq_crt_symm

/-- info: 'TDLean.NumberTheory.ExplainableAdelic.bezout_are_idempotents' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ExplainableAdelic.bezout_are_idempotents

/-- info: 'TDLean.NumberTheory.ExplainableAdelic.explain_eq_iff' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ExplainableAdelic.explain_eq_iff

/-- info: 'TDLean.NumberTheory.ExplainableAdelic.classify_not_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ExplainableAdelic.classify_not_mul

/-- info: 'TDLean.NumberTheory.AdelicFrobenius.adelic_product_frob_is_crt_classifier' does not
depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.AdelicFrobenius.adelic_product_frob_is_crt_classifier

/-- info: 'TDLean.NumberTheory.AdelicFrobenius.crt_reconstruct_eq_crt_symm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.AdelicFrobenius.crt_reconstruct_eq_crt_symm

/-- info: 'TDLean.NumberTheory.AdelicFrobenius.arc_crt_class_injective' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.AdelicFrobenius.arc_crt_class_injective

/-- info: 'TDLean.NumberTheory.AdelicFrobenius.tower_step_idem' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.AdelicFrobenius.tower_step_idem

/-- info: 'TDLean.NumberTheory.AdelicFrobenius.frob_action_pow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.AdelicFrobenius.frob_action_pow

/-- info: 'TDLean.NumberTheory.KroneckerBridge.complete_bridge' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.KroneckerBridge.complete_bridge

/-- info: 'TDLean.NumberTheory.KroneckerBridge.kronecker_bridge' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.KroneckerBridge.kronecker_bridge

/-- info: 'TDLean.NumberTheory.KroneckerBridge.kron_nat_eq_crt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.KroneckerBridge.kron_nat_eq_crt

/-- info: 'TDLean.NumberTheory.KroneckerBridge.kron72_bijective_fin72' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.KroneckerBridge.kron72_bijective_fin72

/-- info: 'TDLean.NumberTheory.KroneckerBridge.on_diagonal_iff_crt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.KroneckerBridge.on_diagonal_iff_crt

/-- info: 'TDLean.NumberTheory.AxialPrimalityConjecture.refined_axial_conjecture' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.AxialPrimalityConjecture.refined_axial_conjecture

/-- info: 'TDLean.NumberTheory.AxialPrimalityConjecture.fermat_mod12' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.AxialPrimalityConjecture.fermat_mod12

/-- info: 'TDLean.NumberTheory.AxialPrimalityConjecture.mersenne_mod12' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.AxialPrimalityConjecture.mersenne_mod12

/-- info: 'TDLean.NumberTheory.AxialPrimalityConjecture.fermat_add_mersenne_zmod12' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.AxialPrimalityConjecture.fermat_add_mersenne_zmod12

/-- info: 'TDLean.NumberTheory.AxialPrimalityConjecture.is_stable_iff_coprime' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.AxialPrimalityConjecture.is_stable_iff_coprime

/-- info: 'TDLean.NumberTheory.AxialPrimalityConjecture.axial_distance_of_stable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.AxialPrimalityConjecture.axial_distance_of_stable

/-- info: 'TDLean.NumberTheory.DiagonalPrimalityConjecture.refined_diagonal_conjecture' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.DiagonalPrimalityConjecture.refined_diagonal_conjecture

/-- info: 'TDLean.NumberTheory.DiagonalPrimalityConjecture.fermat_mod6' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.DiagonalPrimalityConjecture.fermat_mod6

/-- info: 'TDLean.NumberTheory.DiagonalPrimalityConjecture.mersenne_mod6' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.DiagonalPrimalityConjecture.mersenne_mod6

/-- info: 'TDLean.NumberTheory.DiagonalPrimalityConjecture.prime_gt3_mod6' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.DiagonalPrimalityConjecture.prime_gt3_mod6

/-- info: 'TDLean.NumberTheory.DiagonalPrimalityConjecture.units_mod6_isUnit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.DiagonalPrimalityConjecture.units_mod6_isUnit

/-- info: 'TDLean.NumberTheory.PrimeSelection.PRIME_SELECTION_FROM_DATA' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.PrimeSelection.PRIME_SELECTION_FROM_DATA

/-- info: 'TDLean.NumberTheory.PrimeSelection.k_min_capacity' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.PrimeSelection.k_min_capacity

/-- info: 'TDLean.NumberTheory.PrimeSelection.k_min_tight_honest' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.PrimeSelection.k_min_tight_honest

/-- info: 'TDLean.NumberTheory.PrimeSelection.first_k_primes_fastest' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.PrimeSelection.first_k_primes_fastest

/-- info: 'TDLean.NumberTheory.PrimeSelection.is_prime_eq_true_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.PrimeSelection.is_prime_eq_true_iff

/-- info: 'TDLean.NumberTheory.DirectedAdic.rotate3_is_outbound_step' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.DirectedAdic.rotate3_is_outbound_step

/-- info: 'TDLean.NumberTheory.DirectedAdic.law3_to_C_means_converging' does not depend on any
axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.DirectedAdic.law3_to_C_means_converging

/-- info: 'TDLean.NumberTheory.DirectedAdic.helix_op_no_identity' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.DirectedAdic.helix_op_no_identity

/-- info: 'TDLean.NumberTheory.DirectedAdic.helix_pos_helix_inv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.DirectedAdic.helix_pos_helix_inv

/-- info: 'TDLean.NumberTheory.DirectedAdic.master_direction_theorem' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.DirectedAdic.master_direction_theorem

/-- info: 'TDLean.NumberTheory.OddPadic.ODD_PADIC_CRT' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.OddPadic.ODD_PADIC_CRT

/-- info: 'TDLean.NumberTheory.OddPadic.chineseRemainder_symm_eq_bezout_reconstruct' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.OddPadic.chineseRemainder_symm_eq_bezout_reconstruct

/-- info: 'TDLean.NumberTheory.OddPadic.reconstruction_correct' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.OddPadic.reconstruction_correct

/-- info: 'TDLean.NumberTheory.OddPadic.map_fixed_iff_diagonal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.OddPadic.map_fixed_iff_diagonal

/-- info: 'TDLean.NumberTheory.PadicCollapse.encode_padic_is_encode_relational_at_level0' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.PadicCollapse.encode_padic_is_encode_relational_at_level0

/-- info: 'TDLean.NumberTheory.PadicCollapse.castHom_eq_iff_lift' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.PadicCollapse.castHom_eq_iff_lift

/-- info: 'TDLean.NumberTheory.PadicCollapse.build_padic_sequence_toZModPow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.PadicCollapse.build_padic_sequence_toZModPow

/-- info: 'TDLean.NumberTheory.PadicCollapse.ring_size_at_level' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.PadicCollapse.ring_size_at_level

/-- info: 'TDLean.NumberTheory.TriadicPrimes.toInt_tmul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TriadicPrimes.toInt_tmul

/-- info: 'TDLean.NumberTheory.TriadicPrimes.t_prime_iff_prime_toInt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TriadicPrimes.t_prime_iff_prime_toInt

/-- info: 'TDLean.NumberTheory.TriadicPrimes.fta_fails_is_unit_ambiguity' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TriadicPrimes.fta_fails_is_unit_ambiguity

/-- info: 'TDLean.NumberTheory.TriadicPrimes.phase_prod_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TriadicPrimes.phase_prod_eq

/-- info: 'TDLean.NumberTheory.TriadicPrimes.phase_parity_law' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TriadicPrimes.phase_parity_law

/-- info: 'TDLean.NumberTheory.GaussianPrimesCorollary.primes_corollary_of_gaussian_line' does not
depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.GaussianPrimesCorollary.primes_corollary_of_gaussian_line

set_option linter.style.longLine false in
/-- info: 'TDLean.NumberTheory.GaussianPrimesCorollary.primes_corollary_of_gaussian_line_corrected'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.GaussianPrimesCorollary.primes_corollary_of_gaussian_line_corrected

/-- info: 'TDLean.NumberTheory.GaussianPrimesCorollary.brahmagupta_fibonacci' does not depend on any
axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.GaussianPrimesCorollary.brahmagupta_fibonacci

/-- info: 'TDLean.NumberTheory.GaussianPrimesCorollary.norm_multiplicative' does not depend on any
axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.GaussianPrimesCorollary.norm_multiplicative

/-- info: 'TDLean.NumberTheory.GaussianPrimesCorollary.prime_splits_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.GaussianPrimesCorollary.prime_splits_iff

/-- info: 'TDLean.NumberTheory.GaussianPrimesCorollary.irreducible_of_gaussian_irreducible' depends
on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.GaussianPrimesCorollary.irreducible_of_gaussian_irreducible

/-! ### Spectral theory -- first wave of `spectral-theory/` (foundation + depth-0 files)

The foundation layer (`C ≃+* ℂ`, modulus, derivatives, series, integrals; see
`TDLean/Spectral/DICTIONARY.md`) and the files importing nothing else from the repository.
Whitespace-lax so the guard does not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.ComplexField.complex_field_axioms' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ComplexField.complex_field_axioms

/-- info: 'TDLean.Spectral.ComplexField.ring_core_generalization' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ComplexField.ring_core_generalization

/-- info: 'TDLean.Spectral.ComplexField.toComplex_Cinv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ComplexField.toComplex_Cinv

/-- info: 'TDLean.Spectral.ComplexField.Cinv_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ComplexField.Cinv_eq

/-- info: 'TDLean.Spectral.Cmodulus.Cmod_eq_norm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Cmodulus.Cmod_eq_norm

/-- info: 'TDLean.Spectral.Cmodulus.Cmod_CauchySchwarz' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Cmodulus.Cmod_CauchySchwarz

/-- info: 'TDLean.Spectral.Cmodulus.Cmod_triangle_C' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Cmodulus.Cmod_triangle_C

/-- info: 'TDLean.Spectral.Holomorphic.is_Cderiv_iff_hasDerivAt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Holomorphic.is_Cderiv_iff_hasDerivAt

/-- info: 'TDLean.Spectral.Holomorphic.is_CderivC_iff_hasDerivAt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Holomorphic.is_CderivC_iff_hasDerivAt

/-- info: 'TDLean.Spectral.Holomorphic.HolomorphicOn_iff_differentiableOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Holomorphic.HolomorphicOn_iff_differentiableOn

/-- info: 'TDLean.Spectral.CDeriv.Cderiv_inv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDeriv.Cderiv_inv

/-- info: 'TDLean.Spectral.CDeriv.Cderiv_comp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDeriv.Cderiv_comp

/-- info: 'TDLean.Spectral.CDeriv.Cmod_inv_all' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDeriv.Cmod_inv_all

/-- info: 'TDLean.Spectral.CHoloCalculus.Cderiv_div' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CHoloCalculus.Cderiv_div

/-- info: 'TDLean.Spectral.CHoloCalculus.is_Cderiv_cont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CHoloCalculus.is_Cderiv_cont

/-- info: 'TDLean.Spectral.CHoloCalculus.Cderiv_nonzero_nbhd' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CHoloCalculus.Cderiv_nonzero_nbhd

/-- info: 'TDLean.Spectral.CSeries.Cseries_cv_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSeries.Cseries_cv_iff

/-- info: 'TDLean.Spectral.CSeries.Cseries_cv_iff_hasSum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSeries.Cseries_cv_iff_hasSum

/-- info: 'TDLean.Spectral.CSeries.Cseries_cv_not_hasSum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSeries.Cseries_cv_not_hasSum

/-- info: 'TDLean.Spectral.CSeries.Cseries_triangle' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSeries.Cseries_triangle

/-- info: 'TDLean.Spectral.RootsOfUnity.w_eq_exp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RootsOfUnity.w_eq_exp

/-- info: 'TDLean.Spectral.RootsOfUnity.dft_orthogonality' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RootsOfUnity.dft_orthogonality

/-- info: 'TDLean.Spectral.RootsOfUnity.w_primitive' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RootsOfUnity.w_primitive

/-- info: 'TDLean.Spectral.EulerFormula.Cexp_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerFormula.Cexp_eq

/-- info: 'TDLean.Spectral.EulerFormula.euler_circle_group' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerFormula.euler_circle_group

/-- info: 'TDLean.Spectral.CexpFull.Cexpf_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CexpFull.Cexpf_eq

/-- info: 'TDLean.Spectral.CexpFull.Cpw_eq_cpow' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CexpFull.Cpw_eq_cpow

/-- info: 'TDLean.Spectral.CexpFull.Cpw_zero_ne_cpow' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CexpFull.Cpw_zero_ne_cpow

/-- info: 'TDLean.Spectral.GaussImproper.monotone_seq_transfer' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussImproper.monotone_seq_transfer

/-- info: 'TDLean.Spectral.GaussImproper.ImproperCv_coq_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussImproper.ImproperCv_coq_iff

/-- info: 'TDLean.Spectral.GaussImproper.improper_welldef' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussImproper.improper_welldef

/-- info: 'TDLean.Spectral.GaussImproper.improperCv_gaussian' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussImproper.improperCv_gaussian

/-- info: 'TDLean.Spectral.ImproperCv1.ImproperCv1_coq_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ImproperCv1.ImproperCv1_coq_iff

/-- info: 'TDLean.Spectral.ImproperCv1.ImproperCv1_iff_integral_Ioi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ImproperCv1.ImproperCv1_iff_integral_Ioi

/-- info: 'TDLean.Spectral.ImproperCv1.improper_bounded_cv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ImproperCv1.improper_bounded_cv

/-- info: 'TDLean.Spectral.CImproperIntegral.CImp_coq_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CImproperIntegral.CImp_coq_iff

/-- info: 'TDLean.Spectral.CImproperIntegral.CImp_triangle' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CImproperIntegral.CImp_triangle

/-- info: 'TDLean.Spectral.CImproperIntegral.abs_conv_component' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CImproperIntegral.abs_conv_component

/-- info: 'TDLean.Spectral.CIntegral2.Cintf_coq_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIntegral2.Cintf_coq_eq

/-- info: 'TDLean.Spectral.CIntegral2.Cintf_additive' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIntegral2.Cintf_additive

/-- info: 'TDLean.Spectral.CIntegral2.Cintf_ML_sharp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIntegral2.Cintf_ML_sharp

/-- info: 'TDLean.Spectral.CPathIntegral.pathint_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPathIntegral.pathint_eq

/-- info: 'TDLean.Spectral.CPathIntegral.pathint_arc_eq_circleIntegral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPathIntegral.pathint_arc_eq_circleIntegral

/-- info: 'TDLean.Spectral.CPathIntegral.pathint_ML' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPathIntegral.pathint_ML

/-- info: 'TDLean.Spectral.ContinuousCoV.FTC_antideriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ContinuousCoV.FTC_antideriv

/-- info: 'TDLean.Spectral.ContinuousCoV.cov_continuous' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ContinuousCoV.cov_continuous

/-- info: 'TDLean.Spectral.LocalCoV.cov_local' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LocalCoV.cov_local

/-- info: 'TDLean.Spectral.CDerivLine.is_Cderiv_line_Re' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDerivLine.is_Cderiv_line_Re

/-- info: 'TDLean.Spectral.CDerivLine.is_Cderiv_line_Im' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDerivLine.is_Cderiv_line_Im

/-- info: 'TDLean.Spectral.CSegCoV.Cintf_cov' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSegCoV.Cintf_cov

/-- info: 'TDLean.Spectral.CSegInt.seg_concat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSegInt.seg_concat

/-- info: 'TDLean.Spectral.CSegInt.seg_reverse' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSegInt.seg_reverse

/-- info: 'TDLean.Spectral.CSegInt.seg_int_eq_chordIntegral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSegInt.seg_int_eq_chordIntegral

/-- info: 'TDLean.Spectral.CoqReals.derivable_pt_lim_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CoqReals.derivable_pt_lim_iff

/-- info: 'TDLean.Spectral.CoqReals.continuity_pt_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CoqReals.continuity_pt_iff

/-- info: 'TDLean.Spectral.CoqReals.antiderivative_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CoqReals.antiderivative_iff

/-- info: 'TDLean.Spectral.CoqReals.Rpower_eq_rpow' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CoqReals.Rpower_eq_rpow

/-- info: 'TDLean.Spectral.RiemannInt.RiemannInt_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannInt.RiemannInt_eq

/-- info: 'TDLean.Spectral.RiemannInt.StepFun.integral_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannInt.StepFun.integral_eq

/-- info: 'TDLean.Spectral.RiemannInt.RiemannInt_const' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannInt.RiemannInt_const

/-- info: 'TDLean.Spectral.AbelSummation.abel_summation' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.AbelSummation.abel_summation

/-- info: 'TDLean.Spectral.AbelSummation.abel_summation_eq_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.AbelSummation.abel_summation_eq_mathlib

/-- info: 'TDLean.Spectral.BaselTrig.cot_sq_bounds' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselTrig.cot_sq_bounds

/-- info: 'TDLean.Spectral.BaselTrig.tan_lb' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselTrig.tan_lb

/-- info: 'TDLean.Spectral.BaselZeta12Poly.cot12_poly_id' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta12Poly.cot12_poly_id

/-- info: 'TDLean.Spectral.BaselZeta14Poly.cot14_poly_id' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta14Poly.cot14_poly_id

/-- info: 'TDLean.Spectral.BaselZeta16Poly.cot16_poly_id' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta16Poly.cot16_poly_id

/-- info: 'TDLean.Spectral.BaselZeta18Poly.cot18_poly_id' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta18Poly.cot18_poly_id

/-- info: 'TDLean.Spectral.BaselZeta20Poly.cot20_poly_id' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta20Poly.cot20_poly_id

/-- info: 'TDLean.Spectral.CentralBinomialBound.central_upper' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CentralBinomialBound.central_upper

/-- info: 'TDLean.Spectral.CentralBinomialBound.central_lower' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CentralBinomialBound.central_lower

/-- info: 'TDLean.Spectral.CentralBinomialBound.central_binom_sandwich' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CentralBinomialBound.central_binom_sandwich

/-- info: 'TDLean.Spectral.CertifiedPi.PI_enclosure' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CertifiedPi.PI_enclosure

/-- info: 'TDLean.Spectral.CertifiedPi.machin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CertifiedPi.machin

/-- info: 'TDLean.Spectral.CertifiedPi.atan_enclose' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CertifiedPi.atan_enclose

/-- info: 'TDLean.Spectral.EulerFactorR.euler_factor_analytic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerFactorR.euler_factor_analytic

/-- info: 'TDLean.Spectral.EulerFactorR.euler_factor' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerFactorR.euler_factor

/-- info: 'TDLean.Spectral.BiView.biview_galois' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BiView.biview_galois

/-- info: 'TDLean.Spectral.BiView.shared_reflection_false_at_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BiView.shared_reflection_false_at_zero

/-- info: 'TDLean.Spectral.BitDensity.dos_eq_card_weight' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BitDensity.dos_eq_card_weight

/-- info: 'TDLean.Spectral.BitDensity.dos_total' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BitDensity.dos_total

/-- info: 'TDLean.Spectral.BitDensity.bit_density_symmetric_about_half' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BitDensity.bit_density_symmetric_about_half

/-- info: 'TDLean.Spectral.CDyadicBracket.dyadic_bracket' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDyadicBracket.dyadic_bracket

/-- info: 'TDLean.Spectral.CDyadicBracket.dyadic_bracket_pos' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDyadicBracket.dyadic_bracket_pos

/-- info: 'TDLean.Spectral.CGeomCauchy.geom_cauchy_cv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGeomCauchy.geom_cauchy_cv

/-- info: 'TDLean.Spectral.CGeomCauchy.geom_cauchy_cv_metric' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGeomCauchy.geom_cauchy_cv_metric

/-- info: 'TDLean.Spectral.CRealCv.cvQ_iff_tendsto' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRealCv.cvQ_iff_tendsto

/-- info: 'TDLean.Spectral.CRealCv.cvQ_of_regular' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRealCv.cvQ_of_regular

/-- info: 'TDLean.Spectral.CRealCv.cvQ_term_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRealCv.cvQ_term_le

/-- info: 'TDLean.Spectral.ChangeOfVariables.change_of_variables' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChangeOfVariables.change_of_variables

/-- info: 'TDLean.Spectral.ChangeOfVariables.cov_integral_eq_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChangeOfVariables.cov_integral_eq_mathlib

/-- info: 'TDLean.Spectral.CichonPoset.cichon_poset' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CichonPoset.cichon_poset

/-- info: 'TDLean.Spectral.CichonPoset.covN_addM_incomparable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CichonPoset.covN_addM_incomparable

/-- info: 'TDLean.Spectral.DiracDiagonal.FIXED_POINT_DIAGONALIZATION' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DiracDiagonal.FIXED_POINT_DIAGONALIZATION

/-- info: 'TDLean.Spectral.DiracDiagonal.valid_chain_length_le' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DiracDiagonal.valid_chain_length_le

/-- info: 'TDLean.Spectral.DiracDiagonal.meta_dirac_tower_eq' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DiracDiagonal.meta_dirac_tower_eq

/-- info: 'TDLean.Spectral.DiracOnCategory.knaster_tarski' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DiracOnCategory.knaster_tarski

/-- info: 'TDLean.Spectral.DiracOnCategory.knaster_tarski_of_expanding' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DiracOnCategory.knaster_tarski_of_expanding

/-- info: 'TDLean.Spectral.DiracOnCategory.tower_bounded' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DiracOnCategory.tower_bounded

/-- info: 'TDLean.Spectral.DiracOnCategory.ext_gap_implies_gap_cell' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DiracOnCategory.ext_gap_implies_gap_cell

/-- info: 'TDLean.Spectral.DominatingModulus.aleph0_lt_bNum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DominatingModulus.aleph0_lt_bNum

/-- info: 'TDLean.Spectral.DominatingModulus.bNum_le_dNum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DominatingModulus.bNum_le_dNum

/-- info: 'TDLean.Spectral.DominatingModulus.no_countable_dominating' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DominatingModulus.no_countable_dominating

/-- info: 'TDLean.Spectral.EigenSystem.spectral_termination_holds' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EigenSystem.spectral_termination_holds

/-- info: 'TDLean.Spectral.EigenSystem.EigenSystem.domain_univ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EigenSystem.EigenSystem.domain_univ

/-- info: 'TDLean.Spectral.EigenSystem.spectral_shift_eq_update' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EigenSystem.spectral_shift_eq_update

/-- info: 'TDLean.Spectral.Ell2.Ell2_complete' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2.Ell2_complete

/-- info: 'TDLean.Spectral.Ell2.ell2_iff_memℓp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2.ell2_iff_memℓp

/-- info: 'TDLean.Spectral.Ell2.ip_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2.ip_coe

/-- info: 'TDLean.Spectral.Ell2.ipC_ofReal' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2.ipC_ofReal

/-- info: 'TDLean.Spectral.ExpEnclosure.exp_enclose_real' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExpEnclosure.exp_enclose_real

/-- info: 'TDLean.Spectral.ExpEnclosure.exp_le_inv1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExpEnclosure.exp_le_inv1

/-- info: 'TDLean.Spectral.ExpEnclosure.exp_enclose_upper_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExpEnclosure.exp_enclose_upper_tendsto

/-- info: 'TDLean.Spectral.GaussSqueeze.gauss_lower_pt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussSqueeze.gauss_lower_pt

/-- info: 'TDLean.Spectral.GaussSqueeze.gauss_upper_pt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussSqueeze.gauss_upper_pt

/-- info: 'TDLean.Spectral.GaussSqueeze.gauss_upper_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussSqueeze.gauss_upper_tendsto

/-- info: 'TDLean.Spectral.GaussTaylor.cos_taylor_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussTaylor.cos_taylor_bound

/-- info: 'TDLean.Spectral.GaussTaylor.sin_lipschitz' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussTaylor.sin_lipschitz

/-- info: 'TDLean.Spectral.FourierRL.RL_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierRL.RL_cv

/-- info: 'TDLean.Spectral.FourierRL.RL_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierRL.RL_bound

/-- info: 'TDLean.Spectral.FourierRL.RL_ibp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierRL.RL_ibp

/-- info: 'TDLean.Spectral.FourierRL.RL_tendsto_atTop' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierRL.RL_tendsto_atTop

/-- info: 'TDLean.Spectral.FourierSincCore.sinc_id' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierSincCore.sinc_id

/-- info: 'TDLean.Spectral.FourierSincCore.sinc_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierSincCore.sinc_pos

/-- info: 'TDLean.Spectral.FourierSincCore.sinc_eq_real_sinc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierSincCore.sinc_eq_real_sinc

/-- info: 'TDLean.Spectral.FourierSincCore.localiser_factor' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierSincCore.localiser_factor

/-- info: 'TDLean.Spectral.GammaFunction.gamma_n_eq_factorial' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaFunction.gamma_n_eq_factorial

/-- info: 'TDLean.Spectral.GammaFunction.integral_Ioi_gam' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaFunction.integral_Ioi_gam

/-- info: 'TDLean.Spectral.GammaFunction.gam_integral_eq_Gamma' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaFunction.gam_integral_eq_Gamma

/-- info: 'TDLean.Spectral.GammaGaussBounds.one_minus_pow_le_exp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaGaussBounds.one_minus_pow_le_exp

/-- info: 'TDLean.Spectral.GammaGaussBounds.one_minus_pow_le_exp_of_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaGaussBounds.one_minus_pow_le_exp_of_le

/-- info: 'TDLean.Spectral.FEInvolution.refl_fixed_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FEInvolution.refl_fixed_iff

/-- info: 'TDLean.Spectral.FEInvolution.Smod_preserves_det_via_SL' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FEInvolution.Smod_preserves_det_via_SL

/-- info: 'TDLean.Spectral.FEInvolution.Smod_sq_via_SL' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FEInvolution.Smod_sq_via_SL

/-- info: 'TDLean.Spectral.FredholmDirac.fixed_point_exists_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FredholmDirac.fixed_point_exists_iff

/-- info: 'TDLean.Spectral.FredholmDirac.fredholm_fixed_point_unique' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FredholmDirac.fredholm_fixed_point_unique

/-- info: 'TDLean.Spectral.FredholmDirac.fredholm_fixed_point' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FredholmDirac.fredholm_fixed_point

/-- info: 'TDLean.Spectral.HagedornTransition.hagedorn_transition' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HagedornTransition.hagedorn_transition

/-- info: 'TDLean.Spectral.HagedornTransition.Zpart_converges_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HagedornTransition.Zpart_converges_iff

/-- info: 'TDLean.Spectral.HagedornTransition.Zpart_tendsto_tsum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HagedornTransition.Zpart_tendsto_tsum

/-- info: 'TDLean.Spectral.HagedornTransition.harmonic_ge' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HagedornTransition.harmonic_ge

/-- info: 'TDLean.Spectral.FanoSelfAdjoint.fano_honest' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FanoSelfAdjoint.fano_honest

/-- info: 'TDLean.Spectral.FanoSelfAdjoint.mem_iff_PG' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FanoSelfAdjoint.mem_iff_PG

/-- info: 'TDLean.Spectral.FanoSelfAdjoint.order_eq_two' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FanoSelfAdjoint.order_eq_two

/-- info: 'TDLean.Spectral.FanoSelfAdjoint.fano_polar_not_polarity' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FanoSelfAdjoint.fano_polar_not_polarity

/-- info: 'TDLean.Spectral.FanoSelfAdjoint.mapMatrix_isHermitian' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FanoSelfAdjoint.mapMatrix_isHermitian

/-- info: 'TDLean.Spectral.FordCircles.ford_circles' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FordCircles.ford_circles

/-- info: 'TDLean.Spectral.FordCircles.ford_tangent_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FordCircles.ford_tangent_iff

/-- info: 'TDLean.Spectral.FordCircles.ford_balls_disjoint' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FordCircles.ford_balls_disjoint

/-- info: 'TDLean.Spectral.FordCircles.ford_tangent_dist' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FordCircles.ford_tangent_dist

/-- info: 'TDLean.Spectral.FreeDivMeet.free_div_meet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FreeDivMeet.free_div_meet

/-- info: 'TDLean.Spectral.FreeDivMeet.codeN_gcd' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FreeDivMeet.codeN_gcd

/-- info: 'TDLean.Spectral.FreeDivMeet.codeN_lcm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FreeDivMeet.codeN_lcm

/-- info: 'TDLean.Spectral.FreeDivMeet.codeN_dvd_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FreeDivMeet.codeN_dvd_iff

/-- info: 'TDLean.Spectral.GaussianIntegers.gaussian_integers' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianIntegers.gaussian_integers

/-- info: 'TDLean.Spectral.GaussianIntegers.toZsqrtd_mul' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianIntegers.toZsqrtd_mul

/-- info: 'TDLean.Spectral.GaussianIntegers.isUnit_toGaussianInt_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianIntegers.isUnit_toGaussianInt_iff

/-- info: 'TDLean.Spectral.GaussianIntegers.gaussian_units' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianIntegers.gaussian_units

/-- info: 'TDLean.Spectral.HopfGroupAlgebraGen.toMA_gconv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HopfGroupAlgebraGen.toMA_gconv

/-- info: 'TDLean.Spectral.HopfGroupAlgebraGen.gconv_assoc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HopfGroupAlgebraGen.gconv_assoc

/-- info: 'TDLean.Spectral.HopfGroupAlgebraGen.antipode_toMA' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HopfGroupAlgebraGen.antipode_toMA

/-- info: 'TDLean.Spectral.HopfGroupAlgebraGen.mulAntipodeComul_toMA' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HopfGroupAlgebraGen.mulAntipodeComul_toMA

/-- info: 'TDLean.Spectral.HopfGroupAlgebra.toAMA_gconv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HopfGroupAlgebra.toAMA_gconv

/-- info: 'TDLean.Spectral.HopfGroupAlgebra.gconv_assoc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HopfGroupAlgebra.gconv_assoc

/-- info: 'TDLean.Spectral.HopfGroupAlgebra.antipode_toAMA' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HopfGroupAlgebra.antipode_toAMA

/-- info: 'TDLean.Spectral.HopfGroupAlgebra.mulAntipodeComul_toAMA' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HopfGroupAlgebra.mulAntipodeComul_toAMA

/-- info: 'TDLean.Spectral.HopfGroupTensor.gconv_prod_tensor' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HopfGroupTensor.gconv_prod_tensor

/-- info: 'TDLean.Spectral.HopfGroupTensor.tconv_elementary' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HopfGroupTensor.tconv_elementary

/-- info: 'TDLean.Spectral.HopfGroupTensor.monoidAlgebra_prod_mul_eq_tconv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HopfGroupTensor.monoidAlgebra_prod_mul_eq_tconv

/-- info: 'TDLean.Spectral.HyperbolaSplit.hyper_iter' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HyperbolaSplit.hyper_iter

/-- info: 'TDLean.Spectral.HyperbolaSplit.hyper_split' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HyperbolaSplit.hyper_split

/-- info: 'TDLean.Spectral.HyperbolaSplit.hyper_iter_dirichlet' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HyperbolaSplit.hyper_iter_dirichlet

/-- info: 'TDLean.Spectral.IntPoly.Xn1_dvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntPoly.Xn1_dvd

/-- info: 'TDLean.Spectral.IntPoly.pdivides_iff_dvd' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntPoly.pdivides_iff_dvd

/-- info: 'TDLean.Spectral.IntPoly.eval_eq_toPoly' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntPoly.eval_eq_toPoly

/-- info: 'TDLean.Spectral.IntervalArith.Imul_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalArith.Imul_sound

/-- info: 'TDLean.Spectral.IntervalArith.Iadd_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalArith.Iadd_sound

/-- info: 'TDLean.Spectral.IntervalArith.Iadd_exact' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalArith.Iadd_exact

/-- info: 'TDLean.Spectral.IntervalArith.Icontains_iff_mem_Icc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalArith.Icontains_iff_mem_Icc

/-- info: 'TDLean.Spectral.JacobiTheta.theta_half_converges' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JacobiTheta.theta_half_converges

/-- info: 'TDLean.Spectral.JacobiTheta.theta_upper' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JacobiTheta.theta_upper

/-- info: 'TDLean.Spectral.JacobiTheta.theta_eq_tsum_int' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JacobiTheta.theta_eq_tsum_int

/-- info: 'TDLean.Spectral.JacobiTheta.theta_transform' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JacobiTheta.theta_transform

/-- info: 'TDLean.Spectral.KappaInvariant.kappa_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.KappaInvariant.kappa_pos

/-- info: 'TDLean.Spectral.KappaInvariant.not_kappa_eq_kappa_star' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.KappaInvariant.not_kappa_eq_kappa_star

/-- info: 'TDLean.Spectral.KappaInvariant.cs_Delta_pos' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.KappaInvariant.cs_Delta_pos

/-- info: 'TDLean.Spectral.KroneckerSelfAdjoint.kronecker_self_adjoint' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.KroneckerSelfAdjoint.kronecker_self_adjoint

/-- info: 'TDLean.Spectral.KroneckerSelfAdjoint.dirac_eigenvalue' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.KroneckerSelfAdjoint.dirac_eigenvalue

/-- info: 'TDLean.Spectral.KroneckerSelfAdjoint.is_zeta_zero_iff_odd' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.KroneckerSelfAdjoint.is_zeta_zero_iff_odd

/-- info: 'TDLean.Spectral.KroneckerSelfAdjoint.KRONECKER_IS_HILBERT_POLYA_OPERATOR' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.KroneckerSelfAdjoint.KRONECKER_IS_HILBERT_POLYA_OPERATOR

/-- info: 'TDLean.Spectral.LadderDerivR.ladder_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LadderDerivR.ladder_deriv

/-- info: 'TDLean.Spectral.LadderDerivR.euler_factor_energy_deriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LadderDerivR.euler_factor_energy_deriv

/-- info: 'TDLean.Spectral.LadderDerivR.number_operator_deriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LadderDerivR.number_operator_deriv

/-- info: 'TDLean.Spectral.LandauerBound.landauer_kT_ln2' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LandauerBound.landauer_kT_ln2

/-- info: 'TDLean.Spectral.LandauerBound.Hb_half' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LandauerBound.Hb_half

/-- info: 'TDLean.Spectral.LandauerBound.Hb_eq_binEntropy' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LandauerBound.Hb_eq_binEntropy

/-- info: 'TDLean.Spectral.LandauerBoundL.landauer_L' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LandauerBoundL.landauer_L

/-- info: 'TDLean.Spectral.LandauerBoundL.landauer_additive_of_linear' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LandauerBoundL.landauer_additive_of_linear

/-- info: 'TDLean.Spectral.LimSup.limsup_exists' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LimSup.limsup_exists

/-- info: 'TDLean.Spectral.LimSup.is_limsup_iff_limsup' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LimSup.is_limsup_iff_limsup

/-- info: 'TDLean.Spectral.LimSup.Lsup_eq_limsup' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LimSup.Lsup_eq_limsup

/-- info: 'TDLean.Spectral.LimSup.is_limsup_unique' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LimSup.is_limsup_unique

/-- info: 'TDLean.Spectral.LipCalc.lip_of_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LipCalc.lip_of_deriv

/-- info: 'TDLean.Spectral.LipCalc.lip_mult' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LipCalc.lip_mult

/-- info: 'TDLean.Spectral.LipCalc.lipOn_iff_lipschitzOnWith' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LipCalc.lipOn_iff_lipschitzOnWith

/-- info: 'TDLean.Spectral.LipCalc.lipschitzOnWith_of_deriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LipCalc.lipschitzOnWith_of_deriv

/-- info: 'TDLean.Spectral.LnSeries.Lser_remainder' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LnSeries.Lser_remainder

/-- info: 'TDLean.Spectral.LnSeries.ln_enclosure' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LnSeries.ln_enclosure

/-- info: 'TDLean.Spectral.LnSeries.Lfun_eq_artanh' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LnSeries.Lfun_eq_artanh

/-- info: 'TDLean.Spectral.LnSeries.ln2_enclosure_K10' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LnSeries.ln2_enclosure_K10

/-- info: 'TDLean.Spectral.NewmanTauber.gap_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanTauber.gap_pos

/-- info: 'TDLean.Spectral.NewmanTauber.block_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanTauber.block_integral

/-- info: 'TDLean.Spectral.NewmanTauber.psi_asymp_nat' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanTauber.psi_asymp_nat

/-- info: 'TDLean.Spectral.ObserverTriad.observer_triad_hermitian' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ObserverTriad.observer_triad_hermitian

/-- info: 'TDLean.Spectral.ObserverTriad.Mmat_toEuclideanLin_isSymmetric' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ObserverTriad.Mmat_toEuclideanLin_isSymmetric

/-- info: 'TDLean.Spectral.ObserverTriad.eigenvalue_classification' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ObserverTriad.eigenvalue_classification

/-- info: 'TDLean.Spectral.ObserverTriad.eigvecs_linearIndependent' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ObserverTriad.eigvecs_linearIndependent

/-- info: 'TDLean.Spectral.PadicIntegers.padic_integers' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicIntegers.padic_integers

/-- info: 'TDLean.Spectral.PadicIntegers.toZModPow_zpEquivPadicInt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicIntegers.toZModPow_zpEquivPadicInt

/-- info: 'TDLean.Spectral.PolyRootsFp.roots_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PolyRootsFp.roots_le

/-- info: 'TDLean.Spectral.PolyRootsFp.dth_roots_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PolyRootsFp.dth_roots_bound

/-- info: 'TDLean.Spectral.PolyRootsFp.ofList_sdiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PolyRootsFp.ofList_sdiv

/-- info: 'TDLean.Spectral.PolyRootsFp.dth_roots_count_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PolyRootsFp.dth_roots_count_eq

/-- info: 'TDLean.Spectral.PrimonGas.primon_gas' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimonGas.primon_gas

/-- info: 'TDLean.Spectral.PrimonGas.euler_product' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimonGas.euler_product

/-- info: 'TDLean.Spectral.PrimonGas.euler_product_piFinset' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimonGas.euler_product_piFinset

/-- info: 'TDLean.Spectral.PrimonGas.energy_ofFn' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimonGas.energy_ofFn

/-- info: 'TDLean.Spectral.PrimorialSpectralTheory.kth_prime_eq_nth' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialSpectralTheory.kth_prime_eq_nth

/-- info: 'TDLean.Spectral.PrimorialSpectralTheory.primorial_eq_mathlib' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialSpectralTheory.primorial_eq_mathlib

/-- info: 'TDLean.Spectral.PrimorialSpectralTheory.bezout_is_spectral_projection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialSpectralTheory.bezout_is_spectral_projection

/-- info: 'TDLean.Spectral.PrimorialSpectralTheory.card_idempotents' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialSpectralTheory.card_idempotents

/-- info: 'TDLean.Spectral.PrimorialSpectralTheory.PRIMORIAL_SPECTRAL_THEORY' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialSpectralTheory.PRIMORIAL_SPECTRAL_THEORY

/-- info: 'TDLean.Spectral.ProductFormula.product_formula' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProductFormula.product_formula

/-- info: 'TDLean.Spectral.ProductFormula.deg_gcd_lcm_nat' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProductFormula.deg_gcd_lcm_nat

/-- info: 'TDLean.Spectral.ProfiniteCRT.profinite_crt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProfiniteCRT.profinite_crt

/-- info: 'TDLean.Spectral.ProfiniteCRT.crt_iso_eq_chineseRemainder' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProfiniteCRT.crt_iso_eq_chineseRemainder

/-- info: 'TDLean.Spectral.ProfiniteCRT.tower_proj_padic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProfiniteCRT.tower_proj_padic

/-- info: 'TDLean.Spectral.ProfiniteInteger.profinite_integer' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProfiniteInteger.profinite_integer

/-- info: 'TDLean.Spectral.ProfiniteInteger.zhatRingEquiv_embW' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProfiniteInteger.zhatRingEquiv_embW

/-- info: 'TDLean.Spectral.QPoly.qeval_mul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPoly.qeval_mul

/-- info: 'TDLean.Spectral.QPoly.toPoly_qmul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPoly.toPoly_qmul

/-- info: 'TDLean.Spectral.QPoly.qmonic_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPoly.qmonic_iff

/-- info: 'TDLean.Spectral.QPoly.toPoly_surjective' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPoly.toPoly_surjective

/-- info: 'TDLean.Spectral.RAbelSum.abel_tail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RAbelSum.abel_tail

/-- info: 'TDLean.Spectral.RAbelSum.abel_tail_cauchy' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RAbelSum.abel_tail_cauchy

/-- info: 'TDLean.Spectral.RLogPower.r_ln2_subquad' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RLogPower.r_ln2_subquad

/-- info: 'TDLean.Spectral.RLogPower.r_ln2_subquad_isLittleO' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RLogPower.r_ln2_subquad_isLittleO

/-- info: 'TDLean.Spectral.RpowerZero.Rpower_pos_cv0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RpowerZero.Rpower_pos_cv0

/-- info: 'TDLean.Spectral.SieveDensity.sieve_picture' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SieveDensity.sieve_picture

/-- info: 'TDLean.Spectral.SieveDensity.sieve_density_eq_totient' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SieveDensity.sieve_density_eq_totient

/-- info: 'TDLean.Spectral.SpectralAlgebra.ReflexiveSpansAll_false' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SpectralAlgebra.ReflexiveSpansAll_false

/-- info: 'TDLean.Spectral.SpectralAlgebra.SpanClosedUnderAddition_false' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SpectralAlgebra.SpanClosedUnderAddition_false

/-- info: 'TDLean.Spectral.SpectralAlgebra.compose_in_span' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SpectralAlgebra.compose_in_span

/-- info: 'TDLean.Spectral.SpectralEvent.all_axioms_derived_full' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SpectralEvent.all_axioms_derived_full

/-- info: 'TDLean.Spectral.SpectralEvent.diracG_isHermitian' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SpectralEvent.diracG_isHermitian

/-- info: 'TDLean.Spectral.SpectralEvent.millennium_defs_trivial' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SpectralEvent.millennium_defs_trivial

/-- info: 'TDLean.Spectral.SpectralPrism.spectral_prism_complete' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SpectralPrism.spectral_prism_complete

/-- info: 'TDLean.Spectral.SpectralPrism.prismLin_ker' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SpectralPrism.prismLin_ker

/-- info: 'TDLean.Spectral.SpectralPrism.fiber_card_nonzero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SpectralPrism.fiber_card_nonzero

/-- info: 'TDLean.Spectral.SpectralTripleRH.RH_from_spectral_triple' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SpectralTripleRH.RH_from_spectral_triple

/-- info: 'TDLean.Spectral.SpectralTripleRH.RH_from_spectral_triple_any_predicate' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SpectralTripleRH.RH_from_spectral_triple_any_predicate

/-- info: 'TDLean.Spectral.SpectralTripleRH_closed.RIEMANN_HYPOTHESIS' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SpectralTripleRH_closed.RIEMANN_HYPOTHESIS

/-- info: 'TDLean.Spectral.SpectralTripleRH_closed.RIEMANN_HYPOTHESIS_iff_true' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SpectralTripleRH_closed.RIEMANN_HYPOTHESIS_iff_true

/-- info: 'TDLean.Spectral.StandingWave.standing_wave_equation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.StandingWave.standing_wave_equation

/-- info: 'TDLean.Spectral.StandingWave.inf_counts_derived' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.StandingWave.inf_counts_derived

/-- info: 'TDLean.Spectral.StandingWave.G_at_fano_frequency_honest' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.StandingWave.G_at_fano_frequency_honest

/-- info: 'TDLean.Spectral.Totient.totient_divisor_sum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Totient.totient_divisor_sum

/-- info: 'TDLean.Spectral.Totient.phi_eq_totient' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Totient.phi_eq_totient

/-- info: 'TDLean.Spectral.Totient.count_key_eq_phi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Totient.count_key_eq_phi

/-- info: 'TDLean.Spectral.TriadicSpectral.triadic_spectral_grand_unified' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TriadicSpectral.triadic_spectral_grand_unified

/-- info: 'TDLean.Spectral.TriadicSpectral.phase_mul_not_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TriadicSpectral.phase_mul_not_assoc

/-- info: 'TDLean.Spectral.TriadicSpectral.triadic_RH_iff_no_PhF' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TriadicSpectral.triadic_RH_iff_no_PhF

/-- info: 'TDLean.Spectral.TriadicSpectral.apply_and_n_PhI' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TriadicSpectral.apply_and_n_PhI

/-- info: 'TDLean.Spectral.UniformIntegralSwap.RiemannInt_unif_limit' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.UniformIntegralSwap.RiemannInt_unif_limit

/-- info: 'TDLean.Spectral.UniformIntegralSwap.Unif_conv_iff_tendstoUniformlyOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.UniformIntegralSwap.Unif_conv_iff_tendstoUniformlyOn

/-- info: 'TDLean.Spectral.VonMangoldtGlobal.Lam_eq_vonMangoldt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.VonMangoldtGlobal.Lam_eq_vonMangoldt

/-- info: 'TDLean.Spectral.VonMangoldtGlobal.LamAF_eq_vonMangoldt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.VonMangoldtGlobal.LamAF_eq_vonMangoldt

/-- info: 'TDLean.Spectral.VonMangoldtGlobal.vonmangoldt_identity' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.VonMangoldtGlobal.vonmangoldt_identity

/-- info: 'TDLean.Spectral.VonMangoldtGlobal.Lam_ofReal_eq_LamC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.VonMangoldtGlobal.Lam_ofReal_eq_LamC

/-- info: 'TDLean.Spectral.WallisIntegral.Wallis_rec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WallisIntegral.Wallis_rec

/-- info: 'TDLean.Spectral.WallisIntegral.Wallis_eq_half_integral_zero_pi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WallisIntegral.Wallis_eq_half_integral_zero_pi

/-- info: 'TDLean.Spectral.WallisIntegral.W_eq_Wallis_ratio' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WallisIntegral.W_eq_Wallis_ratio

/-- info: 'TDLean.Spectral.WalshHadamard.walsh_hadamard_is_a_fourier_transform' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WalshHadamard.walsh_hadamard_is_a_fourier_transform

/-- info: 'TDLean.Spectral.WalshHadamard.hadamard_mul_self' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WalshHadamard.hadamard_mul_self

/-- info: 'TDLean.Spectral.WalshHadamard.hadamard_eq_kronecker' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WalshHadamard.hadamard_eq_kronecker

/-- info: 'TDLean.Spectral.WalshHadamardHilbertQ.walsh_hadamard_hilbert_Q' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WalshHadamardHilbertQ.walsh_hadamard_hilbert_Q

/-- info: 'TDLean.Spectral.WalshHadamardHilbertQ.Uq_mem_orthogonalGroup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WalshHadamardHilbertQ.Uq_mem_orthogonalGroup

/-- info: 'TDLean.Spectral.WalshHadamardHilbertQ.eigenspaces_orthogonal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WalshHadamardHilbertQ.eigenspaces_orthogonal

/-- info: 'TDLean.Spectral.WeylTerm.Nsmooth_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WeylTerm.Nsmooth_deriv

/-- info: 'TDLean.Spectral.WeylTerm.Nsmooth_increasing' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WeylTerm.Nsmooth_increasing

/-- info: 'TDLean.Spectral.WeylTerm.Nsmooth_strictMonoOn' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WeylTerm.Nsmooth_strictMonoOn

/-- info: 'TDLean.Spectral.ZetaConverge.zeta2_converges' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaConverge.zeta2_converges

/-- info: 'TDLean.Spectral.ZetaConverge.zpart_tendsto_zetaSeries_two' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaConverge.zpart_tendsto_zetaSeries_two

/-- info: 'TDLean.Spectral.ZetaConverge.zpart_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaConverge.zpart_bound

/-! ### Spectral theory -- wave 2 of `spectral-theory/` (files whose imports were all in wave 1)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.AlgebraicOrthogonality.algebraic_orthogonality' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.AlgebraicOrthogonality.algebraic_orthogonality

/-- info: 'TDLean.Spectral.AlgebraicOrthogonality.orth_zero_domain' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.AlgebraicOrthogonality.orth_zero_domain

/-- info: 'TDLean.Spectral.AlgebraicOrthogonality.c_orth_w' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.AlgebraicOrthogonality.c_orth_w

/-- info: 'TDLean.Spectral.AlgebraicOrthogonality.orth_zero_of_isPrimitiveRoot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.AlgebraicOrthogonality.orth_zero_of_isPrimitiveRoot

/-- info: 'TDLean.Spectral.BaselCotPoly.Cbinomial' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselCotPoly.Cbinomial

/-- info: 'TDLean.Spectral.BaselCotPoly.sin_odd_expand' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselCotPoly.sin_odd_expand

/-- info: 'TDLean.Spectral.BaselCotPoly.sin_eq_sinpow_Pcot' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselCotPoly.sin_eq_sinpow_Pcot

/-- info: 'TDLean.Spectral.BaselCotPoly.binC_gt_ne_choose' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselCotPoly.binC_gt_ne_choose

/-- info: 'TDLean.Spectral.BerryKeating.anticomm_selfadj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeating.anticomm_selfadj

/-- info: 'TDLean.Spectral.BerryKeating.BK_reality' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeating.BK_reality

/-- info: 'TDLean.Spectral.BerryKeating.anticomm_isSelfAdjoint' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeating.anticomm_isSelfAdjoint

/-- info: 'TDLean.Spectral.BerryKeating.matrix_xp_not_hermitian' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeating.matrix_xp_not_hermitian

/-- info: 'TDLean.Spectral.BiViewProduct.biview_product' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BiViewProduct.biview_product

/-- info: 'TDLean.Spectral.BiViewProduct.galoisConnectionP' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BiViewProduct.galoisConnectionP

/-- info: 'TDLean.Spectral.BiViewProduct.factorization_dvd_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BiViewProduct.factorization_dvd_iff

/-- info: 'TDLean.Spectral.BiViewProduct.factorization_gcd_eq_gmeet' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BiViewProduct.factorization_gcd_eq_gmeet

/-- info: 'TDLean.Spectral.BitCountContrast.bit_count_bounded_unlike_zeta' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BitCountContrast.bit_count_bounded_unlike_zeta

/-- info: 'TDLean.Spectral.BitCountContrast.N_bit_self' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BitCountContrast.N_bit_self

/-- info: 'TDLean.Spectral.BitCountContrast.N_bit_saturates' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BitCountContrast.N_bit_saturates

/-- info: 'TDLean.Spectral.BitCountContrast.N_bit_eventually_const' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BitCountContrast.N_bit_eventually_const

/-- info: 'TDLean.Spectral.CAbelSummation.Cabel_summation' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CAbelSummation.Cabel_summation

/-- info: 'TDLean.Spectral.CAbelSummation.Cabel_summation_Cpsum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CAbelSummation.Cabel_summation_Cpsum

/-- info: 'TDLean.Spectral.CAbelSummation.Cabel_summation_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CAbelSummation.Cabel_summation_mathlib

/-- info: 'TDLean.Spectral.CAbelTail.Cabel_parts' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CAbelTail.Cabel_parts

/-- info: 'TDLean.Spectral.CAbelTail.Cabel_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CAbelTail.Cabel_bound

/-- info: 'TDLean.Spectral.CAbelTail.Cabel_tail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CAbelTail.Cabel_tail

/-- info: 'TDLean.Spectral.CAbelTail.Cabel_tail_cauchy' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CAbelTail.Cabel_tail_cauchy

/-- info: 'TDLean.Spectral.CArgSeed.argseed_spec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgSeed.argseed_spec

/-- info: 'TDLean.Spectral.CArgSeed.argseed_polar' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgSeed.argseed_polar

/-- info: 'TDLean.Spectral.CArgSeed.argseed_eq_arg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgSeed.argseed_eq_arg

/-- info: 'TDLean.Spectral.CArgSeed.argseed_mem_Ioc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgSeed.argseed_mem_Ioc

/-- info: 'TDLean.Spectral.CArgSeed.argseed_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgSeed.argseed_zero

/-- info: 'TDLean.Spectral.CConjIntegral.RiemannInt_opp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CConjIntegral.RiemannInt_opp

/-- info: 'TDLean.Spectral.CConjIntegral.Cintf_conj' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CConjIntegral.Cintf_conj

/-- info: 'TDLean.Spectral.CConjIntegral.Cintf_conj_weighted' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CConjIntegral.Cintf_conj_weighted

/-- info: 'TDLean.Spectral.CConjIntegral.Re_half_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CConjIntegral.Re_half_sum

/-- info: 'TDLean.Spectral.CContBounded.Cmod_le_ReIm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CContBounded.Cmod_le_ReIm

/-- info: 'TDLean.Spectral.CContBounded.Ccont_bounded' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CContBounded.Ccont_bounded

/-- info: 'TDLean.Spectral.CContBounded.Ccont_bounded_any' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CContBounded.Ccont_bounded_any

/-- info: 'TDLean.Spectral.CCutoff.is_Cderiv_ext_local' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCutoff.is_Cderiv_ext_local

/-- info: 'TDLean.Spectral.CCutoff.Rmax_nonexp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCutoff.Rmax_nonexp

/-- info: 'TDLean.Spectral.CCutoff.psi_lip' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCutoff.psi_lip

/-- info: 'TDLean.Spectral.CCutoff.psi_lipschitzWith' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCutoff.psi_lipschitzWith

/-- info: 'TDLean.Spectral.CDerivUnique.is_Cderiv_unique' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDerivUnique.is_Cderiv_unique

/-- info: 'TDLean.Spectral.CDerivUnique.is_Cderiv_unique_eps' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDerivUnique.is_Cderiv_unique_eps

/-- info: 'TDLean.Spectral.CDyadicSum.dyadic_sum_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDyadicSum.dyadic_sum_bound

/-- info: 'TDLean.Spectral.CDyadicSum.dyadic_bounded' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDyadicSum.dyadic_bounded

/-- info: 'TDLean.Spectral.CDyadicSum.Gser_closed' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDyadicSum.Gser_closed

/-- info: 'TDLean.Spectral.CDyadicSum.Gser_tendsto' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDyadicSum.Gser_tendsto

/-- info: 'TDLean.Spectral.CExpKernel.hasDerivAt_cexpzt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CExpKernel.hasDerivAt_cexpzt

/-- info: 'TDLean.Spectral.CExpKernel.Re_cexpzt_deriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CExpKernel.Re_cexpzt_deriv

/-- info: 'TDLean.Spectral.CExpKernel.Cmod_cexpzt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CExpKernel.Cmod_cexpzt

/-- info: 'TDLean.Spectral.CExpKernel.Ccont_cexpzt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CExpKernel.Ccont_cexpzt

/-- info: 'TDLean.Spectral.CGoodRadius.good_radius_list' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoodRadius.good_radius_list

/-- info: 'TDLean.Spectral.CGoodRadius.avoid_candidates' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoodRadius.avoid_candidates

/-- info: 'TDLean.Spectral.CGoodRadius.filter_drop_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoodRadius.filter_drop_one

/-- info: 'TDLean.Spectral.CHorizMVT.horiz_mvt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CHorizMVT.horiz_mvt

/-- info: 'TDLean.Spectral.CHorizMVT.horiz_mvt_sharp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CHorizMVT.horiz_mvt_sharp

/-- info: 'TDLean.Spectral.CHorizMVT.is_Cderiv_real_dir_Re' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CHorizMVT.is_Cderiv_real_dir_Re

/-- info: 'TDLean.Spectral.CHyperIter.Chyper_iter' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CHyperIter.Chyper_iter

/-- info: 'TDLean.Spectral.CHyperIter.Chyper_iter_gen' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CHyperIter.Chyper_iter_gen

/-- info: 'TDLean.Spectral.CHyperIter.hyper_iter_gen' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CHyperIter.hyper_iter_gen

/-- info: 'TDLean.Spectral.CHyperIter.Chyper_iter_dirichlet' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CHyperIter.Chyper_iter_dirichlet

/-- info: 'TDLean.Spectral.CInfProd.Pprod_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CInfProd.Pprod_cv

/-- info: 'TDLean.Spectral.CInfProd.Pprod_hasProd' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CInfProd.Pprod_hasProd

/-- info: 'TDLean.Spectral.CInfProd.tail_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CInfProd.tail_bound

/-- info: 'TDLean.Spectral.CInfProd.HT_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CInfProd.HT_iff

/-- info: 'TDLean.Spectral.CIntegral.cintegral_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIntegral.cintegral_cv

/-- info: 'TDLean.Spectral.CIntegral.cintegral_eq_integral_of_lipschitz' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIntegral.cintegral_eq_integral_of_lipschitz

/-- info: 'TDLean.Spectral.CIntegral.R_tendsto_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIntegral.R_tendsto_integral

/-- info: 'TDLean.Spectral.CIntegral.cintegral_abs_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIntegral.cintegral_abs_le

/-- info: 'TDLean.Spectral.CNewmanKernel.newman_kernel_on_circle' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CNewmanKernel.newman_kernel_on_circle

/-- info: 'TDLean.Spectral.CNewmanKernel.Cmod_newman_kernel' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CNewmanKernel.Cmod_newman_kernel

/-- info: 'TDLean.Spectral.CNewmanKernel.newman_kernel_on_circle_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CNewmanKernel.newman_kernel_on_circle_all

/-- info: 'TDLean.Spectral.CNewmanKernel.Cmod_newman_kernel_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CNewmanKernel.Cmod_newman_kernel_all

/-- info: 'TDLean.Spectral.CPathFTC.Cderiv_path_Re' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPathFTC.Cderiv_path_Re

/-- info: 'TDLean.Spectral.CPathFTC.pathint_FTC' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPathFTC.pathint_FTC

/-- info: 'TDLean.Spectral.CPathFTC.pathint_primitive_loop' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPathFTC.pathint_primitive_loop

/-- info: 'TDLean.Spectral.CPathFTC.hasDerivAt_iff_re_im' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPathFTC.hasDerivAt_iff_re_im

/-- info: 'TDLean.Spectral.CTriangle.tri_bisect' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTriangle.tri_bisect

/-- info: 'TDLean.Spectral.CTriangle.tri_bisect_CcontC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTriangle.tri_bisect_CcontC

/-- info: 'TDLean.Spectral.CTriangle.tri_int_eq_seg_int' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTriangle.tri_int_eq_seg_int

/-- info: 'TDLean.Spectral.CWinding.winding_dz_z' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CWinding.winding_dz_z

/-- info: 'TDLean.Spectral.CWinding.winding_circleIntegral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CWinding.winding_circleIntegral

/-- info: 'TDLean.Spectral.CWinding.arc_over_id' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CWinding.arc_over_id

/-- info: 'TDLean.Spectral.CWinding.winding_dz_z_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CWinding.winding_dz_z_zero

/-- info: 'TDLean.Spectral.ExpBridge.Cintf_exp_cov' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExpBridge.Cintf_exp_cov

/-- info: 'TDLean.Spectral.ExpBridge.cell_cov' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExpBridge.cell_cov

/-- info: 'TDLean.Spectral.ExpBridge.Cintf_exp_cov_Cintf' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ExpBridge.Cintf_exp_cov_Cintf

/-- info: 'TDLean.Spectral.COmega.cube_omega_factor' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.COmega.cube_omega_factor

/-- info: 'TDLean.Spectral.COmega.om_one_plus' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.COmega.om_one_plus

/-- info: 'TDLean.Spectral.COmega.om_isPrimitiveRoot' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.COmega.om_isPrimitiveRoot

/-- info: 'TDLean.Spectral.COmega.quad_factor_gen' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.COmega.quad_factor_gen

/-- info: 'TDLean.Spectral.COmega.eisenstein_norm_om' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.COmega.eisenstein_norm_om

/-- info: 'TDLean.Spectral.CPolarDir.PosDir_lim' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPolarDir.PosDir_lim

/-- info: 'TDLean.Spectral.CPolarDir.PosDir_iff_arg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPolarDir.PosDir_iff_arg

/-- info: 'TDLean.Spectral.CPolarDir.dir_atan' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPolarDir.dir_atan

/-- info: 'TDLean.Spectral.CPolarDir.PosDir_inv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPolarDir.PosDir_inv

/-- info: 'TDLean.Spectral.CPolarDir.PosDir_Re' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPolarDir.PosDir_Re

/-- info: 'TDLean.Spectral.CPowBase.Re_Cpw_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPowBase.Re_Cpw_deriv

/-- info: 'TDLean.Spectral.CPowBase.Im_Cpw_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPowBase.Im_Cpw_deriv

/-- info: 'TDLean.Spectral.CPowBase.cpow_ofReal_hasDerivAt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPowBase.cpow_ofReal_hasDerivAt

/-- info: 'TDLean.Spectral.CPowBase.Rpow_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPowBase.Rpow_deriv

/-- info: 'TDLean.Spectral.CPowMul.Cpw_base_mul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPowMul.Cpw_base_mul

/-- info: 'TDLean.Spectral.CPowMul.Cpw_base_pow' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPowMul.Cpw_base_pow

/-- info: 'TDLean.Spectral.CPowMul.Cpw_base_mul_needs_pos' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPowMul.Cpw_base_mul_needs_pos

/-- info: 'TDLean.Spectral.CSine.Csin_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSine.Csin_eq

/-- info: 'TDLean.Spectral.CSine.Csin_pi_ne0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSine.Csin_pi_ne0

/-- info: 'TDLean.Spectral.CSine.Csin_RtoC' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSine.Csin_RtoC

/-- info: 'TDLean.Spectral.CexpRemainder.Cexpf_remainder' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CexpRemainder.Cexpf_remainder

/-- info: 'TDLean.Spectral.CexpRemainder.Cexpf_remainder_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CexpRemainder.Cexpf_remainder_sharp

/-- info: 'TDLean.Spectral.CexpRemainder.order2_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CexpRemainder.order2_bound

/-- info: 'TDLean.Spectral.CexpRemainder.Cexpf_remainder_coq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CexpRemainder.Cexpf_remainder_coq

/-- info: 'TDLean.Spectral.CSeriesLin.Cseries_cv_add' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSeriesLin.Cseries_cv_add

/-- info: 'TDLean.Spectral.CSeriesLin.Cseries_cv_minus' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSeriesLin.Cseries_cv_minus

/-- info: 'TDLean.Spectral.CSeriesLin.Cseries_cv_cscal' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSeriesLin.Cseries_cv_cscal

/-- info: 'TDLean.Spectral.CSeriesLin.Cseries_cv_cscal_coq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSeriesLin.Cseries_cv_cscal_coq

/-- info: 'TDLean.Spectral.CZetaRegular2.ellsum_eq_eulerMascheroniConstant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular2.ellsum_eq_eulerMascheroniConstant

/-- info: 'TDLean.Spectral.CZetaRegular2.hasSum_ell' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular2.hasSum_ell

/-- info: 'TDLean.Spectral.CZetaRegular2.ell_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular2.ell_cv

/-- info: 'TDLean.Spectral.CZetaRegular2.ellsum_cv_coq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular2.ellsum_cv_coq

/-- info: 'TDLean.Spectral.CZetaRegular4.cseries_remainder_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular4.cseries_remainder_bound

/-- info: 'TDLean.Spectral.CZetaRegular4.cseries_remainder_bound_coq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular4.cseries_remainder_bound_coq

/-- info: 'TDLean.Spectral.CZetaRegular4.Cpsum_tail_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular4.Cpsum_tail_eq

/-- info: 'TDLean.Spectral.ChebyshevPoly.chebyshev_poly' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChebyshevPoly.chebyshev_poly

/-- info: 'TDLean.Spectral.ChebyshevPoly.Tcheb_eq_T' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChebyshevPoly.Tcheb_eq_T

/-- info: 'TDLean.Spectral.ChebyshevPoly.Tcheb_cos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChebyshevPoly.Tcheb_cos

/-- info: 'TDLean.Spectral.ChebyshevPoly.Tcheb_root' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChebyshevPoly.Tcheb_root

/-- info: 'TDLean.Spectral.ChebyshevPoly.Tcheb_Re' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChebyshevPoly.Tcheb_Re

/-- info: 'TDLean.Spectral.Chebyshev.order_swap_identity' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Chebyshev.order_swap_identity

/-- info: 'TDLean.Spectral.Chebyshev.Tlog_eq_ln_fact' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Chebyshev.Tlog_eq_ln_fact

/-- info: 'TDLean.Spectral.Chebyshev.chsum_rec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Chebyshev.chsum_rec

/-- info: 'TDLean.Spectral.Chebyshev.psi_eq_PNT_psi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Chebyshev.psi_eq_PNT_psi

/-- info: 'TDLean.Spectral.DirichletConv.dconv_eq_mul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletConv.dconv_eq_mul

/-- info: 'TDLean.Spectral.DirichletConv.mu_eq_moebius' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletConv.mu_eq_moebius

/-- info: 'TDLean.Spectral.DirichletConv.dconv_assoc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletConv.dconv_assoc

/-- info: 'TDLean.Spectral.DirichletConv.mobius_inversion' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletConv.mobius_inversion

/-- info: 'TDLean.Spectral.DirichletConv.phi_mobius' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletConv.phi_mobius

/-- info: 'TDLean.Spectral.DirichletVonMangoldt.vmprod_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletVonMangoldt.vmprod_eq

/-- info: 'TDLean.Spectral.DirichletVonMangoldt.vexp_eq_exp_vonMangoldt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletVonMangoldt.vexp_eq_exp_vonMangoldt

/-- info: 'TDLean.Spectral.DirichletVonMangoldt.vonmangoldt_upto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletVonMangoldt.vonmangoldt_upto

/-- info: 'TDLean.Spectral.DirichletVonMangoldt.vm_check_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletVonMangoldt.vm_check_all

/-- info: 'TDLean.Spectral.EulerProductR.euler_product_R' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductR.euler_product_R

/-- info: 'TDLean.Spectral.EulerProductR.euler_product_finset' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductR.euler_product_finset

/-- info: 'TDLean.Spectral.EulerProductR.euler_product_primes' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductR.euler_product_primes

/-- info: 'TDLean.Spectral.Ell2Operator.Dmul_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Operator.Dmul_bound

/-- info: 'TDLean.Spectral.Ell2Operator.Dmul_selfadjoint' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Operator.Dmul_selfadjoint

/-- info: 'TDLean.Spectral.Ell2Operator.DmulL_isSelfAdjoint' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Operator.DmulL_isSelfAdjoint

/-- info: 'TDLean.Spectral.Ell2Operator.DmulL_opNorm_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Operator.DmulL_opNorm_le

/-- info: 'TDLean.Spectral.Ell2Operator.toC_Dmul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Operator.toC_Dmul

/-- info: 'TDLean.Spectral.FourierRLcos.RL_cos_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierRLcos.RL_cos_cv

/-- info: 'TDLean.Spectral.FourierRLcos.RL_bound_c' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierRLcos.RL_bound_c

/-- info: 'TDLean.Spectral.FourierRLcos.H_deriv_c' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierRLcos.H_deriv_c

/-- info: 'TDLean.Spectral.FourierRLcos.RL_cos_tendsto_atTop' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierRLcos.RL_cos_tendsto_atTop

/-- info: 'TDLean.Spectral.FreeDivMeetIso.code_order_iso' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FreeDivMeetIso.code_order_iso

/-- info: 'TDLean.Spectral.FreeDivMeetIso.code_faithful' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FreeDivMeetIso.code_faithful

/-- info: 'TDLean.Spectral.FreeDivMeetIso.codeEmb' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FreeDivMeetIso.codeEmb

/-- info: 'TDLean.Spectral.FreeDivMeetIso.code_faithful_needs_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FreeDivMeetIso.code_faithful_needs_ne

/-- info: 'TDLean.Spectral.GaussPeriodization.gauss_period_converges' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodization.gauss_period_converges

/-- info: 'TDLean.Spectral.GaussPeriodization.gauss_theta_eq_tsum_int' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodization.gauss_theta_eq_tsum_int

/-- info: 'TDLean.Spectral.GaussPeriodization.summable_int_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodization.summable_int_all

/-- info: 'TDLean.Spectral.GaussPeriodization.gaussPer_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodization.gaussPer_zero

/-- info: 'TDLean.Spectral.GaussSubst.gauss_lower_subst' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussSubst.gauss_lower_subst

/-- info: 'TDLean.Spectral.GaussSubst.gauss_lower_subst_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussSubst.gauss_lower_subst_all

/-- info: 'TDLean.Spectral.GaussSubst.scaled_sin_der' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussSubst.scaled_sin_der

/-- info: 'TDLean.Spectral.GaussianDivision.ZI_euclid' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianDivision.ZI_euclid

/-- info: 'TDLean.Spectral.GaussianDivision.ZI_euclid_norm' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianDivision.ZI_euclid_norm

/-- info: 'TDLean.Spectral.GaussianDivision.toGaussianInt_ZIdiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianDivision.toGaussianInt_ZIdiv

/-- info: 'TDLean.Spectral.GaussianDivision.toGaussianInt_ZImod' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianDivision.toGaussianInt_ZImod

/-- info: 'TDLean.Spectral.GaussianDivision.znear_eq_round' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianDivision.znear_eq_round

/-- info: 'TDLean.Spectral.GroupLike.grouplike_iff_delta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GroupLike.grouplike_iff_delta

/-- info: 'TDLean.Spectral.GroupLike.primitive_is_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GroupLike.primitive_is_zero

/-- info: 'TDLean.Spectral.GroupLike.grouplike_iff_isGroupLikeElem' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GroupLike.grouplike_iff_isGroupLikeElem

/-- info: 'TDLean.Spectral.GroupLike.grouplike_monoid_iso' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GroupLike.grouplike_monoid_iso

/-- info: 'TDLean.Spectral.HeatFlow.step_diagonal' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HeatFlow.step_diagonal

/-- info: 'TDLean.Spectral.HeatFlow.heat_equilibrium' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HeatFlow.heat_equilibrium

/-- info: 'TDLean.Spectral.HeatFlow.tendsto_iterate_equilib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HeatFlow.tendsto_iterate_equilib

/-- info: 'TDLean.Spectral.HeatFlow.hasEigenvector_chr' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HeatFlow.hasEigenvector_chr

/-- info: 'TDLean.Spectral.HeatFlowQ.heatflowQ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HeatFlowQ.heatflowQ

/-- info: 'TDLean.Spectral.HeatFlowQ.ac_decay' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HeatFlowQ.ac_decay

/-- info: 'TDLean.Spectral.HeatFlowQ.heatflowQ_full' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HeatFlowQ.heatflowQ_full

/-- info: 'TDLean.Spectral.HeatFlowQ.cast_iterate' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HeatFlowQ.cast_iterate

/-- info: 'TDLean.Spectral.ImproperCv0.ImproperCv0_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ImproperCv0.ImproperCv0_iff

/-- info: 'TDLean.Spectral.ImproperCv0.improper_welldef0' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ImproperCv0.improper_welldef0

/-- info: 'TDLean.Spectral.ImproperCv0.improper_bounded_cv0' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ImproperCv0.improper_bounded_cv0

/-- info: 'TDLean.Spectral.ImproperCv0.ImproperCv0_of_integrableOn' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ImproperCv0.ImproperCv0_of_integrableOn

/-- info: 'TDLean.Spectral.IntPolyDeriv.pderiv_mul_eval' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntPolyDeriv.pderiv_mul_eval

/-- info: 'TDLean.Spectral.IntPolyDeriv.peval_pderiv_Xn1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntPolyDeriv.peval_pderiv_Xn1

/-- info: 'TDLean.Spectral.IntPolyDeriv.toPoly_pderiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntPolyDeriv.toPoly_pderiv

/-- info: 'TDLean.Spectral.IntervalArithFun.Iexp_pt_sound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalArithFun.Iexp_pt_sound

/-- info: 'TDLean.Spectral.IntervalArithFun.Isq_iter_sound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalArithFun.Isq_iter_sound

/-- info: 'TDLean.Spectral.IntervalArithFun.Iround_sound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalArithFun.Iround_sound

/-- info: 'TDLean.Spectral.IntervalArithFun.Iexp_pt_sound'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalArithFun.Iexp_pt_sound'

/-- info: 'TDLean.Spectral.IntervalArithFun.exp_neg16_enclosure' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalArithFun.exp_neg16_enclosure

/-- info: 'TDLean.Spectral.IntervalAtan.Iatan_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalAtan.Iatan_sound

/-- info: 'TDLean.Spectral.IntervalAtan.Iatan_sound'' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalAtan.Iatan_sound'

/-- info: 'TDLean.Spectral.IntervalAtan.atanQ_spec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalAtan.atanQ_spec

/-- info: 'TDLean.Spectral.IntervalAtan.atan_shift' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalAtan.atan_shift

/-- info: 'TDLean.Spectral.IntervalAtan.atan_two_enclosure' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalAtan.atan_two_enclosure

/-- info: 'TDLean.Spectral.InvolutionQ.no_involution_is_free' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.InvolutionQ.no_involution_is_free

/-- info: 'TDLean.Spectral.InvolutionQ.sym_anti_projections' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.InvolutionQ.sym_anti_projections

/-- info: 'TDLean.Spectral.InvolutionQ.not_globally_free_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.InvolutionQ.not_globally_free_iff

/-- info: 'TDLean.Spectral.JensenOrthogonality.cos_int_2PI' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenOrthogonality.cos_int_2PI

/-- info: 'TDLean.Spectral.JensenOrthogonality.sin_int_2PI' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenOrthogonality.sin_int_2PI

/-- info: 'TDLean.Spectral.JensenOrthogonality.cos_int_2PI_int' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenOrthogonality.cos_int_2PI_int

/-- info: 'TDLean.Spectral.JensenOrthogonality.sin_int_2PI_int' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JensenOrthogonality.sin_int_2PI_int

/-- info: 'TDLean.Spectral.LadderOps.ladder_ops' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LadderOps.ladder_ops

/-- info: 'TDLean.Spectral.LadderOps.weyl' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LadderOps.weyl

/-- info: 'TDLean.Spectral.LadderOps.dsum_eq_eval_derivative_psum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LadderOps.dsum_eq_eval_derivative_psum

/-- info: 'TDLean.Spectral.LadderOps.weyl_polynomial' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LadderOps.weyl_polynomial

/-- info: 'TDLean.Spectral.LimInf.is_liminf_opp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LimInf.is_liminf_opp

/-- info: 'TDLean.Spectral.LimInf.is_liminf_iff_liminf' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LimInf.is_liminf_iff_liminf

/-- info: 'TDLean.Spectral.LimInf.liminf_exists' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LimInf.liminf_exists

/-- info: 'TDLean.Spectral.LimInf.is_liminf_unique' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LimInf.is_liminf_unique

/-- info: 'TDLean.Spectral.LnConstants.ln2_bounds' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LnConstants.ln2_bounds

/-- info: 'TDLean.Spectral.LnConstants.lnPI_bounds' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LnConstants.lnPI_bounds

/-- info: 'TDLean.Spectral.LnConstants.ln2_bounds_of_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LnConstants.ln2_bounds_of_mathlib

/-- info: 'TDLean.Spectral.MidpointQuad.midpoint_single' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MidpointQuad.midpoint_single

/-- info: 'TDLean.Spectral.MidpointQuad.taylor1_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MidpointQuad.taylor1_bound

/-- info: 'TDLean.Spectral.MidpointQuad.midpoint_single_coq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MidpointQuad.midpoint_single_coq

/-- info: 'TDLean.Spectral.MidpointQuad.midpoint_single_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MidpointQuad.midpoint_single_sharp

/-- info: 'TDLean.Spectral.MobiusReciprocal.mobius_reciprocal' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusReciprocal.mobius_reciprocal

/-- info: 'TDLean.Spectral.MobiusReciprocal.mu_zeta_product' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusReciprocal.mu_zeta_product

/-- info: 'TDLean.Spectral.MobiusReciprocal.mu_pp_eq_moebius' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusReciprocal.mu_pp_eq_moebius

/-- info: 'TDLean.Spectral.MobiusReciprocal.hasSum_moebius_pow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusReciprocal.hasSum_moebius_pow

/-- info: 'TDLean.Spectral.MobiusReciprocalR.mobius_zeta_delta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusReciprocalR.mobius_zeta_delta

/-- info: 'TDLean.Spectral.MobiusReciprocalR.mu_inverse' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusReciprocalR.mu_inverse

/-- info: 'TDLean.Spectral.MobiusReciprocalR.hasSum_mul_one_sub' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusReciprocalR.hasSum_mul_one_sub

/-- info: 'TDLean.Spectral.NxnZero.nxn_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NxnZero.nxn_zero

/-- info: 'TDLean.Spectral.NxnZero.number_series' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NxnZero.number_series

/-- info: 'TDLean.Spectral.NxnZero.ber2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NxnZero.ber2

/-- info: 'TDLean.Spectral.NxnZero.number_series_hasSum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NxnZero.number_series_hasSum

/-- info: 'TDLean.Spectral.PoissonLHS.poisson_lhs_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PoissonLHS.poisson_lhs_cv

/-- info: 'TDLean.Spectral.PoissonLHS.P_regular' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PoissonLHS.P_regular

/-- info: 'TDLean.Spectral.PoissonLHS.poisson_lhs_hasSum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PoissonLHS.poisson_lhs_hasSum

/-- info: 'TDLean.Spectral.PoissonLHS.poisson_lhs_eq_tsum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PoissonLHS.poisson_lhs_eq_tsum

/-- info: 'TDLean.Spectral.Padic.padic_ultrametric' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Padic.padic_ultrametric

/-- info: 'TDLean.Spectral.Padic.padicNorm_pow_eq_pabs' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Padic.padicNorm_pow_eq_pabs

/-- info: 'TDLean.Spectral.Padic.padicNorm_ultrametric' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Padic.padicNorm_ultrametric

/-- info: 'TDLean.Spectral.Padic.pabs_ultrametric' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Padic.pabs_ultrametric

/-- info: 'TDLean.Spectral.PadicRing.Zp_comm_semiring' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicRing.Zp_comm_semiring

/-- info: 'TDLean.Spectral.PadicRing.Zeq_iff_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicRing.Zeq_iff_eq

/-- info: 'TDLean.Spectral.PadicRing.Zp_neg_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicRing.Zp_neg_exists

/-- info: 'TDLean.Spectral.PadicRing.redcoh_mod_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicRing.redcoh_mod_self

/-- info: 'TDLean.Spectral.PadicUncountable.Zp2_uncountable' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicUncountable.Zp2_uncountable

/-- info: 'TDLean.Spectral.PadicUncountable.mk_Zp2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicUncountable.mk_Zp2

/-- info: 'TDLean.Spectral.PadicUncountable.mk_padicInt_two' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicUncountable.mk_padicInt_two

/-- info: 'TDLean.Spectral.PadicUncountable.padicInt_two_not_countable' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicUncountable.padicInt_two_not_countable

/-- info: 'TDLean.Spectral.PadicUncountable.stream_uncountable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicUncountable.stream_uncountable

/-- info: 'TDLean.Spectral.PosetTopology.poset_topology' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PosetTopology.poset_topology

/-- info: 'TDLean.Spectral.PosetTopology.Op_iff_isOpen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PosetTopology.Op_iff_isOpen

/-- info: 'TDLean.Spectral.PosetTopology.le_iff_specializes' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PosetTopology.le_iff_specializes

/-- info: 'TDLean.Spectral.PosetTopology.cl_eq_closureOperator' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PosetTopology.cl_eq_closureOperator

/-- info: 'TDLean.Spectral.PosetTopology.monotone_iff_continuous' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PosetTopology.monotone_iff_continuous

/-- info: 'TDLean.Spectral.MonoidAlgebraZero.gconv_adj_zero_full' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MonoidAlgebraZero.gconv_adj_zero_full

/-- info: 'TDLean.Spectral.MonoidAlgebraZero.gconv_adj_elt_full' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MonoidAlgebraZero.gconv_adj_elt_full

/-- info: 'TDLean.Spectral.MonoidAlgebraZero.gconv_zero_absorb' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MonoidAlgebraZero.gconv_zero_absorb

/-- info: 'TDLean.Spectral.MonoidAlgebraZero.adj_no_inverse' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MonoidAlgebraZero.adj_no_inverse

/-- info: 'TDLean.Spectral.MonoidAlgebraZero.alift_conv_via_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MonoidAlgebraZero.alift_conv_via_mathlib

/-- info: 'TDLean.Spectral.PrimorialTensorGen.primorial_tensor_factorization_gen' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialTensorGen.primorial_tensor_factorization_gen

/-- info: 'TDLean.Spectral.PrimorialTensorGen.crt_monoid_iso_gen' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialTensorGen.crt_monoid_iso_gen

/-- info: 'TDLean.Spectral.PrimorialTensorGen.sumf_reindex_crt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialTensorGen.sumf_reindex_crt

/-- info: 'TDLean.Spectral.PrimorialTensorGen.crt_eq_crtMulEquiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialTensorGen.crt_eq_crtMulEquiv

/-- info: 'TDLean.Spectral.PrimorialTensorGen.monoidAlgebraCRT' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialTensorGen.monoidAlgebraCRT

/-- info: 'TDLean.Spectral.PrimorialMonoidAlgebra.primorial_tensor_factorization' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialMonoidAlgebra.primorial_tensor_factorization

/-- info: 'TDLean.Spectral.PrimorialMonoidAlgebra.gconv6_tensor' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialMonoidAlgebra.gconv6_tensor

/-- info: 'TDLean.Spectral.PrimorialMonoidAlgebra.crt_monoid_iso' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialMonoidAlgebra.crt_monoid_iso

/-- info: 'TDLean.Spectral.PrimorialMonoidAlgebra.crt_monoid_iso_via_gen' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialMonoidAlgebra.crt_monoid_iso_via_gen

/-- info: 'TDLean.Spectral.PrimorialRiemann.riemann_grid_id' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialRiemann.riemann_grid_id

/-- info: 'TDLean.Spectral.PrimorialRiemann.Rsum_id_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialRiemann.Rsum_id_tendsto

/-- info: 'TDLean.Spectral.PrimorialRiemann.int_id_val' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialRiemann.int_id_val

/-- info: 'TDLean.Spectral.PrimorialRiemann.nprimorial_kth_prime' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialRiemann.nprimorial_kth_prime

/-- info: 'TDLean.Spectral.PolyDiv.monic_div' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PolyDiv.monic_div

/-- info: 'TDLean.Spectral.PolyDiv.monic_div_all_d' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PolyDiv.monic_div_all_d

/-- info: 'TDLean.Spectral.PolyDiv.monic_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PolyDiv.monic_iff

/-- info: 'TDLean.Spectral.PolyDiv.degle_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PolyDiv.degle_iff

/-- info: 'TDLean.Spectral.PolyDiv.monic_div_poly' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PolyDiv.monic_div_poly

/-- info: 'TDLean.Spectral.QPolyDeg.qlead_nonzero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyDeg.qlead_nonzero

/-- info: 'TDLean.Spectral.QPolyDeg.qdegle_qdeg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyDeg.qdegle_qdeg

/-- info: 'TDLean.Spectral.QPolyDeg.qdeg_eq_natDegree' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyDeg.qdeg_eq_natDegree

/-- info: 'TDLean.Spectral.QPolyDeg.qlead_eq_leadingCoeff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyDeg.qlead_eq_leadingCoeff

/-- info: 'TDLean.Spectral.QPolyDiv.qdivmod_spec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyDiv.qdivmod_spec

/-- info: 'TDLean.Spectral.QPolyDiv.qdivmod_eq_divmod' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyDiv.qdivmod_eq_divmod

/-- info: 'TDLean.Spectral.QPolyDiv.qcoeff_monom_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyDiv.qcoeff_monom_hi

/-- info: 'TDLean.Spectral.NewmanArcML.arc_ML' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanArcML.arc_ML

/-- info: 'TDLean.Spectral.NewmanArcML.newman_arc_ML' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanArcML.newman_arc_ML

/-- info: 'TDLean.Spectral.NewmanArcML.arc_ML_sharp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanArcML.arc_ML_sharp

/-- info: 'TDLean.Spectral.NewmanArcML.newman_arc_ML_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanArcML.newman_arc_ML_sharp

/-- info: 'TDLean.Spectral.NewmanBlock.block_int' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanBlock.block_int

/-- info: 'TDLean.Spectral.NewmanBlock.block_int_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanBlock.block_int_pos

/-- info: 'TDLean.Spectral.NewmanBlock.block_int_coq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanBlock.block_int_coq

/-- info: 'TDLean.Spectral.NewmanBlock.div_const_deriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.NewmanBlock.div_const_deriv

/-- info: 'TDLean.Spectral.PeriodShift.int_period_shift' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PeriodShift.int_period_shift

/-- info: 'TDLean.Spectral.PeriodShift.int_period_shift_of_periodic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PeriodShift.int_period_shift_of_periodic

/-- info: 'TDLean.Spectral.PeriodShift.int_period_shift_coq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PeriodShift.int_period_shift_coq

/-- info: 'TDLean.Spectral.PerronBound.Cintf_mod_le2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronBound.Cintf_mod_le2

/-- info: 'TDLean.Spectral.PerronBound.Cintf_mod_le_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronBound.Cintf_mod_le_sharp

/-- info: 'TDLean.Spectral.PerronBound.Rpower_exp_deriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronBound.Rpower_exp_deriv

/-- info: 'TDLean.Spectral.PerronBound.Rpower_exp_deriv_coq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronBound.Rpower_exp_deriv_coq

/-- info: 'TDLean.Spectral.RSubQuad.SubQuad_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RSubQuad.SubQuad_le

/-- info: 'TDLean.Spectral.RSubQuad.SubQuad_rln2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RSubQuad.SubQuad_rln2

/-- info: 'TDLean.Spectral.RSubQuad.SubQuad_iff_eventually' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RSubQuad.SubQuad_iff_eventually

/-- info: 'TDLean.Spectral.RSubQuad.not_isLittleO_neg_cube' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RSubQuad.not_isLittleO_neg_cube

/-- info: 'TDLean.Spectral.RSubQuad.MonoR_iff_monotone' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RSubQuad.MonoR_iff_monotone

/-- info: 'TDLean.Spectral.RecipSquareBound.recip_sq_nodup_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RecipSquareBound.recip_sq_nodup_bound

/-- info: 'TDLean.Spectral.RecipSquareBound.recip_sq_nodup_bound_any' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RecipSquareBound.recip_sq_nodup_bound_any

/-- info: 'TDLean.Spectral.RecipSquareBound.finset_recip_sq_le_tsum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RecipSquareBound.finset_recip_sq_le_tsum

/-- info: 'TDLean.Spectral.RecipSquareBound.recip_sq_nodup_bound_zetaSeries' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RecipSquareBound.recip_sq_nodup_bound_zetaSeries

/-- info: 'TDLean.Spectral.SqrtSumAsym.sqrt_sum_asym' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SqrtSumAsym.sqrt_sum_asym

/-- info: 'TDLean.Spectral.SqrtSumAsym.sqrt_sum_asym'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SqrtSumAsym.sqrt_sum_asym'

/-- info: 'TDLean.Spectral.SqrtSumAsym.sqrt_sum_tail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SqrtSumAsym.sqrt_sum_tail

/-- info: 'TDLean.Spectral.SqrtSumAsym.dt_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SqrtSumAsym.dt_bound

/-- info: 'TDLean.Spectral.StandingWaveSpectrum.standing_wave_spectrum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.StandingWaveSpectrum.standing_wave_spectrum

/-- info: 'TDLean.Spectral.StandingWaveSpectrum.spectrum_vanishes_of_antisym' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.StandingWaveSpectrum.spectrum_vanishes_of_antisym

/-- info: 'TDLean.Spectral.StandingWaveSpectrum.hadamardQ_eq_kronecker' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.StandingWaveSpectrum.hadamardQ_eq_kronecker

/-- info: 'TDLean.Spectral.StandingWaveSpectrum.hadamardQ_mul_self' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.StandingWaveSpectrum.hadamardQ_mul_self

/-- info: 'TDLean.Spectral.VonMangoldtR.vonmangoldt_logderiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.VonMangoldtR.vonmangoldt_logderiv

/-- info: 'TDLean.Spectral.VonMangoldtR.neg_logderiv_hasSum_vonMangoldt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.VonMangoldtR.neg_logderiv_hasSum_vonMangoldt

/-- info: 'TDLean.Spectral.WallisProduct.Wallis_product' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WallisProduct.Wallis_product

/-- info: 'TDLean.Spectral.WallisProduct.Wallis_ratio_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WallisProduct.Wallis_ratio_bounds

/-- info: 'TDLean.Spectral.WallisProduct.Wallis_ratio_tendsto_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WallisProduct.Wallis_ratio_tendsto_one

/-- info: 'TDLean.Spectral.WallisProduct.Wallis_sq_asymptotic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WallisProduct.Wallis_sq_asymptotic

/-- info: 'TDLean.Spectral.WalshSampling.poisson_summation' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WalshSampling.poisson_summation

/-- info: 'TDLean.Spectral.WalshSampling.bandlimited_reconstruction' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WalshSampling.bandlimited_reconstruction

/-- info: 'TDLean.Spectral.WalshSampling.bandlimited_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WalshSampling.bandlimited_iff

/-- info: 'TDLean.Spectral.WalshSampling.WH_comb' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WalshSampling.WH_comb

/-- info: 'TDLean.Spectral.WalshUncertainty.discrete_uncertainty' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WalshUncertainty.discrete_uncertainty

/-- info: 'TDLean.Spectral.WalshUncertainty.discrete_uncertainty_card' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WalshUncertainty.discrete_uncertainty_card

/-- info: 'TDLean.Spectral.WalshUncertainty.discrete_uncertainty_sharp' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WalshUncertainty.discrete_uncertainty_sharp

/-- info: 'TDLean.Spectral.WalshUncertainty.ssize_eq_ncard_support' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WalshUncertainty.ssize_eq_ncard_support

/-- info: 'TDLean.Spectral.XSpaceIntegral.xspace_substitution' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XSpaceIntegral.xspace_substitution

/-- info: 'TDLean.Spectral.XSpaceIntegral.xspace_substitution_uIcc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.XSpaceIntegral.xspace_substitution_uIcc

/-- info: 'TDLean.Spectral.ZetaConstructive.zeta2c_cv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaConstructive.zeta2c_cv

/-- info: 'TDLean.Spectral.ZetaConstructive.zpartQ_cauchymod' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaConstructive.zpartQ_cauchymod

/-- info: 'TDLean.Spectral.ZetaConstructive.zeta2c_rate' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaConstructive.zeta2c_rate

/-- info: 'TDLean.Spectral.ZetaConstructive.zeta2c_eq_zetaSeries' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaConstructive.zeta2c_eq_zetaSeries

/-- info: 'TDLean.Spectral.ZetaContinuation.zeta_analytic_continuation' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaContinuation.zeta_analytic_continuation

/-- info: 'TDLean.Spectral.ZetaContinuation.gterm_eq_zetaDiff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaContinuation.gterm_eq_zetaDiff

/-- info: 'TDLean.Spectral.ZetaContinuation.zetaCont_ofReal' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaContinuation.zetaCont_ofReal

/-- info: 'TDLean.Spectral.ZetaContinuation.zeta_analytic_continuation_zetaCont' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaContinuation.zeta_analytic_continuation_zetaCont

/-- info: 'TDLean.Spectral.ZetaContinuation.Zpart_tendsto_zetaSeries' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaContinuation.Zpart_tendsto_zetaSeries

/-- info: 'TDLean.Spectral.ZmodPStar.fermat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZmodPStar.fermat

/-- info: 'TDLean.Spectral.ZmodPStar.fermat_by_permutation' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZmodPStar.fermat_by_permutation

/-- info: 'TDLean.Spectral.ZmodPStar.units_perm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZmodPStar.units_perm

/-- info: 'TDLean.Spectral.ZmodPStar.units_iff_ne_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZmodPStar.units_iff_ne_zero

/-- info: 'TDLean.Spectral.ZmodPStar.units_isCyclic' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZmodPStar.units_isCyclic

/-! ### Spectral theory -- wave 3 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.AdjProduct.adj_not_closed_under_product' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.AdjProduct.adj_not_closed_under_product

/-- info: 'TDLean.Spectral.AdjProduct.adj_prod_mulEquiv_isEmpty' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.AdjProduct.adj_prod_mulEquiv_isEmpty

/-- info: 'TDLean.Spectral.AdjProduct.adjK_nonunit_is_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.AdjProduct.adjK_nonunit_is_zero

/-- info: 'TDLean.Spectral.AdjProduct.adj_prod_empty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.AdjProduct.adj_prod_empty

/-- info: 'TDLean.Spectral.AdjRatioBreak.adj_ratio_break' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.AdjRatioBreak.adj_ratio_break

/-- info: 'TDLean.Spectral.AdjRatioBreak.invertible_grouplikes_iso_G' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.AdjRatioBreak.invertible_grouplikes_iso_G

/-- info: 'TDLean.Spectral.AdjRatioBreak.no_hopf_structure' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.AdjRatioBreak.no_hopf_structure

/-- info: 'TDLean.Spectral.AdjRatioBreak.isUnit_single_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.AdjRatioBreak.isUnit_single_iff

/-- info: 'TDLean.Spectral.BaselVieta.cot_sq_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselVieta.cot_sq_sum

/-- info: 'TDLean.Spectral.BaselVieta.cot_sq_sum_range' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselVieta.cot_sq_sum_range

/-- info: 'TDLean.Spectral.BaselVieta.vieta_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselVieta.vieta_sum

/-- info: 'TDLean.Spectral.BaselVieta.toPoly_Plist_factor' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselVieta.toPoly_Plist_factor

/-- info: 'TDLean.Spectral.BaselVieta.too_many_roots' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselVieta.too_many_roots

/-- info: 'TDLean.Spectral.BerryKeatingFree.qp_not_selfadj' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeatingFree.qp_not_selfadj

/-- info: 'TDLean.Spectral.BerryKeatingFree.symmetrised_selfadj_free' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeatingFree.symmetrised_selfadj_free

/-- info: 'TDLean.Spectral.BerryKeatingFree.Fdag_comp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeatingFree.Fdag_comp

/-- info: 'TDLean.Spectral.BerryKeatingFree.ofMA_mul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeatingFree.ofMA_mul

/-- info: 'TDLean.Spectral.BerryKeatingFree.ofFree_injective' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeatingFree.ofFree_injective

/-- info: 'TDLean.Spectral.BerryKeatingM2.XZ_not_selfadj' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeatingM2.XZ_not_selfadj

/-- info: 'TDLean.Spectral.BerryKeatingM2.symmetrised_selfadj' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeatingM2.symmetrised_selfadj

/-- info: 'TDLean.Spectral.BerryKeatingM2.selfAdj_iff_isHermitian' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeatingM2.selfAdj_iff_isHermitian

/-- info: 'TDLean.Spectral.BerryKeatingM2.pauli_mul_not_isHermitian' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeatingM2.pauli_mul_not_isHermitian

/-- info: 'TDLean.Spectral.CBaseDeriv.d2k_hasDerivAt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CBaseDeriv.d2k_hasDerivAt

/-- info: 'TDLean.Spectral.CBaseDeriv.Cmod_dd2k' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CBaseDeriv.Cmod_dd2k

/-- info: 'TDLean.Spectral.CBaseDeriv.d2k_cpow_hasDerivAt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CBaseDeriv.d2k_cpow_hasDerivAt

/-- info: 'TDLean.Spectral.CBaseDeriv.Cmod_dd2k_rpow' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CBaseDeriv.Cmod_dd2k_rpow

/-- info: 'TDLean.Spectral.CCircleBound.Ccont_circle_bounded' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCircleBound.Ccont_circle_bounded

/-- info: 'TDLean.Spectral.CCircleBound.arc_reduce' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCircleBound.arc_reduce

/-- info: 'TDLean.Spectral.CCircleBound.arc_shift' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCircleBound.arc_shift

/-- info: 'TDLean.Spectral.CCircleBound.circle_bounded_of_continuous' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCircleBound.circle_bounded_of_continuous

/-- info: 'TDLean.Spectral.CDescription.Cderiv_fun_spec' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDescription.Cderiv_fun_spec

/-- info: 'TDLean.Spectral.CDescription.Cderiv_fun_eq_deriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDescription.Cderiv_fun_eq_deriv

/-- info: 'TDLean.Spectral.CDescription.C_definite_description' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDescription.C_definite_description

/-- info: 'TDLean.Spectral.CDescription.Cderiv_fun_on_sq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDescription.Cderiv_fun_on_sq

/-- info: 'TDLean.Spectral.CDyadicSum2.dyadic_sum_inv1' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDyadicSum2.dyadic_sum_inv1

/-- info: 'TDLean.Spectral.CDyadicSum2.dyadic_sum_tail' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDyadicSum2.dyadic_sum_tail

/-- info: 'TDLean.Spectral.CDyadicSum2.dyadic_tail_range' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDyadicSum2.dyadic_tail_range

/-- info: 'TDLean.Spectral.CDyadicSum2.Aser_closed' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDyadicSum2.Aser_closed

/-- info: 'TDLean.Spectral.CEisenstein.enorm_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisenstein.enorm_mul

/-- info: 'TDLean.Spectral.CEisenstein.enorm_eq_Cnorm2' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisenstein.enorm_eq_Cnorm2

/-- info: 'TDLean.Spectral.CEisenstein.toQA' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisenstein.toQA

/-- info: 'TDLean.Spectral.CEisenstein.enorm_eq_norm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisenstein.enorm_eq_norm

/-- info: 'TDLean.Spectral.CEisenstein.eimg_mul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisenstein.eimg_mul

/-- info: 'TDLean.Spectral.CGoursatFTC.seg_FTC' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatFTC.seg_FTC

/-- info: 'TDLean.Spectral.CGoursatFTC.tri_int_primitive_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatFTC.tri_int_primitive_zero

/-- info: 'TDLean.Spectral.CGoursatFTC.tri_int_eq_zero_of_differentiable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatFTC.tri_int_eq_zero_of_differentiable

/-- info: 'TDLean.Spectral.CGoursatFTC.continuous_of_primitive' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatFTC.continuous_of_primitive

/-- info: 'TDLean.Spectral.CGoursatLin.RInt_plus' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatLin.RInt_plus

/-- info: 'TDLean.Spectral.CGoursatLin.Cintf_add' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatLin.Cintf_add

/-- info: 'TDLean.Spectral.CGoursatLin.tri_int_add' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatLin.tri_int_add

/-- info: 'TDLean.Spectral.CGoursatLin.tri_int_linear' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatLin.tri_int_linear

/-- info: 'TDLean.Spectral.CGoursatML.tri_int_ML' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatML.tri_int_ML

/-- info: 'TDLean.Spectral.CGoursatML.tri_int_ML_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatML.tri_int_ML_sharp

/-- info: 'TDLean.Spectral.CGoursatML.seg_int_ML_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatML.seg_int_ML_sharp

/-- info: 'TDLean.Spectral.CGoursatML.perim_le_three_diam' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatML.perim_le_three_diam

/-- info: 'TDLean.Spectral.CexpfDeriv.Cexpf_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CexpfDeriv.Cexpf_deriv

/-- info: 'TDLean.Spectral.CexpfDeriv.Cexpf_deriv_of_remainder' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CexpfDeriv.Cexpf_deriv_of_remainder

/-- info: 'TDLean.Spectral.CexpfDeriv.Cexpf_comp_deriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CexpfDeriv.Cexpf_comp_deriv

/-- info: 'TDLean.Spectral.CPower.Cpw_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPower.Cpw_deriv

/-- info: 'TDLean.Spectral.CPower.Cpw_deriv_cpow' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPower.Cpw_deriv_cpow

/-- info: 'TDLean.Spectral.CWeierFactor.weier_dev_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CWeierFactor.weier_dev_le

/-- info: 'TDLean.Spectral.CWeierFactor.weier_dev_le_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CWeierFactor.weier_dev_le_sharp

/-- info: 'TDLean.Spectral.CWeierFactor.weierFactor1_sub_one_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CWeierFactor.weierFactor1_sub_one_le

/-- info: 'TDLean.Spectral.CInfProdUnif.tail_bound_gen' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CInfProdUnif.tail_bound_gen

/-- info: 'TDLean.Spectral.CInfProdUnif.tail_bound_of_gen' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CInfProdUnif.tail_bound_of_gen

/-- info: 'TDLean.Spectral.ChainTower.chain_tower' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChainTower.chain_tower

/-- info: 'TDLean.Spectral.ChainTower.card_chain' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChainTower.card_chain

/-- info: 'TDLean.Spectral.ChainTower.trunc_continuous_upperSet' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChainTower.trunc_continuous_upperSet

/-- info: 'TDLean.Spectral.CWindingCenter.winding_center' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CWindingCenter.winding_center

/-- info: 'TDLean.Spectral.CWindingCenter.winding_center_circleIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CWindingCenter.winding_center_circleIntegral

/-- info: 'TDLean.Spectral.CWindingCenter.carc_eq_circleMap' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CWindingCenter.carc_eq_circleMap

/-- info: 'TDLean.Spectral.CMeanValue.circint_Fp_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CMeanValue.circint_Fp_zero

/-- info: 'TDLean.Spectral.CMeanValue.circint_Fp_zero_circleIntegral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CMeanValue.circint_Fp_zero_circleIntegral

/-- info: 'TDLean.Spectral.CMeanValue.Farc_r_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CMeanValue.Farc_r_deriv

/-- info: 'TDLean.Spectral.CPtcontPath.ptcont_path' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPtcontPath.ptcont_path

/-- info: 'TDLean.Spectral.CPtcontPath.ptcont_hyp_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPtcontPath.ptcont_hyp_iff

/-- info: 'TDLean.Spectral.CPolarPath.pathint_logderiv_phase' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPolarPath.pathint_logderiv_phase

/-- info: 'TDLean.Spectral.CPolarPath.pathint_phase_loc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPolarPath.pathint_phase_loc

/-- info: 'TDLean.Spectral.CPolarPath.polar_iff_exp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPolarPath.polar_iff_exp

/-- info: 'TDLean.Spectral.CPolarPath.count_eq_phase' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPolarPath.count_eq_phase

/-- info: 'TDLean.Spectral.CPathLift.path_polar_lift' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPathLift.path_polar_lift

/-- info: 'TDLean.Spectral.CPathLift.path_polar_lift_exp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPathLift.path_polar_lift_exp

/-- info: 'TDLean.Spectral.CPathLift.path_polar_lift_phase' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPathLift.path_polar_lift_phase

/-- info: 'TDLean.Spectral.CStripBound.strip_bounded' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CStripBound.strip_bounded

/-- info: 'TDLean.Spectral.CStripBound.strip_bounded_aux' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CStripBound.strip_bounded_aux

/-- info: 'TDLean.Spectral.CStripBound.strip_bounded_of_continuous' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CStripBound.strip_bounded_of_continuous

/-- info: 'TDLean.Spectral.CTruncWind.trunc_winding' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTruncWind.trunc_winding

/-- info: 'TDLean.Spectral.CTruncWind.chord_winding' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTruncWind.chord_winding

/-- info: 'TDLean.Spectral.CTruncWind.trunc_winding_eq_truncContour' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTruncWind.trunc_winding_eq_truncContour

/-- info: 'TDLean.Spectral.CTruncWind.trunc_winding_newman' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTruncWind.trunc_winding_newman

/-- info: 'TDLean.Spectral.CZetaTerm.gtermC_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaTerm.gtermC_cv

/-- info: 'TDLean.Spectral.CZetaTerm.gtermC_eq_zetaDiff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaTerm.gtermC_eq_zetaDiff

/-- info: 'TDLean.Spectral.CZetaTerm.gtermC_cv_zetaCont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaTerm.gtermC_cv_zetaCont

/-- info: 'TDLean.Spectral.CZetaTerm.norm_gtermC_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaTerm.norm_gtermC_le

/-- info: 'TDLean.Spectral.CZetaTerm.Cmod_gtermC_bound_fails_at_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaTerm.Cmod_gtermC_bound_fails_at_one

/-- info: 'TDLean.Spectral.ChebyshevBound.chebyshev_psi_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChebyshevBound.chebyshev_psi_bound

/-- info: 'TDLean.Spectral.ChebyshevBound.psi_upper' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChebyshevBound.psi_upper

/-- info: 'TDLean.Spectral.ChebyshevBound.psi_lower' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChebyshevBound.psi_lower

/-- info: 'TDLean.Spectral.ChebyshevBound.PNT_psi_le_Kup' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChebyshevBound.PNT_psi_le_Kup

/-- info: 'TDLean.Spectral.ChebyshevBound.Kup_le_Ccheb' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChebyshevBound.Kup_le_Ccheb

/-- info: 'TDLean.Spectral.CompositeQuad.composite_midpoint' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CompositeQuad.composite_midpoint

/-- info: 'TDLean.Spectral.CompositeQuad.composite_midpoint_ab' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CompositeQuad.composite_midpoint_ab

/-- info: 'TDLean.Spectral.CompositeQuad.composite_midpoint_ab_coq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CompositeQuad.composite_midpoint_ab_coq

/-- info: 'TDLean.Spectral.CompositeQuad.msum_eq_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CompositeQuad.msum_eq_sum

/-- info: 'TDLean.Spectral.ConstructivePi.constructive_pi_eq_pi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ConstructivePi.constructive_pi_eq_pi

/-- info: 'TDLean.Spectral.ConstructivePi.constructive_pi_cv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ConstructivePi.constructive_pi_cv

/-- info: 'TDLean.Spectral.ConstructivePi.cpi_regular' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ConstructivePi.cpi_regular

/-- info: 'TDLean.Spectral.ConstructivePi.pi_le_cpi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ConstructivePi.pi_le_cpi

/-- info: 'TDLean.Spectral.ConstructivePi.cpi_is_numerically_pi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ConstructivePi.cpi_is_numerically_pi

/-- info: 'TDLean.Spectral.CycIndex.msub_madd' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CycIndex.msub_madd

/-- info: 'TDLean.Spectral.CycIndex.mulmod_perm0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CycIndex.mulmod_perm0

/-- info: 'TDLean.Spectral.CycIndex.rotation_perm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CycIndex.rotation_perm

/-- info: 'TDLean.Spectral.CycIndex.cgp_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CycIndex.cgp_iff

/-- info: 'TDLean.Spectral.CycIndex.msub_eq_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CycIndex.msub_eq_val

/-- info: 'TDLean.Spectral.Ell2Basis.ip_e_diag' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Basis.ip_e_diag

/-- info: 'TDLean.Spectral.Ell2Basis.ip_e_off' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Basis.ip_e_off

/-- info: 'TDLean.Spectral.Ell2Basis.Dmul_eigen' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Basis.Dmul_eigen

/-- info: 'TDLean.Spectral.Ell2Basis.stdBasis_apply' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Basis.stdBasis_apply

/-- info: 'TDLean.Spectral.Ell2Basis.mem_spectrum_DmulL' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Basis.mem_spectrum_DmulL

/-- info: 'TDLean.Spectral.FiniteTopology.finite_topology' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FiniteTopology.finite_topology

/-- info: 'TDLean.Spectral.FiniteTopology.f_continuous'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FiniteTopology.f_continuous'

/-- info: 'TDLean.Spectral.FiniteTopology.twoHomeomorphProp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FiniteTopology.twoHomeomorphProp

/-- info: 'TDLean.Spectral.FiniteTopology.not_isOpen_L' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FiniteTopology.not_isOpen_L

/-- info: 'TDLean.Spectral.GaussPeriodCoeff.unit_shift' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodCoeff.unit_shift

/-- info: 'TDLean.Spectral.GaussPeriodCoeff.unit_shift_int' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodCoeff.unit_shift_int

/-- info: 'TDLean.Spectral.GaussPeriodCoeff.unit_shift_coq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodCoeff.unit_shift_coq

/-- info: 'TDLean.Spectral.GaussPeriodCoeff.cont_sg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodCoeff.cont_sg

/-- info: 'TDLean.Spectral.GaussPeriodicity.gauss_period_shift' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodicity.gauss_period_shift

/-- info: 'TDLean.Spectral.GaussPeriodicity.gauss_period_at_1' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodicity.gauss_period_at_1

/-- info: 'TDLean.Spectral.GaussPeriodicity.gauss_period_shift_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodicity.gauss_period_shift_iff

/-- info: 'TDLean.Spectral.GaussPeriodicity.gTheta_shift' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodicity.gTheta_shift

/-- info: 'TDLean.Spectral.GaussWallis.cos_pow_int' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussWallis.cos_pow_int

/-- info: 'TDLean.Spectral.GaussWallis.gauss_lower_wallis' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussWallis.gauss_lower_wallis

/-- info: 'TDLean.Spectral.GaussWallis.gauss_lower_wallis_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussWallis.gauss_lower_wallis_all

/-- info: 'TDLean.Spectral.GaussWallis.reflect_integral_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussWallis.reflect_integral_all

/-- info: 'TDLean.Spectral.GaussianGCD.ZI_bezout' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianGCD.ZI_bezout

/-- info: 'TDLean.Spectral.GaussianGCD.ZI_gcd_lincomb' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianGCD.ZI_gcd_lincomb

/-- info: 'TDLean.Spectral.GaussianGCD.ZIdvd_iff_dvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianGCD.ZIdvd_iff_dvd

/-- info: 'TDLean.Spectral.GaussianGCD.ZI_bezout_associated' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianGCD.ZI_bezout_associated

/-- info: 'TDLean.Spectral.HopfPoly.beval_Delta' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HopfPoly.beval_Delta

/-- info: 'TDLean.Spectral.HopfPoly.antipode_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HopfPoly.antipode_left

/-- info: 'TDLean.Spectral.HopfPoly.coassoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HopfPoly.coassoc

/-- info: 'TDLean.Spectral.HopfPoly.toPoly2_Delta' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HopfPoly.toPoly2_Delta

/-- info: 'TDLean.Spectral.HopfPoly.polyEquivTensor_Delta_X' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HopfPoly.polyEquivTensor_Delta_X

/-- info: 'TDLean.Spectral.INFMonoid.INF_is_mobius_value_monoid' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.INFMonoid.INF_is_mobius_value_monoid

/-- info: 'TDLean.Spectral.INFMonoid.val_hom' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.INFMonoid.val_hom

/-- info: 'TDLean.Spectral.INFMonoid.toZMod3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.INFMonoid.toZMod3

/-- info: 'TDLean.Spectral.INFMonoid.is_unit_iff_ne_F' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.INFMonoid.is_unit_iff_ne_F

/-- info: 'TDLean.Spectral.INFMonoid.sym_of_moebius' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.INFMonoid.sym_of_moebius

/-- info: 'TDLean.Spectral.ImproperIntegral.improper_integral_eq_integral_Ioi'' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ImproperIntegral.improper_integral_eq_integral_Ioi'

/-- info: 'TDLean.Spectral.ImproperIntegral.improper_integral_spec' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ImproperIntegral.improper_integral_spec

/-- info: 'TDLean.Spectral.ImproperIntegral.series_limit_hasSum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ImproperIntegral.series_limit_hasSum

/-- info: 'TDLean.Spectral.ImproperIntegral.psum_cauchy' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ImproperIntegral.psum_cauchy

/-- info: 'TDLean.Spectral.IntervalCos.Icos_pt_sound'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalCos.Icos_pt_sound'

/-- info: 'TDLean.Spectral.IntervalCos.Icos_pt_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalCos.Icos_pt_sound

/-- info: 'TDLean.Spectral.IntervalCos.cos_taylor_alt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalCos.cos_taylor_alt

/-- info: 'TDLean.Spectral.IntervalCos.cos_approx_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalCos.cos_approx_tendsto

/-- info: 'TDLean.Spectral.IntervalCos.cos_1288_enclosure' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalCos.cos_1288_enclosure

/-- info: 'TDLean.Spectral.IntervalLn.Iln_bisect_sound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalLn.Iln_bisect_sound

/-- info: 'TDLean.Spectral.IntervalLn.Iln_bisect_sound'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalLn.Iln_bisect_sound'

/-- info: 'TDLean.Spectral.IntervalLn.Iexp_itv_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalLn.Iexp_itv_sound

/-- info: 'TDLean.Spectral.IntervalLn.Ipow_neg34_sound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalLn.Ipow_neg34_sound

/-- info: 'TDLean.Spectral.IntervalLnSeries.LserQ_spec' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalLnSeries.LserQ_spec

/-- info: 'TDLean.Spectral.IntervalLnSeries.Ilfun_sound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalLnSeries.Ilfun_sound

/-- info: 'TDLean.Spectral.IntervalLnSeries.Ilnstep_sound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalLnSeries.Ilnstep_sound

/-- info: 'TDLean.Spectral.IntervalLnSeries.Ilntab_sound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalLnSeries.Ilntab_sound

/-- info: 'TDLean.Spectral.IntervalLnSeries.ln_ten_enclosure' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalLnSeries.ln_ten_enclosure

/-- info: 'TDLean.Spectral.LandauerQ.no_involution_is_free_thermo' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LandauerQ.no_involution_is_free_thermo

/-- info: 'TDLean.Spectral.LandauerQ.landauer' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LandauerQ.landauer

/-- info: 'TDLean.Spectral.LandauerQ.heat_dissipated_eq_zero_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LandauerQ.heat_dissipated_eq_zero_iff

/-- info: 'TDLean.Spectral.LandauerQ.fixed_signal_dissipates' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LandauerQ.fixed_signal_dissipates

/-- info: 'TDLean.Spectral.LandauerQ.WHq_heatstep' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LandauerQ.WHq_heatstep

/-- info: 'TDLean.Spectral.LogBaseChange.logb_change' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LogBaseChange.logb_change

/-- info: 'TDLean.Spectral.LogBaseChange.four_constants_collapse' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LogBaseChange.four_constants_collapse

/-- info: 'TDLean.Spectral.LogBaseChange.logb_coq_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LogBaseChange.logb_coq_eq

/-- info: 'TDLean.Spectral.LogBaseChange.ln10_split' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LogBaseChange.ln10_split

/-- info: 'TDLean.Spectral.MassGapQ.massgapQ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MassGapQ.massgapQ

/-- info: 'TDLean.Spectral.MassGapQ.mu_eq_weight' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MassGapQ.mu_eq_weight

/-- info: 'TDLean.Spectral.MassGapQ.spectral_gap' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MassGapQ.spectral_gap

/-- info: 'TDLean.Spectral.MellinElem.eker_pint' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinElem.eker_pint

/-- info: 'TDLean.Spectral.MellinElem.eker_improper' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinElem.eker_improper

/-- info: 'TDLean.Spectral.MellinElem.eker_improper_Ioi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinElem.eker_improper_Ioi

/-- info: 'TDLean.Spectral.MellinElem.pint1_le_improper' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinElem.pint1_le_improper

/-- info: 'TDLean.Spectral.PadicMetric.padic_metric' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicMetric.padic_metric

/-- info: 'TDLean.Spectral.PadicMetric.strong_triangle' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicMetric.strong_triangle

/-- info: 'TDLean.Spectral.PadicMetric.agree_digits_succ_iff_norm_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicMetric.agree_digits_succ_iff_norm_le

/-- info: 'TDLean.Spectral.PadicMetric.agree_digits_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicMetric.agree_digits_one

/-- info: 'TDLean.Spectral.PadicRingOpp.neg_coh' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicRingOpp.neg_coh

/-- info: 'TDLean.Spectral.PadicRingOpp.Zadd_opp_l' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicRingOpp.Zadd_opp_l

/-- info: 'TDLean.Spectral.PadicRingOpp.Zopp_eq_neg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicRingOpp.Zopp_eq_neg

/-- info: 'TDLean.Spectral.PadicRingOpp.zpEquivPadicInt_Zopp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicRingOpp.zpEquivPadicInt_Zopp

/-- info: 'TDLean.Spectral.PolyDivComp.pdivmod_spec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PolyDivComp.pdivmod_spec

/-- info: 'TDLean.Spectral.PolyDivComp.pdivmod_eq_divByMonic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PolyDivComp.pdivmod_eq_divByMonic

/-- info: 'TDLean.Spectral.PolyMonic.monic_pmul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PolyMonic.monic_pmul

/-- info: 'TDLean.Spectral.PolyMonic.coeff_pmul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PolyMonic.coeff_pmul

/-- info: 'TDLean.Spectral.PolyMonic.conv_eq_coeff_mul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PolyMonic.conv_eq_coeff_mul

/-- info: 'TDLean.Spectral.PolyMonic.coeff_pmul_top' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PolyMonic.coeff_pmul_top

/-- info: 'TDLean.Spectral.PrimeFactorizationN.unique_factorization_first_n_primes' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimeFactorizationN.unique_factorization_first_n_primes

/-- info: 'TDLean.Spectral.PrimeFactorizationN.code_inj' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimeFactorizationN.code_inj

/-- info: 'TDLean.Spectral.PrimeFactorizationN.eq_codeN_factorization' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimeFactorizationN.eq_codeN_factorization

/-- info: 'TDLean.Spectral.PrimeFactorizationN.factorization_codeN' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimeFactorizationN.factorization_codeN

/-- info: 'TDLean.Spectral.PrimorialEuler.primorial_euler' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialEuler.primorial_euler

/-- info: 'TDLean.Spectral.PrimorialEuler.EP_is_limit' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialEuler.EP_is_limit

/-- info: 'TDLean.Spectral.PrimorialEuler.EP_monotone' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialEuler.EP_monotone

/-- info: 'TDLean.Spectral.PrimorialEuler.primor_nth_prime_succ' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialEuler.primor_nth_prime_succ

/-- info: 'TDLean.Spectral.QPolyGcd.qeuclid_spec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyGcd.qeuclid_spec

/-- info: 'TDLean.Spectral.QPolyGcd.qeuclid_associated_gcd' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyGcd.qeuclid_associated_gcd

/-- info: 'TDLean.Spectral.QPolyGcd.qdivides_iff_dvd' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyGcd.qdivides_iff_dvd

/-- info: 'TDLean.Spectral.QPolyGcd.qeuclid_isUnit_of_isCoprime' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyGcd.qeuclid_isUnit_of_isCoprime

/-- info: 'TDLean.Spectral.QPolyMul.qcoeff_qmul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyMul.qcoeff_qmul

/-- info: 'TDLean.Spectral.QPolyMul.qcoeff_qmul_top' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyMul.qcoeff_qmul_top

/-- info: 'TDLean.Spectral.QPolyMul.qconv_eq_coeff_mul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyMul.qconv_eq_coeff_mul

/-- info: 'TDLean.Spectral.QPolyMul.qdeg_qmul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyMul.qdeg_qmul

/-- info: 'TDLean.Spectral.RealMobius.mu_real_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RealMobius.mu_real_sum

/-- info: 'TDLean.Spectral.RealMobius.mu_real_sum'' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RealMobius.mu_real_sum'

/-- info: 'TDLean.Spectral.RealMobius.sum_moebius_divisors_real' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RealMobius.sum_moebius_divisors_real

/-- info: 'TDLean.Spectral.RealMobius.Rls_divisors' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RealMobius.Rls_divisors

/-- info: 'TDLean.Spectral.RiemannSumGeneral.riemann_sum_cv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannSumGeneral.riemann_sum_cv

/-- info: 'TDLean.Spectral.RiemannSumGeneral.riemann_grid_cv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannSumGeneral.riemann_grid_cv

/-- info: 'TDLean.Spectral.RiemannSumGeneral.riemann_integrable_of_continuousOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannSumGeneral.riemann_integrable_of_continuousOn

/-- info: 'TDLean.Spectral.RiemannSumGeneral.riemann_sum_tendsto_of_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RiemannSumGeneral.riemann_sum_tendsto_of_tendsto

/-- info: 'TDLean.Spectral.VonMangoldt.von_mangoldt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.VonMangoldt.von_mangoldt

/-- info: 'TDLean.Spectral.VonMangoldt.vm_mobius_inversion_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.VonMangoldt.vm_mobius_inversion_eq

/-- info: 'TDLean.Spectral.VonMangoldt.vm_summatory_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.VonMangoldt.vm_summatory_eq

/-- info: 'TDLean.Spectral.VonMangoldt.dconv_eq_mul_apply' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.VonMangoldt.dconv_eq_mul_apply

/-- info: 'TDLean.Spectral.WallisAsymptotics.Wallis_ratio_cv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WallisAsymptotics.Wallis_ratio_cv

/-- info: 'TDLean.Spectral.WallisAsymptotics.Wallis_sq_asymp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WallisAsymptotics.Wallis_sq_asymp

/-- info: 'TDLean.Spectral.WallisAsymptotics.Wallis_isEquivalent' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WallisAsymptotics.Wallis_isEquivalent

/-- info: 'TDLean.Spectral.WalshHadamardHilbert.walsh_hadamard_hilbert_lift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WalshHadamardHilbert.walsh_hadamard_hilbert_lift

/-- info: 'TDLean.Spectral.WalshHadamardHilbert.WHr_isSymmetric' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WalshHadamardHilbert.WHr_isSymmetric

/-- info: 'TDLean.Spectral.WalshHadamardHilbert.UrMat_mem_orthogonalGroup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WalshHadamardHilbert.UrMat_mem_orthogonalGroup

/-- info: 'TDLean.Spectral.Xn1Bezout.xn1_bezout' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Xn1Bezout.xn1_bezout

/-- info: 'TDLean.Spectral.Xn1Bezout.span_pow_sub_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Xn1Bezout.span_pow_sub_one

/-- info: 'TDLean.Spectral.Xn1Bezout.int_gcd_pow_sub_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Xn1Bezout.int_gcd_pow_sub_one

/-- info: 'TDLean.Spectral.ZmodMultCounterex.no_iso_of_zero_divisor' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZmodMultCounterex.no_iso_of_zero_divisor

/-- info: 'TDLean.Spectral.ZmodMultCounterex.not_mulEquiv_withZero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZmodMultCounterex.not_mulEquiv_withZero

/-- info: 'TDLean.Spectral.ZmodMultCounterex.zmod_mulEquiv_withZero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZmodMultCounterex.zmod_mulEquiv_withZero_iff

/-- info: 'TDLean.Spectral.ZmodMultMonoid.zmod_prime_iso' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZmodMultMonoid.zmod_prime_iso

/-- info: 'TDLean.Spectral.ZmodMultMonoid.phiEquiv_eq_zmodPrimeEquiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZmodMultMonoid.phiEquiv_eq_zmodPrimeEquiv

/-- info: 'TDLean.Spectral.ZmodMultMonoid.card_Up' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZmodMultMonoid.card_Up

/-- info: 'TDLean.Spectral.ZmodOrder.ord_div_pm1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZmodOrder.ord_div_pm1

/-- info: 'TDLean.Spectral.ZmodOrder.pow_inj_below' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZmodOrder.pow_inj_below

/-- info: 'TDLean.Spectral.ZmodOrder.ord_eq_orderOf' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZmodOrder.ord_eq_orderOf

/-! ### Spectral theory -- wave 4 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.AdjBoolINF.Adj_bool_iso_INF' depends on axioms: [propext,
Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.AdjBoolINF.Adj_bool_iso_INF

/-- info: 'TDLean.Spectral.AdjBoolINF.phi_hom' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.AdjBoolINF.phi_hom

/-- info: 'TDLean.Spectral.AdjBoolINF.adjMulEquiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.AdjBoolINF.adjMulEquiv

/-- info: 'TDLean.Spectral.AdjBoolINF.phi_eq_adjMulEquiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.AdjBoolINF.phi_eq_adjMulEquiv

/-- info: 'TDLean.Spectral.ArakelovDegree.arith_deg_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ArakelovDegree.arith_deg_zero

/-- info: 'TDLean.Spectral.ArakelovDegree.product_formula_log' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ArakelovDegree.product_formula_log

/-- info: 'TDLean.Spectral.ArakelovDegree.product_formula' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ArakelovDegree.product_formula

/-- info: 'TDLean.Spectral.ArakelovDegree.deg_fin_eq_sum_padicNorm' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ArakelovDegree.deg_fin_eq_sum_padicNorm

/-- info: 'TDLean.Spectral.BaselZeta.basel' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta.basel

/-- info: 'TDLean.Spectral.BaselZeta.basel_tendsto' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta.basel_tendsto

/-- info: 'TDLean.Spectral.BaselZeta.hasSum_zeta2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta.hasSum_zeta2

/-- info: 'TDLean.Spectral.BaselZeta.zetaSeries_two' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta.zetaSeries_two

/-- info: 'TDLean.Spectral.BaselZeta.zpart_bounds' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta.zpart_bounds

/-- info: 'TDLean.Spectral.BaselZeta4.cot4_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta4.cot4_sum

/-- info: 'TDLean.Spectral.BaselZeta4.cot4_sum_all' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta4.cot4_sum_all

/-- info: 'TDLean.Spectral.BaselZeta4.e2_eq_esymm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta4.e2_eq_esymm

/-- info: 'TDLean.Spectral.BaselZeta4.hasSum_zeta4' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta4.hasSum_zeta4

/-- info: 'TDLean.Spectral.BaselZeta4.zetaSeries_four' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta4.zetaSeries_four

/-- info: 'TDLean.Spectral.BerryKeatingH.H_selfadj' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeatingH.H_selfadj

/-- info: 'TDLean.Spectral.BerryKeatingH.BK_H_real_seam' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeatingH.BK_H_real_seam

/-- info: 'TDLean.Spectral.BerryKeatingH.H_eq_ofFree' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeatingH.H_eq_ofFree

/-- info: 'TDLean.Spectral.BerryKeatingH.omegaS_not_positive' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeatingH.omegaS_not_positive

/-- info: 'TDLean.Spectral.CArgPath.path_arg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgPath.path_arg

/-- info: 'TDLean.Spectral.CArgPath.path_arg_exp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgPath.path_arg_exp

/-- info: 'TDLean.Spectral.CArgPath.Lgfun_eq_log_norm' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgPath.Lgfun_eq_log_norm

/-- info: 'TDLean.Spectral.CArgPath.phfun_coe_angle' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgPath.phfun_coe_angle

/-- info: 'TDLean.Spectral.CBaseDeriv2.base_deriv_d2sGC_Re' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CBaseDeriv2.base_deriv_d2sGC_Re

/-- info: 'TDLean.Spectral.CBaseDeriv2.d2sGC_hasDerivAt_cpow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CBaseDeriv2.d2sGC_hasDerivAt_cpow

/-- info: 'TDLean.Spectral.CBaseDeriv2.GC_hasDerivAt_s' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CBaseDeriv2.GC_hasDerivAt_s

/-- info: 'TDLean.Spectral.CBaseDeriv2.d1sGC_hasDerivAt_s' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CBaseDeriv2.d1sGC_hasDerivAt_s

/-- info: 'TDLean.Spectral.CBaseDeriv3.Re_d3kb_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CBaseDeriv3.Re_d3kb_deriv

/-- info: 'TDLean.Spectral.CBaseDeriv3.Cmod_dd3kb' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CBaseDeriv3.Cmod_dd3kb

/-- info: 'TDLean.Spectral.CBaseDeriv3.d3kb_cpow_hasDerivAt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CBaseDeriv3.d3kb_cpow_hasDerivAt

/-- info: 'TDLean.Spectral.CBaseDeriv3.Cmod_dd3kb_rpow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CBaseDeriv3.Cmod_dd3kb_rpow

/-- info: 'TDLean.Spectral.CDeriv2.Cpw_deriv2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDeriv2.Cpw_deriv2

/-- info: 'TDLean.Spectral.CDeriv2.Cpw_deriv2_cpow' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDeriv2.Cpw_deriv2_cpow

/-- info: 'TDLean.Spectral.CDeriv2.Cderiv_inv2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDeriv2.Cderiv_inv2

/-- info: 'TDLean.Spectral.CDeriv2.Cderiv_inv2_clean' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDeriv2.Cderiv_inv2_clean

/-- info: 'TDLean.Spectral.CEisensteinUnits.eunit_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinUnits.eunit_iff

/-- info: 'TDLean.Spectral.CEisensteinUnits.eunits_six' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinUnits.eunits_six

/-- info: 'TDLean.Spectral.CEisensteinUnits.card_units' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinUnits.card_units

/-- info: 'TDLean.Spectral.CEisensteinUnits.orderOf_neg_omega' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinUnits.orderOf_neg_omega

/-- info: 'TDLean.Spectral.CEisensteinUnits.irreducible_of_norm_prime' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinUnits.irreducible_of_norm_prime

/-- info: 'TDLean.Spectral.CExpQuot.Cexpf_remainder2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CExpQuot.Cexpf_remainder2

/-- info: 'TDLean.Spectral.CExpQuot.Cexpf_remainder2_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CExpQuot.Cexpf_remainder2_sharp

/-- info: 'TDLean.Spectral.CExpQuot.expQuot_differentiable' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CExpQuot.expQuot_differentiable

/-- info: 'TDLean.Spectral.CFTC.gC_FTC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CFTC.gC_FTC

/-- info: 'TDLean.Spectral.CFTC.integral_gderivC' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CFTC.integral_gderivC

/-- info: 'TDLean.Spectral.CFTC.CgderivInt_eq_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CFTC.CgderivInt_eq_integral

/-- info: 'TDLean.Spectral.CFTC.cpow_sub_succ_eq_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CFTC.cpow_sub_succ_eq_integral

/-- info: 'TDLean.Spectral.GaussChasles.chasles_R' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussChasles.chasles_R

/-- info: 'TDLean.Spectral.GaussChasles.chasles_L' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussChasles.chasles_L

/-- info: 'TDLean.Spectral.GaussChasles.chasles_R_general' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussChasles.chasles_R_general

/-- info: 'TDLean.Spectral.GaussChasles.chasles_L_general' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussChasles.chasles_L_general

/-- info: 'TDLean.Spectral.CGoursatGeom.diam_sub3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatGeom.diam_sub3

/-- info: 'TDLean.Spectral.CGoursatGeom.diam_eq_metric_diam' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatGeom.diam_eq_metric_diam

/-- info: 'TDLean.Spectral.CGoursatGeom.metric_diam_sub3' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatGeom.metric_diam_sub3

/-- info: 'TDLean.Spectral.CGoursatGeom.diam_sub0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatGeom.diam_sub0

/-- info: 'TDLean.Spectral.CGoursatGeom.vmove_m01' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatGeom.vmove_m01

/-- info: 'TDLean.Spectral.CListSum.Cls_prodsep' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CListSum.Cls_prodsep

/-- info: 'TDLean.Spectral.CListSum.Cpsum_shift_eq_Cls' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CListSum.Cpsum_shift_eq_Cls

/-- info: 'TDLean.Spectral.CListSum.Re_Cls' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CListSum.Re_Cls

/-- info: 'TDLean.Spectral.CListSum.Cls_eq_finset_sum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CListSum.Cls_eq_finset_sum

/-- info: 'TDLean.Spectral.CTaylor.kernel_geom' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTaylor.kernel_geom

/-- info: 'TDLean.Spectral.CTaylor.Cintf_Csum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTaylor.Cintf_Csum

/-- info: 'TDLean.Spectral.CTaylor.kernel_geom_geom_sum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTaylor.kernel_geom_geom_sum

/-- info: 'TDLean.Spectral.CTaylor.kernel_geom_needs_z_ne0' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTaylor.kernel_geom_needs_z_ne0

/-- info: 'TDLean.Spectral.CLeibniz.leibniz_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLeibniz.leibniz_deriv

/-- info: 'TDLean.Spectral.CLeibniz.leibniz_hasDerivAt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLeibniz.leibniz_hasDerivAt

/-- info: 'TDLean.Spectral.CLeibniz.leibniz_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLeibniz.leibniz_bound

/-- info: 'TDLean.Spectral.CLeibniz.leibniz_comp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLeibniz.leibniz_comp

/-- info: 'TDLean.Spectral.EulerMaclaurin.b_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerMaclaurin.b_bound

/-- info: 'TDLean.Spectral.EulerMaclaurin.summable_bdefect' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerMaclaurin.summable_bdefect

/-- info: 'TDLean.Spectral.EulerMaclaurin.bdefect_eq_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerMaclaurin.bdefect_eq_integral

/-- info: 'TDLean.Spectral.EulerMaclaurin.dQ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerMaclaurin.dQ

/-- info: 'TDLean.Spectral.CZetaDeriv.gtermC_holo' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaDeriv.gtermC_holo

/-- info: 'TDLean.Spectral.CZetaDeriv.zetaC_head_holo' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaDeriv.zetaC_head_holo

/-- info: 'TDLean.Spectral.CZetaDeriv.differentiableAt_zetaDiff_of_ne_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaDeriv.differentiableAt_zetaDiff_of_ne_one

/-- info: 'TDLean.Spectral.CZetaRegular.bterm_eq_zetaDiff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular.bterm_eq_zetaDiff

/-- info: 'TDLean.Spectral.CZetaRegular.Bfn_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular.Bfn_eq

/-- info: 'TDLean.Spectral.CZetaRegular.differentiableAt_Breg' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular.differentiableAt_Breg

/-- info: 'TDLean.Spectral.CZetaRegular.tendsto_sub_one_mul_zetaCont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular.tendsto_sub_one_mul_zetaCont

/-- info: 'TDLean.Spectral.CZetaRegular.bterm_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular.bterm_cv

/-- info: 'TDLean.Spectral.FusionKernel.Fpow_exp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FusionKernel.Fpow_exp

/-- info: 'TDLean.Spectral.FusionKernel.integral_Fpow_eq_integral_cexpzt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FusionKernel.integral_Fpow_eq_integral_cexpzt

/-- info: 'TDLean.Spectral.FusionKernel.Fpow_eq_cpow' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FusionKernel.Fpow_eq_cpow

/-- info: 'TDLean.Spectral.ChebyshevPsiR.psiR_eq_PNT_psi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChebyshevPsiR.psiR_eq_PNT_psi

/-- info: 'TDLean.Spectral.ChebyshevPsiR.psiR_upper' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChebyshevPsiR.psiR_upper

/-- info: 'TDLean.Spectral.ChebyshevPsiR.psiR_step' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChebyshevPsiR.psiR_step

/-- info: 'TDLean.Spectral.ChebyshevPsiR.floorN_eq_natFloor' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChebyshevPsiR.floorN_eq_natFloor

/-- info: 'TDLean.Spectral.ConstructiveSqrtPi.constructive_sqrt_pi_eq_sqrt_pi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ConstructiveSqrtPi.constructive_sqrt_pi_eq_sqrt_pi

/-- info: 'TDLean.Spectral.ConstructiveSqrtPi.gamma_half_sq_eq_pi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ConstructiveSqrtPi.gamma_half_sq_eq_pi

/-- info: 'TDLean.Spectral.ConstructiveSqrtPi.constructive_sqrt_pi_eq_Gamma_half' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ConstructiveSqrtPi.constructive_sqrt_pi_eq_Gamma_half

/-- info: 'TDLean.Spectral.ConstructiveSqrtPi.constructive_sqrt_pi_eq_integral_gaussian' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ConstructiveSqrtPi.constructive_sqrt_pi_eq_integral_gaussian

/-- info: 'TDLean.Spectral.ConstructiveSqrtPi.sq_is_numerically_sqrt_pi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ConstructiveSqrtPi.sq_is_numerically_sqrt_pi

/-- info: 'TDLean.Spectral.Ell2Parseval.parseval' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Parseval.parseval

/-- info: 'TDLean.Spectral.Ell2Parseval.parseval_hilbertBasis' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Parseval.parseval_hilbertBasis

/-- info: 'TDLean.Spectral.Ell2Parseval.ip_coord_eq_inner' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Parseval.ip_coord_eq_inner

/-- info: 'TDLean.Spectral.Ell2Parseval.bessel' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Parseval.bessel

/-- info: 'TDLean.Spectral.Ell2Parseval.ip_self_eq_norm_sq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Parseval.ip_self_eq_norm_sq

/-- info: 'TDLean.Spectral.EulerReindex.euler_product_reindexed' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerReindex.euler_product_reindexed

/-- info: 'TDLean.Spectral.EulerReindex.euler_reindex' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerReindex.euler_reindex

/-- info: 'TDLean.Spectral.EulerReindex.weight_fug' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerReindex.weight_fug

/-- info: 'TDLean.Spectral.EulerReindex.euler_reindex_finset' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerReindex.euler_reindex_finset

/-- info: 'TDLean.Spectral.EulerReindex.nodup_codes' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerReindex.nodup_codes

/-- info: 'TDLean.Spectral.GaussPeriodSum.unit_shift_neg' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodSum.unit_shift_neg

/-- info: 'TDLean.Spectral.GaussPeriodSum.RInt_sum_coq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodSum.RInt_sum_coq

/-- info: 'TDLean.Spectral.GaussPeriodSum.cont_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodSum.cont_sum

/-- info: 'TDLean.Spectral.GaussPeriodTotal.GTheta_spec' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodTotal.GTheta_spec

/-- info: 'TDLean.Spectral.GaussPeriodTotal.GTheta_at_0' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodTotal.GTheta_at_0

/-- info: 'TDLean.Spectral.GaussPeriodTotal.GTheta_periodic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodTotal.GTheta_periodic

/-- info: 'TDLean.Spectral.GaussPeriodTotal.hasSum_int_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodTotal.hasSum_int_all

/-- info: 'TDLean.Spectral.GaussSqrtStep.sqrt_wallis_2np1_cv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussSqrtStep.sqrt_wallis_2np1_cv

/-- info: 'TDLean.Spectral.GaussSqrtStep.gauss_lower_integral_cv_coq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussSqrtStep.gauss_lower_integral_cv_coq

/-- info: 'TDLean.Spectral.GaussSqrtStep.gauss_lower_integral_tendsto_gaussian' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussSqrtStep.gauss_lower_integral_tendsto_gaussian

/-- info: 'TDLean.Spectral.GaussUpperSubst.gauss_upper_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussUpperSubst.gauss_upper_bound

/-- info: 'TDLean.Spectral.GaussUpperSubst.gauss_upper_bound_coq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussUpperSubst.gauss_upper_bound_coq

/-- info: 'TDLean.Spectral.GaussUpperSubst.upper_integrand_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussUpperSubst.upper_integrand_eq

/-- info: 'TDLean.Spectral.GaussianIrreducible.ZI_euclid_lemma' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianIrreducible.ZI_euclid_lemma

/-- info: 'TDLean.Spectral.GaussianIrreducible.ZIirreducible_iff_irreducible' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianIrreducible.ZIirreducible_iff_irreducible

/-- info: 'TDLean.Spectral.GaussianIrreducible.ZIassoc_iff_associated' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianIrreducible.ZIassoc_iff_associated

/-- info: 'TDLean.Spectral.GaussianIrreducible.ZIirreducible_natPrime_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianIrreducible.ZIirreducible_natPrime_iff

/-- info: 'TDLean.Spectral.HarmonicSum.Harm_bracket' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HarmonicSum.Harm_bracket

/-- info: 'TDLean.Spectral.HarmonicSum.Harm_eq_harmonic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HarmonicSum.Harm_eq_harmonic

/-- info: 'TDLean.Spectral.HarmonicSum.Harm_sub_log_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HarmonicSum.Harm_sub_log_tendsto

/-- info: 'TDLean.Spectral.HopfGrouplike.beval_Deltam' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HopfGrouplike.beval_Deltam

/-- info: 'TDLean.Spectral.HopfGrouplike.grouplike_iff_monomial' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HopfGrouplike.grouplike_iff_monomial

/-- info: 'TDLean.Spectral.HopfGrouplike.grouplike_iff_isGroupLikeElem' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HopfGrouplike.grouplike_iff_isGroupLikeElem

/-- info: 'TDLean.Spectral.HopfGrouplike.polyEquivTensor_Deltam_X' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.HopfGrouplike.polyEquivTensor_Deltam_X

/-- info: 'TDLean.Spectral.INFProduct.INF_many_observers' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.INFProduct.INF_many_observers

/-- info: 'TDLean.Spectral.INFProduct.val_n_moebius' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.INFProduct.val_n_moebius

/-- info: 'TDLean.Spectral.INFProduct.val_n_eq_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.INFProduct.val_n_eq_lift

/-- info: 'TDLean.Spectral.IntervalTrig.Icos_itv_sound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalTrig.Icos_itv_sound

/-- info: 'TDLean.Spectral.IntervalTrig.Isin_itv_sound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalTrig.Isin_itv_sound

/-- info: 'TDLean.Spectral.IntervalTrig.cos_lip' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntervalTrig.cos_lip

/-- info: 'TDLean.Spectral.InvLimit.inverse_limit' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.InvLimit.inverse_limit

/-- info: 'TDLean.Spectral.InvLimit.orderIsoENat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.InvLimit.orderIsoENat

/-- info: 'TDLean.Spectral.InvLimit.eq_ofENat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.InvLimit.eq_ofENat

/-- info: 'TDLean.Spectral.InvLimit.mediate_unique' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.InvLimit.mediate_unique

/-- info: 'TDLean.Spectral.Involution.no_involution_is_free' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Involution.no_involution_is_free

/-- info: 'TDLean.Spectral.Involution.symL_add_antiL' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Involution.symL_add_antiL

/-- info: 'TDLean.Spectral.Involution.isIdempotentElem_symL' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Involution.isIdempotentElem_symL

/-- info: 'TDLean.Spectral.LogHarmonic.log_harmonic' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LogHarmonic.log_harmonic

/-- info: 'TDLean.Spectral.LogHarmonic.log_harmonic_abs' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LogHarmonic.log_harmonic_abs

/-- info: 'TDLean.Spectral.LogHarmonic.lnx_dec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LogHarmonic.lnx_dec

/-- info: 'TDLean.Spectral.LogHarmonic.Slh_eq_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LogHarmonic.Slh_eq_sum

/-- info: 'TDLean.Spectral.MellinTailBound.improper_tail_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinTailBound.improper_tail_le

/-- info: 'TDLean.Spectral.MellinTailBound.improper_tail_le_coq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MellinTailBound.improper_tail_le_coq

/-- info: 'TDLean.Spectral.MertensSecond.iterated_log_bracket' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensSecond.iterated_log_bracket

/-- info: 'TDLean.Spectral.MertensSecond.llstep' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensSecond.llstep

/-- info: 'TDLean.Spectral.MertensSecond.dLL' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensSecond.dLL

/-- info: 'TDLean.Spectral.MertensSecond.sum_gll_bracket' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensSecond.sum_gll_bracket

/-- info: 'TDLean.Spectral.MertensVonMangoldt.mertens_lam' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensVonMangoldt.mertens_lam

/-- info: 'TDLean.Spectral.MertensVonMangoldt.mertens_vonMangoldt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensVonMangoldt.mertens_vonMangoldt

/-- info: 'TDLean.Spectral.MertensVonMangoldt.msum_key' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensVonMangoldt.msum_key

/-- info: 'TDLean.Spectral.MertensVonMangoldt.Tlog_lower'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensVonMangoldt.Tlog_lower'

/-- info: 'TDLean.Spectral.MuLog.div_swap' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MuLog.div_swap

/-- info: 'TDLean.Spectral.MuLog.div_swap_finset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MuLog.div_swap_finset

/-- info: 'TDLean.Spectral.MuLog.Lam_eq_mulog' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MuLog.Lam_eq_mulog

/-- info: 'TDLean.Spectral.MuLog.vonMangoldt_eq_sum_moebius_log' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MuLog.vonMangoldt_eq_sum_moebius_log

/-- info: 'TDLean.Spectral.ObserverSwap.observer_swap_involution' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ObserverSwap.observer_swap_involution

/-- info: 'TDLean.Spectral.ObserverSwap.eigenvalue_classification' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ObserverSwap.eigenvalue_classification

/-- info: 'TDLean.Spectral.ObserverSwap.Smat_isHermitian' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ObserverSwap.Smat_isHermitian

/-- info: 'TDLean.Spectral.ObserverSwap.Smat_mul_self' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ObserverSwap.Smat_mul_self

/-- info: 'TDLean.Spectral.PolyDivQuot.monic_div_monic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PolyDivQuot.monic_div_monic

/-- info: 'TDLean.Spectral.PolyDivQuot.pdivmod_coeff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PolyDivQuot.pdivmod_coeff

/-- info: 'TDLean.Spectral.PolyDivQuot.monic_divByMonic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PolyDivQuot.monic_divByMonic

/-- info: 'TDLean.Spectral.PolyDivQuot.coeff_pmul_pmonom_l' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PolyDivQuot.coeff_pmul_pmonom_l

/-- info: 'TDLean.Spectral.PosetMobiusFTC.poset_mobius_ftc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PosetMobiusFTC.poset_mobius_ftc

/-- info: 'TDLean.Spectral.PosetMobiusFTC.incidence_mu_eq_muf' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PosetMobiusFTC.incidence_mu_eq_muf

/-- info: 'TDLean.Spectral.PosetMobiusFTC.mobius_t_eq_incidence_mu' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PosetMobiusFTC.mobius_t_eq_incidence_mu

/-- info: 'TDLean.Spectral.PosetMobiusFTC.mobius_t_eq_moebius_mul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PosetMobiusFTC.mobius_t_eq_moebius_mul

/-- info: 'TDLean.Spectral.PrimeFactorizationExists.code_bijection_smooth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimeFactorizationExists.code_bijection_smooth

/-- info: 'TDLean.Spectral.PrimeFactorizationExists.code_surj' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimeFactorizationExists.code_surj

/-- info: 'TDLean.Spectral.PrimeFactorizationExists.smoothEquiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimeFactorizationExists.smoothEquiv

/-- info: 'TDLean.Spectral.PrimeFactorizationExists.padic_val' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimeFactorizationExists.padic_val

/-- info: 'TDLean.Spectral.PrimitiveRoot.units_cyclic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimitiveRoot.units_cyclic

/-- info: 'TDLean.Spectral.PrimitiveRoot.psi_le_phi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimitiveRoot.psi_le_phi

/-- info: 'TDLean.Spectral.PrimitiveRoot.root_is_power' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimitiveRoot.root_is_power

/-- info: 'TDLean.Spectral.PrimitiveRoot.exists_isPrimitiveRoot' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimitiveRoot.exists_isPrimitiveRoot

/-- info: 'TDLean.Spectral.PrimitiveRoot.units_cyclic_via_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimitiveRoot.units_cyclic_via_mathlib

/-- info: 'TDLean.Spectral.PrimorialEulerBound.primorial_euler_converges' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialEulerBound.primorial_euler_converges

/-- info: 'TDLean.Spectral.PrimorialEulerBound.EP_bounded' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialEulerBound.EP_bounded

/-- info: 'TDLean.Spectral.PrimorialEulerBound.M_closed' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialEulerBound.M_closed

/-- info: 'TDLean.Spectral.PrimorialEulerBound.EP_nthPrime_converges' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialEulerBound.EP_nthPrime_converges

/-- info: 'TDLean.Spectral.QPolyCoprime.coprime_bezout' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyCoprime.coprime_bezout

/-- info: 'TDLean.Spectral.QPolyCoprime.qcopr_product_divides' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyCoprime.qcopr_product_divides

/-- info: 'TDLean.Spectral.QPolyCoprime.qcopr_iff_isCoprime' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyCoprime.qcopr_iff_isCoprime

/-- info: 'TDLean.Spectral.QPolyCoprime.isUnit_toPoly_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyCoprime.isUnit_toPoly_iff

/-- info: 'TDLean.Spectral.QPolyRoot.factor_theorem' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyRoot.factor_theorem

/-- info: 'TDLean.Spectral.QPolyRoot.factor_theorem_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyRoot.factor_theorem_iff

/-- info: 'TDLean.Spectral.QPolyRoot.mem_roots_toPoly_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyRoot.mem_roots_toPoly_iff

/-- info: 'TDLean.Spectral.QPolyRoot.card_roots_le_qdeg' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyRoot.card_roots_le_qdeg

/-- info: 'TDLean.Spectral.RPowerTail.ptail_step' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RPowerTail.ptail_step

/-- info: 'TDLean.Spectral.RPowerTail.ptail_ub' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RPowerTail.ptail_ub

/-- info: 'TDLean.Spectral.RPowerTail.ptail_delta' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RPowerTail.ptail_delta

/-- info: 'TDLean.Spectral.RPowerTail.ptail_tsum_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RPowerTail.ptail_tsum_le

/-- info: 'TDLean.Spectral.RectWinding.rect_winding' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RectWinding.rect_winding

/-- info: 'TDLean.Spectral.RectWinding.rect_winding_boundary' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RectWinding.rect_winding_boundary

/-- info: 'TDLean.Spectral.RectWinding.rect_winding_chordIntegral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RectWinding.rect_winding_chordIntegral

/-- info: 'TDLean.Spectral.RectWinding.vseg_winding' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RectWinding.vseg_winding

/-- info: 'TDLean.Spectral.RectWinding.hseg_winding' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RectWinding.hseg_winding

/-- info: 'TDLean.Spectral.SelbergEndgame.Rem_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergEndgame.Rem_bound

/-- info: 'TDLean.Spectral.SelbergEndgame.Rem_eq_PNT' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergEndgame.Rem_eq_PNT

/-- info: 'TDLean.Spectral.SelbergEndgame.Rem_div_tendsto_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergEndgame.Rem_div_tendsto_zero

/-- info: 'TDLean.Spectral.SelbergEndgame.Rem_isLittleO' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergEndgame.Rem_isLittleO

/-- info: 'TDLean.Spectral.SimpsonQuad.taylor3_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SimpsonQuad.taylor3_bound

/-- info: 'TDLean.Spectral.SimpsonQuad.simpson_single' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SimpsonQuad.simpson_single

/-- info: 'TDLean.Spectral.SimpsonQuad.composite_simpson_ab' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SimpsonQuad.composite_simpson_ab

/-- info: 'TDLean.Spectral.SimpsonQuad.simpson_single_example' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SimpsonQuad.simpson_single_example

/-- info: 'TDLean.Spectral.StirlingSharp.Tlog_sharp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.StirlingSharp.Tlog_sharp

/-- info: 'TDLean.Spectral.StirlingSharp.Tlog_sub_eq_log_stirlingSeq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.StirlingSharp.Tlog_sub_eq_log_stirlingSeq

/-- info: 'TDLean.Spectral.StirlingSharp.tendsto_Tlog_stirling' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.StirlingSharp.tendsto_Tlog_stirling

/-- info: 'TDLean.Spectral.StirlingSharp.Tlog_lower_weaker_than_mathlib' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.StirlingSharp.Tlog_lower_weaker_than_mathlib

/-- info: 'TDLean.Spectral.Xn1Gcd.pdiv_gcd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Xn1Gcd.pdiv_gcd

/-- info: 'TDLean.Spectral.Xn1Gcd.dvd_pow_sub_one_gcd_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Xn1Gcd.dvd_pow_sub_one_gcd_iff

/-- info: 'TDLean.Spectral.Xn1Gcd.pdiv_gcd_poly' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Xn1Gcd.pdiv_gcd_poly

/-- info: 'TDLean.Spectral.Xn1Gcd.pdivides_Xn1_gcd_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Xn1Gcd.pdivides_Xn1_gcd_iff

/-! ### Spectral theory -- wave 5 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.BaselZeta6.cot6_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta6.cot6_sum

/-- info: 'TDLean.Spectral.BaselZeta6.cot6_sum_all' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta6.cot6_sum_all

/-- info: 'TDLean.Spectral.BaselZeta6.e3_eq_esymm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta6.e3_eq_esymm

/-- info: 'TDLean.Spectral.BaselZeta6.hasSum_zeta6' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta6.hasSum_zeta6

/-- info: 'TDLean.Spectral.BaselZeta6.zetaSeries_six' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta6.zetaSeries_six

/-- info: 'TDLean.Spectral.BaselMaster.basel_arc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselMaster.basel_arc

/-- info: 'TDLean.Spectral.BaselMaster.basel_arc_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselMaster.basel_arc_mathlib

/-- info: 'TDLean.Spectral.BerryKeatingRep.vacuum_moments' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeatingRep.vacuum_moments

/-- info: 'TDLean.Spectral.BerryKeatingRep.moment_eq_pow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeatingRep.moment_eq_pow

/-- info: 'TDLean.Spectral.BerryKeatingRep.omega0_ofFree' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeatingRep.omega0_ofFree

/-- info: 'TDLean.Spectral.BerryKeatingRep.H_acts_nonzero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BerryKeatingRep.H_acts_nonzero

/-- info: 'TDLean.Spectral.CArgPathInt.path_logderiv_int' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgPathInt.path_logderiv_int

/-- info: 'TDLean.Spectral.CArgPathInt.path_logderiv_mod' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgPathInt.path_logderiv_mod

/-- info: 'TDLean.Spectral.CArgPathInt.path_logderiv_closed' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgPathInt.path_logderiv_closed

/-- info: 'TDLean.Spectral.CArgPathInt.path_logderiv_closed_int' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArgPathInt.path_logderiv_closed_int

/-- info: 'TDLean.Spectral.CEisensteinDiv.euclid' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinDiv.euclid

/-- info: 'TDLean.Spectral.CEisensteinDiv.toQA_erem' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinDiv.toQA_erem

/-- info: 'TDLean.Spectral.CEisensteinDiv.isPrincipalIdealRing' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinDiv.isPrincipalIdealRing

/-- info: 'TDLean.Spectral.CEisensteinDiv.uniqueFactorizationMonoid' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinDiv.uniqueFactorizationMonoid

/-- info: 'TDLean.Spectral.CExpEntire.Eexp_deriv_at0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CExpEntire.Eexp_deriv_at0

/-- info: 'TDLean.Spectral.CExpEntire.Eexp_entire' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CExpEntire.Eexp_entire

/-- info: 'TDLean.Spectral.CExpEntire.Eexp_eq_expQuot' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CExpEntire.Eexp_eq_expQuot

/-- info: 'TDLean.Spectral.CLaplace.gT_holo' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLaplace.gT_holo

/-- info: 'TDLean.Spectral.CLaplace.gT_holo_of_continuous' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLaplace.gT_holo_of_continuous

/-- info: 'TDLean.Spectral.CLaplace.g_T_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLaplace.g_T_eq

/-- info: 'TDLean.Spectral.CLaplace.lint_increment_mod' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLaplace.lint_increment_mod

/-- info: 'TDLean.Spectral.CTurnLock.arg_locked' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTurnLock.arg_locked

/-- info: 'TDLean.Spectral.CTurnLock.arg_is_seed' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTurnLock.arg_is_seed

/-- info: 'TDLean.Spectral.CTurnLock.turn_eq_arg_diff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTurnLock.turn_eq_arg_diff

/-- info: 'TDLean.Spectral.CTurnLock.turn_lt_PI' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTurnLock.turn_lt_PI

/-- info: 'TDLean.Spectral.CWindingOffCenter.winding_interior' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CWindingOffCenter.winding_interior

/-- info: 'TDLean.Spectral.CWindingOffCenter.winding_offcenter' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CWindingOffCenter.winding_offcenter

/-- info: 'TDLean.Spectral.CWindingOffCenter.winding_interior_circleIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CWindingOffCenter.winding_interior_circleIntegral

/-- info: 'TDLean.Spectral.CWindingOffCenter.winding_interior_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CWindingOffCenter.winding_interior_mathlib

/-- info: 'TDLean.Spectral.CWindingOffCenter.wphi_hunif' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CWindingOffCenter.wphi_hunif

/-- info: 'TDLean.Spectral.CZetaTerm2.norm_d2gtermC_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaTerm2.norm_d2gtermC_le

/-- info: 'TDLean.Spectral.CZetaTerm2.Cmod_d2gtermC_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaTerm2.Cmod_d2gtermC_bound

/-- info: 'TDLean.Spectral.CZetaTerm2.d2bound_sum_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaTerm2.d2bound_sum_cv

/-- info: 'TDLean.Spectral.CZetaTerm2.d2gtermC_eq_deriv_deriv_zetaDiff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaTerm2.d2gtermC_eq_deriv_deriv_zetaDiff

/-- info: 'TDLean.Spectral.CZetaRegular3.gtermC_term_limit' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular3.gtermC_term_limit

/-- info: 'TDLean.Spectral.CZetaRegular3.gtermC_tendsto_ell' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular3.gtermC_tendsto_ell

/-- info: 'TDLean.Spectral.CZetaRegular3.zetaDiff_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular3.zetaDiff_one

/-- info: 'TDLean.Spectral.CZetaRegular3.zetaDiffSum_one_eq_eulerMascheroni' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular3.zetaDiffSum_one_eq_eulerMascheroni

/-- info: 'TDLean.Spectral.CZetaRegular3.gtermC_one_ne_ell' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular3.gtermC_one_ne_ell

/-- info: 'TDLean.Spectral.Cyclotomic.cyclotomic_monic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Cyclotomic.cyclotomic_monic

/-- info: 'TDLean.Spectral.Cyclotomic.toPoly_Phi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Cyclotomic.toPoly_Phi

/-- info: 'TDLean.Spectral.Cyclotomic.prod_Phi_divisors' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Cyclotomic.prod_Phi_divisors

/-- info: 'TDLean.Spectral.Cyclotomic.Phi_rem_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Cyclotomic.Phi_rem_zero

/-- info: 'TDLean.Spectral.Cyclotomic.Phi_6_val' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Cyclotomic.Phi_6_val

/-- info: 'TDLean.Spectral.DirichletPeel.nat_ppow_peel' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletPeel.nat_ppow_peel

/-- info: 'TDLean.Spectral.DirichletPeel.mult_ind' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletPeel.mult_ind

/-- info: 'TDLean.Spectral.DirichletPeel.multiplicative_eq_of_prime_powers' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletPeel.multiplicative_eq_of_prime_powers

/-- info: 'TDLean.Spectral.Ell2Reconstruct.reconstruction' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Reconstruct.reconstruction

/-- info: 'TDLean.Spectral.Ell2Reconstruct.ip_tail_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Reconstruct.ip_tail_eq

/-- info: 'TDLean.Spectral.Ell2Reconstruct.toL2_recon' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Reconstruct.toL2_recon

/-- info: 'TDLean.Spectral.Ell2Reconstruct.recon_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Reconstruct.recon_tendsto

/-- info: 'TDLean.Spectral.Ell2VonMangoldt.vm_trace_eq_psi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2VonMangoldt.vm_trace_eq_psi

/-- info: 'TDLean.Spectral.Ell2VonMangoldt.vm_trace_upper' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2VonMangoldt.vm_trace_upper

/-- info: 'TDLean.Spectral.Ell2VonMangoldt.vm_trace_lower' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2VonMangoldt.vm_trace_lower

/-- info: 'TDLean.Spectral.Ell2VonMangoldt.not_Ell2_Dmul_Lam' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2VonMangoldt.not_Ell2_Dmul_Lam

/-- info: 'TDLean.Spectral.Ell2Zeta.trace_Hlog_eq_chsum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Zeta.trace_Hlog_eq_chsum

/-- info: 'TDLean.Spectral.Ell2Zeta.dzeta_tendsto' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Zeta.dzeta_tendsto

/-- info: 'TDLean.Spectral.Ell2Zeta.dvmzeta_tendsto' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Zeta.dvmzeta_tendsto

/-- info: 'TDLean.Spectral.Ell2Zeta.zetaOp_isSelfAdjoint' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Zeta.zetaOp_isSelfAdjoint

/-- info: 'TDLean.Spectral.Ell2Zeta.energy_eq_divisor_sum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Zeta.energy_eq_divisor_sum

/-- info: 'TDLean.Spectral.EuclidPrimes.euclid_primes' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EuclidPrimes.euclid_primes

/-- info: 'TDLean.Spectral.EuclidPrimes.euclid_primes_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EuclidPrimes.euclid_primes_mathlib

/-- info: 'TDLean.Spectral.EuclidPrimes.setOf_prime_infinite' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EuclidPrimes.setOf_prime_infinite

/-- info: 'TDLean.Spectral.EulerMascheroni.gamma_eq_eulerMascheroniConstant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerMascheroni.gamma_eq_eulerMascheroniConstant

/-- info: 'TDLean.Spectral.EulerMascheroni.gamma_is_limit' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerMascheroni.gamma_is_limit

/-- info: 'TDLean.Spectral.EulerMascheroni.gamma_le_1' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerMascheroni.gamma_le_1

/-- info: 'TDLean.Spectral.EulerMascheroni.egamma_le_e' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerMascheroni.egamma_le_e

/-- info: 'TDLean.Spectral.EulerProductZetaBound.euler_factor_le_zeta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductZetaBound.euler_factor_le_zeta

/-- info: 'TDLean.Spectral.EulerProductZetaBound.euler_partial_reindex_R' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductZetaBound.euler_partial_reindex_R

/-- info: 'TDLean.Spectral.EulerProductZetaBound.euler_factor_le_pi_sq_div_six' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductZetaBound.euler_factor_le_pi_sq_div_six

/-- info: 'TDLean.Spectral.EulerProductZetaBound.prod_primes_le_pi_sq_div_six' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductZetaBound.prod_primes_le_pi_sq_div_six

/-- info: 'TDLean.Spectral.FEResidue.Gamma_half_is_sqrt_pi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FEResidue.Gamma_half_is_sqrt_pi

/-- info: 'TDLean.Spectral.FEResidue.GammaHalf_eq_Gamma_half' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FEResidue.GammaHalf_eq_Gamma_half

/-- info: 'TDLean.Spectral.FEResidue.gammaFactor_at_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FEResidue.gammaFactor_at_one

/-- info: 'TDLean.Spectral.FEResidue.completedZeta_residue_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FEResidue.completedZeta_residue_one

/-- info: 'TDLean.Spectral.FusionIntegral.CgderivInt_Laplace' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FusionIntegral.CgderivInt_Laplace

/-- info: 'TDLean.Spectral.FusionIntegral.integral_cpow_eq_laplace' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FusionIntegral.integral_cpow_eq_laplace

/-- info: 'TDLean.Spectral.FusionIntegral.RiemannInt_bound_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FusionIntegral.RiemannInt_bound_eq

/-- info: 'TDLean.Spectral.GaussPeriodInt.period_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodInt.period_integral

/-- info: 'TDLean.Spectral.GaussPeriodInt.period_integral_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodInt.period_integral_integral

/-- info: 'TDLean.Spectral.GaussPeriodInt.right_reduction_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodInt.right_reduction_integral

/-- info: 'TDLean.Spectral.GaussPeriodInt.left_reduction_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodInt.left_reduction_integral

/-- info: 'TDLean.Spectral.GaussValue.gauss_improper' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussValue.gauss_improper

/-- info: 'TDLean.Spectral.GaussValue.gauss_partial_cv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussValue.gauss_partial_cv

/-- info: 'TDLean.Spectral.GaussValue.sqrt_wallis_2nm2_cv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussValue.sqrt_wallis_2nm2_cv

/-- info: 'TDLean.Spectral.GaussValue.gauss_improper_eq_integral_Ioi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussValue.gauss_improper_eq_integral_Ioi

/-- info: 'TDLean.Spectral.GaussianCoprime.gaussian_split' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianCoprime.gaussian_split

/-- info: 'TDLean.Spectral.GaussianCoprime.GaussianInt_split' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianCoprime.GaussianInt_split

/-- info: 'TDLean.Spectral.GaussianCoprime.gaussian_split_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianCoprime.gaussian_split_all

/-- info: 'TDLean.Spectral.GaussianFactorization.factor_exists' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianFactorization.factor_exists

/-- info: 'TDLean.Spectral.GaussianFactorization.factor_exists_gaussianInt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianFactorization.factor_exists_gaussianInt

/-- info: 'TDLean.Spectral.GaussianFactorization.factor_unique' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianFactorization.factor_unique

/-- info: 'TDLean.Spectral.GaussianFactorization.ZIdiv_exact' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianFactorization.ZIdiv_exact

/-- info: 'TDLean.Spectral.Landauer.no_involution_is_free_thermo' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Landauer.no_involution_is_free_thermo

/-- info: 'TDLean.Spectral.Landauer.residue_dissipation' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Landauer.residue_dissipation

/-- info: 'TDLean.Spectral.Landauer.heat_dissipated_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Landauer.heat_dissipated_eq

/-- info: 'TDLean.Spectral.Landauer.fixed_signal_dissipates' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Landauer.fixed_signal_dissipates

/-- info: 'TDLean.Spectral.MertensTail.mertens_tail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensTail.mertens_tail

/-- info: 'TDLean.Spectral.MertensTail.mertens_tail_vonMangoldt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensTail.mertens_tail_vonMangoldt

/-- info: 'TDLean.Spectral.MertensTail.mertens_tail_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensTail.mertens_tail_sharp

/-- info: 'TDLean.Spectral.ObserverSpectral.commuting_observables' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ObserverSpectral.commuting_observables

/-- info: 'TDLean.Spectral.ObserverSpectral.MS_commute' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ObserverSpectral.MS_commute

/-- info: 'TDLean.Spectral.ObserverSpectral.Mmat_commute_Smat' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ObserverSpectral.Mmat_commute_Smat

/-- info: 'TDLean.Spectral.PadicValuation.peel_code' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicValuation.peel_code

/-- info: 'TDLean.Spectral.PadicValuation.vp_correct' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicValuation.vp_correct

/-- info: 'TDLean.Spectral.PadicValuation.vp_eq_padicValInt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicValuation.vp_eq_padicValInt

/-- info: 'TDLean.Spectral.PadicValuation.peel_eq_factorization' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PadicValuation.peel_eq_factorization

/-- info: 'TDLean.Spectral.PerronSeriesInt.Cintf_series' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronSeriesInt.Cintf_series

/-- info: 'TDLean.Spectral.PerronSeriesInt.Cintf_series_hasSum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronSeriesInt.Cintf_series_hasSum

/-- info: 'TDLean.Spectral.PerronSeriesInt.tail_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PerronSeriesInt.tail_bound

/-- info: 'TDLean.Spectral.PiecewiseTransform.cell_transform_inner' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PiecewiseTransform.cell_transform_inner

/-- info: 'TDLean.Spectral.PiecewiseTransform.transform_eq_sum_cell_contrib' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PiecewiseTransform.transform_eq_sum_cell_contrib

/-- info: 'TDLean.Spectral.PiecewiseTransform.Cintf_ext_ab' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PiecewiseTransform.Cintf_ext_ab

/-- info: 'TDLean.Spectral.PrimorialZeta.tower_is_zeta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialZeta.tower_is_zeta

/-- info: 'TDLean.Spectral.PrimorialZeta.EP_nthPrime_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialZeta.EP_nthPrime_tendsto

/-- info: 'TDLean.Spectral.PrimorialZeta.tower_is_zeta2_nthPrime' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialZeta.tower_is_zeta2_nthPrime

/-- info: 'TDLean.Spectral.ProductFTC.product_ftc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProductFTC.product_ftc

/-- info: 'TDLean.Spectral.ProductFTC.ftc2_2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProductFTC.ftc2_2

/-- info: 'TDLean.Spectral.ProductFTC.M2_eq_incidence_mu' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProductFTC.M2_eq_incidence_mu

/-- info: 'TDLean.Spectral.ProductFormulaQ.product_formula' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProductFormulaQ.product_formula

/-- info: 'TDLean.Spectral.ProductFormulaQ.fabs_eq_prod_padicNorm' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProductFormulaQ.fabs_eq_prod_padicNorm

/-- info: 'TDLean.Spectral.ProductFormulaQ.product_formula_Q_padicNorm' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProductFormulaQ.product_formula_Q_padicNorm

/-- info: 'TDLean.Spectral.PsiRIntegrable.psiR_integrable' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiRIntegrable.psiR_integrable

/-- info: 'TDLean.Spectral.PsiRIntegrable.tint_integrable' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiRIntegrable.tint_integrable

/-- info: 'TDLean.Spectral.PsiRIntegrable.Riemann_integrable_chasles' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiRIntegrable.Riemann_integrable_chasles

/-- info: 'TDLean.Spectral.PsiRIntegrable.tint_RiemannInt_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiRIntegrable.tint_RiemannInt_eq

/-- info: 'TDLean.Spectral.QPolyPIT.poly_roots_eval' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyPIT.poly_roots_eval

/-- info: 'TDLean.Spectral.QPolyPIT.poly_roots_toPoly_eq_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyPIT.poly_roots_toPoly_eq_zero

/-- info: 'TDLean.Spectral.QPolyPIT.factor_theorem_deg' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyPIT.factor_theorem_deg

/-- info: 'TDLean.Spectral.RemSpike.Rem_mono_lb' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RemSpike.Rem_mono_lb

/-- info: 'TDLean.Spectral.RemSpike.Rem_spike_forward' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RemSpike.Rem_spike_forward

/-- info: 'TDLean.Spectral.RemSpike.Rem_mono_lb_PNT' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RemSpike.Rem_mono_lb_PNT

/-- info: 'TDLean.Spectral.SelbergSymmetry.selberg_symmetry' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergSymmetry.selberg_symmetry

/-- info: 'TDLean.Spectral.SelbergSymmetry.selberg_symmetry_arith' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergSymmetry.selberg_symmetry_arith

/-- info: 'TDLean.Spectral.SelbergSymmetry.logsq_dsum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergSymmetry.logsq_dsum

/-- info: 'TDLean.Spectral.SelbergSymmetry.selberg_summatory' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergSymmetry.selberg_summatory

/-- info: 'TDLean.Spectral.SelbergSymmetry.sum_Lam2_eq_psi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergSymmetry.sum_Lam2_eq_psi

/-- info: 'TDLean.Spectral.SumTwoSquares.sum_two_squares_pillars' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SumTwoSquares.sum_two_squares_pillars

/-- info: 'TDLean.Spectral.SumTwoSquares.neg1_QR' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SumTwoSquares.neg1_QR

/-- info: 'TDLean.Spectral.SumTwoSquares.neg1_QR_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SumTwoSquares.neg1_QR_iff

/-- info: 'TDLean.Spectral.SumTwoSquares.fermat_sum_two_squares' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SumTwoSquares.fermat_sum_two_squares

/-- info: 'TDLean.Spectral.SumTwoSquares.sum2_natCast_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SumTwoSquares.sum2_natCast_iff

/-- info: 'TDLean.Spectral.ZetaClosureBridge.zeta_pos_iff_dclose' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaClosureBridge.zeta_pos_iff_dclose

/-- info: 'TDLean.Spectral.ZetaClosureBridge.dclose_lossy' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaClosureBridge.dclose_lossy

/-- info: 'TDLean.Spectral.ZetaClosureBridge.dclose_eq_upperClosure' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaClosureBridge.dclose_eq_upperClosure

/-- info: 'TDLean.Spectral.ZetaClosureBridge.zetaEquiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaClosureBridge.zetaEquiv

/-- info: 'TDLean.Spectral.ZetaTrap.Cmod_htermC_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaTrap.Cmod_htermC_bound

/-- info: 'TDLean.Spectral.ZetaTrap.norm_htermC_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaTrap.norm_htermC_le

/-- info: 'TDLean.Spectral.ZetaTrap.trap_bound_norm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaTrap.trap_bound_norm

/-- info: 'TDLean.Spectral.ZetaTrap.htermC_hasSum_zetaCont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaTrap.htermC_hasSum_zetaCont

/-- info: 'TDLean.Spectral.ZmodUnitsCyclic.zmod_units_cyclic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZmodUnitsCyclic.zmod_units_cyclic

/-- info: 'TDLean.Spectral.ZmodUnitsCyclic.expgEquiv_val' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZmodUnitsCyclic.expgEquiv_val

/-- info: 'TDLean.Spectral.ZmodUnitsCyclic.isCyclic_units' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZmodUnitsCyclic.isCyclic_units

/-- info: 'TDLean.Spectral.ZmodUnitsCyclic.zmod_units_cyclic_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZmodUnitsCyclic.zmod_units_cyclic_mathlib

/-! ### Spectral theory -- wave 6 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.ArchimedeanTower.archimedean_reconstruct' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ArchimedeanTower.archimedean_reconstruct

/-- info: 'TDLean.Spectral.ArchimedeanTower.archimedean_stationary' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ArchimedeanTower.archimedean_stationary

/-- info: 'TDLean.Spectral.ArchimedeanTower.archimedean_padicNorm' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ArchimedeanTower.archimedean_padicNorm

/-- info: 'TDLean.Spectral.ArchimedeanTower.archimedean_reconstruct_padicNorm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ArchimedeanTower.archimedean_reconstruct_padicNorm

/-- info: 'TDLean.Spectral.BandlimitedInterp.sampling_unique' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BandlimitedInterp.sampling_unique

/-- info: 'TDLean.Spectral.BandlimitedInterp.newton_interpolates' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BandlimitedInterp.newton_interpolates

/-- info: 'TDLean.Spectral.BandlimitedInterp.nyquist_sampling' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BandlimitedInterp.nyquist_sampling

/-- info: 'TDLean.Spectral.BandlimitedInterp.toPoly_newton' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BandlimitedInterp.toPoly_newton

/-- info: 'TDLean.Spectral.BaselZeta8.cot8_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta8.cot8_sum

/-- info: 'TDLean.Spectral.BaselZeta8.cot8_sum_all' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta8.cot8_sum_all

/-- info: 'TDLean.Spectral.BaselZeta8.hasSum_zeta8' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta8.hasSum_zeta8

/-- info: 'TDLean.Spectral.BaselZeta8.zetaSeries_eight' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta8.zetaSeries_eight

/-- info: 'TDLean.Spectral.CCauchyCont.Cpow_diff_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyCont.Cpow_diff_bound

/-- info: 'TDLean.Spectral.CCauchyCont.Cinv_pow_diff_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyCont.Cinv_pow_diff_bound

/-- info: 'TDLean.Spectral.CCauchyCont.lipschitzOnWith_pow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyCont.lipschitzOnWith_pow

/-- info: 'TDLean.Spectral.CCauchyCont.lipschitzOnWith_inv_pow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyCont.lipschitzOnWith_inv_pow

/-- info: 'TDLean.Spectral.CCauchyAnalytic.cauchy_type_holo_gen' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyAnalytic.cauchy_type_holo_gen

/-- info: 'TDLean.Spectral.CCauchyAnalytic.cauchy_integral_holo' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyAnalytic.cauchy_integral_holo

/-- info: 'TDLean.Spectral.CCauchyAnalytic.hasDerivAt_circleIntegral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyAnalytic.hasDerivAt_circleIntegral

/-- info: 'TDLean.Spectral.CCauchyAnalytic.cauchy_integral_analyticOnNhd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyAnalytic.cauchy_integral_analyticOnNhd

/-- info: 'TDLean.Spectral.CCauchyAnalytic.cauchy_integral_formula' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyAnalytic.cauchy_integral_formula

/-- info: 'TDLean.Spectral.CDerivCoeff.coeff_recur' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDerivCoeff.coeff_recur

/-- info: 'TDLean.Spectral.CDerivCoeff.coeff_recur_circleIntegral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDerivCoeff.coeff_recur_circleIntegral

/-- info: 'TDLean.Spectral.CDerivCoeff.coeff_eq_iteratedDeriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDerivCoeff.coeff_eq_iteratedDeriv

/-- info: 'TDLean.Spectral.CDerivCoeff.coeff_zero_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDerivCoeff.coeff_zero_iff

/-- info: 'TDLean.Spectral.CEisensteinGcd.ebezout' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinGcd.ebezout

/-- info: 'TDLean.Spectral.CEisensteinGcd.irred_prime' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinGcd.irred_prime

/-- info: 'TDLean.Spectral.CEisensteinGcd.eirred_iff_prime' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinGcd.eirred_iff_prime

/-- info: 'TDLean.Spectral.CEisensteinGcd.Bez_associated_gcd' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinGcd.Bez_associated_gcd

/-- info: 'TDLean.Spectral.DirichletVexpCoprime.vexp_coprime' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletVexpCoprime.vexp_coprime

/-- info: 'TDLean.Spectral.DirichletVexpCoprime.strip_reverse' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletVexpCoprime.strip_reverse

/-- info: 'TDLean.Spectral.DirichletVexpCoprime.find_seq_least' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletVexpCoprime.find_seq_least

/-- info: 'TDLean.Spectral.DirichletVexpCoprime.vonMangoldt_mul_coprime' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletVexpCoprime.vonMangoldt_mul_coprime

/-- info: 'TDLean.Spectral.CIntegralD.CintfD_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIntegralD.CintfD_eq

/-- info: 'TDLean.Spectral.CIntegralD.CintfD_split' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIntegralD.CintfD_split

/-- info: 'TDLean.Spectral.CIntegralD.CintfD_ext_open' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIntegralD.CintfD_ext_open

/-- info: 'TDLean.Spectral.CIntegralD.CintfD_ML_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIntegralD.CintfD_ML_sharp

/-- info: 'TDLean.Spectral.CellAdditivity.Cintf_partition' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CellAdditivity.Cintf_partition

/-- info: 'TDLean.Spectral.CellAdditivity.logpart_additive' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CellAdditivity.logpart_additive

/-- info: 'TDLean.Spectral.CellAdditivity.upart_additive' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CellAdditivity.upart_additive

/-- info: 'TDLean.Spectral.CellAdditivity.step_transform_eq_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CellAdditivity.step_transform_eq_integral

/-- info: 'TDLean.Spectral.CZetaDeriv2.gtermC_sderiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaDeriv2.gtermC_sderiv

/-- info: 'TDLean.Spectral.CZetaDeriv2.dgtermC_sderiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaDeriv2.dgtermC_sderiv

/-- info: 'TDLean.Spectral.CZetaDeriv2.deriv_zetaDiff_eq_dgtermC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaDeriv2.deriv_zetaDiff_eq_dgtermC

/-- info: 'TDLean.Spectral.CZetaDeriv2.dsGC_eq_d1sGC' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaDeriv2.dsGC_eq_d1sGC

/-- info: 'TDLean.Spectral.CZetaDeriv4.d2gtermC_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaDeriv4.d2gtermC_cv

/-- info: 'TDLean.Spectral.CZetaDeriv4.hasSum_d2gtermC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaDeriv4.hasSum_d2gtermC

/-- info: 'TDLean.Spectral.CZetaDeriv4.deriv_deriv_zetaCont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaDeriv4.deriv_deriv_zetaCont

/-- info: 'TDLean.Spectral.CZetaRegular5.G_limit' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular5.G_limit

/-- info: 'TDLean.Spectral.CZetaRegular5.gtermC_unif_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular5.gtermC_unif_bound

/-- info: 'TDLean.Spectral.CZetaRegular5.finite_sum_limit' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular5.finite_sum_limit

/-- info: 'TDLean.Spectral.CZetaRegular5.zetaDiffSum_tendsto_ellsum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular5.zetaDiffSum_tendsto_ellsum

/-- info: 'TDLean.Spectral.CZetaRegular5.zetaCont_sub_pole_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular5.zetaCont_sub_pole_tendsto

/-- info: 'TDLean.Spectral.CLWeightAnti.wln_anti' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLWeightAnti.wln_anti

/-- info: 'TDLean.Spectral.CLWeightAnti.wln_antitoneOn' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLWeightAnti.wln_antitoneOn

/-- info: 'TDLean.Spectral.CLWeightAnti.wln_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLWeightAnti.wln_le

/-- info: 'TDLean.Spectral.CLWeightAnti.wln_one_lt_two' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLWeightAnti.wln_one_lt_two

/-- info: 'TDLean.Spectral.Ell2Fock.primon_fock_tower' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Fock.primon_fock_tower

/-- info: 'TDLean.Spectral.Ell2Fock.anniL_eq_adjoint' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Fock.anniL_eq_adjoint

/-- info: 'TDLean.Spectral.Ell2Fock.not_ccr' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Fock.not_ccr

/-- info: 'TDLean.Spectral.Ell2Fock.crea_anni_ne_Nop' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Fock.crea_anni_ne_Nop

/-- info: 'TDLean.Spectral.Ell2Fock.Nop_eigen_factorization' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Fock.Nop_eigen_factorization

/-- info: 'TDLean.Spectral.Ell2MellinVM.mvm_trace_0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2MellinVM.mvm_trace_0

/-- info: 'TDLean.Spectral.Ell2MellinVM.mvm_trace_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2MellinVM.mvm_trace_tendsto

/-- info: 'TDLean.Spectral.Ell2MellinVM.mvmOp_isPositive' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2MellinVM.mvmOp_isPositive

/-- info: 'TDLean.Spectral.Ell2MellinVM.mvm_trace_eq_dvmzeta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2MellinVM.mvm_trace_eq_dvmzeta

/-- info: 'TDLean.Spectral.Ell2Primes.vm_spectrum_prime_power' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Primes.vm_spectrum_prime_power

/-- info: 'TDLean.Spectral.Ell2Primes.vmPointSpectrum_nonzero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Primes.vmPointSpectrum_nonzero

/-- info: 'TDLean.Spectral.Ell2Primes.vmPointSpectrum_eq_range' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Primes.vmPointSpectrum_eq_range

/-- info: 'TDLean.Spectral.Ell2Primes.vm_prime_eigenvalue' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Primes.vm_prime_eigenvalue

/-- info: 'TDLean.Spectral.Ell2Spectral.spectral_theorem' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Spectral.spectral_theorem

/-- info: 'TDLean.Spectral.Ell2Spectral.spectrum_DmulL' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Spectral.spectrum_DmulL

/-- info: 'TDLean.Spectral.Ell2Spectral.DmulL_hasSum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Spectral.DmulL_hasSum

/-- info: 'TDLean.Spectral.Ell2ZetaConverge.zeta_partition_converges' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2ZetaConverge.zeta_partition_converges

/-- info: 'TDLean.Spectral.Ell2ZetaConverge.zeta_partition_converges_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2ZetaConverge.zeta_partition_converges_iff

/-- info: 'TDLean.Spectral.Ell2ZetaConverge.zeta_partition_tendsto_two' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2ZetaConverge.zeta_partition_tendsto_two

/-- info: 'TDLean.Spectral.EulerProductZeta.euler_product_zeta2' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductZeta.euler_product_zeta2

/-- info: 'TDLean.Spectral.EulerProductZeta.euler_product_zeta2_pi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductZeta.euler_product_zeta2_pi

/-- info: 'TDLean.Spectral.EulerProductZeta.euler_product_zeta2_mathlib' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductZeta.euler_product_zeta2_mathlib

/-- info: 'TDLean.Spectral.EulerReindexR.euler_partial_reindex_Rs' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerReindexR.euler_partial_reindex_Rs

/-- info: 'TDLean.Spectral.EulerReindexR.R_euler_prod' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerReindexR.R_euler_prod

/-- info: 'TDLean.Spectral.EulerReindexR.euler_factor_le_zetaSeries' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerReindexR.euler_factor_le_zetaSeries

/-- info: 'TDLean.Spectral.FermatTwoSquares.fermat_two_squares' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FermatTwoSquares.fermat_two_squares

/-- info: 'TDLean.Spectral.FermatTwoSquares.fermat_core' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FermatTwoSquares.fermat_core

/-- info: 'TDLean.Spectral.FermatTwoSquares.fermat_two_squares_iff_sq_add_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FermatTwoSquares.fermat_two_squares_iff_sq_add_sq

/-- info: 'TDLean.Spectral.GammaConst.gamma_bounds' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaConst.gamma_bounds

/-- info: 'TDLean.Spectral.GammaConst.cseq_bracket' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaConst.cseq_bracket

/-- info: 'TDLean.Spectral.GammaConst.eulerMascheroniConstant_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GammaConst.eulerMascheroniConstant_bounds

/-- info: 'TDLean.Spectral.GaussFull.gauss_R' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussFull.gauss_R

/-- info: 'TDLean.Spectral.GaussFull.gauss_R_eq_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussFull.gauss_R_eq_integral

/-- info: 'TDLean.Spectral.GaussFull.gauss_symmetric' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussFull.gauss_symmetric

/-- info: 'TDLean.Spectral.LegendreSymbol.legendre_euler' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LegendreSymbol.legendre_euler

/-- info: 'TDLean.Spectral.LegendreSymbol.legendre_eq_legendreSym' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LegendreSymbol.legendre_eq_legendreSym

/-- info: 'TDLean.Spectral.LegendreSymbol.legendre_quadratic_reciprocity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LegendreSymbol.legendre_quadratic_reciprocity

/-- info: 'TDLean.Spectral.LegendreSymbol.legendre_mult_unit' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LegendreSymbol.legendre_mult_unit

/-- info: 'TDLean.Spectral.LocalGlobalCompat.local_global_compat' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LocalGlobalCompat.local_global_compat

/-- info: 'TDLean.Spectral.LocalGlobalCompat.fabs_is_recip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LocalGlobalCompat.fabs_is_recip

/-- info: 'TDLean.Spectral.LocalGlobalCompat.local_global_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LocalGlobalCompat.local_global_mathlib

/-- info: 'TDLean.Spectral.LocalGlobalCompat.card_local_eq_inv_padicNorm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LocalGlobalCompat.card_local_eq_inv_padicNorm

/-- info: 'TDLean.Spectral.PrimorialWaveSieve.primorial_wave_sieve' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialWaveSieve.primorial_wave_sieve

/-- info: 'TDLean.Spectral.PrimorialWaveSieve.primes_via_wave' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialWaveSieve.primes_via_wave

/-- info: 'TDLean.Spectral.PrimorialWaveSieve.SW_nonzero_iff_coprime_primorial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialWaveSieve.SW_nonzero_iff_coprime_primorial

/-- info: 'TDLean.Spectral.PrimorialWaveSieve.pw_zero_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialWaveSieve.pw_zero_iff

/-- info: 'TDLean.Spectral.ProductMobius.product_mobius' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProductMobius.product_mobius

/-- info: 'TDLean.Spectral.ProductMobius.vonMangoldt_eq_M2' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProductMobius.vonMangoldt_eq_M2

/-- info: 'TDLean.Spectral.ProductMobius.museries2_eq_moebius_sum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProductMobius.museries2_eq_moebius_sum

/-- info: 'TDLean.Spectral.ProductMobius.mu2_eq_moebius' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProductMobius.mu2_eq_moebius

/-- info: 'TDLean.Spectral.ProfiniteBridge.profinite_bridge' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProfiniteBridge.profinite_bridge

/-- info: 'TDLean.Spectral.ProfiniteBridge.zhatToPadic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProfiniteBridge.zhatToPadic

/-- info: 'TDLean.Spectral.ProfiniteBridge.padic_Phi_coe' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProfiniteBridge.padic_Phi_coe

/-- info: 'TDLean.Spectral.ProfiniteBridge.padic_Phi_top' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProfiniteBridge.padic_Phi_top

/-- info: 'TDLean.Spectral.ProfiniteBridge.toZModPow_zhatToPadic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProfiniteBridge.toZModPow_zhatToPadic

/-- info: 'TDLean.Spectral.QPolyCoeffPIT.qeval_zero_norm' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyCoeffPIT.qeval_zero_norm

/-- info: 'TDLean.Spectral.QPolyCoeffPIT.qeval_zero_norm_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyCoeffPIT.qeval_zero_norm_iff

/-- info: 'TDLean.Spectral.SelbergRForm.selberg_identity' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergRForm.selberg_identity

/-- info: 'TDLean.Spectral.SelbergRForm.selberg_R_form' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergRForm.selberg_R_form

/-- info: 'TDLean.Spectral.SelbergRForm.selberg_forms_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergRForm.selberg_forms_iff

/-- info: 'TDLean.Spectral.SelbergRForm.sum_vonMangoldt_log_div_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergRForm.sum_vonMangoldt_log_div_le

/-- info: 'TDLean.Spectral.SelbergRForm.selberg_R_form_of_summatory' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergRForm.selberg_R_form_of_summatory

/-- info: 'TDLean.Spectral.SelbergSum.hyperbola_swap' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergSum.hyperbola_swap

/-- info: 'TDLean.Spectral.SelbergSum.selberg_sum_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergSum.selberg_sum_eq

/-- info: 'TDLean.Spectral.SelbergSum.mu_hyperbola' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergSum.mu_hyperbola

/-- info: 'TDLean.Spectral.TauberianBlock.block_lower' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TauberianBlock.block_lower

/-- info: 'TDLean.Spectral.TauberianBlock.block_upper' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TauberianBlock.block_upper

/-- info: 'TDLean.Spectral.TauberianBlock.gen_block_int' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TauberianBlock.gen_block_int

/-- info: 'TDLean.Spectral.TauberianBlock.tint_integral_eq_fNewman' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TauberianBlock.tint_integral_eq_fNewman

/-- info: 'TDLean.Spectral.TauberianBlock.block_lower_of_PNT' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TauberianBlock.block_lower_of_PNT

/-! ### Spectral theory -- wave 7 of `spectral-theory/` (Selberg symmetry formula)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.ArchimedeanCompletion.archimedean_recon_climit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ArchimedeanCompletion.archimedean_recon_climit

/-- info: 'TDLean.Spectral.ArchimedeanCompletion.archimedean_place_climit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ArchimedeanCompletion.archimedean_place_climit

/-- info: 'TDLean.Spectral.ArchimedeanCompletion.padicNorm_recon_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ArchimedeanCompletion.padicNorm_recon_tendsto

/-- info: 'TDLean.Spectral.BaselZeta10.cot10_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta10.cot10_sum

/-- info: 'TDLean.Spectral.BaselZeta10.cot10_sum_all' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta10.cot10_sum_all

/-- info: 'TDLean.Spectral.BaselZeta10.hasSum_zeta10' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta10.hasSum_zeta10

/-- info: 'TDLean.Spectral.BaselZeta10.zetaSeries_ten' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta10.zetaSeries_ten

/-- info: 'TDLean.Spectral.CClampCont.clampw_lipschitz' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CClampCont.clampw_lipschitz

/-- info: 'TDLean.Spectral.CClampCont.clampw_ptcont' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CClampCont.clampw_ptcont

/-- info: 'TDLean.Spectral.CClampCont.clampw_lipschitzWith_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CClampCont.clampw_lipschitzWith_one

/-- info: 'TDLean.Spectral.CClampCont.continuous_clampw' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CClampCont.continuous_clampw

/-- info: 'TDLean.Spectral.CDerivCoeffDom.coeff_recur_D' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDerivCoeffDom.coeff_recur_D

/-- info: 'TDLean.Spectral.CDerivCoeffDom.coeff_recur_D_circleIntegral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDerivCoeffDom.coeff_recur_D_circleIntegral

/-- info: 'TDLean.Spectral.CDerivCoeffDom.coeff_eq_iteratedDeriv_D' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDerivCoeffDom.coeff_eq_iteratedDeriv_D

/-- info: 'TDLean.Spectral.CEisensteinInert.eisenstein_inert' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinInert.eisenstein_inert

/-- info: 'TDLean.Spectral.CEisensteinInert.no_norm_2mod3' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinInert.no_norm_2mod3

/-- info: 'TDLean.Spectral.CEisensteinInert.prime_of_mod_three_eq_two' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinInert.prime_of_mod_three_eq_two

/-- info: 'TDLean.Spectral.CEisensteinInert.three_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinInert.three_eq

/-- info: 'TDLean.Spectral.CEisensteinSplit.eisenstein_split_witness' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinSplit.eisenstein_split_witness

/-- info: 'TDLean.Spectral.CEisensteinSplit.eisenstein_split_conj' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinSplit.eisenstein_split_conj

/-- info: 'TDLean.Spectral.CEisensteinSplit.prime_natCast_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinSplit.prime_natCast_iff

/-- info: 'TDLean.Spectral.CEisensteinSplit.legendreSym_neg_three' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinSplit.legendreSym_neg_three

/-- info: 'TDLean.Spectral.CEisensteinSplit.exists_norm_eq_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinSplit.exists_norm_eq_iff

/-- info: 'TDLean.Spectral.CEisensteinUFD.exists_factorization' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinUFD.exists_factorization

/-- info: 'TDLean.Spectral.CEisensteinUFD.irred_dvd_prodl' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinUFD.irred_dvd_prodl

/-- info: 'TDLean.Spectral.CEisensteinUFD.factorization_unique' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinUFD.factorization_unique

/-- info: 'TDLean.Spectral.CEisensteinUFD.toQA_prodl' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinUFD.toQA_prodl

/-- info: 'TDLean.Spectral.CGoursatAffine.AffH_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatAffine.AffH_deriv

/-- info: 'TDLean.Spectral.CGoursatAffine.affine_tri_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatAffine.affine_tri_zero

/-- info: 'TDLean.Spectral.CGoursatAffine.affine_tri_zero_of_differentiable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatAffine.affine_tri_zero_of_differentiable

/-- info: 'TDLean.Spectral.CHyperbolaSwap.Chyperbola_swap' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CHyperbolaSwap.Chyperbola_swap

/-- info: 'TDLean.Spectral.CHyperbolaSwap.Chyperbola_swap_finset' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CHyperbolaSwap.Chyperbola_swap_finset

/-- info: 'TDLean.Spectral.CHyperbolaSwap.Chyperbola_swap_dirichlet' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CHyperbolaSwap.Chyperbola_swap_dirichlet

/-- info: 'TDLean.Spectral.CIntegralDLin.RI_scal_int' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIntegralDLin.RI_scal_int

/-- info: 'TDLean.Spectral.CIntegralDLin.RI_lincomb_val' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIntegralDLin.RI_lincomb_val

/-- info: 'TDLean.Spectral.CIntegralDLin.CintfD_add' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIntegralDLin.CintfD_add

/-- info: 'TDLean.Spectral.CIntegralDLin.CintfD_cmul_l' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIntegralDLin.CintfD_cmul_l

/-- info: 'TDLean.Spectral.CZetaDeriv3.norm_dgtermC_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaDeriv3.norm_dgtermC_le

/-- info: 'TDLean.Spectral.CZetaDeriv3.dgtermC_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaDeriv3.dgtermC_cv

/-- info: 'TDLean.Spectral.CZetaDeriv3.hasSum_dgtermC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaDeriv3.hasSum_dgtermC

/-- info: 'TDLean.Spectral.CZetaDeriv3.deriv_zetaCont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaDeriv3.deriv_zetaCont

/-- info: 'TDLean.Spectral.CZetaDeriv5.d2sGC_sderiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaDeriv5.d2sGC_sderiv

/-- info: 'TDLean.Spectral.CZetaDeriv5.d2gtermC_sderiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaDeriv5.d2gtermC_sderiv

/-- info: 'TDLean.Spectral.CZetaDeriv5.deriv3_zetaDiff_eq_d3gtermC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaDeriv5.deriv3_zetaDiff_eq_d3gtermC

/-- info: 'TDLean.Spectral.Ell2Basel.zeta2_value' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Basel.zeta2_value

/-- info: 'TDLean.Spectral.Ell2Basel.zeta2_partition_value' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Basel.zeta2_partition_value

/-- info: 'TDLean.Spectral.Ell2Basel.zeta2_partition_value_zetaSeries' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Basel.zeta2_partition_value_zetaSeries

/-- info: 'TDLean.Spectral.Ell2Partition.partition_function_is_zeta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Partition.partition_function_is_zeta

/-- info: 'TDLean.Spectral.Ell2Partition.partition_function_tendsto_zetaSeries' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Partition.partition_function_tendsto_zetaSeries

/-- info: 'TDLean.Spectral.Ell2Partition.partition_function_converges_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Partition.partition_function_converges_iff

/-- info: 'TDLean.Spectral.Ell2ZetaCont.operator_zeta_eq_cont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2ZetaCont.operator_zeta_eq_cont

/-- info: 'TDLean.Spectral.Ell2ZetaCont.zeta_cont_eq_zetaCont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2ZetaCont.zeta_cont_eq_zetaCont

/-- info: 'TDLean.Spectral.Ell2ZetaCont.zeta_cont_eq_zetaSeries' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2ZetaCont.zeta_cont_eq_zetaSeries

/-- info: 'TDLean.Spectral.GaussLemma.fres_perm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussLemma.fres_perm

/-- info: 'TDLean.Spectral.GaussLemma.legendre_gauss' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussLemma.legendre_gauss

/-- info: 'TDLean.Spectral.GaussLemma.mu_eq_card' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussLemma.mu_eq_card

/-- info: 'TDLean.Spectral.GaussLemma.legendre_gauss_of_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussLemma.legendre_gauss_of_mathlib

/-- info: 'TDLean.Spectral.OrderPrimeMod.order_prime_mod' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.OrderPrimeMod.order_prime_mod

/-- info: 'TDLean.Spectral.OrderPrimeMod.order_prime_mod'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.OrderPrimeMod.order_prime_mod'

/-- info: 'TDLean.Spectral.OrderPrimeMod.orderOf_eq_of_primitive' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.OrderPrimeMod.orderOf_eq_of_primitive

/-- info: 'TDLean.Spectral.OrderPrimeMod.order_prime_mod_modEq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.OrderPrimeMod.order_prime_mod_modEq

/-- info: 'TDLean.Spectral.LegendreMonoidHom.legendre_universal_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LegendreMonoidHom.legendre_universal_quotient

/-- info: 'TDLean.Spectral.LegendreMonoidHom.mulEquiv_leg_sym' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LegendreMonoidHom.mulEquiv_leg_sym

/-- info: 'TDLean.Spectral.LegendreMonoidHom.legendreSign_surjective' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LegendreMonoidHom.legendreSign_surjective

/-- info: 'TDLean.Spectral.LegendreMonoidHom.leg_sym_mul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LegendreMonoidHom.leg_sym_mul

/-- info: 'TDLean.Spectral.LegendreMonoidHom.leg_sym_eq_I_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LegendreMonoidHom.leg_sym_eq_I_iff

/-- info: 'TDLean.Spectral.ReciprocityCount.reciprocity_count' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ReciprocityCount.reciprocity_count

/-- info: 'TDLean.Spectral.ReciprocityCount.reciprocity_count_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ReciprocityCount.reciprocity_count_mathlib

/-- info: 'TDLean.Spectral.ReciprocityCount.legendre_eq_neg_one_pow_fsum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ReciprocityCount.legendre_eq_neg_one_pow_fsum

/-- info: 'TDLean.Spectral.ReciprocityCount.reciprocity_via_count' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ReciprocityCount.reciprocity_via_count

/-- info: 'TDLean.Spectral.MobiusMertens.conv_swap' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusMertens.conv_swap

/-- info: 'TDLean.Spectral.MobiusMertens.mob_mertens_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusMertens.mob_mertens_one

/-- info: 'TDLean.Spectral.MobiusMertens.conv_swap_arith' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusMertens.conv_swap_arith

/-- info: 'TDLean.Spectral.MobiusMertens.sum_moebius_div_mul_harmonic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusMertens.sum_moebius_div_mul_harmonic

/-- info: 'TDLean.Spectral.MobiusMertens.sum_moebius_div_mul_logsum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusMertens.sum_moebius_div_mul_logsum

/-- info: 'TDLean.Spectral.GaussPiValue.gauss_pi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPiValue.gauss_pi

/-- info: 'TDLean.Spectral.GaussPiValue.gauss_scale' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPiValue.gauss_scale

/-- info: 'TDLean.Spectral.GaussPiValue.integral_exp_pi_eq_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPiValue.integral_exp_pi_eq_one

/-- info: 'TDLean.Spectral.GaussPiValue.gauss_pi_eq_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPiValue.gauss_pi_eq_integral

/-- info: 'TDLean.Spectral.QPolyDeriv.toPoly_qderiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyDeriv.toPoly_qderiv

/-- info: 'TDLean.Spectral.QPolyDeriv.qderiv_mul_eval' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyDeriv.qderiv_mul_eval

/-- info: 'TDLean.Spectral.QPolyDeriv.qderiv_resp_eval' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyDeriv.qderiv_resp_eval

/-- info: 'TDLean.Spectral.QPolyDeriv.qeval_qderiv_Xn1' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyDeriv.qeval_qderiv_Xn1

/-- info: 'TDLean.Spectral.QPolyDeriv.squarefree_Xn1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyDeriv.squarefree_Xn1

/-- info: 'TDLean.Spectral.ProfiniteLimits.infinity_zero_neginfty' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProfiniteLimits.infinity_zero_neginfty

/-- info: 'TDLean.Spectral.ProfiniteLimits.zpEquivPadicInt_embZp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProfiniteLimits.zpEquivPadicInt_embZp

/-- info: 'TDLean.Spectral.ProfiniteLimits.tendsto_embZp_pow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProfiniteLimits.tendsto_embZp_pow

/-- info: 'TDLean.Spectral.ProfiniteLimits.log_norm_padic_pow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProfiniteLimits.log_norm_padic_pow

/-- info: 'TDLean.Spectral.ProfiniteLimits.isBot_Zbot' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ProfiniteLimits.isBot_Zbot

/-- info: 'TDLean.Spectral.PrimorialInfinity.primorial_infinity_coheres' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialInfinity.primorial_infinity_coheres

/-- info: 'TDLean.Spectral.PrimorialInfinity.PrimInf.eq_primorial_infinity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialInfinity.PrimInf.eq_primorial_infinity

/-- info: 'TDLean.Spectral.PrimorialInfinity.PrimInf.primInf_padic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialInfinity.PrimInf.primInf_padic

/-- info: 'TDLean.Spectral.PrimorialInfinity.adele_split' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialInfinity.adele_split

/-- info: 'TDLean.Spectral.PrimorialInfinity.adele_split_padicNorm' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialInfinity.adele_split_padicNorm

/-- info: 'TDLean.Spectral.SumLogSq.Slog2_bracket' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SumLogSq.Slog2_bracket

/-- info: 'TDLean.Spectral.SumLogSq.selberg_symmetry_formula' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SumLogSq.selberg_symmetry_formula

/-- info: 'TDLean.Spectral.SumLogSq.selberg_psi_form' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SumLogSq.selberg_psi_form

/-- info: 'TDLean.Spectral.SumLogSq.selberg_R_form_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SumLogSq.selberg_R_form_bound

/-- info: 'TDLean.Spectral.SumLogSq.sum_moebius_logsq_asymp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SumLogSq.sum_moebius_logsq_asymp

/-- info: 'TDLean.Spectral.Slog2Swap.Slog2_swap' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Slog2Swap.Slog2_swap

/-- info: 'TDLean.Spectral.Slog2Swap.Slog2_swap_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Slog2Swap.Slog2_swap_sum

/-- info: 'TDLean.Spectral.SumTwoSquaresConverse.two_squares_characterisation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SumTwoSquaresConverse.two_squares_characterisation

/-- info: 'TDLean.Spectral.SumTwoSquaresConverse.prime3_obstruction' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SumTwoSquaresConverse.prime3_obstruction

/-- info: 'TDLean.Spectral.SumTwoSquaresConverse.even_padicValInt_of_sum2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SumTwoSquaresConverse.even_padicValInt_of_sum2

/-- info: 'TDLean.Spectral.SumTwoSquaresConverse.sum2_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SumTwoSquaresConverse.sum2_iff

/-- info: 'TDLean.Spectral.SymHyperbola.hyperbola_swap_sym' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SymHyperbola.hyperbola_swap_sym

/-- info: 'TDLean.Spectral.SymHyperbola.dsum_involution' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SymHyperbola.dsum_involution

/-- info: 'TDLean.Spectral.SymHyperbola.sum_comm_hyperbola' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SymHyperbola.sum_comm_hyperbola

/-- info: 'TDLean.Spectral.WaveSieveSpectral.wave_duality' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WaveSieveSpectral.wave_duality

/-- info: 'TDLean.Spectral.WaveSieveSpectral.roots_wave_div' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WaveSieveSpectral.roots_wave_div

/-- info: 'TDLean.Spectral.WaveSieveSpectral.sin_roots_dual' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WaveSieveSpectral.sin_roots_dual

/-- info: 'TDLean.Spectral.WaveSieveSpectral.zero_wave_mod'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WaveSieveSpectral.zero_wave_mod'

/-! ### Spectral theory -- wave 8 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.ArchimedeanConcrete.recon_climit' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ArchimedeanConcrete.recon_climit

/-- info: 'TDLean.Spectral.ArchimedeanConcrete.recon_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ArchimedeanConcrete.recon_eq

/-- info: 'TDLean.Spectral.ArchimedeanConcrete.recon_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ArchimedeanConcrete.recon_tendsto

/-- info: 'TDLean.Spectral.ArchimedeanConcrete.recon_eq_prod_padicNorm' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ArchimedeanConcrete.recon_eq_prod_padicNorm

/-- info: 'TDLean.Spectral.BaselZeta12.cot12_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta12.cot12_sum

/-- info: 'TDLean.Spectral.BaselZeta12.cot12_sum_all' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta12.cot12_sum_all

/-- info: 'TDLean.Spectral.BaselZeta12.hasSum_zeta12' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta12.hasSum_zeta12

/-- info: 'TDLean.Spectral.BaselZeta12.zetaSeries_twelve' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta12.zetaSeries_twelve

/-- info: 'TDLean.Spectral.CD3sGCKnot.dd_eq3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CD3sGCKnot.dd_eq3

/-- info: 'TDLean.Spectral.CD3sGCKnot.base_deriv_d3sGC_Re' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CD3sGCKnot.base_deriv_d3sGC_Re

/-- info: 'TDLean.Spectral.CD3sGCKnot.base_deriv_d3sGC_Im' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CD3sGCKnot.base_deriv_d3sGC_Im

/-- info: 'TDLean.Spectral.CD3sGCKnot.d3sGC_hasDerivAt_cpow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CD3sGCKnot.d3sGC_hasDerivAt_cpow

/-- info: 'TDLean.Spectral.CEisensteinResidue.int_cong_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinResidue.int_cong_iff

/-- info: 'TDLean.Spectral.CEisensteinResidue.cube_root_trichotomy' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinResidue.cube_root_trichotomy

/-- info: 'TDLean.Spectral.CEisensteinResidue.cubic_symbol_unique' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinResidue.cubic_symbol_unique

/-- info: 'TDLean.Spectral.CEisensteinResidue.residueEquiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinResidue.residueEquiv

/-- info: 'TDLean.Spectral.CEisensteinResidue.cubic_symbol_value_beyond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinResidue.cubic_symbol_value_beyond

/-- info: 'TDLean.Spectral.CEisensteinUnique.unique_aux' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinUnique.unique_aux

/-- info: 'TDLean.Spectral.CEisensteinUnique.unique_factorization' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinUnique.unique_factorization

/-- info: 'TDLean.Spectral.CEisensteinUnique.aperm_iff_rel' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinUnique.aperm_iff_rel

/-- info: 'TDLean.Spectral.CEisensteinUnique.eassoc_iff_associated' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinUnique.eassoc_iff_associated

/-- info: 'TDLean.Spectral.CFEChainCont.pole_lipschitz' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CFEChainCont.pole_lipschitz

/-- info: 'TDLean.Spectral.CFEChainCont.pole_lipschitzOnWith' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CFEChainCont.pole_lipschitzOnWith

/-- info: 'TDLean.Spectral.CFEChainCont.PhiN_ptcont_uncond' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CFEChainCont.PhiN_ptcont_uncond

/-- info: 'TDLean.Spectral.CFEChainCont.continuous_PhiN' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CFEChainCont.continuous_PhiN

/-- info: 'TDLean.Spectral.CGoursat.goursat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursat.goursat

/-- info: 'TDLean.Spectral.CGoursat.TI_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursat.TI_zero

/-- info: 'TDLean.Spectral.CGoursat.tin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursat.tin

/-- info: 'TDLean.Spectral.CGoursat.goursat_starAboutZero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursat.goursat_starAboutZero

/-- info: 'TDLean.Spectral.CGoursat.goursat_rect' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursat.goursat_rect

/-- info: 'TDLean.Spectral.CZeta.zetaC_agree' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZeta.zetaC_agree

/-- info: 'TDLean.Spectral.CZeta.zetaC_eq_zetaCont' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZeta.zetaC_eq_zetaCont

/-- info: 'TDLean.Spectral.CZeta.gtermC_RtoC'' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZeta.gtermC_RtoC'

/-- info: 'TDLean.Spectral.CZeta.zetaC_eq_zetaSeries' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZeta.zetaC_eq_zetaSeries

/-- info: 'TDLean.Spectral.DirichletMod4.dirichlet_1_mod_4' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletMod4.dirichlet_1_mod_4

/-- info: 'TDLean.Spectral.DirichletMod4.infinite_primes_one_mod_four' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletMod4.infinite_primes_one_mod_four

/-- info: 'TDLean.Spectral.DirichletMod4.dirichlet_1_mod_4_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletMod4.dirichlet_1_mod_4_mathlib

/-- info: 'TDLean.Spectral.EisensteinLemma.legendre_eisenstein' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EisensteinLemma.legendre_eisenstein

/-- info: 'TDLean.Spectral.EisensteinLemma.eis_parity' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EisensteinLemma.eis_parity

/-- info: 'TDLean.Spectral.EisensteinLemma.legendre_eisenstein_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EisensteinLemma.legendre_eisenstein_mathlib

/-- info: 'TDLean.Spectral.EisensteinLemma.legendre_eisenstein_fails_even' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EisensteinLemma.legendre_eisenstein_fails_even

/-- info: 'TDLean.Spectral.GaussDeriv.dexp_pi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussDeriv.dexp_pi

/-- info: 'TDLean.Spectral.GaussDeriv.gauss_deriv_ftc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussDeriv.gauss_deriv_ftc

/-- info: 'TDLean.Spectral.GaussDeriv.integral_Ioi_deriv_integrand' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussDeriv.integral_Ioi_deriv_integrand

/-- info: 'TDLean.Spectral.GaussCauchy.cauchy_dominated_cv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussCauchy.cauchy_dominated_cv

/-- info: 'TDLean.Spectral.GaussCauchy.E_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussCauchy.E_cv

/-- info: 'TDLean.Spectral.GaussCauchy.D_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussCauchy.D_cv

/-- info: 'TDLean.Spectral.GaussCauchy.D_cv_integral' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussCauchy.D_cv_integral

/-- info: 'TDLean.Spectral.GaussFourier.gaussian_ode_unique' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussFourier.gaussian_ode_unique

/-- info: 'TDLean.Spectral.GaussFourier.fourier_exp_pi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussFourier.fourier_exp_pi

/-- info: 'TDLean.Spectral.GaussFourier.cosine_transform_exp_pi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussFourier.cosine_transform_exp_pi

/-- info: 'TDLean.Spectral.GaussFourier.cosine_transform_ode' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussFourier.cosine_transform_ode

/-- info: 'TDLean.Spectral.LeibnizInterval.leibniz_eventually' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LeibnizInterval.leibniz_eventually

/-- info: 'TDLean.Spectral.LeibnizInterval.leibniz_interval' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LeibnizInterval.leibniz_interval

/-- info: 'TDLean.Spectral.LeibnizInterval.leibniz_interval_local' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LeibnizInterval.leibniz_interval_local

/-- info: 'TDLean.Spectral.JacobiMonoidHom.jacobi_universal_quotient' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JacobiMonoidHom.jacobi_universal_quotient

/-- info: 'TDLean.Spectral.JacobiMonoidHom.jacobi_val_eq_jacobiSym' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JacobiMonoidHom.jacobi_val_eq_jacobiSym

/-- info: 'TDLean.Spectral.JacobiMonoidHom.castHom_jacobiHom' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JacobiMonoidHom.castHom_jacobiHom

/-- info: 'TDLean.Spectral.JacobiMonoidHom.jacobi_F_iff_not_coprime' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JacobiMonoidHom.jacobi_F_iff_not_coprime

/-- info: 'TDLean.Spectral.Ell2Euler.euler_factor' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Euler.euler_factor

/-- info: 'TDLean.Spectral.Ell2Euler.inner_zetaOp_stdBasis' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Euler.inner_zetaOp_stdBasis

/-- info: 'TDLean.Spectral.Ell2Euler.hasSum_inner_zetaOp_prime_powers' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Euler.hasSum_inner_zetaOp_prime_powers

/-- info: 'TDLean.Spectral.Ell2Euler.euler_product_operator_2' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Euler.euler_product_operator_2

/-- info: 'TDLean.Spectral.EulerProductZetaCont.euler_product_zeta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductZetaCont.euler_product_zeta

/-- info: 'TDLean.Spectral.EulerProductZetaCont.euler_product_zetaSeries' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductZetaCont.euler_product_zetaSeries

/-- info: 'TDLean.Spectral.EulerProductZetaCont.euler_product_zeta_mathlib' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductZetaCont.euler_product_zeta_mathlib

/-- info: 'TDLean.Spectral.EulerProductZetaCont.Zfactor_primes_upto_eq_s' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductZetaCont.Zfactor_primes_upto_eq_s

/-- info: 'TDLean.Spectral.Ell2SpectralTriple.primon_spectral_triple' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2SpectralTriple.primon_spectral_triple

/-- info: 'TDLean.Spectral.Ell2SpectralTriple.Dop_crea_commutator' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2SpectralTriple.Dop_crea_commutator

/-- info: 'TDLean.Spectral.Ell2SpectralTriple.Dop_partition_tendsto_zetaSeries' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2SpectralTriple.Dop_partition_tendsto_zetaSeries

/-- info: 'TDLean.Spectral.Ell2SpectralTriple.Dop_unbounded' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2SpectralTriple.Dop_unbounded

/-- info: 'TDLean.Spectral.QPolyEmbed.toPoly_emb' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyEmbed.toPoly_emb

/-- info: 'TDLean.Spectral.QPolyEmbed.emb_pmul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyEmbed.emb_pmul

/-- info: 'TDLean.Spectral.QPolyEmbed.qeval_emb' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyEmbed.qeval_emb

/-- info: 'TDLean.Spectral.QPolyEmbed.qeval_emb_via_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyEmbed.qeval_emb_via_mathlib

/-- info: 'TDLean.Spectral.QPolySqfree.qsqfree_iff_squarefree' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolySqfree.qsqfree_iff_squarefree

/-- info: 'TDLean.Spectral.QPolySqfree.qsqfree_Xn1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolySqfree.qsqfree_Xn1

/-- info: 'TDLean.Spectral.QPolySqfree.qsqfree_mul_copr' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolySqfree.qsqfree_mul_copr

/-- info: 'TDLean.Spectral.QPolySqfree.qsqfree_iff_separable' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolySqfree.qsqfree_iff_separable

/-- info: 'TDLean.Spectral.TwoSquaresFull.two_squares_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TwoSquaresFull.two_squares_iff

/-- info: 'TDLean.Spectral.TwoSquaresFull.q3even_iff_padicValInt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TwoSquaresFull.q3even_iff_padicValInt

/-- info: 'TDLean.Spectral.TwoSquaresFull.q3even_natCast_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TwoSquaresFull.q3even_natCast_iff

/-- info: 'TDLean.Spectral.TwoSquaresFull.q3even_neg_one_not_sum2' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.TwoSquaresFull.q3even_neg_one_not_sum2

/-- info: 'TDLean.Spectral.WsumEval.Wsum_eval' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WsumEval.Wsum_eval

/-- info: 'TDLean.Spectral.WsumEval.Wsum_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WsumEval.Wsum_bound

/-- info: 'TDLean.Spectral.WsumEval.Wsum_bound_sharp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WsumEval.Wsum_bound_sharp

/-- info: 'TDLean.Spectral.WsumEval.moebius_mul_gArith' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WsumEval.moebius_mul_gArith

/-- info: 'TDLean.Spectral.WsumEval.Wsum_eval_arith' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.WsumEval.Wsum_eval_arith

/-! ### Spectral theory -- wave 9 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.BaselZeta14.cot14_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta14.cot14_sum

/-- info: 'TDLean.Spectral.BaselZeta14.cot_e7' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta14.cot_e7

/-- info: 'TDLean.Spectral.BaselZeta14.e7_eq_esymm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta14.e7_eq_esymm

/-- info: 'TDLean.Spectral.BaselZeta14.hasSum_zeta14' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta14.hasSum_zeta14

/-- info: 'TDLean.Spectral.BaselZeta14.zetaSeries_fourteen' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta14.zetaSeries_fourteen

/-- info: 'TDLean.Spectral.CDirichlet.zetaC_eq_dirichlet' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDirichlet.zetaC_eq_dirichlet

/-- info: 'TDLean.Spectral.CDirichlet.czeta_EM_identity' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDirichlet.czeta_EM_identity

/-- info: 'TDLean.Spectral.CDirichlet.hasSum_cterm_zetaSeries' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDirichlet.hasSum_cterm_zetaSeries

/-- info: 'TDLean.Spectral.CDirichlet.zetaC_hasSum_dirichlet' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDirichlet.zetaC_hasSum_dirichlet

/-- info: 'TDLean.Spectral.CEisensteinFermat.efermat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinFermat.efermat

/-- info: 'TDLean.Spectral.CEisensteinFermat.cubic_symbol' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinFermat.cubic_symbol

/-- info: 'TDLean.Spectral.CEisensteinFermat.cubicSymbol' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinFermat.cubicSymbol

/-- info: 'TDLean.Spectral.CEisensteinFermat.cubicSymbol_value' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinFermat.cubicSymbol_value

/-- info: 'TDLean.Spectral.CEisensteinFermat.mem_rootsOfUnity_three_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinFermat.mem_rootsOfUnity_three_iff

/-- info: 'TDLean.Spectral.CEisensteinPrimary.primary_exists' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinPrimary.primary_exists

/-- info: 'TDLean.Spectral.CEisensteinPrimary.primary_unique' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinPrimary.primary_unique

/-- info: 'TDLean.Spectral.CEisensteinPrimary.primary_prime' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinPrimary.primary_prime

/-- info: 'TDLean.Spectral.CEisensteinPrimary.existsUnique_unit_primary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinPrimary.existsUnique_unit_primary

/-- info: 'TDLean.Spectral.CEisensteinPrimary.existsUnique_associated_primary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinPrimary.existsUnique_associated_primary

/-- info: 'TDLean.Spectral.CGoursatConv.tri_int_conv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatConv.tri_int_conv

/-- info: 'TDLean.Spectral.CGoursatConv.tri_int_conv'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatConv.tri_int_conv'

/-- info: 'TDLean.Spectral.CGoursatConv.InTri_iff_mem_convexHull' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatConv.InTri_iff_mem_convexHull

/-- info: 'TDLean.Spectral.CGoursatConv.tri_int_eq_zero_of_convexHull' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatConv.tri_int_eq_zero_of_convexHull

/-- info: 'TDLean.Spectral.CPrimitive.Prim_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPrimitive.Prim_deriv

/-- info: 'TDLean.Spectral.CPrimitive.pathint_loop_holo' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPrimitive.pathint_loop_holo

/-- info: 'TDLean.Spectral.CPrimitive.isExactOn_univ_Prim' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPrimitive.isExactOn_univ_Prim

/-- info: 'TDLean.Spectral.CPrimitive.circleIntegral_holo_eq_zero'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPrimitive.circleIntegral_holo_eq_zero'

/-- info: 'TDLean.Spectral.CZetaHolo.zetaC_holo' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaHolo.zetaC_holo

/-- info: 'TDLean.Spectral.CZetaHolo.zetaCont_hasDerivAt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaHolo.zetaCont_hasDerivAt

/-- info: 'TDLean.Spectral.CZetaHolo.zetaC_holo_D_eq_deriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaHolo.zetaC_holo_D_eq_deriv

/-- info: 'TDLean.Spectral.CZetaHolo.sum_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaHolo.sum_deriv

/-- info: 'TDLean.Spectral.CZetaHolo.Rn_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaHolo.Rn_bound

/-- info: 'TDLean.Spectral.CZetaTerm3.norm_d3gtermC_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaTerm3.norm_d3gtermC_le

/-- info: 'TDLean.Spectral.CZetaTerm3.Cmod_d3gtermC_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaTerm3.Cmod_d3gtermC_bound

/-- info: 'TDLean.Spectral.CZetaTerm3.d3bound_sum_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaTerm3.d3bound_sum_cv

/-- info: 'TDLean.Spectral.CZetaTerm3.summable_d3gtermC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaTerm3.summable_d3gtermC

/-- info: 'TDLean.Spectral.CZetaTerm3.summable_deriv3_zetaDiff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaTerm3.summable_deriv3_zetaDiff

/-- info: 'TDLean.Spectral.CauchyRectangle.rect_cauchy' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CauchyRectangle.rect_cauchy

/-- info: 'TDLean.Spectral.CauchyRectangle.rect_cauchy_of_differentiable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CauchyRectangle.rect_cauchy_of_differentiable

/-- info: 'TDLean.Spectral.CauchyRectangle.rect_seg_int_eq_boundary' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CauchyRectangle.rect_seg_int_eq_boundary

/-- info: 'TDLean.Spectral.CauchyRectangle.rect_cauchy_boundary' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CauchyRectangle.rect_cauchy_boundary

/-- info: 'TDLean.Spectral.Ell2Symmetry.character_symmetry' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Symmetry.character_symmetry

/-- info: 'TDLean.Spectral.Ell2Symmetry.twisted_partition_tendsto_tsum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Symmetry.twisted_partition_tendsto_tsum

/-- info: 'TDLean.Spectral.Ell2Symmetry.spectrum_symL' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Symmetry.spectrum_symL

/-- info: 'TDLean.Spectral.Ell2Symmetry.symL_mul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Symmetry.symL_mul

/-- info: 'TDLean.Spectral.Ell2Symmetry.sym_not_injective_example' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Symmetry.sym_not_injective_example

/-- info: 'TDLean.Spectral.FourierSincC1.sinc_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierSincC1.sinc_deriv

/-- info: 'TDLean.Spectral.FourierSincC1.sincderiv_eq_deriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierSincC1.sincderiv_eq_deriv

/-- info: 'TDLean.Spectral.FourierSincC1.sincderiv_lipschitzWith' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierSincC1.sincderiv_lipschitzWith

/-- info: 'TDLean.Spectral.FourierSincC1.contDiff_one_real_sinc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierSincC1.contDiff_one_real_sinc

/-- info: 'TDLean.Spectral.FourierSincC1.sincC1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierSincC1.sincC1

/-- info: 'TDLean.Spectral.GaussDerivValue.g_deriv_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussDerivValue.g_deriv_eq

/-- info: 'TDLean.Spectral.GaussDerivValue.hasDerivAt_cosine_transform' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussDerivValue.hasDerivAt_cosine_transform

/-- info: 'TDLean.Spectral.GaussDerivValue.g_deriv_eq_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussDerivValue.g_deriv_eq_integral

/-- info: 'TDLean.Spectral.GaussDerivValue.tendstoUniformly_S_deriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussDerivValue.tendstoUniformly_S_deriv

/-- info: 'TDLean.Spectral.GaussDerivValue.Lg_eq_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussDerivValue.Lg_eq_zero

/-- info: 'TDLean.Spectral.GaussPeriodDeriv.GTheta_C1' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodDeriv.GTheta_C1

/-- info: 'TDLean.Spectral.GaussPeriodDeriv.gTheta_deriv_cvu' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodDeriv.gTheta_deriv_cvu

/-- info: 'TDLean.Spectral.GaussPeriodDeriv.gTheta_deriv_tendstoUniformlyOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodDeriv.gTheta_deriv_tendstoUniformlyOn

/-- info: 'TDLean.Spectral.GaussPeriodDeriv.hasSum_GTheta1_int' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodDeriv.hasSum_GTheta1_int

/-- info: 'TDLean.Spectral.GaussPeriodDeriv.GTheta_cont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodDeriv.GTheta_cont

/-- info: 'TDLean.Spectral.GaussTransform.F_transform_cv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussTransform.F_transform_cv

/-- info: 'TDLean.Spectral.GaussTransform.F_transform_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussTransform.F_transform_eq

/-- info: 'TDLean.Spectral.GaussTransform.transform_tail_sym' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussTransform.transform_tail_sym

/-- info: 'TDLean.Spectral.GaussTransform.S_transform_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussTransform.S_transform_tendsto

/-- info: 'TDLean.Spectral.GaussianPrimes.gaussian_prime_classification' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianPrimes.gaussian_prime_classification

/-- info: 'TDLean.Spectral.GaussianPrimes.irreducible_of_prime_norm' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianPrimes.irreducible_of_prime_norm

/-- info: 'TDLean.Spectral.GaussianPrimes.prime_natCast_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianPrimes.prime_natCast_iff

/-- info: 'TDLean.Spectral.GaussianPrimes.exists_norm_eq_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianPrimes.exists_norm_eq_iff

/-- info: 'TDLean.Spectral.LnPiPrimes.lnPI_prime_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LnPiPrimes.lnPI_prime_sum

/-- info: 'TDLean.Spectral.LnPiPrimes.logPI_e_prime_sum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LnPiPrimes.logPI_e_prime_sum

/-- info: 'TDLean.Spectral.LnPiPrimes.hasSum_plog' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LnPiPrimes.hasSum_plog

/-- info: 'TDLean.Spectral.LnPiPrimes.log_pi_eq_tsum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LnPiPrimes.log_pi_eq_tsum

/-- info: 'TDLean.Spectral.QPolyTransfer.qeval_ext_Z' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyTransfer.qeval_ext_Z

/-- info: 'TDLean.Spectral.QPolyTransfer.qdiv_gcd' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyTransfer.qdiv_gcd

/-- info: 'TDLean.Spectral.QPolyTransfer.qdiv_gcd_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyTransfer.qdiv_gcd_iff

/-- info: 'TDLean.Spectral.QPolyTransfer.pdivides_emb_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyTransfer.pdivides_emb_mathlib

/-- info: 'TDLean.Spectral.QPolyTransfer.qxn1_bezout' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyTransfer.qxn1_bezout

/-- info: 'TDLean.Spectral.QProd.toPoly_qprod' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QProd.toPoly_qprod

/-- info: 'TDLean.Spectral.QProd.qdivides_qprod_incl' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QProd.qdivides_qprod_incl

/-- info: 'TDLean.Spectral.QProd.qdivides_qprod_incl'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QProd.qdivides_qprod_incl'

/-- info: 'TDLean.Spectral.QProd.qprod_dvd_X_pow_sub_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QProd.qprod_dvd_X_pow_sub_one

/-- info: 'TDLean.Spectral.QuadraticReciprocity.quadratic_reciprocity' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QuadraticReciprocity.quadratic_reciprocity

/-- info: 'TDLean.Spectral.QuadraticReciprocity.first_supplement' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QuadraticReciprocity.first_supplement

/-- info: 'TDLean.Spectral.QuadraticReciprocity.second_supplement' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QuadraticReciprocity.second_supplement

/-- info: 'TDLean.Spectral.QuadraticReciprocity.quadratic_reciprocity_legendreSym' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QuadraticReciprocity.quadratic_reciprocity_legendreSym

/-- info: 'TDLean.Spectral.QuadraticReciprocity.neg_one_pow_eq_chi8' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QuadraticReciprocity.neg_one_pow_eq_chi8

/-- info: 'TDLean.Spectral.R2Count.two_squares_count' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.R2Count.two_squares_count

/-- info: 'TDLean.Spectral.R2Count.r2_div4' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.R2Count.r2_div4

/-- info: 'TDLean.Spectral.R2Count.r2_eq_card_gaussianInt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.R2Count.r2_eq_card_gaussianInt

/-- info: 'TDLean.Spectral.R2Count.jacobi_formula_check' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.R2Count.jacobi_formula_check

/-- info: 'TDLean.Spectral.ZetaEM.zetaC_trapezoid' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaEM.zetaC_trapezoid

/-- info: 'TDLean.Spectral.ZetaEM.htermC_tail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaEM.htermC_tail

/-- info: 'TDLean.Spectral.ZetaEM.zetaCont_trapezoid_error' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaEM.zetaCont_trapezoid_error

/-- info: 'TDLean.Spectral.ZetaEM.zetaCont_trapezoid_error_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaEM.zetaCont_trapezoid_error_sharp

/-- info: 'TDLean.Spectral.ZetaStripBound.zetaC_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaStripBound.zetaC_bound

/-- info: 'TDLean.Spectral.ZetaStripBound.zetaC_bound_ge1' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaStripBound.zetaC_bound_ge1

/-- info: 'TDLean.Spectral.ZetaStripBound.norm_zetaCont_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaStripBound.norm_zetaCont_le

/-- info: 'TDLean.Spectral.ZetaStripBound.norm_zetaCont_le_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaStripBound.norm_zetaCont_le_sharp

/-! ### Spectral theory -- wave 10 of `spectral-theory/` (Jacobi two-squares)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.BaselZeta16.cot16_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta16.cot16_sum

/-- info: 'TDLean.Spectral.BaselZeta16.cot16_sum_all' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta16.cot16_sum_all

/-- info: 'TDLean.Spectral.BaselZeta16.hasSum_zeta16' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta16.hasSum_zeta16

/-- info: 'TDLean.Spectral.BaselZeta16.zetaSeries_sixteen' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta16.zetaSeries_sixteen

/-- info: 'TDLean.Spectral.CCauchyFormula.cauchy_integral_formula' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyFormula.cauchy_integral_formula

/-- info: 'TDLean.Spectral.CCauchyFormula.cauchy_integral_formula_of_differentiable' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyFormula.cauchy_integral_formula_of_differentiable

/-- info: 'TDLean.Spectral.CCauchyFormula.cauchy_integral_formula_circleIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyFormula.cauchy_integral_formula_circleIntegral

/-- info: 'TDLean.Spectral.CCauchyFormula.Harc_uc_of_continuous' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyFormula.Harc_uc_of_continuous

/-- info: 'TDLean.Spectral.CCauchyFormula.M_const' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyFormula.M_const

/-- info: 'TDLean.Spectral.CEisensteinCubicMul.cubic_symbol_mul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCubicMul.cubic_symbol_mul

/-- info: 'TDLean.Spectral.CEisensteinCubicMul.cuberoot_unique' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCubicMul.cuberoot_unique

/-- info: 'TDLean.Spectral.CEisensteinCubicMul.cuberoot_iff_pow_three' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCubicMul.cuberoot_iff_pow_three

/-- info: 'TDLean.Spectral.CEisensteinCubicMul.cubicSymbol_mul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCubicMul.cubicSymbol_mul

/-- info: 'TDLean.Spectral.CEisensteinCubicMul.econg_iff_cubicSymbol' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCubicMul.econg_iff_cubicSymbol

/-- info: 'TDLean.Spectral.CEisensteinRamified.three_factor' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinRamified.three_factor

/-- info: 'TDLean.Spectral.CEisensteinRamified.elam_irred' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinRamified.elam_irred

/-- info: 'TDLean.Spectral.CEisensteinRamified.four_p_form' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinRamified.four_p_form

/-- info: 'TDLean.Spectral.CEisensteinRamified.span_three_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinRamified.span_three_eq

/-- info: 'TDLean.Spectral.CEisensteinRamified.not_squarefree_three' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinRamified.not_squarefree_three

/-- info: 'TDLean.Spectral.CPrimConv.PrimC_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPrimConv.PrimC_deriv

/-- info: 'TDLean.Spectral.CPrimConv.pathint_loop_conv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPrimConv.pathint_loop_conv

/-- info: 'TDLean.Spectral.CPrimConv.tri_int_conv_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPrimConv.tri_int_conv_all

/-- info: 'TDLean.Spectral.CPrimConv.isExactOn_PrimC' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPrimConv.isExactOn_PrimC

/-- info: 'TDLean.Spectral.CPrimConv.Convex_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPrimConv.Convex_iff

/-- info: 'TDLean.Spectral.CZetaHolo2.sum_deriv2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaHolo2.sum_deriv2

/-- info: 'TDLean.Spectral.CZetaHolo2.hasDerivAt_tsum_dgtermC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaHolo2.hasDerivAt_tsum_dgtermC

/-- info: 'TDLean.Spectral.CZetaHolo2.deriv_zetaCont_hasDerivAt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaHolo2.deriv_zetaCont_hasDerivAt

/-- info: 'TDLean.Spectral.CZetaHolo2.Rn_bound2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaHolo2.Rn_bound2

/-- info: 'TDLean.Spectral.CZetaHolo2.weighted_pseries_cv2' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaHolo2.weighted_pseries_cv2

/-- info: 'TDLean.Spectral.GaussianNormCount.r2_as_gnorm' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianNormCount.r2_as_gnorm

/-- info: 'TDLean.Spectral.GaussianNormCount.r2_eq_ncard_normSet' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianNormCount.r2_eq_ncard_normSet

/-- info: 'TDLean.Spectral.GaussianNormCount.normSet_finite' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianNormCount.normSet_finite

/-- info: 'TDLean.Spectral.GaussianPrimePowerCount.prime_pow_dvd' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianPrimePowerCount.prime_pow_dvd

/-- info: 'TDLean.Spectral.GaussianPrimePowerCount.cnt_p1_pow_mul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianPrimePowerCount.cnt_p1_pow_mul

/-- info: 'TDLean.Spectral.GaussianPrimePowerCount.cnt_p3_pow_mul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianPrimePowerCount.cnt_p3_pow_mul

/-- info: 'TDLean.Spectral.GaussianPrimePowerCount.r2_prime_pow_one_mod_four' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianPrimePowerCount.r2_prime_pow_one_mod_four

/-- info: 'TDLean.Spectral.GaussianPrimePowerCount.r2_two_pow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussianPrimePowerCount.r2_two_pow

/-- info: 'TDLean.Spectral.JacobiRHS.jacobi_two_squares' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JacobiRHS.jacobi_two_squares

/-- info: 'TDLean.Spectral.JacobiRHS.r2_eq_jacobiCount' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JacobiRHS.r2_eq_jacobiCount

/-- info: 'TDLean.Spectral.JacobiRHS.r2_eq_four_mul_Sfun' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JacobiRHS.r2_eq_four_mul_Sfun

/-- info: 'TDLean.Spectral.JacobiRHS.Sfun_pos_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JacobiRHS.Sfun_pos_iff

/-- info: 'TDLean.Spectral.JacobiRHS.jacobi_rhs' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.JacobiRHS.jacobi_rhs

/-- info: 'TDLean.Spectral.Ell2Chi4.chi4_eq_χ₄' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Chi4.chi4_eq_χ₄

/-- info: 'TDLean.Spectral.Ell2Chi4.chi4_mult' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Chi4.chi4_mult

/-- info: 'TDLean.Spectral.Ell2Chi4.chi4_symmetry' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Chi4.chi4_symmetry

/-- info: 'TDLean.Spectral.Ell2Chi4.chi4_tendsto_tsum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Chi4.chi4_tendsto_tsum

/-- info: 'TDLean.Spectral.Ell2Chi4.symL_chi4_unitary_fails' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2Chi4.symL_chi4_unitary_fails

/-- info: 'TDLean.Spectral.GaussLeibniz.leibniz_bounded' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussLeibniz.leibniz_bounded

/-- info: 'TDLean.Spectral.GaussLeibniz.leibniz_interval' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussLeibniz.leibniz_interval

/-- info: 'TDLean.Spectral.GaussLeibniz.leibniz_bounded_coq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussLeibniz.leibniz_bounded_coq

/-- info: 'TDLean.Spectral.GaussScaledTail.Tpart_cv_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussScaledTail.Tpart_cv_all

/-- info: 'TDLean.Spectral.GaussScaledTail.Tpart_tail' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussScaledTail.Tpart_tail

/-- info: 'TDLean.Spectral.GaussScaledTail.cauchy_real_transfer' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussScaledTail.cauchy_real_transfer

/-- info: 'TDLean.Spectral.GaussScaledTail.Tpart_tendsto_exp_pi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussScaledTail.Tpart_tendsto_exp_pi

/-- info: 'TDLean.Spectral.GaussPeriodDeriv2.GTheta_C2' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodDeriv2.GTheta_C2

/-- info: 'TDLean.Spectral.GaussPeriodDeriv2.contDiff_GTheta_two' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodDeriv2.contDiff_GTheta_two

/-- info: 'TDLean.Spectral.GaussPeriodDeriv2.hasSum_GTheta2_int' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodDeriv2.hasSum_GTheta2_int

/-- info: 'TDLean.Spectral.GaussPeriodDeriv2.ftil_C2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodDeriv2.ftil_C2

/-- info: 'TDLean.Spectral.GaussPeriodDeriv2.contDiff_ftil_two' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodDeriv2.contDiff_ftil_two

/-- info: 'TDLean.Spectral.QPolyProdDvd.qprod_dvd' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyProdDvd.qprod_dvd

/-- info: 'TDLean.Spectral.QPolyProdDvd.qprod_dvd'' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyProdDvd.qprod_dvd'

/-- info: 'TDLean.Spectral.QPolyProdDvd.qcopr_Phi_Phi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyProdDvd.qcopr_Phi_Phi

/-- info: 'TDLean.Spectral.QPolyProdDvd.qdiv_deg_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyProdDvd.qdiv_deg_zero

/-- info: 'TDLean.Spectral.QPolyProdDvd.qprod_dvd_poly' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyProdDvd.qprod_dvd_poly

/-- info: 'TDLean.Spectral.ZetaFn.zF_holomorphic' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaFn.zF_holomorphic

/-- info: 'TDLean.Spectral.ZetaFn.zF_eq_zetaCont' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaFn.zF_eq_zetaCont

/-- info: 'TDLean.Spectral.ZetaFn.zF_differentiableOn' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaFn.zF_differentiableOn

/-- info: 'TDLean.Spectral.ZetaFn.zF_eq_indicator' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaFn.zF_eq_indicator

/-- info: 'TDLean.Spectral.ZetaFn.zF_not_continuousAt_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaFn.zF_not_continuousAt_one

/-- info: 'TDLean.Spectral.ZetaResidue.zeta_residue_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaResidue.zeta_residue_one

/-- info: 'TDLean.Spectral.ZetaResidue.zeta_residue_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaResidue.zeta_residue_bound

/-- info: 'TDLean.Spectral.ZetaResidue.zeta_residue_one_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaResidue.zeta_residue_one_tendsto

/-- info: 'TDLean.Spectral.ZetaResidue.residue_slope_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaResidue.residue_slope_tendsto

/-- info: 'TDLean.Spectral.ZetaResidue.hasDerivAt_Breg_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaResidue.hasDerivAt_Breg_one

/-! ### Spectral theory -- wave 11 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.BaselZeta18.cot18_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta18.cot18_sum

/-- info: 'TDLean.Spectral.BaselZeta18.hasSum_zeta18' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta18.hasSum_zeta18

/-- info: 'TDLean.Spectral.BaselZeta18.zetaSeries_eighteen' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta18.zetaSeries_eighteen

/-- info: 'TDLean.Spectral.CDerivConst.Cderiv0_const' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDerivConst.Cderiv0_const

/-- info: 'TDLean.Spectral.CDerivConst.curve_comp_deriv0' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDerivConst.curve_comp_deriv0

/-- info: 'TDLean.Spectral.CDerivConst.Cderiv0_const_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDerivConst.Cderiv0_const_mathlib

/-- info: 'TDLean.Spectral.CEisensteinCubicSupp.cubic_symbol_omega' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCubicSupp.cubic_symbol_omega

/-- info: 'TDLean.Spectral.CEisensteinCubicSupp.cubic_symbol_cube' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCubicSupp.cubic_symbol_cube

/-- info: 'TDLean.Spectral.CEisensteinCubicSupp.cubicSymbol_omega' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCubicSupp.cubicSymbol_omega

/-- info: 'TDLean.Spectral.CEisensteinCubicSupp.cubicSymbol_cube' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCubicSupp.cubicSymbol_cube

/-- info: 'TDLean.Spectral.CGoursatExcept.tri_int_except' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatExcept.tri_int_except

/-- info: 'TDLean.Spectral.CGoursatExcept.PrimE_deriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatExcept.PrimE_deriv

/-- info: 'TDLean.Spectral.CGoursatExcept.pathint_loop_except' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatExcept.pathint_loop_except

/-- info: 'TDLean.Spectral.CGoursatExcept.isExactOn_PrimE' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatExcept.isExactOn_PrimE

/-- info: 'TDLean.Spectral.CGoursatExcept.seg_split_param_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGoursatExcept.seg_split_param_all

/-- info: 'TDLean.Spectral.CSegFTCDisk.seg_FTC_disk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSegFTCDisk.seg_FTC_disk

/-- info: 'TDLean.Spectral.CSegFTCDisk.edge_FTC_disk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CSegFTCDisk.edge_FTC_disk

/-- info: 'TDLean.Spectral.CTruncDisk.TruncDisk_convex' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTruncDisk.TruncDisk_convex

/-- info: 'TDLean.Spectral.CTruncDisk.TruncDisk_open' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTruncDisk.TruncDisk_open

/-- info: 'TDLean.Spectral.CTruncDisk.TruncDisk_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTruncDisk.TruncDisk_eq

/-- info: 'TDLean.Spectral.CUnifCont.arc_Fp_unif' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CUnifCont.arc_Fp_unif

/-- info: 'TDLean.Spectral.CUnifCont.cauchy_formula_full' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CUnifCont.cauchy_formula_full

/-- info: 'TDLean.Spectral.CUnifCont.PCont_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CUnifCont.PCont_iff

/-- info: 'TDLean.Spectral.CUnifCont.Ebox_half' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CUnifCont.Ebox_half

/-- info: 'TDLean.Spectral.CZetaRegular6.BfnT_holo' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular6.BfnT_holo

/-- info: 'TDLean.Spectral.CZetaRegular6.BfnT_deriv1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular6.BfnT_deriv1

/-- info: 'TDLean.Spectral.CZetaRegular6.BfnT_eq_Breg' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular6.BfnT_eq_Breg

/-- info: 'TDLean.Spectral.CZetaRegular6.BfnT_eq_zetaCont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaRegular6.BfnT_eq_zetaCont

/-- info: 'TDLean.Spectral.CyclotomicProd.cyclotomic_prod' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CyclotomicProd.cyclotomic_prod

/-- info: 'TDLean.Spectral.CyclotomicProd.cyclotomic_prod_Z' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CyclotomicProd.cyclotomic_prod_Z

/-- info: 'TDLean.Spectral.CyclotomicProd.Phi_dvd_pow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CyclotomicProd.Phi_dvd_pow

/-- info: 'TDLean.Spectral.CyclotomicProd.toPoly_Dprod' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CyclotomicProd.toPoly_Dprod

/-- info: 'TDLean.Spectral.CyclotomicProd.cyclotomic_prod_poly' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CyclotomicProd.cyclotomic_prod_poly

/-- info: 'TDLean.Spectral.DirichletMult.dconv_mult' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletMult.dconv_mult

/-- info: 'TDLean.Spectral.DirichletMult.mu_mult' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletMult.mu_mult

/-- info: 'TDLean.Spectral.DirichletMult.phi_mult' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletMult.phi_mult

/-- info: 'TDLean.Spectral.DirichletMult.multiplicative_iff_isMultiplicative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletMult.multiplicative_iff_isMultiplicative

/-- info: 'TDLean.Spectral.DirichletVexpSem.vexp_ppow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletVexpSem.vexp_ppow

/-- info: 'TDLean.Spectral.DirichletVexpSem.vmprod_ppow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletVexpSem.vmprod_ppow

/-- info: 'TDLean.Spectral.DirichletVexpSem.least_factor_least' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletVexpSem.least_factor_least

/-- info: 'TDLean.Spectral.DirichletVexpSem.vonMangoldt_ppow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletVexpSem.vonMangoldt_ppow

/-- info: 'TDLean.Spectral.GaussLeibnizCVU.fourier_deriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussLeibnizCVU.fourier_deriv

/-- info: 'TDLean.Spectral.GaussLeibnizCVU.fourier_deriv_via_uniform' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussLeibnizCVU.fourier_deriv_via_uniform

/-- info: 'TDLean.Spectral.GaussLeibnizCVU.S_deriv_lip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussLeibnizCVU.S_deriv_lip

/-- info: 'TDLean.Spectral.GaussLeibnizCVU.S_deriv_cont' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussLeibnizCVU.S_deriv_cont

/-- info: 'TDLean.Spectral.GaussLeibnizCVU.mbnd_int' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussLeibnizCVU.mbnd_int

/-- info: 'TDLean.Spectral.GaussPeriodLip.GTheta2_lip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodLip.GTheta2_lip

/-- info: 'TDLean.Spectral.GaussPeriodLip.ftil2_lip' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodLip.ftil2_lip

/-- info: 'TDLean.Spectral.GaussPeriodLip.GTheta2_lipschitzOnWith' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodLip.GTheta2_lipschitzOnWith

/-- info: 'TDLean.Spectral.GaussPeriodLip.ftil2_lipschitzOnWith' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodLip.ftil2_lipschitzOnWith

/-- info: 'TDLean.Spectral.GaussPeriodLip.dgRq2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussPeriodLip.dgRq2

/-- info: 'TDLean.Spectral.R2PrimePower.r2_prime_power_2_3' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.R2PrimePower.r2_prime_power_2_3

/-- info: 'TDLean.Spectral.R2PrimePower.r2_prime_power_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.R2PrimePower.r2_prime_power_all

/-- info: 'TDLean.Spectral.R2PrimePower.decomp_p3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.R2PrimePower.decomp_p3

/-- info: 'TDLean.Spectral.R2PrimePower.decomp_p2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.R2PrimePower.decomp_p2

/-- info: 'TDLean.Spectral.R2PrimePower.count_via_assoc4' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.R2PrimePower.count_via_assoc4

/-- info: 'TDLean.Spectral.ZetaDeriv.zF_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaDeriv.zF_deriv

/-- info: 'TDLean.Spectral.ZetaDeriv.zDF_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaDeriv.zDF_deriv

/-- info: 'TDLean.Spectral.ZetaDeriv.zD2_eq_deriv_deriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaDeriv.zD2_eq_deriv_deriv

/-- info: 'TDLean.Spectral.ZetaDeriv.zDF_eq_indicator' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaDeriv.zDF_eq_indicator

/-- info: 'TDLean.Spectral.ZetaEMExt.Bfn1_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaEMExt.Bfn1_eq

/-- info: 'TDLean.Spectral.ZetaEMExt.Bfn1_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaEMExt.Bfn1_bound

/-- info: 'TDLean.Spectral.ZetaEMExt.HsumT_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaEMExt.HsumT_bound

/-- info: 'TDLean.Spectral.ZetaEMExt.Bfn1_differentiableOn' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaEMExt.Bfn1_differentiableOn

/-- info: 'TDLean.Spectral.ZetaLogBound.zeta_log_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaLogBound.zeta_log_bound

/-- info: 'TDLean.Spectral.ZetaLogBound.psum_bound_N' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaLogBound.psum_bound_N

/-- info: 'TDLean.Spectral.ZetaLogBound.zetaCont_log_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaLogBound.zetaCont_log_bound

/-- info: 'TDLean.Spectral.ZetaSquareConstructive.zeta_square_constructive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaSquareConstructive.zeta_square_constructive

/-- info: 'TDLean.Spectral.ZetaSquareConstructive.Spart_eq_Dpart' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaSquareConstructive.Spart_eq_Dpart

/-- info: 'TDLean.Spectral.ZetaSquareConstructive.hasSum_sigma_zero_div_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaSquareConstructive.hasSum_sigma_zero_div_sq

/-! ### Spectral theory -- wave 12 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.BaselZeta20.cot20_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta20.cot20_sum

/-- info: 'TDLean.Spectral.BaselZeta20.cot20_sum_all' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta20.cot20_sum_all

/-- info: 'TDLean.Spectral.BaselZeta20.hasSum_zeta20' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta20.hasSum_zeta20

/-- info: 'TDLean.Spectral.BaselZeta20.zetaSeries_twenty' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.BaselZeta20.zetaSeries_twenty

/-- info: 'TDLean.Spectral.CCauchyInterior.cauchy_interior_cond' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyInterior.cauchy_interior_cond

/-- info: 'TDLean.Spectral.CCauchyInterior.cauchy_interior_entire' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyInterior.cauchy_interior_entire

/-- info: 'TDLean.Spectral.CCauchyInterior.cauchy_interior_pathint' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyInterior.cauchy_interior_pathint

/-- info: 'TDLean.Spectral.CCauchyInterior.phi_loop_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CCauchyInterior.phi_loop_zero

/-- info: 'TDLean.Spectral.CEisensteinCubicConv.cube_root_of_unity_is_cube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCubicConv.cube_root_of_unity_is_cube

/-- info: 'TDLean.Spectral.CEisensteinCubicConv.euler_criterion_cubic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCubicConv.euler_criterion_cubic

/-- info: 'TDLean.Spectral.CEisensteinCubicConv.cubicSymbol_eq_one_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCubicConv.cubicSymbol_eq_one_iff

/-- info: 'TDLean.Spectral.CEisensteinCubicConv.units_cube_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCubicConv.units_cube_iff

/-- info: 'TDLean.Spectral.CEisensteinCubicFun.chiv_mul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCubicFun.chiv_mul

/-- info: 'TDLean.Spectral.CEisensteinCubicFun.chiv_cong' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCubicFun.chiv_cong

/-- info: 'TDLean.Spectral.CEisensteinCubicFun.chiv_eq_cubicSymbol' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCubicFun.chiv_eq_cubicSymbol

/-- info: 'TDLean.Spectral.CEisensteinCubicFun.edvd_rem_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCubicFun.edvd_rem_all

/-- info: 'TDLean.Spectral.CEisensteinCubicFun.chiv_example_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinCubicFun.chiv_example_two

/-- info: 'TDLean.Spectral.CHoloCcontC.holo_CcontC' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CHoloCcontC.holo_CcontC

/-- info: 'TDLean.Spectral.CHoloCcontC.holo_ptcont' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CHoloCcontC.holo_ptcont

/-- info: 'TDLean.Spectral.CHoloCcontC.forall_hasDerivAt_iff_differentiable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CHoloCcontC.forall_hasDerivAt_iff_differentiable

/-- info: 'TDLean.Spectral.CPrimitiveDisk.primitive_on_disk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPrimitiveDisk.primitive_on_disk

/-- info: 'TDLean.Spectral.CPrimitiveDisk.primitive_on_disk_holo' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPrimitiveDisk.primitive_on_disk_holo

/-- info: 'TDLean.Spectral.CPrimitiveDisk.primitive_on_disk_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPrimitiveDisk.primitive_on_disk_mathlib

/-- info: 'TDLean.Spectral.CTruncCauchy.trunc_cauchy' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTruncCauchy.trunc_cauchy

/-- info: 'TDLean.Spectral.CTruncCauchy.trunc_cauchy_unconditional' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTruncCauchy.trunc_cauchy_unconditional

/-- info: 'TDLean.Spectral.CTruncCauchy.pathint_split_pole' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CTruncCauchy.pathint_split_pole

/-- info: 'TDLean.Spectral.DirichletDivisor.dsigmak_eq_sigma' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletDivisor.dsigmak_eq_sigma

/-- info: 'TDLean.Spectral.DirichletDivisor.dsigmak_mult' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletDivisor.dsigmak_mult

/-- info: 'TDLean.Spectral.DirichletDivisor.dtau_eq_card_divisors' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletDivisor.dtau_eq_card_divisors

/-- info: 'TDLean.Spectral.MobiusBound.mu_abs_le_1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusBound.mu_abs_le_1

/-- info: 'TDLean.Spectral.MobiusBound.abs_sum_mu_mul_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusBound.abs_sum_mu_mul_le

/-- info: 'TDLean.Spectral.MobiusBound.moebius_sum_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusBound.moebius_sum_bounds

/-- info: 'TDLean.Spectral.DirichletVonMangoldtGen.vonmangoldt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletVonMangoldtGen.vonmangoldt

/-- info: 'TDLean.Spectral.DirichletVonMangoldtGen.vmprod_step' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletVonMangoldtGen.vmprod_step

/-- info: 'TDLean.Spectral.DirichletVonMangoldtGen.prod_exp_vonMangoldt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletVonMangoldtGen.prod_exp_vonMangoldt

/-- info: 'TDLean.Spectral.IntPolyDerivResp.eval_ext_coeff_Z' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntPolyDerivResp.eval_ext_coeff_Z

/-- info: 'TDLean.Spectral.IntPolyDerivResp.pderiv_resp_eval' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntPolyDerivResp.pderiv_resp_eval

/-- info: 'TDLean.Spectral.IntPolyDerivResp.derivativeQuot_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.IntPolyDerivResp.derivativeQuot_eq

/-- info: 'TDLean.Spectral.QPolyQuot.zeta_primitive' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyQuot.zeta_primitive

/-- info: 'TDLean.Spectral.QPolyQuot.zeta_pow_sub_unit' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyQuot.zeta_pow_sub_unit

/-- info: 'TDLean.Spectral.QPolyQuot.req_iff_mk_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyQuot.req_iff_mk_eq

/-- info: 'TDLean.Spectral.QPolyQuot.isPrimitiveRoot_root' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.QPolyQuot.isPrimitiveRoot_root

/-- info: 'TDLean.Spectral.R2PrimePowerSplit.r2_1pow' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.R2PrimePowerSplit.r2_1pow

/-- info: 'TDLean.Spectral.R2PrimePowerSplit.decomp_p1' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.R2PrimePowerSplit.decomp_p1

/-- info: 'TDLean.Spectral.R2PrimePowerSplit.base_distinct' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.R2PrimePowerSplit.base_distinct

/-- info: 'TDLean.Spectral.R2PrimePowerSplit.norm_eq_p1_pow_iff_associated' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.R2PrimePowerSplit.norm_eq_p1_pow_iff_associated

/-- info: 'TDLean.Spectral.GaussSelfDual.fourier_ode' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussSelfDual.fourier_ode

/-- info: 'TDLean.Spectral.GaussSelfDual.ibp_identity' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussSelfDual.ibp_identity

/-- info: 'TDLean.Spectral.GaussSelfDual.fourier_self_dual' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussSelfDual.fourier_self_dual

/-- info: 'TDLean.Spectral.FourierHadamard.had_id' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierHadamard.had_id

/-- info: 'TDLean.Spectral.FourierHadamard.had_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierHadamard.had_deriv

/-- info: 'TDLean.Spectral.FourierHadamard.had_eq_dslope' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierHadamard.had_eq_dslope

/-- info: 'TDLean.Spectral.FourierHadamard.contDiff_had' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierHadamard.contDiff_had

/-- info: 'TDLean.Spectral.RPowerLogTail.ln_le_pow' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RPowerLogTail.ln_le_pow

/-- info: 'TDLean.Spectral.RPowerLogTail.ln_le_pow_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RPowerLogTail.ln_le_pow_eq

/-- info: 'TDLean.Spectral.RPowerLogTail.logptail_ub' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RPowerLogTail.logptail_ub

/-- info: 'TDLean.Spectral.RPowerLogTail.logptail_tsum_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RPowerLogTail.logptail_tsum_le

/-- info: 'TDLean.Spectral.ZetaDerivBound.logtail_tele' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaDerivBound.logtail_tele

/-- info: 'TDLean.Spectral.ZetaDerivBound.dpsum_bound_N' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaDerivBound.dpsum_bound_N

/-- info: 'TDLean.Spectral.ZetaDerivBound.zeta_deriv_log_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaDerivBound.zeta_deriv_log_bound

/-- info: 'TDLean.Spectral.ZetaDerivBound.norm_deriv_zetaCont_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaDerivBound.norm_deriv_zetaCont_le

/-- info: 'TDLean.Spectral.ZetaDerivBound.zetaCont_hasDerivAt_log_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaDerivBound.zetaCont_hasDerivAt_log_bound

/-- info: 'TDLean.Spectral.ZetaMasterConstructive.zeta_arc_constructive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaMasterConstructive.zeta_arc_constructive

/-- info: 'TDLean.Spectral.ZetaMasterConstructive.recip_sq_lt_zeta2c' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaMasterConstructive.recip_sq_lt_zeta2c

/-- info: 'TDLean.Spectral.ZetaMasterConstructive.zeta2c_eq_pi_sq_div_six' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaMasterConstructive.zeta2c_eq_pi_sq_div_six

/-- info: 'TDLean.Spectral.ZetaMasterConstructive.zeta_arc_pi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaMasterConstructive.zeta_arc_pi

/-! ### Spectral theory -- wave 13 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CIntfLinear.Cintf_scal' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIntfLinear.Cintf_scal

/-- info: 'TDLean.Spectral.CIntfLinear.Cintf_add' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIntfLinear.Cintf_add

/-- info: 'TDLean.Spectral.CIntfLinear.Cintf_dom' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIntfLinear.Cintf_dom

/-- info: 'TDLean.Spectral.CIntfLinear.Cintf_dom_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIntfLinear.Cintf_dom_sharp

/-- info: 'TDLean.Spectral.CIntfLinear.RInt_lin2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CIntfLinear.RInt_lin2

/-- info: 'TDLean.Spectral.CPrimitiveEntire.primitive_entire' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPrimitiveEntire.primitive_entire

/-- info: 'TDLean.Spectral.CPrimitiveEntire.primitive_entire_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPrimitiveEntire.primitive_entire_mathlib

/-- info: 'TDLean.Spectral.CPrimitiveEntire.primitive_entire_holo' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CPrimitiveEntire.primitive_entire_holo

/-- info: 'TDLean.Spectral.CLogFExp.logF_exp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLogFExp.logF_exp

/-- info: 'TDLean.Spectral.CLogFExp.exists_log_ball' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLogFExp.exists_log_ball

/-- info: 'TDLean.Spectral.CLogFExp.log_norm_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLogFExp.log_norm_eq

/-- info: 'TDLean.Spectral.CLogFExp.clog_comp_hasDerivAt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLogFExp.clog_comp_hasDerivAt

/-- info: 'TDLean.Spectral.CMeanValueDisk.M_const_disk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CMeanValueDisk.M_const_disk

/-- info: 'TDLean.Spectral.CMeanValueDisk.meanval0_disk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CMeanValueDisk.meanval0_disk

/-- info: 'TDLean.Spectral.CMeanValueDisk.mean_value_disk_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CMeanValueDisk.mean_value_disk_mathlib

/-- info: 'TDLean.Spectral.CMeanValueDisk.M_eq_circleAverage' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CMeanValueDisk.M_eq_circleAverage

/-- info: 'TDLean.Spectral.CGcutCont.gcut_cmod_cont' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGcutCont.gcut_cmod_cont

/-- info: 'TDLean.Spectral.CGcutCont.gcut_continuous' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGcutCont.gcut_continuous

/-- info: 'TDLean.Spectral.CGcutCont.gcut_holo' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGcutCont.gcut_holo

/-- info: 'TDLean.Spectral.CGcutCont.gcut_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CGcutCont.gcut_one

/-- info: 'TDLean.Spectral.CEisensteinSum.char_sum_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinSum.char_sum_zero

/-- info: 'TDLean.Spectral.CEisensteinSum.char_sum_zero_full' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinSum.char_sum_zero_full

/-- info: 'TDLean.Spectral.CEisensteinSum.chiv_nontrivial' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinSum.chiv_nontrivial

/-- info: 'TDLean.Spectral.CEisensteinSum.cubicSymbol_sum_eq_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinSum.cubicSymbol_sum_eq_zero

/-- info: 'TDLean.Spectral.CEisensteinSum.toQA_Esum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CEisensteinSum.toQA_Esum

/-- info: 'TDLean.Spectral.CycloOrthogonality.r_orthogonality' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CycloOrthogonality.r_orthogonality

/-- info: 'TDLean.Spectral.CycloOrthogonality.cyclo_orth_vanish' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CycloOrthogonality.cyclo_orth_vanish

/-- info: 'TDLean.Spectral.CycloOrthogonality.r_orthogonality_adjoinRoot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CycloOrthogonality.r_orthogonality_adjoinRoot

/-- info: 'TDLean.Spectral.CycloOrthogonality.geom_sum_root_eq_zero_mathlib' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CycloOrthogonality.geom_sum_root_eq_zero_mathlib

/-- info: 'TDLean.Spectral.DirichletPPow.mu_ppow' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletPPow.mu_ppow

/-- info: 'TDLean.Spectral.DirichletPPow.mu_p' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletPPow.mu_p

/-- info: 'TDLean.Spectral.DirichletPPow.phi_ppow' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletPPow.phi_ppow

/-- info: 'TDLean.Spectral.DirichletPPow.tau_ppow' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletPPow.tau_ppow

/-- info: 'TDLean.Spectral.DirichletPPow.sigma_ppow_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletPPow.sigma_ppow_mathlib

/-- info: 'TDLean.Spectral.EulerProductConstructive.euler_product_constructive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductConstructive.euler_product_constructive

/-- info: 'TDLean.Spectral.EulerProductConstructive.euler_product_trunc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductConstructive.euler_product_trunc

/-- info: 'TDLean.Spectral.EulerProductConstructive.euler_product_constructive_pi' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductConstructive.euler_product_constructive_pi

/-- info: 'TDLean.Spectral.EulerProductConstructive.ZfactorQ_le_zeta2c' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductConstructive.ZfactorQ_le_zeta2c

/-- info: 'TDLean.Spectral.EulerProductConstructive.ZfactorQ_primes_upto_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.EulerProductConstructive.ZfactorQ_primes_upto_eq

/-- info: 'TDLean.Spectral.MobiusOverD.mu_over_d_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusOverD.mu_over_d_bound

/-- info: 'TDLean.Spectral.MobiusOverD.abs_sum_moebius_div_le_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusOverD.abs_sum_moebius_div_le_one

/-- info: 'TDLean.Spectral.MobiusOverD.abs_sum_moebius_div_le_succ_div' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusOverD.abs_sum_moebius_div_le_succ_div

/-- info: 'TDLean.Spectral.MobiusOverD.mul_sum_moebius_div' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusOverD.mul_sum_moebius_div

/-- info: 'TDLean.Spectral.PrimeDivisorPhi.phi_primitive' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimeDivisorPhi.phi_primitive

/-- info: 'TDLean.Spectral.PrimeDivisorPhi.phi_primitive_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimeDivisorPhi.phi_primitive_mathlib

/-- info: 'TDLean.Spectral.PrimeDivisorPhi.isPrimitiveRoot_of_dvd_cyclotomic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimeDivisorPhi.isPrimitiveRoot_of_dvd_cyclotomic

/-- info: 'TDLean.Spectral.PrimeDivisorPhi.orderOf_eq_of_dvd_cyclotomic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimeDivisorPhi.orderOf_eq_of_dvd_cyclotomic

/-- info: 'TDLean.Spectral.VonMangoldtReal.vonmangoldt_R' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.VonMangoldtReal.vonmangoldt_R

/-- info: 'TDLean.Spectral.VonMangoldtReal.Lam_eq_vonMangoldt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.VonMangoldtReal.Lam_eq_vonMangoldt

/-- info: 'TDLean.Spectral.VonMangoldtReal.Lam_eq_global' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.VonMangoldtReal.Lam_eq_global

/-- info: 'TDLean.Spectral.VonMangoldtReal.vonmangoldt_R_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.VonMangoldtReal.vonmangoldt_R_mathlib

/-- info: 'TDLean.Spectral.GaussScaledTransform.scaled_transform' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussScaledTransform.scaled_transform

/-- info: 'TDLean.Spectral.GaussScaledTransform.scaled_cosine_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussScaledTransform.scaled_cosine_integral

/-- info: 'TDLean.Spectral.GaussScaledTransform.scaled_cosine_integral_eq_F_transform' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussScaledTransform.scaled_cosine_integral_eq_F_transform

/-- info: 'TDLean.Spectral.GaussScaledTransform.fourier_scaled_gaussian' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussScaledTransform.fourier_scaled_gaussian

/-- info: 'TDLean.Spectral.R2Multiplicative.r2_mult' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.R2Multiplicative.r2_mult

/-- info: 'TDLean.Spectral.R2Multiplicative.split_unique_gaussianInt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.R2Multiplicative.split_unique_gaussianInt

/-- info: 'TDLean.Spectral.R2Multiplicative.r2Quarter_isMultiplicative' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.R2Multiplicative.r2Quarter_isMultiplicative

/-- info: 'TDLean.Spectral.R2Multiplicative.r2_eq_four_mul_r2Quarter' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.R2Multiplicative.r2_eq_four_mul_r2Quarter

/-- info: 'TDLean.Spectral.R2Multiplicative.ncard_normSet_mul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.R2Multiplicative.ncard_normSet_mul

/-- info: 'TDLean.Spectral.RectWindingGen.rect_winding_interior' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RectWindingGen.rect_winding_interior

/-- info: 'TDLean.Spectral.RectWindingGen.rect_winding_interior_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RectWindingGen.rect_winding_interior_boundary

/-- info: 'TDLean.Spectral.RectWindingGen.rect_winding_interior_eq_circleIntegral' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RectWindingGen.rect_winding_interior_eq_circleIntegral

/-- info: 'TDLean.Spectral.RectWindingGen.rect_winding_origin' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.RectWindingGen.rect_winding_origin

/-- info: 'TDLean.Spectral.FourierLocalizeGauss.gloc_identity' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierLocalizeGauss.gloc_identity

/-- info: 'TDLean.Spectral.FourierLocalizeGauss.q_deriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierLocalizeGauss.q_deriv

/-- info: 'TDLean.Spectral.FourierLocalizeGauss.sinc_mod_pos' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierLocalizeGauss.sinc_mod_pos

/-- info: 'TDLean.Spectral.FourierLocalizeGauss.gloc_eq_div' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierLocalizeGauss.gloc_eq_div

/-- info: 'TDLean.Spectral.FourierLocalizeGauss.contDiff_gloc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierLocalizeGauss.contDiff_gloc

/-- info: 'TDLean.Spectral.ZetaDerivBoundExt.zeta_deriv_log_bound_ext' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaDerivBoundExt.zeta_deriv_log_bound_ext

/-- info: 'TDLean.Spectral.ZetaDerivBoundExt.zeta_deriv_log_bound_below' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaDerivBoundExt.zeta_deriv_log_bound_below

/-- info: 'TDLean.Spectral.ZetaDerivBoundExt.norm_deriv_zetaCont_le_ext' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaDerivBoundExt.norm_deriv_zetaCont_le_ext

/-- info: 'TDLean.Spectral.ZetaDerivBoundExt.norm_deriv_zetaCont_le_below' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaDerivBoundExt.norm_deriv_zetaCont_le_below

/-- info: 'TDLean.Spectral.ZetaDerivBoundExt.dpsum_bound_ext' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaDerivBoundExt.dpsum_bound_ext

/-- info: 'TDLean.Spectral.ZetaLogBoundExt.zeta_log_bound_ext' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaLogBoundExt.zeta_log_bound_ext

/-- info: 'TDLean.Spectral.ZetaLogBoundExt.zeta_log_bound_below' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaLogBoundExt.zeta_log_bound_below

/-- info: 'TDLean.Spectral.ZetaLogBoundExt.zetaCont_log_bound_ext' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaLogBoundExt.zetaCont_log_bound_ext

/-- info: 'TDLean.Spectral.ZetaLogBoundExt.psum_bound_ext' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaLogBoundExt.psum_bound_ext

/-- info: 'TDLean.Spectral.ZetaSquareAnalytic.zeta_square_analytic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaSquareAnalytic.zeta_square_analytic

/-- info: 'TDLean.Spectral.ZetaSquareAnalytic.hasSum_sigma_zero_cpow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaSquareAnalytic.hasSum_sigma_zero_cpow

/-- info: 'TDLean.Spectral.ZetaSquareAnalytic.hasSum_sigma_zero_div_sq_pi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaSquareAnalytic.hasSum_sigma_zero_div_sq_pi

/-- info: 'TDLean.Spectral.ZetaSquareAnalytic.Lz_eq_zeta2c' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaSquareAnalytic.Lz_eq_zeta2c

/-! ### Spectral theory -- wave 14 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CArcWeight.kernel3_wgt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArcWeight.kernel3_wgt

/-- info: 'TDLean.Spectral.CArcWeight.Cintf_wgt_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArcWeight.Cintf_wgt_zero

/-- info: 'TDLean.Spectral.CArcWeight.circleIntegral_mul_inv_cube' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArcWeight.circleIntegral_mul_inv_cube

/-- info: 'TDLean.Spectral.CArcWeight.integral_wgt_eq_zero_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArcWeight.integral_wgt_eq_zero_mathlib

/-- info: 'TDLean.Spectral.CArcWeight.wgt_eq_exp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CArcWeight.wgt_eq_exp

/-- info: 'TDLean.Spectral.CDirichletExhaustion.Csq_split' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDirichletExhaustion.Csq_split

/-- info: 'TDLean.Spectral.CDirichletExhaustion.Csq_hyp_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDirichletExhaustion.Csq_hyp_bound

/-- info: 'TDLean.Spectral.CDirichletExhaustion.Chyp_eq_divisors' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDirichletExhaustion.Chyp_eq_divisors

/-- info: 'TDLean.Spectral.CDirichletExhaustion.Chyp_eq_dirichlet' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDirichletExhaustion.Chyp_eq_dirichlet

/-- info: 'TDLean.Spectral.CDirichletTail.Rbound_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDirichletTail.Rbound_le

/-- info: 'TDLean.Spectral.CDirichletTail.corner_cv0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDirichletTail.corner_cv0

/-- info: 'TDLean.Spectral.CDirichletTail.tendsto_sum_dirichlet_mul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDirichletTail.tendsto_sum_dirichlet_mul

/-- info: 'TDLean.Spectral.CLogFExpEntire.logF_exp_entire' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLogFExpEntire.logF_exp_entire

/-- info: 'TDLean.Spectral.CLogFExpEntire.exists_log_entire' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLogFExpEntire.exists_log_entire

/-- info: 'TDLean.Spectral.CLogFExpEntire.log_norm_eq_re' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CLogFExpEntire.log_norm_eq_re

/-- info: 'TDLean.Spectral.CRectWindingExt.winding_im_sum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRectWindingExt.winding_im_sum

/-- info: 'TDLean.Spectral.CRectWindingExt.rect_winding_exterior' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRectWindingExt.rect_winding_exterior

/-- info: 'TDLean.Spectral.CRectWindingExt.rect_winding_off_box' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRectWindingExt.rect_winding_off_box

/-- info: 'TDLean.Spectral.CRectWindingExt.rect_winding_exterior_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CRectWindingExt.rect_winding_exterior_boundary

/-- info: 'TDLean.Spectral.DFTInversion.orthogonality_2' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DFTInversion.orthogonality_2

/-- info: 'TDLean.Spectral.DFTInversion.dft_inversion' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DFTInversion.dft_inversion

/-- info: 'TDLean.Spectral.DFTInversion.dft_inversion_R' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DFTInversion.dft_inversion_R

/-- info: 'TDLean.Spectral.DFTInversion.DFT_eq_dft' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DFTInversion.DFT_eq_dft

/-- info: 'TDLean.Spectral.DFTInversion.dft_inversion_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DFTInversion.dft_inversion_mathlib

/-- info: 'TDLean.Spectral.DirichletAP.dirichlet_primes_1_mod_n' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletAP.dirichlet_primes_1_mod_n

/-- info: 'TDLean.Spectral.DirichletAP.infinite_primes_one_mod' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletAP.infinite_primes_one_mod

/-- info: 'TDLean.Spectral.DirichletAP.dirichlet_primes_1_mod_n_mathlib' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletAP.dirichlet_primes_1_mod_n_mathlib

/-- info: 'TDLean.Spectral.DirichletAP.monic_eval_lower' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletAP.monic_eval_lower

/-- info: 'TDLean.Spectral.DirichletMaster.dirichlet_theory' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletMaster.dirichlet_theory

/-- info: 'TDLean.Spectral.DirichletMaster.dirichlet_theory_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletMaster.dirichlet_theory_mathlib

/-- info: 'TDLean.Spectral.DirichletZetaSquare.two_om_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletZetaSquare.two_om_eq

/-- info: 'TDLean.Spectral.DirichletZetaSquare.two_om_eq_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletZetaSquare.two_om_eq_mathlib

/-- info: 'TDLean.Spectral.DirichletZetaSquare.omega_eq_cardDistinctFactors' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletZetaSquare.omega_eq_cardDistinctFactors

/-- info: 'TDLean.Spectral.DirichletZetaSquare.hasSum_dtau_cpow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletZetaSquare.hasSum_dtau_cpow

/-- info: 'TDLean.Spectral.DirichletZetaSquare.zeta_square' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletZetaSquare.zeta_square

/-- info: 'TDLean.Spectral.GaussCoeffValue.coeff_value' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussCoeffValue.coeff_value

/-- info: 'TDLean.Spectral.GaussCoeffValue.gauss_theta_cos_coeff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussCoeffValue.gauss_theta_cos_coeff

/-- info: 'TDLean.Spectral.GaussCoeffValue.coeff_value_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.GaussCoeffValue.coeff_value_tendsto

/-- info: 'TDLean.Spectral.LambdaConv.lambda_conv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LambdaConv.lambda_conv

/-- info: 'TDLean.Spectral.LambdaConv.lambda_conv_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LambdaConv.lambda_conv_mathlib

/-- info: 'TDLean.Spectral.LambdaConv.lambda_conv_dirichletCharacter' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LambdaConv.lambda_conv_dirichletCharacter

/-- info: 'TDLean.Spectral.LiouvilleSign.L_split' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LiouvilleSign.L_split

/-- info: 'TDLean.Spectral.LiouvilleSign.tosym_hom' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LiouvilleSign.tosym_hom

/-- info: 'TDLean.Spectral.LiouvilleSign.sum_divisors_liouville' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LiouvilleSign.sum_divisors_liouville

/-- info: 'TDLean.Spectral.LiouvilleSign.liouville_L_split' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LiouvilleSign.liouville_L_split

/-- info: 'TDLean.Spectral.MajorantSum.bdefect_sum_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MajorantSum.bdefect_sum_bound

/-- info: 'TDLean.Spectral.MajorantSum.Bsum_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MajorantSum.Bsum_bound

/-- info: 'TDLean.Spectral.MajorantSum.tsum_abs_bdefect_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MajorantSum.tsum_abs_bdefect_le

/-- info: 'TDLean.Spectral.MajorantSum.phi_dec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MajorantSum.phi_dec

/-- info: 'TDLean.Spectral.MobiusINFSeam.mu_smooth_val_n' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusINFSeam.mu_smooth_val_n

/-- info: 'TDLean.Spectral.MobiusINFSeam.mu_smooth_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusINFSeam.mu_smooth_eq

/-- info: 'TDLean.Spectral.MobiusINFSeam.mu_smooth_val_n_moebius' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusINFSeam.mu_smooth_val_n_moebius

/-- info: 'TDLean.Spectral.MobiusINFSeam.moebius_smooth_signType' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusINFSeam.moebius_smooth_signType

/-- info: 'TDLean.Spectral.MobiusINFSeam.mu_smooth_eq_zero_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MobiusINFSeam.mu_smooth_eq_zero_iff

/-- info: 'TDLean.Spectral.PrimorialTowerConstructive.cvQ_tower' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialTowerConstructive.cvQ_tower

/-- info: 'TDLean.Spectral.PrimorialTowerConstructive.primorial_tower_zeta2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialTowerConstructive.primorial_tower_zeta2

/-- info: 'TDLean.Spectral.PrimorialTowerConstructive.ZfactorQ_primes_mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialTowerConstructive.ZfactorQ_primes_mono

/-- info: 'TDLean.Spectral.PrimorialTowerConstructive.primorial_tower_pi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialTowerConstructive.primorial_tower_pi

/-- info: 'TDLean.Spectral.R2Jacobi.jacobi_full' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.R2Jacobi.jacobi_full

/-- info: 'TDLean.Spectral.R2Jacobi.jacobi_two_squares' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.R2Jacobi.jacobi_two_squares

/-- info: 'TDLean.Spectral.R2Jacobi.r2_ppow_eq_4S' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.R2Jacobi.r2_ppow_eq_4S

/-- info: 'TDLean.Spectral.R2Jacobi.jacobi_two_squares_card' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.R2Jacobi.jacobi_two_squares_card

/-- info: 'TDLean.Spectral.SelbergIterate.selberg2_reindex' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergIterate.selberg2_reindex

/-- info: 'TDLean.Spectral.SelbergIterate.selberg2_reindex_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergIterate.selberg2_reindex_mathlib

/-- info: 'TDLean.Spectral.SelbergIterate.lamlam_eq_mul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergIterate.lamlam_eq_mul

/-- info: 'TDLean.Spectral.SelbergIterate.selberg2_reindex_psi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SelbergIterate.selberg2_reindex_psi

/-- info: 'TDLean.Spectral.SmoothingLemma.lam2_over_n_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SmoothingLemma.lam2_over_n_bound

/-- info: 'TDLean.Spectral.SmoothingLemma.lamlam_over_n' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SmoothingLemma.lamlam_over_n

/-- info: 'TDLean.Spectral.SmoothingLemma.lam2_over_n_bound_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SmoothingLemma.lam2_over_n_bound_mathlib

/-- info: 'TDLean.Spectral.SmoothingLemma.lam2_over_n_isBigO' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SmoothingLemma.lam2_over_n_isBigO

/-- info: 'TDLean.Spectral.ZetaMaster.zeta_arc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaMaster.zeta_arc

/-- info: 'TDLean.Spectral.ZetaMaster.zeta_arc_limit' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaMaster.zeta_arc_limit

/-- info: 'TDLean.Spectral.ZetaMaster.zeta_arc_pi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaMaster.zeta_arc_pi

/-! ### Spectral theory -- wave 15 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CharactersModN.characters_of_Z_mod_N' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CharactersModN.characters_of_Z_mod_N

/-- info: 'TDLean.Spectral.CharactersModN.char_orthogonality_row' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CharactersModN.char_orthogonality_row

/-- info: 'TDLean.Spectral.CharactersModN.dualEquiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CharactersModN.dualEquiv

/-- info: 'TDLean.Spectral.CharactersModN.char_orthogonality_col_via_mathlib' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CharactersModN.char_orthogonality_col_via_mathlib

/-- info: 'TDLean.Spectral.COmegaOrth.om_orth3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.COmegaOrth.om_orth3

/-- info: 'TDLean.Spectral.COmegaOrth.residue_split' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.COmegaOrth.residue_split

/-- info: 'TDLean.Spectral.COmegaOrth.residue_split_filter' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.COmegaOrth.residue_split_filter

/-- info: 'TDLean.Spectral.COmegaOrth.om_orth3_isPrimitiveRoot' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.COmegaOrth.om_orth3_isPrimitiveRoot

/-- info: 'TDLean.Spectral.CDirichletProduct.cdirichlet_product' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDirichletProduct.cdirichlet_product

/-- info: 'TDLean.Spectral.CDirichletProduct.cdirichlet_product_finset' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDirichletProduct.cdirichlet_product_finset

/-- info: 'TDLean.Spectral.CDirichletProduct.cdirichlet_product_arith' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CDirichletProduct.cdirichlet_product_arith

/-- info: 'TDLean.Spectral.COrderOne.order_one_step' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.COrderOne.order_one_step

/-- info: 'TDLean.Spectral.COrderOne.borelCaratheodory_holds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.COrderOne.borelCaratheodory_holds

/-- info: 'TDLean.Spectral.COrderOne.order_one_step_unconditional' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.COrderOne.order_one_step_unconditional

/-- info: 'TDLean.Spectral.COrderOne.order_one_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.COrderOne.order_one_mathlib

/-- info: 'TDLean.Spectral.DFTConvolution.conv_theorem' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DFTConvolution.conv_theorem

/-- info: 'TDLean.Spectral.DFTConvolution.conv_theorem_R' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DFTConvolution.conv_theorem_R

/-- info: 'TDLean.Spectral.DFTConvolution.dft_conv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DFTConvolution.dft_conv

/-- info: 'TDLean.Spectral.DFTConvolution.conv_theorem_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DFTConvolution.conv_theorem_mathlib

/-- info: 'TDLean.Spectral.DirichletKernel.dirichlet_kernel_thm' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletKernel.dirichlet_kernel_thm

/-- info: 'TDLean.Spectral.DirichletKernel.DK_eq_Dsum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletKernel.DK_eq_Dsum

/-- info: 'TDLean.Spectral.DirichletKernel.DK_eq_fourier' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletKernel.DK_eq_fourier

/-- info: 'TDLean.Spectral.DirichletKernel.dk_geom' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletKernel.dk_geom

/-- info: 'TDLean.Spectral.LiouvilleConcrete.lam_eq_liouville' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LiouvilleConcrete.lam_eq_liouville

/-- info: 'TDLean.Spectral.LiouvilleConcrete.lam_mult' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LiouvilleConcrete.lam_mult

/-- info: 'TDLean.Spectral.LiouvilleConcrete.L_split_lam' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LiouvilleConcrete.L_split_lam

/-- info: 'TDLean.Spectral.LiouvilleConcrete.tosym_lam_hom' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LiouvilleConcrete.tosym_lam_hom

/-- info: 'TDLean.Spectral.Parseval.plancherel' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Parseval.plancherel

/-- info: 'TDLean.Spectral.Parseval.parseval_norm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Parseval.parseval_norm

/-- info: 'TDLean.Spectral.Parseval.plancherel_zmod' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Parseval.plancherel_zmod

/-- info: 'TDLean.Spectral.Parseval.parseval_zmod' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Parseval.parseval_zmod

/-- info: 'TDLean.Spectral.PartB.Pprime_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PartB.Pprime_bound

/-- info: 'TDLean.Spectral.PartB.Pprime_bound_sharp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PartB.Pprime_bound_sharp

/-- info: 'TDLean.Spectral.PartB.psi_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PartB.psi_id

/-- info: 'TDLean.Spectral.PartB.swap_BdW' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PartB.swap_BdW

/-- info: 'TDLean.Spectral.PrimePowerReindex.psi_le_picount_lnN' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimePowerReindex.psi_le_picount_lnN

/-- info: 'TDLean.Spectral.PrimePowerReindex.PNT_psi_le_piCount_mul_log' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimePowerReindex.PNT_psi_le_piCount_mul_log

/-- info: 'TDLean.Spectral.PrimePowerReindex.is_pp'_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimePowerReindex.is_pp'_iff

/-- info: 'TDLean.Spectral.PrimePowerReindex.pi_count_eq_piCount' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimePowerReindex.pi_count_eq_piCount

/-- info: 'TDLean.Spectral.ZeroFreeMVP.zero_free_MVP' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroFreeMVP.zero_free_MVP

/-- info: 'TDLean.Spectral.ZeroFreeMVP.zero_free_MVP_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroFreeMVP.zero_free_MVP_mathlib

/-- info: 'TDLean.Spectral.ZeroFreeMVP.circleAverage_log_norm_entire' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroFreeMVP.circleAverage_log_norm_entire

/-- info: 'TDLean.Spectral.ZeroFreeMVP.zero_free_MVP_exp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZeroFreeMVP.zero_free_MVP_exp

/-- info: 'TDLean.Spectral.ZetaArcConstructive.zeta_arc_free' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaArcConstructive.zeta_arc_free

/-- info: 'TDLean.Spectral.ZetaArcConstructive.zeta_arc_free_pi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaArcConstructive.zeta_arc_free_pi

/-- info: 'TDLean.Spectral.ZetaArcConstructive.zeta_arc_free_limit_eq_classical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaArcConstructive.zeta_arc_free_limit_eq_classical

/-- info: 'TDLean.Spectral.ZetaArcConstructive.DpartQ_tendsto_pi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ZetaArcConstructive.DpartQ_tendsto_pi

/-! ### Spectral theory -- wave 16 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CConjHalf.conj_half_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CConjHalf.conj_half_zero

/-- info: 'TDLean.Spectral.CConjHalf.Cintf_G_arcsq_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CConjHalf.Cintf_G_arcsq_zero

/-- info: 'TDLean.Spectral.CConjHalf.conj_half_zero_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CConjHalf.conj_half_zero_mathlib

/-- info: 'TDLean.Spectral.CConjHalf.circleIntegral_mul_id' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CConjHalf.circleIntegral_mul_id

/-- info: 'TDLean.Spectral.CVonMangoldtSeries.Phi_spec' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtSeries.Phi_spec

/-- info: 'TDLean.Spectral.CVonMangoldtSeries.pvm_cv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtSeries.pvm_cv

/-- info: 'TDLean.Spectral.CVonMangoldtSeries.Phi_eq_neg_logDeriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtSeries.Phi_eq_neg_logDeriv

/-- info: 'TDLean.Spectral.CVonMangoldtSeries.pterm_hasSum_logDeriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtSeries.pterm_hasSum_logDeriv

/-- info: 'TDLean.Spectral.CZetaMod3.zeta_mod3_split' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaMod3.zeta_mod3_split

/-- info: 'TDLean.Spectral.CZetaMod3.zeta_split_finite' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaMod3.zeta_split_finite

/-- info: 'TDLean.Spectral.CZetaMod3.zeta_mod3_split_zeta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaMod3.zeta_mod3_split_zeta

/-- info: 'TDLean.Spectral.CZetaMod3.ztw_zero_hasSum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaMod3.ztw_zero_hasSum

/-- info: 'TDLean.Spectral.ChebyshevPrime.chebyshev_theorem' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChebyshevPrime.chebyshev_theorem

/-- info: 'TDLean.Spectral.ChebyshevPrime.theta_le_psi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChebyshevPrime.theta_le_psi

/-- info: 'TDLean.Spectral.ChebyshevPrime.theta_eq_PNT_theta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChebyshevPrime.theta_eq_PNT_theta

/-- info: 'TDLean.Spectral.ChebyshevPrime.chebyshev_theorem_PNT' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ChebyshevPrime.chebyshev_theorem_PNT

/-- info: 'TDLean.Spectral.DirichletIntegral.dirichlet_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletIntegral.dirichlet_integral

/-- info: 'TDLean.Spectral.DirichletIntegral.cos_int_0' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletIntegral.cos_int_0

/-- info: 'TDLean.Spectral.DirichletIntegral.dirichlet_integral_normalised' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletIntegral.dirichlet_integral_normalised

/-- info: 'TDLean.Spectral.DirichletIntegral.DK_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletIntegral.DK_integral

/-- info: 'TDLean.Spectral.DirichletModP.dirichlet_characters_mod_p' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletModP.dirichlet_characters_mod_p

/-- info: 'TDLean.Spectral.DirichletModP.dirichlet_orthogonality' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletModP.dirichlet_orthogonality

/-- info: 'TDLean.Spectral.DirichletModP.dchar_eq_dcharMC' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletModP.dchar_eq_dcharMC

/-- info: 'TDLean.Spectral.DirichletModP.exists_dchar_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletModP.exists_dchar_eq

/-- info: 'TDLean.Spectral.DirichletModP.dchar_mul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletModP.dchar_mul

/-- info: 'TDLean.Spectral.FinitePoisson.finite_poisson' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FinitePoisson.finite_poisson

/-- info: 'TDLean.Spectral.FinitePoisson.finite_poisson_R' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FinitePoisson.finite_poisson_R

/-- info: 'TDLean.Spectral.FinitePoisson.finite_poisson_zmod' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FinitePoisson.finite_poisson_zmod

/-- info: 'TDLean.Spectral.FinitePoisson.poisson_gen' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FinitePoisson.poisson_gen

/-- info: 'TDLean.Spectral.FourierRsum.Rsum_telescope' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierRsum.Rsum_telescope

/-- info: 'TDLean.Spectral.FourierRsum.Rsum_derivable' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierRsum.Rsum_derivable

/-- info: 'TDLean.Spectral.FourierRsum.Rsum_cont' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierRsum.Rsum_cont

/-- info: 'TDLean.Spectral.FourierRsum.lin_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierRsum.lin_deriv

/-- info: 'TDLean.Spectral.LiouvilleMobius.lam_conv_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LiouvilleMobius.lam_conv_one

/-- info: 'TDLean.Spectral.LiouvilleMobius.lam_eq_sq_conv_mu' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LiouvilleMobius.lam_eq_sq_conv_mu

/-- info: 'TDLean.Spectral.LiouvilleMobius.L_mertens' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LiouvilleMobius.L_mertens

/-- info: 'TDLean.Spectral.LiouvilleMobius.liouvilleAF_eq_squareAF_mul_moebius' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LiouvilleMobius.liouvilleAF_eq_squareAF_mul_moebius

/-- info: 'TDLean.Spectral.LiouvilleMobius.liouvilleAF_mul_absMoebius' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LiouvilleMobius.liouvilleAF_mul_absMoebius

/-- info: 'TDLean.Spectral.MertensTailAnalytic.series_sum_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensTailAnalytic.series_sum_bound

/-- info: 'TDLean.Spectral.MertensTailAnalytic.geom_tail_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensTailAnalytic.geom_tail_bound

/-- info: 'TDLean.Spectral.MertensTailAnalytic.series_tsum_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensTailAnalytic.series_tsum_le

/-- info: 'TDLean.Spectral.MertensTailAnalytic.higher_prime_power_tail_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensTailAnalytic.higher_prime_power_tail_le

/-! ### Spectral theory -- wave 17 of `spectral-theory/`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Spectral.CVonMangoldtAbel.phi_abel' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtAbel.phi_abel

/-- info: 'TDLean.Spectral.CVonMangoldtAbel.cell_increment' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtAbel.cell_increment

/-- info: 'TDLean.Spectral.CVonMangoldtAbel.phi_abel_cells' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtAbel.phi_abel_cells

/-- info: 'TDLean.Spectral.CVonMangoldtAbel.phi_abel_integral' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CVonMangoldtAbel.phi_abel_integral

/-- info: 'TDLean.Spectral.CZetaDerivDirichlet.dcterm_series_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaDerivDirichlet.dcterm_series_eq

/-- info: 'TDLean.Spectral.CZetaDerivDirichlet.dsGC_decay' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaDerivDirichlet.dsGC_decay

/-- info: 'TDLean.Spectral.CZetaDerivDirichlet.hasSum_dcterm_deriv_zetaCont' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaDerivDirichlet.hasSum_dcterm_deriv_zetaCont

/-- info: 'TDLean.Spectral.CZetaDerivDirichlet.hasSum_dcterm_deriv_zetaSeries' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CZetaDerivDirichlet.hasSum_dcterm_deriv_zetaSeries

/-- info: 'TDLean.Spectral.CharModulus.Cmod_w' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CharModulus.Cmod_w

/-- info: 'TDLean.Spectral.CharModulus.Cmod_dchar_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CharModulus.Cmod_dchar_le

/-- info: 'TDLean.Spectral.CharModulus.Cmod_dchar_eq_one_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CharModulus.Cmod_dchar_eq_one_iff

/-- info: 'TDLean.Spectral.CharModulus.Cmod_dchar_le_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.CharModulus.Cmod_dchar_le_mathlib

/-- info: 'TDLean.Spectral.DirichletLEuler.dlog_mul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletLEuler.dlog_mul

/-- info: 'TDLean.Spectral.DirichletLEuler.euler_product_C' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletLEuler.euler_product_C

/-- info: 'TDLean.Spectral.DirichletLEuler.dirichlet_L_function' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletLEuler.dirichlet_L_function

/-- info: 'TDLean.Spectral.DirichletLEuler.dirichlet_L_euler_hasProd' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.DirichletLEuler.dirichlet_L_euler_hasProd

/-- info: 'TDLean.Spectral.Ell2VMPartition.vm_partition_converges' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2VMPartition.vm_partition_converges

/-- info: 'TDLean.Spectral.Ell2VMPartition.vm_partition_tendsto_logDeriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2VMPartition.vm_partition_tendsto_logDeriv

/-- info: 'TDLean.Spectral.Ell2VMPartition.dvm_le_blam' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.Ell2VMPartition.dvm_le_blam

/-- info: 'TDLean.Spectral.FourierPartialSum.RI_scal' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierPartialSum.RI_scal

/-- info: 'TDLean.Spectral.FourierPartialSum.RI_add' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierPartialSum.RI_add

/-- info: 'TDLean.Spectral.FourierPartialSum.RI_scal_general' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierPartialSum.RI_scal_general

/-- info: 'TDLean.Spectral.FourierPartialSum.RI_add_general' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FourierPartialSum.RI_add_general

/-- info: 'TDLean.Spectral.FpField.Fp_field_triad' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FpField.Fp_field_triad

/-- info: 'TDLean.Spectral.FpField.dlog_triad' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FpField.dlog_triad

/-- info: 'TDLean.Spectral.FpField.finv_eq_inv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FpField.finv_eq_inv

/-- info: 'TDLean.Spectral.FpField.dlog_finv_add' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.FpField.dlog_finv_add

/-- info: 'TDLean.Spectral.LnLimits.cv_infty_ln' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LnLimits.cv_infty_ln

/-- info: 'TDLean.Spectral.LnLimits.inv_ln_cv0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LnLimits.inv_ln_cv0

/-- info: 'TDLean.Spectral.LnLimits.ln_over_N_cv0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LnLimits.ln_over_N_cv0

/-- info: 'TDLean.Spectral.LnLimits.ln_over_N_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.LnLimits.ln_over_N_le

/-- info: 'TDLean.Spectral.MertensPrime.mertens_prime_of_tail' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensPrime.mertens_prime_of_tail

/-- info: 'TDLean.Spectral.MertensPrime.ppTail_le_eight' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensPrime.ppTail_le_eight

/-- info: 'TDLean.Spectral.MertensPrime.higherPPTailBounded' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensPrime.higherPPTailBounded

/-- info: 'TDLean.Spectral.MertensPrime.mertens_prime' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.MertensPrime.mertens_prime

/-- info: 'TDLean.Spectral.PiUpperSplit.pi_upper_split' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PiUpperSplit.pi_upper_split

/-- info: 'TDLean.Spectral.PiUpperSplit.pi_upper_split_PNT' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PiUpperSplit.pi_upper_split_PNT

/-- info: 'TDLean.Spectral.PiUpperSplit.pi_upper_split_log' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PiUpperSplit.pi_upper_split_log

/-- info: 'TDLean.Spectral.PrimorialChebyshev.log_Nprimorial' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialChebyshev.log_Nprimorial

/-- info: 'TDLean.Spectral.PrimorialChebyshev.primorial_exp_chebyshev' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialChebyshev.primorial_exp_chebyshev

/-- info: 'TDLean.Spectral.PrimorialChebyshev.Nprimorial_eq_primorial' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialChebyshev.Nprimorial_eq_primorial

/-- info: 'TDLean.Spectral.PrimorialChebyshev.pnt_theta_holds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialChebyshev.pnt_theta_holds

/-- info: 'TDLean.Spectral.PrimorialChebyshev.primorial_rate' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PrimorialChebyshev.primorial_rate

/-- info: 'TDLean.Spectral.PsiThetaTail.psi_minus_theta_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiThetaTail.psi_minus_theta_bound

/-- info: 'TDLean.Spectral.PsiThetaTail.PNT_psiErr_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiThetaTail.PNT_psiErr_le

/-- info: 'TDLean.Spectral.PsiThetaTail.psi_sub_theta_div_tendsto_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiThetaTail.psi_sub_theta_div_tendsto_zero

/-- info: 'TDLean.Spectral.PsiThetaTail.psi_tendsto_iff_theta_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.PsiThetaTail.psi_tendsto_iff_theta_tendsto

/-- info: 'TDLean.Spectral.SumLogSqRatio.sumlogsq_ratio_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SumLogSqRatio.sumlogsq_ratio_bound

/-- info: 'TDLean.Spectral.SumLogSqRatio.sumlogsq_ratio_sharp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SumLogSqRatio.sumlogsq_ratio_sharp

/-- info: 'TDLean.Spectral.SumLogSqRatio.sumlogsq_ratio_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.SumLogSqRatio.sumlogsq_ratio_tendsto

/-- info: 'TDLean.Spectral.ThetaPiBound.pi_lower_of_theta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaPiBound.pi_lower_of_theta

/-- info: 'TDLean.Spectral.ThetaPiBound.pi_lower' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaPiBound.pi_lower

/-- info: 'TDLean.Spectral.ThetaPiBound.pi_count_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Spectral.ThetaPiBound.pi_count_tendsto
