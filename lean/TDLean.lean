/-
  TDLean -- root import file.

  TDLean.Audit is imported LAST and on purpose: it wraps every headline theorem in
  `#guard_msgs in #print axioms`, so a green `lake build TDLean` *is* the axiom audit.
  If a `sorry` appears anywhere in a headline's dependency graph, `sorryAx` enters the
  message, `#guard_msgs` fails, and the build fails.

  TDLean.Audit.CrossCheck is deliberately NOT imported here -- it is the only file
  allowed to touch banned mathlib modules, and keeping it out of this graph is what
  guarantees those lemmas never discharge a headline.
-/
import TDLean.Basic

-- Cluster B -- monoid algebra of prime length
import TDLean.MonoidAlgebra.ZMod.PrimeIsWithZero
import TDLean.MonoidAlgebra.Sym.SignType
import TDLean.MonoidAlgebra.PrimorialLimit

-- Cluster C -- Newman contour route
import TDLean.Newman.Region
import TDLean.Newman.Kernel
import TDLean.Newman.Contour
import TDLean.Newman.Winding
import TDLean.Newman.StarPrimitive
import TDLean.Newman.TruncCauchy
import TDLean.Newman.Laplace
import TDLean.Newman.Split
import TDLean.Newman.LeftLimit
import TDLean.Newman.Tauberian

-- Cluster C9 -- zeta from scratch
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
import TDLean.FE.Mellin.Split
import TDLean.FE.Theta.Decay
import TDLean.FE.Mellin.Integrable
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
import TDLean.Operator.Ell2C
import TDLean.Operator.Number
import TDLean.Operator.Isometry
import TDLean.Operator.BCAlgebra
import TDLean.Operator.QModZ
import TDLean.Operator.Rep
import TDLean.Operator.RootSum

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

-- Spectral theory -- wave 18 of `spectral-theory/`
import TDLean.Spectral.CEisensteinJacobi
import TDLean.Spectral.CEulerFactorSmooth
import TDLean.Spectral.CLFamily
import TDLean.Spectral.CRealChar
import TDLean.Spectral.CVonMangoldtIntegral
import TDLean.Spectral.CharOrthogonality
import TDLean.Spectral.FourierKernelRep
import TDLean.Spectral.GaussSum
import TDLean.Spectral.LnLnLimits
import TDLean.Spectral.MertensTailBound
import TDLean.Spectral.SelbergMainTerm
import TDLean.Spectral.SelfPowerDynamics
import TDLean.Spectral.ThetaLimit

-- Spectral theory -- wave 19 of `spectral-theory/`
import TDLean.Spectral.CCharSumBound
import TDLean.Spectral.CCubicChar
import TDLean.Spectral.CEisensteinNormJ
import TDLean.Spectral.CEulerProductConv
import TDLean.Spectral.CEulerReindexGen
import TDLean.Spectral.CRealCharPos
import TDLean.Spectral.FourierLocalize
import TDLean.Spectral.MertensSecondThm
import TDLean.Spectral.PhiCellRep
import TDLean.Spectral.QuadraticGaussSum
import TDLean.Spectral.SelbergPsiForm
import TDLean.Spectral.SelfPowerFixedCount

-- Spectral theory -- wave 20 of `spectral-theory/`
import TDLean.Spectral.CEisensteinCyc
import TDLean.Spectral.CEisensteinJPrimary
import TDLean.Spectral.CEisensteinSupp2
import TDLean.Spectral.CEulerProductZeta
import TDLean.Spectral.CharTailBound
import TDLean.Spectral.ErdosSelberg
import TDLean.Spectral.FourierConverge
import TDLean.Spectral.HyperbolaLower
import TDLean.Spectral.MertensThirdThm
import TDLean.Spectral.NewmanPhiTerm
import TDLean.Spectral.SelbergAverageSigned

-- Spectral theory -- wave 21 of `spectral-theory/`
import TDLean.Spectral.CEisensteinCycQuot
import TDLean.Spectral.CEisensteinPiDivJ
import TDLean.Spectral.CVonMangoldtZeta
import TDLean.Spectral.FourierConvergeLoc
import TDLean.Spectral.FourierCosSin
import TDLean.Spectral.FourierMode
import TDLean.Spectral.GaussCoeffTrue
import TDLean.Spectral.HyperbolaDouble
import TDLean.Spectral.LogGeomSeries
import TDLean.Spectral.MertensThirdReduction
import TDLean.Spectral.NewmanG
import TDLean.Spectral.SelbergAverage
import TDLean.Spectral.SelbergDynamics

-- Spectral theory -- wave 22 of `spectral-theory/`
import TDLean.Spectral.CDiagOperator
import TDLean.Spectral.CEisensteinGaussSum
import TDLean.Spectral.CEulerProductFull
import TDLean.Spectral.CPPowTail
import TDLean.Spectral.CPhiZetaLower
import TDLean.Spectral.CountTwoCollapse
import TDLean.Spectral.EulerFactorLog
import TDLean.Spectral.ExpTailIntegral
import TDLean.Spectral.FourierTrigPoly
import TDLean.Spectral.GaussFourierCoeff
import TDLean.Spectral.HyperbolaBridges
import TDLean.Spectral.JensenIntegral
import TDLean.Spectral.ScaleMeasure
import TDLean.Spectral.SelbergCollapse
import TDLean.Spectral.SelbergSignedExtremes
import TDLean.Spectral.StarInequality

-- Spectral theory -- wave 23 of `spectral-theory/`
import TDLean.Spectral.CEisensteinBinomial
import TDLean.Spectral.CLPhi0Lower
import TDLean.Spectral.CTwistPerPrime
import TDLean.Spectral.CTwistedCoeff
import TDLean.Spectral.EtaZeta
import TDLean.Spectral.FirstPrimeZeta
import TDLean.Spectral.FunctionFieldPNT
import TDLean.Spectral.GaussThetaTransform
import TDLean.Spectral.HyperbolaUpper
import TDLean.Spectral.JensenZeroFactor
import TDLean.Spectral.PhiThreeFourOne
import TDLean.Spectral.PrimeInfinities
import TDLean.Spectral.PrimorialGrid
import TDLean.Spectral.ThreeFourOne

-- Spectral theory -- wave 24 of `spectral-theory/`
import TDLean.Spectral.CDirichletClass
import TDLean.Spectral.CEisensteinFrobenius
import TDLean.Spectral.CEisensteinInertFermat
import TDLean.Spectral.CLSeries
import TDLean.Spectral.EtaZetaStripC
import TDLean.Spectral.EulerProductAssembly
import TDLean.Spectral.EulerProductZetaS
import TDLean.Spectral.JensenOneZero
import TDLean.Spectral.JensenZeroFactorC
import TDLean.Spectral.PrimeReciprocalCollapse
import TDLean.Spectral.PrimorialCircleFourier
import TDLean.Spectral.RiemannPsi
import TDLean.Spectral.ZetaLineNonzero
import TDLean.Spectral.ZetaLowerBound

-- Spectral theory -- wave 25 of `spectral-theory/`
import TDLean.Spectral.CEisensteinInertChar
import TDLean.Spectral.CEisensteinQuotCong
import TDLean.Spectral.CLContinue
import TDLean.Spectral.CLPrincipal
import TDLean.Spectral.CTwistedSmooth
import TDLean.Spectral.CVonMangoldtChi
import TDLean.Spectral.EventMonoidZeta
import TDLean.Spectral.PNTZetaLine
import TDLean.Spectral.PrimorialDFTEuler
import TDLean.Spectral.RiemannPsiCont
import TDLean.Spectral.ThetaTailBounds
import TDLean.Spectral.ZetaInvHolo

-- Spectral theory -- wave 26 of `spectral-theory/`
import TDLean.Spectral.CEisensteinRelA
import TDLean.Spectral.CLHolo1
import TDLean.Spectral.CLLineTools
import TDLean.Spectral.CTwistedEuler
import TDLean.Spectral.CVonMangoldtLChi
import TDLean.Spectral.ClosedSystems
import TDLean.Spectral.MellinTail
import TDLean.Spectral.OddTower
import TDLean.Spectral.ThetaDerivMajorant
import TDLean.Spectral.ThetaTailSharp
import TDLean.Spectral.TowerConstruction
import TDLean.Spectral.ZetaPoleCancel
import TDLean.Spectral.four_fundamental_forces

-- Spectral theory -- wave 27 of `spectral-theory/`
import TDLean.Spectral.CEisensteinReciprocity
import TDLean.Spectral.CharSelectorSeries
import TDLean.Spectral.GammaReal
import TDLean.Spectral.KappaOmega
import TDLean.Spectral.MassGap
import TDLean.Spectral.MellinHead
import TDLean.Spectral.PsiXSpace
import TDLean.Spectral.TGrowthBound
import TDLean.Spectral.ThetaDeriv
import TDLean.Spectral.ThetaTailEntire
import TDLean.Spectral.XMomentMajorant

-- Spectral theory -- wave 28 of `spectral-theory/`
import TDLean.Spectral.CEisensteinRecInert
import TDLean.Spectral.GammaOne
import TDLean.Spectral.GammaRecur
import TDLean.Spectral.GammaTailC
import TDLean.Spectral.MellinCoV
import TDLean.Spectral.MellinKernel
import TDLean.Spectral.PerronPower
import TDLean.Spectral.RiemannThetaFE
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.ThetaDeriv2

-- Spectral theory -- wave 29 of `spectral-theory/`
import TDLean.Spectral.GammaExtend
import TDLean.Spectral.MellinOperatorBridge
import TDLean.Spectral.MellinTailSeries
import TDLean.Spectral.NicolasCriterion
import TDLean.Spectral.PerronRemovable
import TDLean.Spectral.PsiXDeriv
import TDLean.Spectral.RiemannHypothesisXi
import TDLean.Spectral.XiNonzero
import TDLean.Spectral.ZeroAsLimit
import TDLean.Spectral.ZetaZeroPairing

-- Spectral theory -- wave 30 of `spectral-theory/`
import TDLean.Spectral.CAnalyticTower
import TDLean.Spectral.CClampedTower
import TDLean.Spectral.CRemovableExt
import TDLean.Spectral.EtaZetaStrip
import TDLean.Spectral.GammaCLogTerm
import TDLean.Spectral.IntegrandLip
import TDLean.Spectral.MellinHeadSeries
import TDLean.Spectral.MertensThird
import TDLean.Spectral.NewmanGLeft
import TDLean.Spectral.PerronKernel
import TDLean.Spectral.SpectralReflectionBridge
import TDLean.Spectral.XMomentSum
import TDLean.Spectral.ZetaZeroQuadruple

-- Spectral theory -- wave 31 of `spectral-theory/`
import TDLean.Spectral.CCauchyFull
import TDLean.Spectral.CRemovableExtDom
import TDLean.Spectral.CSquareNoZero
import TDLean.Spectral.CoherenceSingularity
import TDLean.Spectral.CriticalLine
import TDLean.Spectral.ExplicitFormulaMainTerm
import TDLean.Spectral.ExplicitFormulaPoleZero
import TDLean.Spectral.IntervalGint
import TDLean.Spectral.NewmanNearAxis
import TDLean.Spectral.PerronEdge
import TDLean.Spectral.PerronVertical
import TDLean.Spectral.PsiXDeriv3
import TDLean.Spectral.WeilPositivityReduction
import TDLean.Spectral.ZetaCompleted
import TDLean.Spectral.ZetaCriticalLine

-- Spectral theory -- wave 32 of `spectral-theory/`
import TDLean.Spectral.BaselZeta4Value
import TDLean.Spectral.BerryKeatingDilation
import TDLean.Spectral.CAnalyticTowerF
import TDLean.Spectral.CCauchyDeriv
import TDLean.Spectral.CCentreBound
import TDLean.Spectral.CSegIntCont
import TDLean.Spectral.CTaylorRem
import TDLean.Spectral.CTruncCauchyDom
import TDLean.Spectral.ExplicitFormulaPole01
import TDLean.Spectral.IntegrandLip4
import TDLean.Spectral.JensenMultiZero
import TDLean.Spectral.LaplaceFull
import TDLean.Spectral.PerronGt1
import TDLean.Spectral.PerronIdentity
import TDLean.Spectral.ReTCTailBound
import TDLean.Spectral.SelfDualCenter
import TDLean.Spectral.XSpaceWire
import TDLean.Spectral.XiGrowthBound
import TDLean.Spectral.XiReflection
import TDLean.Spectral.XirIntegralReduction
import TDLean.Spectral.ZetaCrit
import TDLean.Spectral.ZetaLineS
import TDLean.Spectral.ZetaXiLink

-- Spectral theory -- wave 33 of `spectral-theory/`
import TDLean.Spectral.BaselZeta6Value
import TDLean.Spectral.CCoeffTwo
import TDLean.Spectral.CDerivHoloDisk
import TDLean.Spectral.CIdentityZero
import TDLean.Spectral.CLogDerivList
import TDLean.Spectral.CTaylorRemDom
import TDLean.Spectral.CTruncKernel
import TDLean.Spectral.DilationBoundary
import TDLean.Spectral.ExplicitFormulaResidueThm
import TDLean.Spectral.JensenCount
import TDLean.Spectral.LaplacePhi
import TDLean.Spectral.NewmanArc
import TDLean.Spectral.NewmanLeft
import TDLean.Spectral.NewmanLimits
import TDLean.Spectral.PerronLt1
import TDLean.Spectral.ReTCQuad
import TDLean.Spectral.ReTCSimpson
import TDLean.Spectral.SelfAdjointExtension
import TDLean.Spectral.XiHlow
import TDLean.Spectral.XiRealGrowth
import TDLean.Spectral.XiTwoSided
import TDLean.Spectral.XirConstants
import TDLean.Spectral.ZeroCounting
import TDLean.Spectral.ZeroFreeMVPDisk
import TDLean.Spectral.ZetaEnclose
import TDLean.Spectral.ZetaFunctionalEq

-- Spectral theory -- wave 34 of `spectral-theory/`
import TDLean.Spectral.BaselZeta8Value
import TDLean.Spectral.CBorelBound
import TDLean.Spectral.CDerivGlobal
import TDLean.Spectral.CIdentityReal
import TDLean.Spectral.CIdentityZeroDom
import TDLean.Spectral.CMorera
import TDLean.Spectral.CZeroFactorDisk
import TDLean.Spectral.ExplicitFormulaRegionResidue
import TDLean.Spectral.JensenMultiZeroDisk
import TDLean.Spectral.NewmanIdentity
import TDLean.Spectral.PerronPsi
import TDLean.Spectral.WeylFunction
import TDLean.Spectral.WeylHerglotz
import TDLean.Spectral.XirSignChange
import TDLean.Spectral.ZetaEncloseS
import TDLean.Spectral.ZetaPoleCancel2
import TDLean.Spectral.ZetaTrivialZeros
import TDLean.Spectral.ZetaValues
import TDLean.Spectral.ZetaZero

-- Spectral theory -- wave 35 of `spectral-theory/`
import TDLean.Spectral.BaselZeta10Value
import TDLean.Spectral.CIdentityProp
import TDLean.Spectral.CIdentityRealDom
import TDLean.Spectral.CLoopCofactor
import TDLean.Spectral.CMoreraDisk
import TDLean.Spectral.CScaledDisk
import TDLean.Spectral.CZeroListFactor
import TDLean.Spectral.FirstZeroBridge
import TDLean.Spectral.FirstZeroChk10
import TDLean.Spectral.FirstZeroChk16
import TDLean.Spectral.GammaContinuity
import TDLean.Spectral.GammaHalf
import TDLean.Spectral.JensenCountDisk
import TDLean.Spectral.RatioLimit
import TDLean.Spectral.SecondZeroChk22
import TDLean.Spectral.ThirdZeroChk26
import TDLean.Spectral.WeylWinding
import TDLean.Spectral.ZetaSBounds

-- Spectral theory -- wave 36 of `spectral-theory/`
import TDLean.Spectral.BaselZeta12Value
import TDLean.Spectral.CArgPrincipleRect
import TDLean.Spectral.CCauchyEstimate
import TDLean.Spectral.CFiniteCancel
import TDLean.Spectral.CIdentityPropDom
import TDLean.Spectral.CImpZero
import TDLean.Spectral.CPeelBound
import TDLean.Spectral.CPeelBoundGen
import TDLean.Spectral.CRealDisk
import TDLean.Spectral.CZetaMarchH
import TDLean.Spectral.FirstZeroT10
import TDLean.Spectral.HilbertPolyaCapstone
import TDLean.Spectral.JensenCountZeros
import TDLean.Spectral.PiUpperAssembly
import TDLean.Spectral.ZetaCertHalf2
import TDLean.Spectral.ZetaCertOff2
import TDLean.Spectral.ZetaNeg3

-- Spectral theory -- wave 37 of `spectral-theory/`
import TDLean.Spectral.BaselZeta14Value
import TDLean.Spectral.CArgPrincipleFilter
import TDLean.Spectral.CRectTurning
import TDLean.Spectral.CWalk
import TDLean.Spectral.CZeroFree
import TDLean.Spectral.GammaGaussLimit
import TDLean.Spectral.GammaNearC
import TDLean.Spectral.PNTConditional
import TDLean.Spectral.ZetaNeg5

-- Spectral theory -- wave 38 of `spectral-theory/`
import TDLean.Spectral.BaselZeta16Value
import TDLean.Spectral.CRectStretch
import TDLean.Spectral.CZeroFreeGen
import TDLean.Spectral.GammaNearCHolo
import TDLean.Spectral.GammaWeierstrass
import TDLean.Spectral.JensenCountComplete
import TDLean.Spectral.PsiAsymp
import TDLean.Spectral.ZetaNeg7

-- Spectral theory -- wave 39 of `spectral-theory/`
import TDLean.Spectral.BaselZeta18Value
import TDLean.Spectral.CPeelAtCentre
import TDLean.Spectral.CRectNoZero
import TDLean.Spectral.GammaC
import TDLean.Spectral.GammaCWeierstrass
import TDLean.Spectral.PNTUnconditional
import TDLean.Spectral.SelbergDip
import TDLean.Spectral.TauberianSqueeze
import TDLean.Spectral.XiZeroCount
import TDLean.Spectral.ZetaNeg9

-- Spectral theory -- wave 40 of `spectral-theory/`
import TDLean.Spectral.BaselZeta20Value
import TDLean.Spectral.GammaCFE
import TDLean.Spectral.GammaCHolo
import TDLean.Spectral.GammaCLogSum
import TDLean.Spectral.GammaCRealAxis
import TDLean.Spectral.GammaDir
import TDLean.Spectral.SelbergDlogWeight
import TDLean.Spectral.SelbergPin
import TDLean.Spectral.SelbergSelfImprove
import TDLean.Spectral.SelbergSignedConc
import TDLean.Spectral.TintCoV
import TDLean.Spectral.XiPeelComplete
import TDLean.Spectral.XiZeroDensity
import TDLean.Spectral.ZetaEMExtHolo
import TDLean.Spectral.ZetaNeg11

-- Spectral theory -- wave 41 of `spectral-theory/`
import TDLean.Spectral.CFEChain
import TDLean.Spectral.CLHolo2
import TDLean.Spectral.CTwist341
import TDLean.Spectral.CZetaXiComplex
import TDLean.Spectral.GammaExpLog
import TDLean.Spectral.NewmanTransform
import TDLean.Spectral.SelbergDlogControl
import TDLean.Spectral.SelbergLambda2Dip
import TDLean.Spectral.SelbergStarSigned
import TDLean.Spectral.XiFiniteFactor
import TDLean.Spectral.XiGoodRadius
import TDLean.Spectral.XiHgrow
import TDLean.Spectral.ZetaNeg13

-- Spectral theory -- wave 42 of `spectral-theory/`
import TDLean.Spectral.CGammaComplete
import TDLean.Spectral.CLDeriv
import TDLean.Spectral.CLHolo3
import TDLean.Spectral.CTwistEuler341
import TDLean.Spectral.CZetaStripId
import TDLean.Spectral.NewmanCellSum
import TDLean.Spectral.NewmanHolo
import TDLean.Spectral.NewmanTail
import TDLean.Spectral.SelbergD2Reduce
import TDLean.Spectral.XiLnBound
import TDLean.Spectral.XiPeelEntire
import TDLean.Spectral.XiSumBounds
import TDLean.Spectral.XiZeroEnum
import TDLean.Spectral.ZetaNeg15

-- Spectral theory -- wave 43 of `spectral-theory/`
import TDLean.Spectral.CLLineNonzero
import TDLean.Spectral.CLLogDeriv
import TDLean.Spectral.GammaCNe0
import TDLean.Spectral.XiHadamardProd
import TDLean.Spectral.XiLxiMajor
import TDLean.Spectral.XiZeroModulus
import TDLean.Spectral.ZetaNeg17

-- Spectral theory -- wave 44 of `spectral-theory/`
import TDLean.Spectral.CEfacLower
import TDLean.Spectral.CLPrincipalLogDeriv
import TDLean.Spectral.CSpecDet
import TDLean.Spectral.CritLineZeroCollapse
import TDLean.Spectral.ExplicitFormulaDigamma
import TDLean.Spectral.LFunOne
import TDLean.Spectral.XiFiniteSubQuad
import TDLean.Spectral.XiHadamardUnif
import TDLean.Spectral.XiProdFactor
import TDLean.Spectral.XirSignZ
import TDLean.Spectral.ZetaNeg19
import TDLean.Spectral.ZetaOpenStrip
import TDLean.Spectral.ZetaStripConfinement

-- Spectral theory -- wave 45 of `spectral-theory/`
import TDLean.Spectral.CClassPartial
import TDLean.Spectral.CLPhiBounded
import TDLean.Spectral.CListProdBound
import TDLean.Spectral.CriticalDepth
import TDLean.Spectral.ExplicitFormulaXiZetaBridge
import TDLean.Spectral.GammaArg
import TDLean.Spectral.XiInfinitelyManyZeros
import TDLean.Spectral.XiProdLimit
import TDLean.Spectral.XiTailProd
import TDLean.Spectral.ZetaWindowCount

-- Spectral theory -- wave 46 of `spectral-theory/`
import TDLean.Spectral.CLPhiUniform
import TDLean.Spectral.DepthBound
import TDLean.Spectral.DigammaSeries
import TDLean.Spectral.ExplicitFormulaXiLogDeriv
import TDLean.Spectral.ThetaEnclose
import TDLean.Spectral.XiHcof
import TDLean.Spectral.XiProdLower
import TDLean.Spectral.XiRmin
import TDLean.Spectral.XiTMHolo
import TDLean.Spectral.ZSign
import TDLean.Spectral.ZeroFreeOpt
import TDLean.Spectral.ZetaNTBound

-- Spectral theory -- wave 47 of `spectral-theory/`
import TDLean.Spectral.CClassLimit
import TDLean.Spectral.CheapSign
import TDLean.Spectral.DigammaBound
import TDLean.Spectral.NewmanGExt
import TDLean.Spectral.ThirdZeroCheap
import TDLean.Spectral.XiBubBound
import TDLean.Spectral.XiGseqSkolem
import TDLean.Spectral.XiHcofCoh
import TDLean.Spectral.XiHlowRelax
import TDLean.Spectral.XiTMSelect
import TDLean.Spectral.ZeroFreeRegion

-- Symbol ladder -- wave 1 (steps 1-3 and 2*3 -> primes)
import TDLean.Symbols.Fano
import TDLean.Symbols.Line
import TDLean.Symbols.Point
import TDLean.Symbols.Primes
import TDLean.Symbols.Triangle

-- Spectral theory -- wave 48 of `spectral-theory/`
import TDLean.Spectral.BfnUniform
import TDLean.Spectral.CDirichletAP
import TDLean.Spectral.MoreZeros
import TDLean.Spectral.NewmanGN
import TDLean.Spectral.XiHadamardLocal
import TDLean.Spectral.XiCountData
import TDLean.Spectral.XiMultiplicity
import TDLean.Spectral.XiPeelBuild
import TDLean.Spectral.XiMultTransfer
import TDLean.Spectral.XiPeelExtend
import TDLean.Spectral.XiLexCount
import TDLean.Spectral.XiJumpRadius
import TDLean.Spectral.XiGreedyEnum
import TDLean.Spectral.XiEnumOnto
import TDLean.Spectral.XiHadamardGlue
import TDLean.Spectral.XiHDiskBound
import TDLean.Spectral.XiHadamardOrderOne
import TDLean.Spectral.XiSubQuadLog
import TDLean.Spectral.XiHadamardUncond
import TDLean.Spectral.XiLogDerivZeros
import TDLean.Spectral.XiLogDerivUncond
import TDLean.Spectral.ZetaZeroFree

-- Number theory -- wave 2 (crypto/ and number-systems/)
import TDLean.NumberTheory.CRTIdempotents
import TDLean.NumberTheory.CyclicDistance
import TDLean.NumberTheory.RSA
import TDLean.NumberTheory.TrialDivision

-- Migration wave: packages/, category-topos/, 05-higher-symbols/
import TDLean.Packages.DIM
import TDLean.Packages.GHS
import TDLean.Packages.Stratum
import TDLean.Category.Cylindric
import TDLean.Category.FormalTower
import TDLean.Category.Lawvere
import TDLean.Symbols.HigherCounts
import TDLean.Symbols.HigherTables
import TDLean.Symbols.TheoryTower

-- Geometry, complexity, millennium -- wave 1 of geometry-metric/, complexity-sat/,
-- millennium-problems/ (docs/migration/wave_geometry_sat_millennium.md)
import TDLean.Complexity.ThreeSAT
import TDLean.Complexity.ConcreteTM
import TDLean.Complexity.TriadicCost
import TDLean.Complexity.Liftoff
import TDLean.Geometry.SymbolTables
import TDLean.Geometry.SetMetric
import TDLean.Geometry.Euclid
import TDLean.Geometry.Flow
import TDLean.Millennium.OctonionTable
import TDLean.Millennium.TriadicMetric
import TDLean.Millennium.PoincareGodel
import TDLean.Millennium.TowerCollapse
import TDLean.Millennium.Bogomolny
import TDLean.Millennium.CriticalLine
import TDLean.Millennium.CoqHyps
import TDLean.Audit.ComplexityWave1
import TDLean.Audit.GeometryWave1
import TDLean.Audit.MillenniumWave11

-- Constructive arithmetic core -- ArithmeticCore and its mathlib bridge
import TDLean.Core.ArithmeticCore
import TDLean.Core.Bridge

-- Constructive arithmetic core -- division with remainder
import TDLean.Core.Division
import TDLean.Core.DivisionCore

-- Constructive arithmetic core -- unique factorisation
import TDLean.Core.Factorisation

-- Constructive arithmetic core -- Euclid's lemma inside the core
import TDLean.Core.Euclid
import TDLean.Core.EuclidCore

-- Constructive arithmetic core -- choice-free counting
import TDLean.Core.CountingCore

-- Constructive arithmetic core -- `iring`, a choice-free ring normaliser on Int/Nat without Mathlib
import TDLean.Core.Ring

-- Constructive ladder -- rationals to analysis, choice-free
import TDLean.Constructive.Complete
import TDLean.Constructive.Continuous
import TDLean.Constructive.E
import TDLean.Constructive.Exp
import TDLean.Constructive.ExpAdd
import TDLean.Constructive.ExpPos
import TDLean.Constructive.ExpMono
import TDLean.Constructive.Log
import TDLean.Constructive.Deriv
import TDLean.Constructive.RAlg
import TDLean.Constructive.DerivRules
import TDLean.Constructive.LogDeriv
import TDLean.Constructive.FTC
import TDLean.Constructive.Integral
import TDLean.Constructive.FTC1
import TDLean.Constructive.FTCReal
import TDLean.Constructive.ExpUC
import TDLean.Constructive.FTCPos
import TDLean.Constructive.Tagged
import TDLean.Constructive.Fast
import TDLean.Constructive.Series
import TDLean.Constructive.Trig
import TDLean.Constructive.Pyth
import TDLean.Constructive.TrigAdd
import TDLean.Constructive.TrigDeriv
import TDLean.Constructive.MVI
import TDLean.Constructive.TrigId
import TDLean.Constructive.Pi
import TDLean.Constructive.Complex
import TDLean.Constructive.Taylor
import TDLean.Constructive.PiFacts
import TDLean.Constructive.TaylorLeft
import TDLean.Constructive.Arctan
import TDLean.Constructive.ArctanTan
import TDLean.Constructive.ComplexLog
import TDLean.Constructive.ArctanInv
import TDLean.Constructive.ArcSin
import TDLean.Constructive.LogExp
import TDLean.Constructive.LogAgree
import TDLean.Constructive.ExpInj
import TDLean.Constructive.CxDeriv
import TDLean.Constructive.CxRules
import TDLean.Constructive.CxTrig
import TDLean.Constructive.ExpInjWide
import TDLean.Constructive.CxSeries
import TDLean.Constructive.CxSeriesDeriv
import TDLean.Constructive.CxExpSeries
import TDLean.Constructive.CxRadius
import TDLean.Constructive.CxRescale
import TDLean.Constructive.CxRadiusDeriv
import TDLean.Constructive.CxZero
import TDLean.Constructive.DirichletTerm
import TDLean.Constructive.CxZeta
import TDLean.Constructive.CxZetaCont
import TDLean.Constructive.CxZetaDeriv
import TDLean.Constructive.CxEtaDeriv
import TDLean.Constructive.CxZetaPole
import TDLean.Constructive.CxEuler
import TDLean.Constructive.RExprDeriv
import TDLean.Constructive.ThreeFourOne
import TDLean.Constructive.CxZeta341
import TDLean.Constructive.CxZetaLine
import TDLean.Constructive.CxZetaNear
import TDLean.Constructive.Chebyshev
import TDLean.Constructive.CxLogSieve
import TDLean.Constructive.CxLogDeriv
import TDLean.Constructive.VonMangoldt
import TDLean.Constructive.CxDirMul
import TDLean.Constructive.CxLambdaSeries
import TDLean.Constructive.CxPathsAgree
import TDLean.Constructive.CxPrimePowers
import TDLean.Constructive.CxRHalf
import TDLean.Constructive.CxZetaDerivAgree
import TDLean.Constructive.CxPhiCont
import TDLean.Constructive.CxPhiPole
import TDLean.Constructive.CxIntegral
import TDLean.Constructive.CxCircle
import TDLean.Constructive.CxUC
import TDLean.Constructive.CxCauchyPrep
import TDLean.Constructive.CxCauchy
import TDLean.Constructive.CxCauchyCore
import TDLean.Constructive.CxFourier
import TDLean.Constructive.CxGeom
import TDLean.Constructive.CxTaylor
import TDLean.Constructive.CxTaylorRep
import TDLean.Constructive.CxHoloDeriv
import TDLean.Constructive.CxClamp
import TDLean.Constructive.CxZetaHolo
import TDLean.Constructive.CxDerivRulesD
import TDLean.Constructive.CxLogDerivHolo
import TDLean.Constructive.CxEtaHolo
import TDLean.Constructive.CxPsiHolo
import TDLean.Constructive.CxCIFHolo
import TDLean.Constructive.CxRDeriv
import TDLean.Constructive.CxThetaHolo
import TDLean.Constructive.CxHoloCalc
import TDLean.Constructive.CxNewmanApart
import TDLean.Constructive.CxNewmanG
import TDLean.Constructive.CxNewmanBd
import TDLean.Constructive.CxIntervalInt
import TDLean.Constructive.CxRectInt
import TDLean.Constructive.CxRectCauchy
import TDLean.Constructive.CxWinding
import TDLean.Constructive.CxRectCIF
import TDLean.Constructive.CxZetaApart
import TDLean.Constructive.CxHoloFam
import TDLean.Constructive.CxNewmanW
import TDLean.Constructive.CxNewmanGlobal
import TDLean.Constructive.CxNewmanKernel
import TDLean.Constructive.CxRealPow
import TDLean.Constructive.CxTailTerm
import TDLean.Constructive.CxTailBound
import TDLean.Constructive.CxTailSum
import TDLean.Constructive.CxIntHolo
import TDLean.Constructive.CxTruncHolo
import TDLean.Constructive.CxNewmanHead
import TDLean.Constructive.CxNewmanIdent
import TDLean.Constructive.CxTruncBound
import TDLean.Constructive.CxNewmanEst
import TDLean.Constructive.CxNewmanSplit
import TDLean.Constructive.CxNewmanBound
import TDLean.Constructive.CxNewmanConv
import TDLean.Constructive.CxPNT
import TDLean.Constructive.CxPNTPi
import TDLean.Constructive.CxRH
import TDLean.Constructive.CxZetaLog
import TDLean.Constructive.CxPrimorial
import TDLean.Constructive.CxZetaLip
import TDLean.Constructive.CxZeroFree
import TDLean.Constructive.CxTermwise
import TDLean.Constructive.CxGamma
import TDLean.Constructive.CxGammaRec
import TDLean.Constructive.CxGammaHolo
import TDLean.Constructive.CxSubst
import TDLean.Constructive.CxLine
import TDLean.Constructive.CxLineShift
import TDLean.Constructive.CxLineFull
import TDLean.Constructive.CxLineReal
import TDLean.Constructive.CxGammaScale
import TDLean.Constructive.CxLineSeries
import TDLean.Constructive.CxMellin
import TDLean.Constructive.CxLineTrunc
import TDLean.Constructive.CxScale
import TDLean.Constructive.CxGaussShift
import TDLean.Constructive.CxFejerPrep
import TDLean.Constructive.CxGaussFT
import TDLean.Constructive.CxFejer
import TDLean.Constructive.CxPoisson
import TDLean.Constructive.CxPoisson2
import TDLean.Constructive.CxPoisson3
import TDLean.Constructive.CxPoisson4
import TDLean.Constructive.CxTheta1
import TDLean.Constructive.CxTheta2
import TDLean.Constructive.CxTheta3
import TDLean.Constructive.CxFE1
import TDLean.Constructive.CxFE2
import TDLean.Constructive.CxFE3
import TDLean.Constructive.CxFE4
import TDLean.Constructive.CxIdentity
import TDLean.Constructive.CxIdentity2
import TDLean.Constructive.CxStripH
import TDLean.Constructive.CxStripId
import TDLean.Constructive.Rat
import TDLean.Constructive.Real

-- Constructive ladder -- order and apartness
import TDLean.Constructive.Order
import TDLean.Constructive.CxGammaLeft
import TDLean.Constructive.CxXi
import TDLean.Constructive.CxExpLog
import TDLean.Constructive.CxWindInt
import TDLean.Constructive.CxArgPrin
import TDLean.Constructive.CxLogHolo
import TDLean.Constructive.CxBeta
import TDLean.Constructive.CxIntDom
import TDLean.Constructive.CxGauss
import TDLean.Constructive.CxLog1p
import TDLean.Constructive.CxLog1pSharp
import TDLean.Constructive.CxStirR
import TDLean.Constructive.CxStirTel
import TDLean.Constructive.CxStirAsym
import TDLean.Constructive.CxStirSer
import TDLean.Constructive.CxStirling
import TDLean.Constructive.CxPoly
import TDLean.Constructive.CxRoot
import TDLean.Constructive.CxKnSel
import TDLean.Constructive.CxKnDesc
import TDLean.Constructive.CxKnData
import TDLean.Constructive.CxKneser
import TDLean.Constructive.CxPolyBd
import TDLean.Constructive.CxFTA
import TDLean.Constructive.CxFTA2
import TDLean.Constructive.CxFactor
import TDLean.Constructive.CxWindPt
import TDLean.Constructive.CxWindVal
import TDLean.Constructive.CxWindPoly
import TDLean.Constructive.CxRootBd
import TDLean.Constructive.CxRootSep
import TDLean.Constructive.CxWindF
import TDLean.Constructive.CxRouche
import TDLean.Constructive.CxRouchePoly
import TDLean.Constructive.CxJensen
import TDLean.Constructive.CxArgSeg
import TDLean.Constructive.CxPolyApprox
import TDLean.Constructive.CxZetaPoly
import TDLean.Constructive.CxArgRatio
import TDLean.Constructive.CxArgPoly
import TDLean.Constructive.CxBacklund
import TDLean.Constructive.CxZetaArg
import TDLean.Constructive.CxXiData
import TDLean.Constructive.CxXiSym
import TDLean.Constructive.CxArgMul
import TDLean.Constructive.CxStirCont
import TDLean.Constructive.CxLogRatio
import TDLean.Constructive.CxXiGamma
import TDLean.Constructive.CxRightHalf
import TDLean.Constructive.CxRightRegion
import TDLean.Constructive.CxZetaRight
import TDLean.Constructive.CxBacklund2
import TDLean.Constructive.CxXiPiece
import TDLean.Constructive.CxXiSide
import TDLean.Constructive.CxMainTerm
import TDLean.Constructive.CxNT
import TDLean.Constructive.CxNTLog
import TDLean.Constructive.CxExpRemK
import TDLean.Constructive.CxEMTaylor
import TDLean.Constructive.CxEMBound
import TDLean.Constructive.CxEMTermAlg
import TDLean.Constructive.CxEMTerm
import TDLean.Constructive.CxEMTail
import TDLean.Constructive.CxEMAgree
import TDLean.Constructive.CxEMBd
import TDLean.Constructive.CxTaylorSum
import TDLean.Constructive.CxEMPoly
import TDLean.Constructive.CxEMMonic
import TDLean.Constructive.CxJensenCount
import TDLean.Constructive.CxLogPoly
import TDLean.Constructive.CxRootsUnity
import TDLean.Constructive.CxBorelCoef
import TDLean.Constructive.CxBorelLow
import TDLean.Constructive.CxJensenCirc
import TDLean.Constructive.CxPolyLow
import TDLean.Constructive.CxMaxPrinc
import TDLean.Constructive.CxPolyLowAsm
import TDLean.Constructive.CxPigeon
import TDLean.Constructive.CxPolyLine
import TDLean.Constructive.CxZetaTaylor
import TDLean.Constructive.CxZetaLow
import TDLean.Constructive.CxEMShift
import TDLean.Constructive.CxZetaBelow
import TDLean.Constructive.CxAvgNat
import TDLean.Constructive.CxAvgReal
import TDLean.Constructive.CxZetaAvg
import TDLean.Constructive.CxBudgetTools
import TDLean.Constructive.CxBudgetErr
import TDLean.Constructive.CxBudgetRest
import TDLean.Constructive.CxBudgetNat
import TDLean.Constructive.CxZetaT
import TDLean.Constructive.CxASize
import TDLean.Constructive.CxZetaConj
import TDLean.Constructive.CxGamLow
import TDLean.Constructive.CxZetaSide
import TDLean.Constructive.CxXiLow
import TDLean.Constructive.CxNTUncond
import TDLean.Constructive.CxNTLogT
import TDLean.Constructive.CxMuSeries
import TDLean.Constructive.CxMertensSeries
import TDLean.Constructive.CxDeltaRem
import TDLean.Constructive.CxMertensHolo
import TDLean.Constructive.CxMertensId
import TDLean.Constructive.CxMertensZero
import TDLean.Constructive.CxXiConj
import TDLean.Constructive.CxGamShift
import TDLean.Constructive.CxHardyZ
import TDLean.Constructive.CxGridIVT
import TDLean.Constructive.CxXiIVT
import TDLean.Constructive.CxExactIVT
import TDLean.Constructive.CxZetaLineZero
import TDLean.Constructive.CxFinDiff
import TDLean.Constructive.CxCoefLow
import TDLean.Constructive.CxFdPoint
import TDLean.Constructive.CxXiTaylor
import TDLean.Constructive.CxXiStepQ
import TDLean.Constructive.CxXiStep
import TDLean.Constructive.CxXiChain
import TDLean.Constructive.CxXiLocNZ
import TDLean.Constructive.CxXiReal
import TDLean.Constructive.CxPiCert
import TDLean.Constructive.CxExpCert
import TDLean.Constructive.CxXiZero0
import TDLean.Constructive.CxExpFix
import TDLean.Constructive.CxCosFix
import TDLean.Constructive.CxXi15Trunc
import TDLean.Constructive.CxMidpoint
import TDLean.Constructive.CxThetaQuad
import TDLean.Constructive.CxXiEval
import TDLean.Constructive.CxXi15Piece
import TDLean.Constructive.CxXi15Run
import TDLean.Constructive.CxXi15Zero
import TDLean.Constructive.CxThetaEval
import TDLean.Constructive.CxThetaCubic
import TDLean.Constructive.CxMidpoint2
import TDLean.Constructive.CxThetaBall
import TDLean.Constructive.CxThetaRun
import TDLean.Constructive.CxThP0_0
import TDLean.Constructive.CxThP0_1
import TDLean.Constructive.CxThP0_2
import TDLean.Constructive.CxThP0_3
import TDLean.Constructive.CxThP0_4
import TDLean.Constructive.CxThP0_5
import TDLean.Constructive.CxThP0_6
import TDLean.Constructive.CxThP0_7
import TDLean.Constructive.CxThP0_8
import TDLean.Constructive.CxThP0_9
import TDLean.Constructive.CxThP1_0
import TDLean.Constructive.CxThP1_1
import TDLean.Constructive.CxThP1_2
import TDLean.Constructive.CxThP1_3
import TDLean.Constructive.CxThP1_4
import TDLean.Constructive.CxThP1_5
import TDLean.Constructive.CxThP1_6
import TDLean.Constructive.CxThP1_7
import TDLean.Constructive.CxThP1_8
import TDLean.Constructive.CxThP1_9
import TDLean.Constructive.CxThPAll
import TDLean.Constructive.CxThetaCoef
import TDLean.Constructive.CxThetaMom
import TDLean.Constructive.CxThetaTrunc
import TDLean.Constructive.CxThetaPiece
import TDLean.Constructive.CxThE_0
import TDLean.Constructive.CxThE_1
import TDLean.Constructive.CxThE_2
import TDLean.Constructive.CxThE_3
import TDLean.Constructive.CxThE_4
import TDLean.Constructive.CxThE_5
import TDLean.Constructive.CxThE_6
import TDLean.Constructive.CxThE_7
import TDLean.Constructive.CxThE_8
import TDLean.Constructive.CxThE_9
import TDLean.Constructive.CxThEAll
import TDLean.Constructive.CxThetaSeries
import TDLean.Constructive.CxThetaModel
import TDLean.Constructive.CxPolyQ
import TDLean.Constructive.CxXiPoly
import TDLean.Constructive.CxXiCover
import TDLean.Constructive.CxXiCert0
import TDLean.Constructive.CxXiCert1
import TDLean.Constructive.CxXiBox
import TDLean.Constructive.CxLipQ
import TDLean.Constructive.CxXiHole
import TDLean.Constructive.CxXiLine
import TDLean.Constructive.CxRH15
import TDLean.Constructive.CxLam341
import TDLean.Constructive.CxLamPole
import TDLean.Constructive.CxCauchyLip
import TDLean.Constructive.CxLogDerivG
import TDLean.Constructive.CxLogDerivCmp
import TDLean.Constructive.CxZetaLowMu
import TDLean.Constructive.CxZModel
import TDLean.Constructive.CxZeroModel
import TDLean.Constructive.CxRootSum
import TDLean.Constructive.CxLandau
import TDLean.Constructive.CxZFParts
import TDLean.Constructive.CxZFModelG
import TDLean.Constructive.CxZFZone
import TDLean.Constructive.CxZFExcl
import TDLean.Constructive.CxZFPoint
import TDLean.Constructive.CxZFPointFree
import TDLean.Constructive.CxZFCore
import TDLean.Constructive.CxZFChoice
import TDLean.Constructive.CxZFDegree
import TDLean.Constructive.CxZFNat
import TDLean.Constructive.CxZFLog

-- Constructive arithmetic core -- division and addition (division as repeated subtraction)
import TDLean.Core.DivAdd
import TDLean.Core.DivAddCore

-- Factor wave 1: graphs, certified extensions, stages, colimit, primorial ladder
import TDLean.Factor.Graph

-- Factor wave 2: choice-free prime enumeration
import TDLean.Factor.Primes

-- Factor wave 3: evaluation, divisibility, unique factorisation, graphs = positive integers
import TDLean.Factor.Evaluation

-- Factor wave 4: reflection, integer exponents, positive rationals
import TDLean.Factor.Reflection

-- Factor wave 5: e from a normalised multiplicative flow
import TDLean.Factor.Flow

-- Factor wave 6: the Mobius function through the INF monoid
import TDLean.Factor.Mobius

-- Factor wave 7: Mobius inversion
import TDLean.Factor.MobiusInv

-- Factor wave 8: the Mertens function and the Mertens-Mobius identity
import TDLean.Factor.Mertens

-- Factor wave 9: the Euclid loop, axiom-free
import TDLean.Factor.EuclidLoop

-- Factor wave 10: the Euclid loop meets the factor graphs
import TDLean.Factor.EuclidBridge

-- Factor wave 11: exponent vectors with no axioms
import TDLean.Factor.PureGraph

-- Factor wave 12: the prime enumeration and evaluation with no axioms
import TDLean.Factor.PureEval

-- Factor wave 13: unique factorisation with no axioms
import TDLean.Factor.PureUnique

-- Factor wave 14: the positive rationals as graphs, with no axioms
import TDLean.Factor.PureRat

-- Factor waves 15-16: Mobius and Mertens with no axioms
import TDLean.Factor.PureMobius
import TDLean.Factor.PureMertens

-- Factor wave 17: the bridge from the axiom-free core to the quotient layer
import TDLean.Factor.PureBridge

-- Factor wave 18: the bridge from the axiom-free rationals to ZGraph
import TDLean.Factor.PureRatBridge

-- Factor wave 19: stages, colimit, truncation, primorials, projective limit with no axioms
import TDLean.Factor.PureStage
import TDLean.Factor.PureFlow

-- Axiom-free reals, R1-R2: integers as pairs, ring normalisers
import TDLean.PureReal.NatRing
import TDLean.PureReal.Int
import TDLean.PureReal.ZRing
import TDLean.PureReal.PRing
import TDLean.PureReal.RingBench
import TDLean.PureReal.ZOrder
import TDLean.PureReal.Rat
import TDLean.PureReal.Real
import TDLean.PureReal.Order
import TDLean.PureReal.RAlg
import TDLean.PureReal.Complete
import TDLean.PureReal.Exp
import TDLean.PureReal.ExpAdd
import TDLean.PureReal.Calculus
import TDLean.PureReal.ExpDeriv
import TDLean.PureReal.Bridge
import TDLean.PureReal.Uncountable
import TDLean.PureReal.UncountableBridge
import TDLean.PureReal.Complex
import TDLean.PureReal.Trig
import TDLean.PureReal.TrigDeriv
import TDLean.PureReal.Rotation
import TDLean.PureReal.ExpMono
import TDLean.PureReal.Log
import TDLean.PureReal.RotAdd
import TDLean.PureReal.Character
import TDLean.PureReal.EulerStage
import TDLean.PureReal.Enclose
import TDLean.PureReal.TrigPar
import TDLean.PureReal.Pi
import TDLean.PureReal.PiDef
import TDLean.PureReal.TrigBox
import TDLean.PureReal.Modulus
import TDLean.PureReal.TermCheck
import TDLean.PureReal.ZSeg308P53
import TDLean.PureReal.Zeta2
import TDLean.PureReal.ZPiece308P53
import TDLean.PureReal.CDeriv
import TDLean.PureReal.CTaylor
import TDLean.PureReal.QPoly
import TDLean.PureReal.EMAlg
import TDLean.PureReal.EMBound
import TDLean.PureReal.EMZeta
import TDLean.PureReal.EMShift
import TDLean.PureReal.BoxArith
import TDLean.PureReal.ZCert
import TDLean.PureReal.ZCertN
import TDLean.PureReal.ZLine308
import TDLean.PureReal.Integral
import TDLean.PureReal.IntegralUC
import TDLean.PureReal.IntegralAdd
import TDLean.PureReal.CIntegral
import TDLean.PureReal.Clamp
import TDLean.PureReal.RectInt
import TDLean.PureReal.RectCauchy
import TDLean.PureReal.CHolo
import TDLean.PureReal.CSeries
import TDLean.PureReal.CSeriesDeriv
import TDLean.PureReal.CExpSeries
import TDLean.PureReal.CRadius
import TDLean.PureReal.CCircle
import TDLean.PureReal.CUC
import TDLean.PureReal.CCauchyPrep
import TDLean.PureReal.CZero
import TDLean.PureReal.CCauchy
import TDLean.PureReal.CCauchyCore
import TDLean.PureReal.CDirichlet
import TDLean.PureReal.CZeta
import TDLean.PureReal.CFourier
import TDLean.PureReal.CGeom
import TDLean.PureReal.CTaylorS
import TDLean.PureReal.CTaylorRep
import TDLean.PureReal.CHoloDeriv
import TDLean.PureReal.CBox
import TDLean.PureReal.CHoloCalc
import TDLean.PureReal.CRealPow
import TDLean.PureReal.CZetaCont
import TDLean.PureReal.CTermwise
import TDLean.PureReal.CZetaDeriv
import TDLean.PureReal.CEtaDeriv
import TDLean.PureReal.CZetaPole
import TDLean.PureReal.CEuler
import TDLean.PureReal.CZetaMisc
import TDLean.PureReal.CDirMul
import TDLean.PureReal.CNewmanHead
import TDLean.PureReal.CGamma
import TDLean.PureReal.CGammaRec
import TDLean.PureReal.CGammaHolo
import TDLean.PureReal.CSubst
import TDLean.PureReal.CLine
import TDLean.PureReal.CLineShift
import TDLean.PureReal.CLineFull
import TDLean.PureReal.CLineReal
import TDLean.PureReal.CGammaScale
import TDLean.PureReal.CLineSeries
import TDLean.PureReal.CMellin
import TDLean.PureReal.CLineTrunc
import TDLean.PureReal.CLogHolo
import TDLean.PureReal.CBeta
import TDLean.PureReal.CIntDom
import TDLean.PureReal.CGauss
import TDLean.PureReal.CLog1p
import TDLean.PureReal.CStirPrep
import TDLean.PureReal.CExpLog
import TDLean.PureReal.CWindInt
import TDLean.PureReal.CScale
import TDLean.PureReal.CGaussShift
import TDLean.PureReal.CFejerPrep
import TDLean.PureReal.CGaussFT
import TDLean.PureReal.CFejer
import TDLean.PureReal.CPoisson
import TDLean.PureReal.CPoisson2
import TDLean.PureReal.CPoisson3
import TDLean.PureReal.CPoisson4
import TDLean.PureReal.CTheta1
import TDLean.PureReal.CTheta2
import TDLean.PureReal.CTheta3
import TDLean.PureReal.CFE1
import TDLean.PureReal.CFE2
import TDLean.PureReal.CFE3
import TDLean.PureReal.CFE4
import TDLean.PureReal.CIdentity
import TDLean.PureReal.CIdentity2
import TDLean.PureReal.CFTCReal
import TDLean.PureReal.CArctan
import TDLean.PureReal.CLogC
import TDLean.PureReal.CArctanInv
import TDLean.PureReal.CLogHolo2
import TDLean.PureReal.CLog1p2
import TDLean.PureReal.CStripH
import TDLean.PureReal.CStripId
import TDLean.PureReal.CStir2
import TDLean.PureReal.CBeta2
import TDLean.PureReal.CGauss2
import TDLean.PureReal.CStirling
import TDLean.PureReal.CExactIVT
import TDLean.PureReal.CFinDiff
import TDLean.PureReal.CCoefLow
import TDLean.PureReal.CGammaLeft
import TDLean.PureReal.CXi
import TDLean.PureReal.CGamLow
import TDLean.PureReal.CHardyZ
import TDLean.PureReal.CPoly
import TDLean.PureReal.CXiData
import TDLean.PureReal.CFdPoint
import TDLean.PureReal.CMuSeries
import TDLean.PureReal.CXiIVT
import TDLean.PureReal.CXiStep
import TDLean.PureReal.CXiChain
import TDLean.PureReal.CXiLocNZ
import TDLean.PureReal.CPiCert
import TDLean.PureReal.CExpFix
import TDLean.PureReal.CCosFix
import TDLean.PureReal.CXi15Trunc
import TDLean.PureReal.CMidpoint
import TDLean.PureReal.CThetaQuad
import TDLean.PureReal.CXiEval
import TDLean.PureReal.CXi15Piece
import TDLean.PureReal.CXi15Run
import TDLean.PureReal.CThetaEval
import TDLean.PureReal.CThetaCubic
import TDLean.PureReal.CMidpoint2
import TDLean.PureReal.CThetaBall
import TDLean.PureReal.CThetaRun
import TDLean.PureReal.CThetaCoef
import TDLean.PureReal.CThetaTrunc
import TDLean.PureReal.CThetaQuart
import TDLean.PureReal.CMidpoint3
import TDLean.PureReal.CThetaPiece
import TDLean.PureReal.CThetaSeries
import TDLean.PureReal.PXi15
import TDLean.PureReal.CThetaModel
import TDLean.PureReal.CPolyQ
import TDLean.PureReal.CXiPoly
import TDLean.PureReal.CLipQ
import TDLean.PureReal.CThetaMom
import TDLean.PureReal.CXiCover
import TDLean.PureReal.CXiCert0
import TDLean.PureReal.CXiCert1
import TDLean.PureReal.CXiBox
import TDLean.PureReal.CXiHole
import TDLean.PureReal.CXiLine
import TDLean.PureReal.CXi15Zero
import TDLean.PureReal.CRH15
import TDLean.PureReal.PThEAll
import TDLean.PureReal.PThP0All
import TDLean.PureReal.PThP1All
import TDLean.PureReal.CTrig308
import TDLean.PureReal.CHoloBase308
import TDLean.PureReal.CWindKern
import TDLean.PureReal.CWinding308
import TDLean.PureReal.CRectCIF308
import TDLean.PureReal.CExpOneInt
import TDLean.PureReal.CWindPt308
import TDLean.PureReal.CExpLogD308
import TDLean.PureReal.CWindPtInt308
import TDLean.PureReal.CArgSide308
import TDLean.PureReal.CWindF308
import TDLean.PureReal.CRouche308
import TDLean.PureReal.CArgMul308
import TDLean.PureReal.CXiSym308
import TDLean.PureReal.CPoly308
import TDLean.PureReal.CRoot308
import TDLean.PureReal.CZetaFar
import TDLean.PureReal.CKnSel308
import TDLean.PureReal.CKnDesc308
import TDLean.PureReal.CKnData308
import TDLean.PureReal.CKneser308
import TDLean.PureReal.CPolyBd308
import TDLean.PureReal.CFTA308
import TDLean.PureReal.CFTA2308
import TDLean.PureReal.CFactor308
import TDLean.PureReal.CWindVal308
import TDLean.PureReal.CWindPoly308
import TDLean.PureReal.CRootBd308
import TDLean.PureReal.CRootSep308
import TDLean.PureReal.CRouchePoly308
import TDLean.PureReal.CArgSeg308
import TDLean.PureReal.CZetaFarMod
import TDLean.PureReal.CZetaFarTab
import TDLean.PureReal.CArgRatio308
import TDLean.PureReal.CRadiusDeriv308
import TDLean.PureReal.CHoloDeriv308
import TDLean.PureReal.CXiData308
import TDLean.PureReal.CArctanInv308
import TDLean.PureReal.CStirCont308
import TDLean.PureReal.CLogRatio308
import TDLean.PureReal.CXiGamma308
import TDLean.PureReal.CRightHalf308
import TDLean.PureReal.CRightRegion308
import TDLean.PureReal.CZetaLine308
import TDLean.PureReal.CZetaRight308
import TDLean.PureReal.CArgSmall308
import TDLean.PureReal.CMisc308
import TDLean.PureReal.CPolyApprox308
import TDLean.PureReal.CWindNonneg308
import TDLean.PureReal.CDivZero308
import TDLean.PureReal.CWindLin308
import TDLean.PureReal.CWindIter308
import TDLean.PureReal.CWindZeroLow308
import TDLean.PureReal.CDeriv2308
import TDLean.PureReal.CMomPrep308
import TDLean.PureReal.CWindMoment308
import TDLean.PureReal.CMomentZero308
import TDLean.PureReal.CMomentExact308
import TDLean.PureReal.CLogHolo308
import TDLean.PureReal.CStirPre308
import TDLean.PureReal.CStirSharp308
import TDLean.PureReal.CStirAll308
import TDLean.PureReal.CStirPhase308
import TDLean.PureReal.CExpRemK308
import TDLean.PureReal.CEMTaylor308
import TDLean.PureReal.CEMBound308
import TDLean.PureReal.CEMTermAlg308
import TDLean.PureReal.CEMTerm308
import TDLean.PureReal.CEMTail308
import TDLean.PureReal.CEMAgree308
import TDLean.PureReal.CEMBd308
import TDLean.PureReal.CDirMisc308
import TDLean.PureReal.CEMTay308
import TDLean.PureReal.CHardyFin308
import TDLean.PureReal.ZLine344
import TDLean.PureReal.CEMTayE308
import TDLean.PureReal.CZetaBox308
import TDLean.PureReal.CZetaCert308
import TDLean.PureReal.CPhaseCert308
import TDLean.PureReal.CZSign308
import TDLean.PureReal.CZetaSegN308
import TDLean.PureReal.CGamAll308
import TDLean.PureReal.CEMBridge308
import TDLean.PureReal.CZetaConj308
import TDLean.PureReal.CCountLog308
import TDLean.PureReal.CRSBox308
import TDLean.PureReal.CRSRotate308
import TDLean.PureReal.CThetaCx308
import TDLean.PureReal.PPH
import TDLean.PureReal.CZetaLogInt308
import TDLean.PureReal.CSideZLog308
import TDLean.PureReal.CZetaFarDecay308
import TDLean.PureReal.CQuadEnc308
import TDLean.PureReal.CTuringNum308
import TDLean.PureReal.CSideQuad308
import TDLean.PureReal.CSideFarNum308
import TDLean.PureReal.CSideBox308
import TDLean.PureReal.CSide308
import TDLean.PureReal.CSideBoxL
import TDLean.PureReal.CSide344
import TDLean.PureReal.CFarNS
import TDLean.PureReal.CFar308
import TDLean.PureReal.CFar344
import TDLean.PureReal.CRSTheta308
import TDLean.PureReal.LogOrder
import TDLean.PureReal.LogBits
import TDLean.PureReal.LogNatural
import TDLean.PureReal.SignVar
import TDLean.PureReal.SignVarQ
import TDLean.PureReal.SignClosed
import TDLean.PureReal.Descartes
import TDLean.PureReal.CRSThetaHolo308
import TDLean.PureReal.CRSRot308
import TDLean.PureReal.CDerivIQ308
import TDLean.PureReal.CSideLog308
import TDLean.PureReal.CSideIBP308
import TDLean.PureReal.CSideRe308
import TDLean.PureReal.CSideV308
import TDLean.PureReal.CSideVRe308
import TDLean.PureReal.CIdentThm308
import TDLean.PureReal.CThetaCFE308
import TDLean.PureReal.CZPtGen308
import TDLean.PureReal.CThetaArc308
import TDLean.PureReal.CEEmod308
import TDLean.PureReal.CRSVert308
import TDLean.PureReal.CIntDeriv308
import TDLean.PureReal.CXiFirst308
import TDLean.PureReal.CXiHalf308
import TDLean.PureReal.CCountSym308
import TDLean.PureReal.CGamFac308
import TDLean.PureReal.CGFLow308
import TDLean.PureReal.CRSGam308
import TDLean.PureReal.CRSGamRot308
import TDLean.PureReal.CRSSeries308
import TDLean.PureReal.CStirConst308
import TDLean.PureReal.CRSTerm308
import TDLean.PureReal.CGamMom308
import TDLean.PureReal.CXiSplit308
import TDLean.PureReal.CGamRight308
import TDLean.PureReal.CTuringAlg308
import TDLean.PureReal.CGamLeft308
import TDLean.PureReal.CRgtWeight308
import TDLean.PureReal.CGamSideH308
import TDLean.PureReal.CThetaIBP308
import TDLean.PureReal.CLxiFacts308
import TDLean.PureReal.CGamBot308
import TDLean.PureReal.CRgtFold308
import TDLean.PureReal.CTuringInst308
import TDLean.PureReal.CDerivClose308
import TDLean.PureReal.CPolyMoment308
import TDLean.PureReal.CMomSand308
import TDLean.PureReal.CTuringList308
import TDLean.PureReal.CMomPartial308
import TDLean.PureReal.CTuringPartial308
import TDLean.PureReal.CRSTail308
import TDLean.PureReal.CRSDisk308
import TDLean.PureReal.CRSCert308
import TDLean.PureReal.CRSAngle308
import TDLean.PureReal.CStirConst1000308
import TDLean.PureReal.CThetaRS308
import TDLean.PureReal.CTuringCert308
import TDLean.PureReal.CTuringUC308
import TDLean.PureReal.CTuringDom308
import TDLean.PureReal.CTuringGam308
import TDLean.PureReal.CCountSides308
import TDLean.PureReal.CCount515308
import TDLean.PureReal.CZetaZero30308
import TDLean.PureReal.CZeroList50308
import TDLean.PureReal.CZeroList100308
import TDLean.PureReal.CZeroList200308
import TDLean.PureReal.CXiLowWide308
import TDLean.PureReal.CRgtWeightL308
import TDLean.PureReal.CSideZeta308
import TDLean.PureReal.CTuringFarN308
import TDLean.PureReal.CPiCert308
import TDLean.PureReal.CThetaBridge308
import TDLean.PureReal.CThetaInt308
import TDLean.PureReal.CLowPt308
import TDLean.PureReal.CWindSimple308
import TDLean.PureReal.CZeroList235308
import TDLean.PureReal.CRH51LZ308
import TDLean.PureReal.CZeroT100308
import TDLean.PureReal.CZeroT235308
import TDLean.PureReal.CTheta344308
import TDLean.PureReal.CCritClose308
import TDLean.PureReal.CRHPrep308
import TDLean.PureReal.CRH308T308
import TDLean.PureReal.CRH308K0308
import TDLean.PureReal.CRH308K1308
import TDLean.PureReal.CRH308K2308
import TDLean.PureReal.CRH308K3308
import TDLean.PureReal.CRH308K4308
import TDLean.PureReal.CRH308K5308
import TDLean.PureReal.CRH308K6308
import TDLean.PureReal.CRH308K7308
import TDLean.PureReal.CRH308K8308
import TDLean.PureReal.CRH308K9308
import TDLean.PureReal.CRH308K10308
import TDLean.PureReal.CRH308K11308
import TDLean.PureReal.CRH308K12308
import TDLean.PureReal.CRH308Key308
import TDLean.PureReal.CRT344308
import TDLean.PureReal.CZeroList308308
import TDLean.PureReal.CZeroT344308
import TDLean.PureReal.CRH308308
import TDLean.PureReal.CThetaCut308
import TDLean.PureReal.CRHXi308
import TDLean.PureReal.CThetaQuarter308
import TDLean.PureReal.CHurA308
import TDLean.PureReal.CLogPoly308
import TDLean.PureReal.CRootsUnity308
import TDLean.PureReal.CRExprDeriv308
import TDLean.PureReal.CThreeFourOne308
import TDLean.PureReal.CEulerProd308
import TDLean.PureReal.CZetaLineEP308
import TDLean.PureReal.PCurveFlowPos
import TDLean.PureReal.PCurveFlow
import TDLean.PureReal.PHasse
import TDLean.PureReal.PManinInitBez
import TDLean.PureReal.PManinInitDeg
import TDLean.PureReal.PManinInit
import TDLean.PureReal.PEuler
import TDLean.PureReal.PFrobPoly
import TDLean.PureReal.PManinStep
import TDLean.PureReal.PGauss
import TDLean.PureReal.PBiquad
import TDLean.PureReal.PRoots
import TDLean.PureReal.PSynth
import TDLean.PureReal.PDeg
import TDLean.PureReal.PFp
import TDLean.PureReal.PFrob
import TDLean.PureReal.PPoly
import TDLean.PureReal.PCRing
import TDLean.PureReal.PHasseZeta
import TDLean.PureReal.PHasseQuad
import TDLean.PureReal.PHasseInst
import TDLean.PureReal.PRamWeilDemo
import TDLean.PureReal.PRamGram
import TDLean.PureReal.PRamIntervalV
import TDLean.PureReal.PRamHilbert
import TDLean.PureReal.PRamIntervalG
import TDLean.PureReal.PRamPrimeErr
import TDLean.PureReal.PRamIntervalR
import TDLean.PureReal.PRamInterval
import TDLean.PureReal.PRamA5b
import TDLean.PureReal.PRamNotRam
import TDLean.PureReal.PRamPrimeInst
import TDLean.PureReal.PRamPrime
import TDLean.PureReal.PNbTailThm308
import TDLean.PureReal.PNbDartLink308
import TDLean.PureReal.PNbPeel308
import TDLean.PureReal.PRamNbInst
import TDLean.PureReal.PRamNbBridge
import TDLean.PureReal.PRamNbTrace
import TDLean.PureReal.PRamGrowth
import TDLean.PureReal.PNbTail308
import TDLean.PureReal.PNbLink308
import TDLean.PureReal.PNbBridge308
import TDLean.PureReal.PRamMomInst
import TDLean.PureReal.PRamSpec
import TDLean.PureReal.PRamMoment
import TDLean.PureReal.PNbDart308
import TDLean.PureReal.PNbPoly308
import TDLean.PureReal.PNbList308
import TDLean.PureReal.PNbWalk308
import TDLean.PureReal.PRamPack
import TDLean.PureReal.PRamA5
import TDLean.PureReal.PRamCayley
import TDLean.PureReal.PRamPaley
import TDLean.PureReal.PRamanujan
import TDLean.PureReal.CXiOnRH308
import TDLean.PureReal.CZCertComp308
import TDLean.PureReal.CZCertStep308
import TDLean.PureReal.CZCertPig308
import TDLean.PureReal.CZCert308
import TDLean.PureReal.CHurHolo308
import TDLean.PureReal.CHoloBudget308
import TDLean.PureReal.CPdil308
import TDLean.PureReal.CHurwitz308
import TDLean.PureReal.CHurBox308
import TDLean.PureReal.CBudget308
import TDLean.PureReal.CPigeon308
import TDLean.PureReal.CPolyLow308
import TDLean.PureReal.CJensenCirc308
import TDLean.PureReal.CBorelLow308
import TDLean.PureReal.CBorelCoef308
import TDLean.PureReal.CThetaBracket308
import TDLean.PureReal.CZetaApart308
import TDLean.PureReal.CNewmanApart308
import TDLean.PureReal.CZetaNear308
import TDLean.PureReal.CZetaNear308
import TDLean.PureReal.CZeta341308
import TDLean.PureReal.CZetaLineEP308

-- Constructive ladder -- W297: the zero-free region sigma >= 1 - c/log t, unconditional in the height (rounding, low zeros by the fixed rectangle, conjugate zeros)
import TDLean.Constructive.CxZFRound
import TDLean.Constructive.CxZFUnc

-- Dual boundary emergence -- phases A-C: torsion-free progressions have no finite invariant orbit; two-ended completion, its universal property, and the segment model
import TDLean.Dual.Ends
import TDLean.Dual.Orbit
import TDLean.Dual.Segment

-- Dual boundary emergence -- the order route: no internal supremum, joint emergence iff cofinal, forced exchange
import TDLean.Dual.Order

-- Dual boundary emergence -- the constructive completion: Z-bar as down-closed predicates and as the inverse limit of clamped stages; classification iff LPO
import TDLean.Dual.Stages
import TDLean.Dual.ZBar

-- Dual boundary emergence -- direction 4: projective coordinates; z is the additive zero, omega the additive infinity, inversion exchanges series and parallel addition
import TDLean.Dual.Proj

-- Emergence of counting and order -- S1-S4: order from preserved succession, counting as an invariant, minimality, symbols
import TDLean.Emerge.Count
import TDLean.Emerge.Succ
import TDLean.Emerge.Symbols

-- Constructive ladder -- W298: the Perron kernel 1/(s(s+1)) (Cauchy integral formula at 0 and -1, Cauchy's theorem, side bounds)
import TDLean.Constructive.CxPerronA
import TDLean.Constructive.CxPerronB
import TDLean.Constructive.CxPerronC
import TDLean.Constructive.CxPerronD

-- Constructive ladder -- W299: the psi_1 identity (Dirichlet series through the Perron kernel, term by term, with the tail)
import TDLean.Constructive.CxPsi1A
import TDLean.Constructive.CxPsi1B
import TDLean.Constructive.CxPsi1C

-- Constructive ladder -- W300a-c: |zeta| bounded below on the whole log9 region, the region as a Newman region, Q = -zeta'/zeta - 1/(s-1) on the contour rectangle with one modulus
import TDLean.Constructive.CxZFLow
import TDLean.Constructive.CxZFQ
import TDLean.Constructive.CxZFReg
import TDLean.Constructive.CxZFDeriv

-- Constructive ladder -- W301-302: the contour for psi_1 (Cauchy integral formula at 1, Cauchy's theorem for Q, the sides) and psi_1(X) = X^2/2 + error
import TDLean.Constructive.CxPNTCont
import TDLean.Constructive.CxPNTPsi1
import TDLean.Constructive.CxPNTSides

-- Constructive ladder -- W303: psi_1 and psi with an explicit error term (rate exp(-c (log X)^(1/10)))
import TDLean.Constructive.CxPNTGrowth
import TDLean.Constructive.CxPNTRate
import TDLean.Constructive.CxPsiDiff

-- Constructive ladder -- W304: psi(X) = X + O(X polylog 2^(-m/2)) in terms of X alone
import TDLean.Constructive.CxPsiX

-- Constructive ladder -- W305: explicit formula EF1-EF3, residue sums over model roots read as rational points
import TDLean.Constructive.CxEFBox
import TDLean.Constructive.CxEFLocal
import TDLean.Constructive.CxEFRoots

-- Constructive ladder -- W306: explicit formula EF4, the box formula for a logarithmic derivative
import TDLean.Constructive.CxEFLogd

-- Constructive ladder -- W307: explicit formula EF5a-c, root bounds, root separation, G = (s-1)zeta on a box
import TDLean.Constructive.CxEFEta
import TDLean.Constructive.CxEFRootBd
import TDLean.Constructive.CxEFSep

-- Constructive ladder -- W308: explicit formula EF5d, the residue formula for zeta on a box with zeros as model roots
import TDLean.Constructive.CxEFShift
import TDLean.Constructive.CxEFZetaA
import TDLean.Constructive.CxEFZetaB
import TDLean.Constructive.CxEFZetaC
import TDLean.Constructive.CxGamAll
import TDLean.Constructive.CxEFRefl
import TDLean.Constructive.CxEFEdge
import TDLean.Constructive.CxEFGT
import TDLean.Constructive.CxEFZetaT
import TDLean.Constructive.CxEFParam
import TDLean.Constructive.CxEFAt
import TDLean.Constructive.CxEFStack
import TDLean.Constructive.CxEFStackZ
import TDLean.Constructive.CxXiMin0
import TDLean.Constructive.CxEFLowG
import TDLean.Constructive.CxEFHoloJ
import TDLean.Constructive.CxEFLowBox
import TDLean.Constructive.CxEFJoin1
import TDLean.Constructive.CxEFConj
import TDLean.Constructive.CxEFGm
import TDLean.Constructive.CxEFLeft
import TDLean.Constructive.CxEFLeftG
import TDLean.Constructive.CxEFJoin2
import TDLean.Constructive.CxEFJoin3
import TDLean.Constructive.CxGamRatio
import TDLean.Constructive.CxEFBlocks
import TDLean.Constructive.CxEFBlocks2
import TDLean.Constructive.CxEFBlocks3
import TDLean.Constructive.CxEFBlocks4
import TDLean.Constructive.CxEFBlocks5
import TDLean.Constructive.CxEFSharpBox
import TDLean.Constructive.CxEFSharpPsi
import TDLean.Constructive.CxLandauBC
import TDLean.Constructive.CxFarLogd
import TDLean.Constructive.CxPolyLogd
import TDLean.Constructive.CxPolyLine2
import TDLean.Constructive.CxZetaBelow2
import TDLean.Constructive.CxLogdTransfer
import TDLean.Constructive.CxBudgetPig
import TDLean.Constructive.CxZetaLowL
import TDLean.Constructive.CxZetaModelL
import TDLean.Constructive.CxZetaLogdL
import TDLean.Constructive.CxEFDecay
import TDLean.Constructive.CxDigammaRec
import TDLean.Constructive.CxDigammaStir
import TDLean.Constructive.CxDigammaBd
import TDLean.Constructive.CxXiLogd
import TDLean.Constructive.CxEFLeftLogd
import TDLean.Constructive.CxZetaDNear1
import TDLean.Constructive.CxEFLeftPt
import TDLean.Constructive.CxEFRightLogd
import TDLean.Constructive.CxZetaLogdNear1
import TDLean.Constructive.CxEFLeftEdge
import TDLean.Constructive.CxEFLeftGen
import TDLean.Constructive.CxEFTopLine
import TDLean.Constructive.CxEFThinBox
import TDLean.Constructive.CxEFLeftResL
import TDLean.Constructive.CxEFPieces
import TDLean.Constructive.CxEFPsiL
import TDLean.Constructive.CxMertensHalf
import TDLean.Constructive.CxMuPerron
import TDLean.Constructive.CxMuContour
import TDLean.Constructive.CxMuRate
import TDLean.Constructive.CxMertensX
import TDLean.Constructive.CxZFRoot
import TDLean.Constructive.CxZFModel
import TDLean.Constructive.CxRootProd
import TDLean.Constructive.CxLamRe
import TDLean.Constructive.CxZetaRegionA
import TDLean.Constructive.CxZetaRegionB
import TDLean.Constructive.CxZetaRegionC
import TDLean.Constructive.CxZetaRegion
import TDLean.Constructive.CxZFWide
import TDLean.Constructive.CxZetaRegionW
import TDLean.Constructive.CxURegion

-- Constructive ladder -- W374: the psi_1 contour on the region sigma >= 1 - c/log T
import TDLean.Constructive.CxUDeriv
import TDLean.Constructive.CxUPsi1
import TDLean.Constructive.CxUQ

-- Constructive ladder -- W375: psi(X) = X + O(X exp(-c sqrt(log X))), explicit
import TDLean.Constructive.CxUGrowth
import TDLean.Constructive.CxURate

-- Constructive ladder -- W376: M(X) = O(X exp(-c sqrt(log X))), explicit
import TDLean.Constructive.CxUMu

-- Constructive ladder -- W377-378: psi - theta = O(sqrt N log^2 N); psi and theta uniformly within X exp(-c sqrt log X)
import TDLean.Constructive.CxPsiTheta
import TDLean.Constructive.CxThetaRate

-- Constructive ladder -- W379: pi(N) = Li(N) + O(N exp(-c sqrt log N)), explicit
import TDLean.Constructive.CxPiLi

-- Constructive ladder -- W380: open problems stated (zero-free half-planes, power savings, Mertens 1/2, Lindelof, primes)
import TDLean.Constructive.CxOpen

-- Constructive ladder -- W381: a Mertens bound gives the uniform zero-free half-plane, down to the real axis
import TDLean.Constructive.CxMertensG

-- Constructive ladder -- W382: M(x) = O(x^(1/2+eps)) implies the Riemann hypothesis
import TDLean.Constructive.CxRHMertens

-- Constructive ladder -- W383-384: a holomorphic logarithm of a function apart from 0, along segments
import TDLean.Constructive.CxLogF
import TDLean.Constructive.CxLogF2

-- Constructive ladder -- W385: the Borel-Caratheodory inequality for holomorphic functions
import TDLean.Constructive.CxBorelHolo

-- Constructive ladder -- W386: the logarithm of G is bounded by the logarithm of the bound of G
import TDLean.Constructive.CxLogBC

-- Constructive ladder -- W387-388: the chain of disks, |G| bounded below polynomially in A
import TDLean.Constructive.CxLogChain
import TDLean.Constructive.CxLogChain2

-- Constructive ladder -- W389: the disk chain for (s-1)zeta in a zero-free half-plane
import TDLean.Constructive.CxRegLip
import TDLean.Constructive.CxZetaChain

-- Constructive ladder -- W390: the disk chain with the polynomial bound for zeta

-- Constructive ladder -- W391: rounding to the chain's centres, the cover above height 3
import TDLean.Constructive.CxZetaCover

-- Constructive ladder -- W392: step 1, |(s-1)zeta| >= 1/(K0 + kCov(T)) on Re s >= sigma_L', |Im s| <= T

-- Constructive ladder -- W393: G'/G on the chain's disks (Borel-Caratheodory + Cauchy estimate)
import TDLean.Constructive.CxZetaLogDeriv

-- Constructive ladder -- W394: step 2a, |G'| <= (K1 + LTn(T))|G| on the cover

-- Constructive ladder -- W395: zeta'/zeta << log T on the cover (t(T) = O(log T))
import TDLean.Constructive.CxZetaBits

-- Constructive ladder -- W396: the Perron kernel 1/s around rectangles of any width
import TDLean.Constructive.CxPerron1

-- Constructive ladder -- W397: each Dirichlet term of psi through the kernel 1/s
import TDLean.Constructive.CxPerron1T

-- Constructive ladder -- W398: psi through the Perron kernel 1/s
import TDLean.Constructive.CxPerron1Psi

-- Constructive ladder -- W399: the integral of 1/|t| is a logarithm, by dyadic pieces
import TDLean.Constructive.CxDyadic

-- Constructive ladder -- W400: the Perron contour in a zero-free half-plane
import TDLean.Constructive.CxGReg
import TDLean.Constructive.CxZFHCont

-- Constructive ladder -- W401: the sides of the Perron contour; psi in a zero-free half-plane before the numbers
import TDLean.Constructive.CxZFHSides

-- Constructive ladder -- W402: psi from a uniformly zero-free half-plane, explicit
import TDLean.Constructive.CxZFHPsi

-- Constructive ladder -- W403: a zero-free half-plane gives psi(x) = x + O(x^sigma1 log^2 x)
import TDLean.Constructive.CxZFHRate

-- Constructive ladder -- W404: a uniformly zero-free half-plane gives a power saving
import TDLean.Constructive.CxZFHPS

-- Constructive ladder -- W405: Hadamard's three circles as a two-radius Borel-Caratheodory inequality
import TDLean.Constructive.CxThreeCircles

-- Constructive ladder -- W406: three circles for the logarithm of a disk of the chain
import TDLean.Constructive.CxLogThree

-- Constructive ladder -- W407: the three-circles chain
import TDLean.Constructive.CxThreeChain

-- Constructive ladder -- W408: the three-circles chain on a chain of disks
import TDLean.Constructive.CxThreeZeta

-- Constructive ladder -- W409: the arithmetic of the three-circles chain
import TDLean.Constructive.CxThreeBits

-- Constructive ladder -- W410: iterating the three-circles step along the chain
import TDLean.Constructive.CxThreeIter

-- W411: the start of the three-circles chain for (s-1)zeta(s)
import TDLean.Constructive.CxThreeStart

-- W412: the three-circles chain for (s-1)zeta(s) above height 3
import TDLean.Constructive.CxThreeZetaUp

-- W413: 1/zeta << T^eps above height 3
import TDLean.Constructive.CxThreeEps

-- W414: 1/zeta << T^eps on the strip piece
import TDLean.Constructive.CxZetaEps

-- W415
import TDLean.Constructive.CxPerron1Mu

-- W416
import TDLean.Constructive.CxZFHMu

-- W417
import TDLean.Constructive.CxZFHMuSides

-- W418: M(x) from a zero-free half-plane and a bound for 1/zeta
import TDLean.Constructive.CxZFHMuRate

-- W419: 1/zeta << T^eps gives a Mertens bound
import TDLean.Constructive.CxMuPS

-- W420: RH => M(x) = O(x^(1/2+eps)), MertensHalf <=> RH
import TDLean.Constructive.CxRHMertensHalf

-- W421: the Cauchy estimate on a rectangle
import TDLean.Constructive.CxCauchyEst

-- W422: zeta << T^eps from the three-circles chain
import TDLean.Constructive.CxThreeUpperB

-- W423: the convexity rectangle for Lindeloef
import TDLean.Constructive.CxLindRect

-- W424: the convexity rectangle for zeta at 1/2 + iy0
import TDLean.Constructive.CxLindZeta

-- W425: Lindeloef at rational heights
import TDLean.Constructive.CxLindRat

-- W426: RH => Lindeloef
import TDLean.Constructive.CxRHLindelof

-- W427: difference series with coefficients of polynomial size
import TDLean.Constructive.CxGenSer

-- W428: sum (psi(n+1)-(n+1)) Delta_n = -zeta'/zeta - zeta
import TDLean.Constructive.CxPsiSer

-- W429
import TDLean.Constructive.CxEtaDM

-- W430
import TDLean.Constructive.CxPsiODE

-- W431
import TDLean.Constructive.CxGronwall

-- W432
import TDLean.Constructive.CxPSZFH

-- W433 Rouche counting for rescaled models
import TDLean.Constructive.CxRoucheSc

-- W434 data pigeonhole
import TDLean.Constructive.CxPigData

-- W435 Hurwitz boxes
import TDLean.Constructive.CxHurBox

-- W436 Hurwitz exact zero
import TDLean.Constructive.CxHurwitz

-- W437 pointwise polynomial lower bound and rescaling
import TDLean.Constructive.CxPdil
import TDLean.Constructive.CxPolyPt

-- W438 holomorphic functions off model roots
import TDLean.Constructive.CxHoloPt

-- W439 budget for holomorphic models
import TDLean.Constructive.CxHoloBudget

-- W440 pointwise to uniform near a point
import TDLean.Constructive.CxHurHolo

-- W441 pointwise RH on a small square
import TDLean.Constructive.CxRHLocal

-- W442 RH pointwise iff uniform
import TDLean.Constructive.CxRHUniform

-- W443 holomorphic pointwise to uniform library
import TDLean.Constructive.CxHoloUniform

-- W444 identity principle from a sequence
import TDLean.Constructive.CxSegZero

-- W445 theta series at complex arguments
import TDLean.Constructive.CxThetaCx

-- W446 vanishing climbs a vertical segment
import TDLean.Constructive.CxStripZero

-- W447 (Hardy H2c): complex theta transformation
import TDLean.Constructive.CxThetaE

-- W448 (Hardy R4): theta near i
import TDLean.Constructive.CxThetaI

-- W449 (Hardy G1): Gaussian under real imaginary shift
import TDLean.Constructive.CxGaussReal

-- W450 (Hardy G2): Fubini on a rectangle
import TDLean.Constructive.CxFubini

-- W451 (Hardy G4): the kernel H on a strip box
import TDLean.Constructive.CxHardyH

-- W452 (Hardy G3): moving the line up
import TDLean.Constructive.CxHardyShift

-- W453 (Hardy G5): Xi in kernel form
import TDLean.Constructive.CxHardyXi

-- W454a: joint uniform continuity
import TDLean.Constructive.CxUC2

-- W454 (Hardy G6a): the Fubini integrand
import TDLean.Constructive.CxHardyFG

-- W455 (Hardy G6b): the single-beta identity
import TDLean.Constructive.CxHardyLam

-- W456 (Hardy G6c): the difference operator
import TDLean.Constructive.CxDelta

-- W457a: cos lower bound
import TDLean.Constructive.CxCosLow

-- W457 (Hardy G6d): E near i
import TDLean.Constructive.CxHardyNearI

-- W458 (Hardy G6e): delta near i
import TDLean.Constructive.CxTrigSmall

-- W459 (Hardy G6f): exponential Gaussian tails
import TDLean.Constructive.CxGaussTail

-- W460 (Hardy G6g): Delta through the integrals
import TDLean.Constructive.CxHardyTrans

-- W461 (Hardy G6h): combining the family
import TDLean.Constructive.CxHardyComb

-- W462 (Hardy G6i): the kernel integral is Xi
import TDLean.Constructive.CxHardyBot

-- W463 (Hardy G7a–b): geometric blocks and the transform-side bound
import TDLean.Constructive.CxHardyGeo
import TDLean.Constructive.CxHardyTB

-- W464 (Hardy G7c): the Gaussian factor
import TDLean.Constructive.CxHardyGs

-- W465 (Hardy G7d): real parts and the weight
import TDLean.Constructive.CxHardyPos

-- W466 (Hardy G7e): the kernel integral against Xi, pointwise
import TDLean.Constructive.CxHardyBX

-- W467 (Hardy G7f): the positivity bound
import TDLean.Constructive.CxHardyPB

-- W468 (Hardy G7g): the weight bounds
import TDLean.Constructive.CxHardyW

-- W469 (Hardy G7h): clamped families
import TDLean.Constructive.CxHardyFam

-- W470 (Hardy G7i): the core inequality
import TDLean.Constructive.CxHardyCore

-- W471 (Hardy G7j): the grid search
import TDLean.Constructive.CxHardyGrid

-- W472 (Hardy G7k): from the gap to a zero
import TDLean.Constructive.CxHardyFin

-- W473 (Hardy G7l): the window
import TDLean.Constructive.CxHardyWin

-- W474 (Hardy G7m): exponentials beat polynomials, explicit constants
import TDLean.Constructive.CxHardyNum

-- W475 (Hardy G7n): the concrete parameters
import TDLean.Constructive.CxHardyPar

-- W476 (Hardy G7o): the gap
import TDLean.Constructive.CxHardyGap

-- W477 (Hardy): infinitely many zeros of zeta on the critical line
import TDLean.Constructive.CxHardyThm

-- Selberg S1: mean value theorem for Dirichlet polynomials
import TDLean.Constructive.CxDirMVT
import TDLean.Constructive.CxDirPoly

-- Selberg A1-A2: multiplicative functions and the local data of zeta^(-1/2)
import TDLean.Constructive.CxMulFun
import TDLean.Constructive.CxMulLoc

-- Selberg A3-A4: the Dirichlet series of zeta^(-1/2) and its Perron formula
import TDLean.Constructive.CxAlPerron
import TDLean.Constructive.CxAlphaSer

-- Selberg A5a: the series over S-smooth numbers
import TDLean.Constructive.CxQSer

-- Selberg A5a: the series over S-smooth numbers

-- Selberg A5b: pointwise bounds for F_S on the Perron line
import TDLean.Constructive.CxLem13
import TDLean.Constructive.CxLem13A
import TDLean.Constructive.CxLem13U

-- Selberg A5c: Lemma 13 (Perron bound for the zeta^(-1/2) sums)
import TDLean.Constructive.CxLem13B
import TDLean.Constructive.CxLem13C
import TDLean.Constructive.CxLem13D

-- Selberg A6a: the rho-decomposition of Y_rho
import TDLean.Constructive.CxRhoDec

-- Selberg A6b: |Y_rho| << B_rho eta W_rho and the multiplicative bound on W_rho
import TDLean.Constructive.CxWbound
import TDLean.Constructive.CxYbound

-- A6d (Selberg): local double sums, W_ρ multiplicative bound
import TDLean.Constructive.CxLocBd

-- A6e (Selberg): Moebius inversion of real divisor functions, S(eps) = sum J Y^2
import TDLean.Constructive.CxMobR
import TDLean.Constructive.CxSdec

-- A6f (Selberg): the multiplicative weight h(rho), |J| Y^2 <= K^2 h
import TDLean.Constructive.CxHloc

-- A6g (Selberg): Euler product of f_N(a)/a^2
import TDLean.Constructive.CxEulerF

-- A6h (Selberg): sum of h(rho) over rho <= Q
import TDLean.Constructive.CxHsum

-- A6 complete (Selberg): S(eps) << eta, Titchmarsh Lemma 16
import TDLean.Constructive.CxSbound

-- P1 (Selberg): finite Schur, Gaussian on blocks
import TDLean.Constructive.CxPlanch1
import TDLean.Constructive.CxPlanch2

-- P1 (Selberg): Gaussian-weighted mean square of trigonometric sums
import TDLean.Constructive.CxPlanch3
import TDLean.Constructive.CxPlanch4

-- P1 (Selberg): Gaussian mean-value inequality at equally spaced nodes
import TDLean.Constructive.CxPlanch5

-- P2 (Selberg): Plancherel as an inequality
import TDLean.Constructive.CxPlanch6
import TDLean.Constructive.CxPlanch7
import TDLean.Constructive.CxPlanch8

-- P2 (Selberg): Plancherel inequality, final form
import TDLean.Constructive.CxPlanch9

-- P3a (Selberg): shifting interval integrals by a real amount
import TDLean.Constructive.CxRShift

-- P3b (Selberg): Hardy kernel on a horizontal line, extending intervals
import TDLean.Constructive.CxKern

-- P3c (Selberg): one pair of the mollified kernel
import TDLean.Constructive.CxKern2

-- P3d (Selberg): the whole mollified kernel and averaging
import TDLean.Constructive.CxKern3

-- Selberg D1 — oscillatory integrals by parts
import TDLean.Constructive.CxIBP

-- Selberg D2 — the real theta profile
import TDLean.Constructive.CxPsiR

-- Selberg D3 — the eps-weighted universal profile
import TDLean.Constructive.CxProfE

-- Selberg D4 — tools for the diagonal integrals
import TDLean.Constructive.CxDiagI

-- Selberg D5 — one eps-weighted diagonal integral
import TDLean.Constructive.CxDiagE

-- Selberg D6 — the universal constant and the eps=0 blocks
import TDLean.Constructive.CxDiagC

-- Selberg D7 — spacing sums of the off-diagonal
import TDLean.Constructive.CxSpace

-- Selberg D8 — the terms of |K|^2
import TDLean.Constructive.CxPairT

-- Selberg D9 — one off-diagonal pair
import TDLean.Constructive.CxOffD

-- Selberg D10 — the off-diagonal of one pair of pairs
import TDLean.Constructive.CxOffS

-- Selberg D11 — the diagonal re-indexed
import TDLean.Constructive.CxDiagR

-- Selberg D12 — a diagonal term is a theta term
import TDLean.Constructive.CxDiagT

-- Selberg D13 — the diagonal of one pair of pairs
import TDLean.Constructive.CxDiagB
import TDLean.Constructive.CxEEmod

-- Selberg D14 — one pair of pairs of the kernel
import TDLean.Constructive.CxPairPP

-- Selberg D15 — diagonal weights are the terms of S(eps)
import TDLean.Constructive.CxWmatch

-- Selberg D16 — diagonal main terms sum to S(0), S(eps)
import TDLean.Constructive.CxQuadS

-- Selberg D17 — the kernel split into its pieces
import TDLean.Constructive.CxKdec

-- Selberg D18 — the theta-part of |K|^2 as a sum over pairs of pairs
import TDLean.Constructive.CxK2int

-- Selberg D19 — one pair of pairs against its main term
import TDLean.Constructive.CxPPmain

-- Selberg D20 — the eps-weighted theta-part of int |K|^2
import TDLean.Constructive.CxThetaSum

-- Selberg D21 — the diagonal for any weight and interval; eps=0 pairs
import TDLean.Constructive.CxDiagQ

-- Selberg D22 — the unweighted theta-part on a block
import TDLean.Constructive.CxBlockSum

-- UCI functions are bounded; parallelogram inequality under a weight
import TDLean.Constructive.CxUciBd

-- From |K2|^2 to |K|^2, epsilon-weighted (Selberg D24)
import TDLean.Constructive.CxKwbd

-- |K|^2 on blocks and eps-weighted (Selberg D25)
import TDLean.Constructive.CxKubd

-- The multiplier m_h (Selberg D26)
import TDLean.Constructive.CxMh

-- Comparing integrals piece by piece (Selberg D27)
import TDLean.Constructive.CxIntChain

-- |Km|^2 on one block and dyadically (Selberg D28)
import TDLean.Constructive.CxBlkK

-- The negative side (Selberg D29)
import TDLean.Constructive.CxKneg

-- The two halves of int |k|^2 (Selberg D30)
import TDLean.Constructive.CxDhalf

-- int_{-S}^{S}|k|^2 split into dyadic halves (Selberg D31)
import TDLean.Constructive.CxDsplit

-- int|k|^2 for the mollified kernel, all pieces inserted (Selberg D32)
import TDLean.Constructive.CxDmol

-- Summing the dyadic series (Selberg D33)
import TDLean.Constructive.CxDnum

-- The second moment int|K|^2 (Selberg M2)
import TDLean.Constructive.CxM2

-- The bound on K1 and K3 (Selberg D34)
import TDLean.Constructive.CxBk

-- W536: |pi^{-w}Gamma(w)| on the critical line from below, (T+1)^{-1/4}e^{-pi|t|/4} (Selberg L1)
import TDLean.Constructive.CxGamLine

-- W537: the pair weights are |phi(1/2+it)|^2; the mollified top is |phi|^2 Top (Selberg L2a)
import TDLean.Constructive.CxPhiSq

-- W538: the Euler-Maclaurin tail with the factor 1/|s-1| (Selberg L3a)
import TDLean.Constructive.CxEMSharp

-- W539: zeta(1/2+it) is its head sum_{n<=N0}(n+1)^{-s} up to O(M/T + 1/M) (Selberg L3b)
import TDLean.Constructive.CxZetaHead

-- W540: the first moment of a triple Dirichlet polynomial, |int G - x0 y0^2 (q-p)| <= 8 sum|x| (sum|y|)^2 (Selberg L3c)
import TDLean.Constructive.CxFirstMom

-- W541: the pointwise lower bound |Re F_K| >= kappa0/4 |G3| - err (Selberg L4a)
import TDLean.Constructive.CxLowPt

-- W542: the lower bound int|Re F_K| >= c(x0 y0^2 (q-p) - 8 sum|x| (sum|y|)^2) - eps(q-p) (Selberg L4b)
import TDLean.Constructive.CxLowInt

-- W544: sliding windows and the counting inequality (Selberg C2)
import TDLean.Constructive.CxCount

-- W543: a gap between int|Re g| and |int Re g| forces both signs; a good window contains a zero (Selberg C1)
import TDLean.Constructive.CxSignSplit

-- W545: the clamped grid, windows as sums of cells, AM-GM on windows (Selberg C3)
import TDLean.Constructive.CxWin

-- W546: pigeonhole over residue classes and a list of distinct zeros, one per good window (Selberg C4)
import TDLean.Constructive.CxZeroList

-- W547: the counting inequality for sliding windows of an integral (Selberg C5)
import TDLean.Constructive.CxCountMain

-- W548: F_K(t) as a function of t; its windows are averaged transforms; sign link (Selberg F1)
import TDLean.Constructive.CxFk

-- W549: shift bounds only for a,b <= N (the unrestricted hypothesis was unsatisfiable); grid sums vs integrals; Stirling at y near pi/2; sum of (n+1)^{-1/2} (Selberg F2)
import TDLean.Constructive.CxRSgrid

-- W550: H does not depend on the box; |H(u)| <= b_HD e^{-|Re u|/4} with b_HD box-free; bline box-free (Selberg Fx2-3)
import TDLean.Constructive.CxHbox

-- W551: the mean square with Selberg's saving near the origin: abstract inner region, unweighted dyadic blocks (Selberg Fx6)
import TDLean.Constructive.CxDgen
import TDLean.Constructive.CxDinner

-- W552: kernel box transfer and range truncation; Plancherel with an absolute constant 2e(408e^{1/4}+1) (Selberg F3-F4)
import TDLean.Constructive.CxPlanchS
import TDLean.Constructive.CxWire1

-- W553: window sums and second moment against Plancherel; sum_id with shifts bounded only for a,b <= N (Selberg F5)
import TDLean.Constructive.CxWire2

-- W554: the pointwise chain from the truncated transform to Xi (Selberg F6)
import TDLean.Constructive.CxWire3

-- Selberg F7: low_pt' and the sign link from the chain
import TDLean.Constructive.CxWire4

-- Selberg F8: mollifier coefficient bounds, pair exponents, height parameter
import TDLean.Constructive.CxMolBd

-- Selberg F9: from the counting inequality to a list of distinct zeros
import TDLean.Constructive.CxCountZ

-- Selberg F10: the sign link for F_K
import TDLean.Constructive.CxWire5

-- Selberg F11: lower bound for the integral of |Re F_K|
import TDLean.Constructive.CxLowFK

-- Selberg F12: second moments of F_K from small-box mean squares
import TDLean.Constructive.CxWire6

-- Selberg F13: the count of zeros conditional on the numerics
import TDLean.Constructive.CxSelCond

-- Selberg G1: Q2K instantiated
import TDLean.Constructive.CxQ2Inst

-- Selberg G2: PK instantiated
import TDLean.Constructive.CxPKInst

-- W564: quartic theta remainder and weighted third-order midpoint rule
import TDLean.Constructive.CxMidpoint3
import TDLean.Constructive.CxThetaQuart

-- W565: RH up to height 22.5 -- quartic error certificate, third theta centre, second zero
import TDLean.Constructive.CxRH22
import TDLean.Constructive.CxRH29
import TDLean.Constructive.CxXi22Zero
import TDLean.Constructive.CxXi25Zero
import TDLean.Constructive.CxXiBox2
import TDLean.Constructive.CxXiBox3
import TDLean.Constructive.CxXiCert2
import TDLean.Constructive.CxXiCert3
import TDLean.Constructive.CxXiLine2
import TDLean.Constructive.CxXiLine3

-- W566: RH up to height 29.25 -- 2000-piece grid, split theta-tail bound, fourth theta centre, third zero

-- W567: the sharp Euler–Maclaurin remainder
import TDLean.Constructive.CxEMTay

-- W568: the Stirling remainder, sharply
import TDLean.Constructive.CxStirSharp

-- W569: Stirling's series for every w
import TDLean.Constructive.CxStirAll

-- W570: the phase of the Gamma factor on the critical line
import TDLean.Constructive.CxStirPhase

-- W571: a kernel certificate for zeta(1/2 + it)
import TDLean.Constructive.CxZetaBox
import TDLean.Constructive.CxZetaCert
import TDLean.Constructive.CxZetaHalf30

-- W572: a kernel certificate for the phase B(t)
import TDLean.Constructive.CxPhaseCert
import TDLean.Constructive.CxPhaseHalf30

-- W573: the sign of Xi(t) from the certificates; the sixth zero
import TDLean.Constructive.CxPhaseHalf31
import TDLean.Constructive.CxZSign
import TDLean.Constructive.CxZetaHalf31
import TDLean.Constructive.CxZetaZero30

-- W574: ten zeros on the critical line below 50
import TDLean.Constructive.CxPhaseHalf14
import TDLean.Constructive.CxPhaseHalf15
import TDLean.Constructive.CxPhaseHalf21
import TDLean.Constructive.CxPhaseHalf22
import TDLean.Constructive.CxPhaseHalf25
import TDLean.Constructive.CxPhaseHalf26
import TDLean.Constructive.CxPhaseHalf32
import TDLean.Constructive.CxPhaseHalf33
import TDLean.Constructive.CxPhaseHalf37
import TDLean.Constructive.CxPhaseHalf38
import TDLean.Constructive.CxPhaseHalf40
import TDLean.Constructive.CxPhaseHalf41
import TDLean.Constructive.CxPhaseHalf43
import TDLean.Constructive.CxPhaseHalf44
import TDLean.Constructive.CxPhaseHalf47
import TDLean.Constructive.CxPhaseHalf485
import TDLean.Constructive.CxPhaseHalf49
import TDLean.Constructive.CxPhaseHalf50
import TDLean.Constructive.CxZeroList50
import TDLean.Constructive.CxZetaHalf14
import TDLean.Constructive.CxZetaHalf15
import TDLean.Constructive.CxZetaHalf21
import TDLean.Constructive.CxZetaHalf22
import TDLean.Constructive.CxZetaHalf25
import TDLean.Constructive.CxZetaHalf26
import TDLean.Constructive.CxZetaHalf32
import TDLean.Constructive.CxZetaHalf33
import TDLean.Constructive.CxZetaHalf37
import TDLean.Constructive.CxZetaHalf38
import TDLean.Constructive.CxZetaHalf40
import TDLean.Constructive.CxZetaHalf41
import TDLean.Constructive.CxZetaHalf43
import TDLean.Constructive.CxZetaHalf44
import TDLean.Constructive.CxZetaHalf47
import TDLean.Constructive.CxZetaHalf485
import TDLean.Constructive.CxZetaHalf49
import TDLean.Constructive.CxZetaHalf50

-- W575: Backlund's condition at height 51.5 (Re zeta ≥ 1/2 on sigma in [1/2,2])
import TDLean.Constructive.CxPhaseHalf515
import TDLean.Constructive.CxZetaSeg
import TDLean.Constructive.CxZetaSeg515
import TDLean.Constructive.CxZetaSeg515P0
import TDLean.Constructive.CxZetaSeg515P1
import TDLean.Constructive.CxZetaSeg515P10
import TDLean.Constructive.CxZetaSeg515P11
import TDLean.Constructive.CxZetaSeg515P12
import TDLean.Constructive.CxZetaSeg515P13
import TDLean.Constructive.CxZetaSeg515P14
import TDLean.Constructive.CxZetaSeg515P15
import TDLean.Constructive.CxZetaSeg515P16
import TDLean.Constructive.CxZetaSeg515P17
import TDLean.Constructive.CxZetaSeg515P18
import TDLean.Constructive.CxZetaSeg515P19
import TDLean.Constructive.CxZetaSeg515P2
import TDLean.Constructive.CxZetaSeg515P20
import TDLean.Constructive.CxZetaSeg515P21
import TDLean.Constructive.CxZetaSeg515P22
import TDLean.Constructive.CxZetaSeg515P23
import TDLean.Constructive.CxZetaSeg515P24
import TDLean.Constructive.CxZetaSeg515P25
import TDLean.Constructive.CxZetaSeg515P26
import TDLean.Constructive.CxZetaSeg515P27
import TDLean.Constructive.CxZetaSeg515P28
import TDLean.Constructive.CxZetaSeg515P29
import TDLean.Constructive.CxZetaSeg515P3
import TDLean.Constructive.CxZetaSeg515P30
import TDLean.Constructive.CxZetaSeg515P31
import TDLean.Constructive.CxZetaSeg515P32
import TDLean.Constructive.CxZetaSeg515P33
import TDLean.Constructive.CxZetaSeg515P34
import TDLean.Constructive.CxZetaSeg515P35
import TDLean.Constructive.CxZetaSeg515P36
import TDLean.Constructive.CxZetaSeg515P37
import TDLean.Constructive.CxZetaSeg515P38
import TDLean.Constructive.CxZetaSeg515P39
import TDLean.Constructive.CxZetaSeg515P4
import TDLean.Constructive.CxZetaSeg515P40
import TDLean.Constructive.CxZetaSeg515P5
import TDLean.Constructive.CxZetaSeg515P6
import TDLean.Constructive.CxZetaSeg515P7
import TDLean.Constructive.CxZetaSeg515P8
import TDLean.Constructive.CxZetaSeg515P9

-- W576: Backlund's exact count at height 51.5 (xiCount = 20, ten zeros of zeta below 51.5)
import TDLean.Constructive.CxCount515
import TDLean.Constructive.CxCountLog
import TDLean.Constructive.CxCountSides
import TDLean.Constructive.CxZetaHalf515

-- Constructive W577: the winding number is a natural number
import TDLean.Constructive.CxWindNonneg

-- Constructive W578: dividing by a linear factor at a zero
import TDLean.Constructive.CxDivZero

-- Constructive W579: the winding number of a linear factor, and dividing out a zero
import TDLean.Constructive.CxWindLin

-- Constructive W580: iterating the division, n apart zeros give winding number at least n
import TDLean.Constructive.CxWindIter

-- Constructive W581: the Riemann hypothesis up to height 51.5
import TDLean.Constructive.CxRH51
import TDLean.Constructive.CxZPtGen

-- Constructive W582: the zeros below height 51.5 are simple
import TDLean.Constructive.CxWindSimple

-- Constructive W583: the Riemann hypothesis up to height 100
import TDLean.Constructive.CxCount100
import TDLean.Constructive.CxRH100
import TDLean.Constructive.CxZeroList100
import TDLean.Constructive.CxCount200
import TDLean.Constructive.CxRH200
import TDLean.Constructive.CxZeroList200
import TDLean.Constructive.CxRSRotate
import TDLean.Constructive.CxRSTheta
import TDLean.Constructive.CxRSThetaHolo
import TDLean.Constructive.CxRSRot
import TDLean.Constructive.CxIdentThm
import TDLean.Constructive.CxThetaCFE
import TDLean.Constructive.CxThetaArc

-- Constructive W584: the Riemann hypothesis up to height 200

-- Constructive W585: Riemann–Siegel RS1, rotating a half-line integral

-- Constructive W585: Riemann–Siegel RS1–RS3a, the rotated representation of Λ₀

-- Constructive W586: Riemann–Siegel RS3b, the identity theorem and the theta functional equation on the arc

-- W587: Riemann–Siegel RS3c, the vertical piece converted (complex ring identities by rational evaluation, Ψ(conj u) = conj Ψ(u), the segment identity, Λ₀ = J + conj J' + E₁, Ξ in Riemann–Siegel form)
import TDLean.Constructive.CxCE
import TDLean.Constructive.CxRSVert
import TDLean.Constructive.CxRSGam
import TDLean.Constructive.CxRSGamRot
import TDLean.Constructive.CxRSSeries
import TDLean.Constructive.CxStirConst
import TDLean.Constructive.CxStirConst1000
import TDLean.Constructive.CxRSBox
import TDLean.Constructive.CxRSTerm
import TDLean.Constructive.CxRSTail
import TDLean.Constructive.CxRSDisk
import TDLean.Constructive.CxRSCert
import TDLean.Constructive.CxRSAngle
import TDLean.Constructive.CxRS1000
import TDLean.Constructive.CxRS9995
import TDLean.Constructive.CxRSZero1000

-- Riemann-Siegel RS4: incomplete-gamma integrals along the ray, the rotated Gamma integral, and the series form of Xi (W588)

-- Riemann-Siegel RS4c: the Stirling constant numerically and Re log Gamma on the critical line (W589)

-- Riemann-Siegel RS6a-b: box arithmetic for the certificate and the boxes of the terms (W590)

-- Riemann-Siegel RS6c: the tail of the series and the kernel certificate for the sign of Xi (W591)

-- Riemann-Siegel RS7: Euclidean disks with checkpointed segments, cos decreasing on [0, 2], and the first instance Xi(1000.5) <= 0 (W592)

-- Riemann-Siegel RS8: the certificate at t = 999.5 and the first zero of zeta certified at sqrt(t) cost (W593)

-- The Riemann-Siegel theta, Z = e^{i theta} zeta, Gram points, and the Gram point g_647 (W594)
import TDLean.Constructive.CxGram647
import TDLean.Constructive.CxThetaRS

-- Towards Turing's method: sign brackets and the discrete Turing lemma (W595)
import TDLean.Constructive.CxTuring
import TDLean.Constructive.CxZeroBrackets

-- The weighted winding integral: Littlewood's lemma in contour form (W596)
import TDLean.Constructive.CxWindMoment

-- The Riemann-Siegel certificate at height 10^4: Xi(10000.5) <= 0 (W597)
import TDLean.Constructive.CxRS10000

-- Monotonicity of the real integral (W598)
import TDLean.Constructive.CxIntMono

-- Two-sided mean value comparison, chord inequality and trapezoid bound (W599)
import TDLean.Constructive.CxMeanValue2
import TDLean.Constructive.CxTrapezoid

-- The derivative, monotonicity and trapezoid bound of the elementary theta (W600)
import TDLean.Constructive.CxThetaDeriv

-- theta = theta0R + Im rho at rational heights and the Gram-interval estimate (W601)
import TDLean.Constructive.CxThetaLink

-- The second derivative on inner rectangles and the vanishing first moment of a zero-free function (W602)
import TDLean.Constructive.CxDeriv2
import TDLean.Constructive.CxMomentZero

-- The minimum modulus of a polynomial with no roots inside a rectangle (W603)
import TDLean.Constructive.CxMinModPoly

-- Winding number zero gives a uniform lower bound on the rectangle (W604)
import TDLean.Constructive.CxWindZeroLow

-- The exact first moment of the zeros (W605)
import TDLean.Constructive.CxMomentExact

-- Derivatives at the rational points of an interval (W606)
import TDLean.Constructive.CxDerivIQ

-- log |F| along a horizontal side and its derivative (W607)
import TDLean.Constructive.CxSideLog

-- Integration by parts along a horizontal side (W608)
import TDLean.Constructive.CxSideIBP

-- The real part of the first moment along a horizontal side (W609)
import TDLean.Constructive.CxSideRe

-- log |F| along a vertical side (W610)
import TDLean.Constructive.CxSideV

-- The logarithm on the log scale (W611)
import TDLean.Constructive.CxLogScale

-- The integral of log|zeta| on the lines of zC_line (W612)
import TDLean.Constructive.CxZetaLogInt

-- The integral of log|zeta| is O(log T) with one constant (W613)
import TDLean.Constructive.CxZetaLogBd

-- Littlewood lemma in first-moment form (W614)
import TDLean.Constructive.CxSideVRe

-- The first moment of xi on a rectangle symmetric about the critical line (W615)
import TDLean.Constructive.CxXiFirst

-- The first moment of xi folded onto the right half (W616)
import TDLean.Constructive.CxXiHalf

-- The Gamma factor of xi as a holomorphic function on a rectangle (W617)
import TDLean.Constructive.CxGamFac

-- The Gamma factor of xi bounded below above height 2 (W618)
import TDLean.Constructive.CxGFLow

-- The first moment of the Gamma factor vanishes on the right half (W619)
import TDLean.Constructive.CxGamMom

-- xi = G zeta(2w) pointwise and the log split (W620)
import TDLean.Constructive.CxXiSplit

-- zeta exponentially close to one far right (W621)
import TDLean.Constructive.CxZetaExp

-- the argument of zeta on the right edge is exponentially small (W622)
import TDLean.Constructive.CxArgSmall

-- from interval integrals to a derivative and the weighted bound (W623)
import TDLean.Constructive.CxIntDeriv

-- the right side for the Gamma factor and xi minus G as delta log zeta (W624)
import TDLean.Constructive.CxGamRight

-- the weighted right side of the rectangle is O(2^-n) (W625)
import TDLean.Constructive.CxRgtWeight

-- G = K e^L everywhere and the Gamma factor along the critical line (W626)
import TDLean.Constructive.CxGamLeft

-- the Gamma factor critical line side by parts (W627)
import TDLean.Constructive.CxThetaIBP

-- the zero count from the top right side alone (W628)
import TDLean.Constructive.CxCountSym

-- log zeta on a horizontal side of the rectangle (W629)
import TDLean.Constructive.CxSideZLog

-- the Gamma factor along a horizontal side (W630)
import TDLean.Constructive.CxGamSideH

-- two facts about the Stirling logarithm (W631)
import TDLean.Constructive.CxLxiFacts

-- the folded right side and the zero count of the box below (W632)
import TDLean.Constructive.CxRgtFold

-- the side split with side-local hypotheses (W633)
import TDLean.Constructive.CxSideSplitL

-- the algebra of the Turing bound in moment form (W634)
import TDLean.Constructive.CxTuringAlg
import TDLean.Constructive.CxGamBot
import TDLean.Constructive.CxTuringInst
import TDLean.Constructive.CxRgtWeightL
import TDLean.Constructive.CxSideZeta
import TDLean.Constructive.CxTuringBound
import TDLean.Constructive.CxTuringList
import TDLean.Constructive.CxThetaBridge
import TDLean.Constructive.CxPolyMoment
import TDLean.Constructive.CxDerivClose
import TDLean.Constructive.CxMomSand
import TDLean.Constructive.CxMomPartial
import TDLean.Constructive.CxTuringPartial
import TDLean.Constructive.CxTuringCert
import TDLean.Constructive.CxTuringUC
import TDLean.Constructive.CxTuringLogT
import TDLean.Constructive.CxTuringDom
import TDLean.Constructive.CxTuringGam
import TDLean.Constructive.CxTuringFar
import TDLean.Constructive.CxTuringAt
import TDLean.Constructive.CxZetaFarDecay
import TDLean.Constructive.CxTuringDec
import TDLean.Constructive.CxBlaschkeLow
import TDLean.Constructive.CxZetaJensenB
import TDLean.Constructive.CxQuadEnc
import TDLean.Constructive.CxTuringNum
import TDLean.Constructive.CxXiLowWide
import TDLean.Constructive.CxZetaSeg100xP0
import TDLean.Constructive.CxZetaSeg100x
import TDLean.Constructive.CxZetaSeg200xP0
import TDLean.Constructive.CxZetaSeg200x
import TDLean.Constructive.CxTuringZRe
import TDLean.Constructive.CxSideQuad
import TDLean.Constructive.CxSide100
import TDLean.Constructive.CxSide200
import TDLean.Constructive.CxTuringFarN
import TDLean.Constructive.CxSideFarNum
import TDLean.Constructive.CxZetaSeg100fP0
import TDLean.Constructive.CxZetaSeg100fP1
import TDLean.Constructive.CxZetaSeg100fP2
import TDLean.Constructive.CxZetaSeg100fP3
import TDLean.Constructive.CxZetaSeg100fP4
import TDLean.Constructive.CxZetaSeg100fP5
import TDLean.Constructive.CxZetaSeg100fP6
import TDLean.Constructive.CxZetaSeg100fP7
import TDLean.Constructive.CxZetaSeg100fP8
import TDLean.Constructive.CxZetaSeg100fP9
import TDLean.Constructive.CxZetaSeg200fP0
import TDLean.Constructive.CxZetaSeg200fP1
import TDLean.Constructive.CxZetaSeg200fP2
import TDLean.Constructive.CxZetaSeg200fP3
import TDLean.Constructive.CxZetaSeg200fP4
import TDLean.Constructive.CxZetaSeg200fP5
import TDLean.Constructive.CxZetaSeg200fP6
import TDLean.Constructive.CxZetaSeg200fP7
import TDLean.Constructive.CxZetaSeg200fP8
import TDLean.Constructive.CxZetaSeg200fP9
import TDLean.Constructive.CxFar100
import TDLean.Constructive.CxFar200
import TDLean.Constructive.CxThetaInt
import TDLean.Constructive.CxTheta100
import TDLean.Constructive.CxZeroT100
import TDLean.Constructive.CxTuring100
import TDLean.Constructive.CxLogIntBd
import TDLean.Constructive.CxNearFar
import TDLean.Constructive.CxNearInt
import TDLean.Constructive.CxNearFac
import TDLean.Constructive.CxEMBits
import TDLean.Constructive.CxMaxPrinc4
import TDLean.Constructive.CxEMHolo
import TDLean.Constructive.CxWeier
import TDLean.Constructive.CxZetaEHolo
import TDLean.Constructive.CxZetaEHoloR
import TDLean.Constructive.CxFELeft
import TDLean.Constructive.CxGamRealLow
import TDLean.Constructive.CxFELeftBd
import TDLean.Constructive.CxFELeftT
import TDLean.Constructive.CxStirRatio
import TDLean.Constructive.CxFELeftS
import TDLean.Constructive.CxFELeftT2
import TDLean.Constructive.CxZetaJensen
import TDLean.Constructive.CxZetaLogJ

-- Factor wave 20: the Redheffer determinant is the Mertens function, with no axioms (no Classical.choice, no propext, no Quot.sound)
import TDLean.Factor.PureRedheffer

-- the Redheffer determinant in the Constructive tower: det R_N = M(N) over the integers, its unconditional bound, and RH as a growth bound on the determinant (a reformulation)
import TDLean.Constructive.CxRedheffer

-- W1330: Dirichlet series with coefficient data continued by Abel summation (lchL, lch_abel, lchL_eq); Move 21 L-function layer
import TDLean.Constructive.CxLchDef

-- W1331: L(s, a) for periodic coefficient data on Re s > 0 (lch_per_psb, lchL0, lchP, lchP_eq); Move 21 L-function layer
import TDLean.Constructive.CxLchPer

-- W1332: partial-sum approximation and polynomial growth in the strip (lch_approx, lch_grow); Move 21 L-function layer
import TDLean.Constructive.CxLchGrow

-- W1333: the Euler product for completely multiplicative coefficient data with a rate (lch_euler), and L(s, a) apart from 0 on Re s > 1 (lch_lower); Move 21 L-function layer
import TDLean.Constructive.CxLchEuler

-- W1334: Dirichlet characters as data (LchChar, chZ_char, instances mod 3, 4, 5, 7, 8); L(s, chi) on Re s > 0 meets its Euler product (lchChar_euler, lchChar_lower); Move 21 L-function layer
import TDLean.Constructive.CxLchChar

-- W1335: twisted Poisson part 1, the twisted double sums S^a_M within 8K of M W_a (twS_close'); Move 21 L-function layer
import TDLean.Constructive.CxTwP1

-- W1336: twisted Poisson part 2, periodizations are periodic (perH_per), the shifted Gaussian periodization and its Fourier coefficients (coefS, int_FKS); Move 21 L-function layer
import TDLean.Constructive.CxTwP2

-- W1337: twisted Poisson summation for the Gaussian, sum e^{-pi x (n+a)^2} = A sum e(ma) e^{-pi m^2/x} (poissonT); Move 21 L-function layer
import TDLean.Constructive.CxTwP3

-- W1338: Gauss sums of separable character tables, G(m) = v(m mod q) tau (gauss_table), instances mod 5 and 8 by decide; Move 21 L-function layer
import TDLean.Constructive.CxGaussSum

-- W1339: regrouping a dominated series by residue classes (dLim_regroup); Move 21 L-function layer
import TDLean.Constructive.CxRegroup

-- W1340: tools for character theta functions, rescaled Gaussians (gG_resR, gG_resL), finite sums of series (esum_dLim); Move 21 L-function layer
import TDLean.Constructive.CxThChi1

-- W1341: the theta transformation for an even character at rational x, theta_v = tau A theta*_v (theta_char; instances mod 5 and 8); Move 21 L-function layer
import TDLean.Constructive.CxThChi2

-- W1342: weighted Psi of a character, continuity (psiw_close), rational identity r Psi_w(r^2/N^2) = tau Psi_w(1/r^2) (theta_chi_rat); Move 21 L-function layer
import TDLean.Constructive.CxThChi3

-- W1343: theta transformation of an even character at real y, y Psi_w(y^2/N^2) = tau Psi_w(1/y^2) (theta_chi_real); Move 21 L-function layer
import TDLean.Constructive.CxThChi4

-- W1344: Mellin transform of a twisted theta series
import TDLean.Constructive.CxLMellin1

-- W1345: Half-line integrands at scale 1/N
import TDLean.Constructive.CxLMellin2

-- W1346: Folded Mellin transform of an even character
import TDLean.Constructive.CxLMellin3

-- W1347: Functional equation up to the root number
import TDLean.Constructive.CxLMellin4

-- W1348: Root number sign and functional equation of L(s,chi)
import TDLean.Constructive.CxLMellin5

-- W1349: Lambda(s,chi) is entire
import TDLean.Constructive.CxLMellin6

-- W1350: Gauss sign tau = +sqrt N for N = 5, 8
import TDLean.Constructive.CxLMellin7

-- W1351: Gaussian second-order Taylor bounds
import TDLean.Constructive.CxOddP1

-- W1352: shift derivative of the Gaussian periodization
import TDLean.Constructive.CxOddP2

-- W1353: shift derivative of the twisted theta side
import TDLean.Constructive.CxOddP3

-- W1354: odd twisted Poisson summation
import TDLean.Constructive.CxOddP4

-- W1355: odd theta function regrouped
import TDLean.Constructive.CxOddT1

-- W1356: theta transformation for odd characters
import TDLean.Constructive.CxOddT2

-- W1357: weighted odd Psi_1, continuity, rational odd theta in Psi_1 form
import TDLean.Constructive.CxOddR1

-- W1358: odd theta transformation at real points
import TDLean.Constructive.CxOddR2

-- W1359: Mellin transform of a weighted twisted theta series
import TDLean.Constructive.CxOddM1

-- W1360: half-line integrands of the weighted twisted theta series
import TDLean.Constructive.CxOddM2

-- W1361: folded Mellin transform of an odd character
import TDLean.Constructive.CxOddM3

-- W1362: functional equation and Gauss sign for odd characters mod 3, 4
import TDLean.Constructive.CxOddM4

-- W1363: Lambda(s, chi) entire for odd real characters
import TDLean.Constructive.CxOddH

-- W1364: Lambda(s, chi) as entire data and the weighted argument principle for it
import TDLean.Constructive.CxLExpl1

-- W1365: the functional equation of Lambda'/Lambda for real characters
import TDLean.Constructive.CxLExpl2

-- W1366: the twisted von Mangoldt series, (chi Lambda) * chi = chi log
import TDLean.Constructive.CxLExpl3

-- W1367: L'(s, chi) as a Dirichlet series and -L'/L = sum chi Lambda n^-s
import TDLean.Constructive.CxLExpl4

-- W1368: Lambda'/Lambda = log(N/pi) + psi(w) - 2 sum chi Lambda n^-2w on the right half-plane
import TDLean.Constructive.CxLExpl5

-- W1369: the right-edge formula for Lambda'/Lambda without apartness hypotheses
import TDLean.Constructive.CxLExpl6

-- W1370: the right-edge formula for an odd real character
import TDLean.Constructive.CxLExpl7

-- W1371: the symmetry of the explicit-formula contour for L(s, chi)
import TDLean.Constructive.CxLExpl8

-- W1372: the kernel integrand on the right edge in arithmetic form
import TDLean.Constructive.CxLExpl9

-- W1373: the contour symmetry for odd real characters
import TDLean.Constructive.CxLExpl10

-- W1374: a lower bound along a whole line for any holomorphic function
import TDLean.Constructive.CxGoodLine1

-- W1375: a good line for the model of any holomorphic function
import TDLean.Constructive.CxGoodLine2

-- W1376: good lines for any holomorphic function: |G| >= 1/A and G'/G bounded
import TDLean.Constructive.CxGoodLine3

-- W1377: stretched entire functions and good lines for entire data
import TDLean.Constructive.CxGoodLine4

-- W1378: good lines for Lambda(s, chi)
import TDLean.Constructive.CxGoodLine5

-- Explicit formula on one symmetric rectangle
import TDLean.Constructive.CxLExpl11

-- Uniform lower bound for Lambda on the edges
import TDLean.Constructive.CxLExpl12

-- Top edge from bottom edge
import TDLean.Constructive.CxLExpl13

-- Good-line window on the bottom edge
import TDLean.Constructive.CxLExpl14

-- Explicit formula with a good bottom edge
import TDLean.Constructive.CxLExpl15

-- Bottom edge of the explicit formula bounded
import TDLean.Constructive.CxLExpl16

-- Right edge of the explicit formula split
import TDLean.Constructive.CxLExpl17

-- Right edge as a series of integrals
import TDLean.Constructive.CxLExpl18

-- W1387: the explicit formula with the arithmetic right edge and explicit errors
import TDLean.Constructive.CxLExpl19

-- W1388: a Gaussian test function for the explicit formula
import TDLean.Constructive.CxLExpl20

-- W1389: the explicit formula with the Gaussian test function
import TDLean.Constructive.CxLExpl21

-- W1390: the explicit formula in contour form, with no zero list
import TDLean.Constructive.CxLExpl22

-- W1391: the explicit formula for an abstract system
import TDLean.Constructive.CxLExpl23

-- W1392: generalized primes satisfy the Euler-product inputs
import TDLean.Constructive.CxBeurling

-- W1393: evenly spaced generalized integers continue zeta past Re w = 1
import TDLean.Constructive.CxBeurlingInt

-- W1394: Euler factor, finite Euler product, a non-integer evenly spaced system
import TDLean.Constructive.CxBeurlingLink

-- W1395: infinite Euler product, sum over generated integers
import TDLean.Constructive.CxBeurlingLim

-- W1396: regular primes give a zero-free continuation
import TDLean.Constructive.CxBeurlingNice

-- W1397: Lambda(s, chi) real on the critical line, line function
import TDLean.Constructive.CxLamLine

-- W1398: truncating the theta integral of Lambda mod 5
import TDLean.Constructive.CxLamTrunc

-- W1399: certified zeros of L(s, chi_5) on the critical line
import TDLean.Constructive.CxLamEval
import TDLean.Constructive.CxLamCert

-- W1400: the theta integral of Lambda(s, chi_5) for Re w <= 1, certified
import TDLean.Constructive.CxLamCertK

-- W1401: Lambda(s, chi_5) as a polynomial on discs, and half-plane tiles
import TDLean.Constructive.CxLamPoly

-- W1402: the winding integral from half-plane pieces, counted in quarter turns
import TDLean.Constructive.CxWindLoop

-- W1403: every zero of L(s, chi_5) with |Im s| <= 16.75 is on the critical line, eight in all
import TDLean.Constructive.CxLamCount
import TDLean.Constructive.CxLamMom
import TDLean.Constructive.CxLamSym
import TDLean.Constructive.CxLamTab
import TDLean.Constructive.CxLamTiles

-- TypeSys W1: System F consistent and Type:Type inconsistent, in one set of PTS rules
import TDLean.TypeSys.Church
import TDLean.TypeSys.Hurkens
import TDLean.TypeSys.Pts
import TDLean.TypeSys.SystemF

-- W1404: the explicit formula for L(s, chi_5) over all its zeros up to height 16.75
import TDLean.Constructive.CxLamExpl5

-- W1405: the bottom edge of the explicit formula for L(s, chi_5) bounded by 1e-80
import TDLean.Constructive.CxLamBot5

-- TypeSys W2: definitions are conservative, and a library grown by a sound kernel is sound
import TDLean.TypeSys.Defs
import TDLean.TypeSys.Library

-- TypeSys W3a: numbers, counting and order from the types of System F
import TDLean.TypeSys.Numerals

-- TypeSys W3b: canonicity for Nat in System F
import TDLean.TypeSys.Canon

-- TypeSys W4: exact canonicity with eta
import TDLean.TypeSys.Eta

-- TypeSys W5a: subject reduction
import TDLean.TypeSys.Subred

-- TypeSys W5b: strong normalisation of System F
import TDLean.TypeSys.Sn

-- TypeSys W6: internal induction (Frege numbers in lambda P2)
import TDLean.TypeSys.Frege
import TDLean.TypeSys.LamP2

-- TypeSys W7: strong normalisation of lambda P2, subject reduction for every PTS, and lambda P2 does not prove 0 = 1
import TDLean.TypeSys.Leibniz
import TDLean.TypeSys.SnP2

-- TypeSys W8: a primitive Nat with a dependent recursor in lambda P2; induction internal for every number, and the system consistent
import TDLean.TypeSys.NatCons
import TDLean.TypeSys.NatInd
import TDLean.TypeSys.NatSyn
import TDLean.TypeSys.NatTy

-- TypeSys W9: strong normalisation, subject reduction and canonicity for lambda P2 with nat
import TDLean.TypeSys.NatCanon
import TDLean.TypeSys.NatSn
import TDLean.TypeSys.NatSubred

-- TypeSys W10: large elimination for nat, a realizability model, and 0 = 1 refuted inside and outside
import TDLean.TypeSys.LargeInd
import TDLean.TypeSys.LargeModel
import TDLean.TypeSys.LargeShape
import TDLean.TypeSys.LargeSyn
import TDLean.TypeSys.LargeTy
import TDLean.TypeSys.NatEmb

-- TypeSys W11: certified primes
import TDLean.TypeSys.PrimeCert

-- Spectral wave 3.14a: critical-line zeros (FirstZero ... ZeroCountSandwich)
import TDLean.Audit.SpectralZerosMathlib
import TDLean.Spectral.FirstZero
import TDLean.Spectral.FirstZeroT16
import TDLean.Spectral.FourthZero
import TDLean.Spectral.NineZeros
import TDLean.Spectral.SecondZero
import TDLean.Spectral.SecondZeroT22
import TDLean.Spectral.ThirdZero
import TDLean.Spectral.ThirdZeroT26
import TDLean.Spectral.ZeroCountSandwich
import TDLean.Spectral.ZfunSigns

-- Spectral wave 3.14a, wave 2: chk16 kernel-checked, msum16_b unconditional, Ncount_50_ge_9
import TDLean.Spectral.FirstZeroChk16Tbl
import TDLean.Spectral.FirstZeroChk16S0
import TDLean.Spectral.FirstZeroChk16S1
import TDLean.Spectral.FirstZeroChk16S2
import TDLean.Spectral.FirstZeroChk16S3
import TDLean.Spectral.FirstZeroChk16S4
import TDLean.Spectral.FirstZeroChk16S5
import TDLean.Spectral.FirstZeroChk16S6
import TDLean.Spectral.FirstZeroChk16S7
import TDLean.Spectral.FirstZeroChk16S8
import TDLean.Spectral.FirstZeroChk16S9
import TDLean.Spectral.FirstZeroChk16S10
import TDLean.Spectral.FirstZeroChk16S11
import TDLean.Spectral.FirstZeroChk16S12
import TDLean.Spectral.FirstZeroChk16S13
import TDLean.Spectral.FirstZeroChk16S14
import TDLean.Spectral.FirstZeroChk16S15
import TDLean.Spectral.FirstZeroChk16S16
import TDLean.Spectral.FirstZeroChk16S17
import TDLean.Spectral.FirstZeroChk16S18
import TDLean.Spectral.FirstZeroChk16S19
import TDLean.Spectral.FirstZeroChk16S20
import TDLean.Spectral.FirstZeroChk16S21
import TDLean.Spectral.FirstZeroChk16S22
import TDLean.Spectral.FirstZeroChk16S23
import TDLean.Spectral.FirstZeroChk16Full
import TDLean.Spectral.XiCountData50

-- Choice-free Nat.log / Nat.sqrt (Core.NatLogSqrt)
import TDLean.Core.NatLogSqrt
-- Choice-free enumerations, pigeonhole and CRT (step 3, A2)
import TDLean.Core.ListDecideFun
import TDLean.Core.PigeonholeChoiceFree
import TDLean.NumberTheory.CRTChoiceFree

import TDLean.Audit
import TDLean.Audit.SpectralWave18
import TDLean.Audit.SpectralWave19
import TDLean.Audit.SpectralWave20
import TDLean.Audit.SpectralWave21
import TDLean.Audit.SpectralWave22
import TDLean.Audit.SpectralWave23
import TDLean.Audit.SpectralWave24
import TDLean.Audit.SpectralWave25
import TDLean.Audit.SpectralWave26
import TDLean.Audit.SpectralWave27
import TDLean.Audit.SpectralWave28
import TDLean.Audit.SpectralWave29
import TDLean.Audit.SpectralWave30
import TDLean.Audit.SpectralWave31
import TDLean.Audit.SpectralWave32
import TDLean.Audit.SpectralWave33
import TDLean.Audit.SpectralWave34
import TDLean.Audit.SpectralWave35
import TDLean.Audit.SpectralWave36
import TDLean.Audit.SpectralWave37
import TDLean.Audit.SpectralWave38
import TDLean.Audit.SpectralWave39
import TDLean.Audit.SpectralWave40
import TDLean.Audit.SpectralWave41
import TDLean.Audit.SpectralWave42
import TDLean.Audit.SpectralWave43
import TDLean.Audit.SpectralWave44
import TDLean.Audit.SpectralWave45
import TDLean.Audit.SpectralWave46
import TDLean.Audit.SpectralWave47
import TDLean.Audit.SymbolsWave1
import TDLean.Audit.SpectralWave48
import TDLean.Audit.SpectralXiWave1
import TDLean.Audit.NumberTheoryWave2
import TDLean.NumberTheory.CoqCover1
import TDLean.NumberTheory.CoqCover2
import TDLean.NumberTheory.CoqCover3
import TDLean.NumberTheory.CoqCover4
import TDLean.Audit.NumberTheoryCover1
import TDLean.Audit.NumberTheoryCover2
import TDLean.Audit.NumberTheoryCover3
import TDLean.Audit.NumberTheoryCover4
import TDLean.AIML.CoqCover1
import TDLean.AIML.CoqCover2
import TDLean.Biology.CoqCover1
import TDLean.Spectral.CoqCover1
import TDLean.Experiments.CoqCover1
import TDLean.Cascade.CoqCover1
import TDLean.Audit.AIMLCover1
import TDLean.Audit.AIMLCover2
import TDLean.Audit.BiologyCover1
import TDLean.Audit.SpectralCover1
import TDLean.Audit.ExperimentsCover1
import TDLean.Audit.CascadeCover1
import TDLean.Audit.PackagesWave1
import TDLean.Audit.CategoryWave1
import TDLean.Audit.SymbolsWave3
import TDLean.Audit.CoreWave1
import TDLean.Audit.CoreWave2
import TDLean.Audit.CoreWave3
import TDLean.Audit.CoreWave4
import TDLean.Audit.CoreWave5
import TDLean.Audit.ConstructiveWave1
import TDLean.Audit.ConstructiveWave2
import TDLean.Audit.ConstructiveWave3
import TDLean.Audit.ConstructiveWave4
import TDLean.Audit.ConstructiveWave5
import TDLean.Audit.ConstructiveWave6
import TDLean.Audit.ConstructiveWave7
import TDLean.Audit.ConstructiveWave8
import TDLean.Audit.ConstructiveWave9
import TDLean.Audit.ConstructiveWave10
import TDLean.Audit.ConstructiveWave11
import TDLean.Audit.ConstructiveWave12
import TDLean.Audit.ConstructiveWave13
import TDLean.Audit.ConstructiveWave14
import TDLean.Audit.ConstructiveWave15
import TDLean.Audit.ConstructiveWave16
import TDLean.Audit.ConstructiveWave17
import TDLean.Audit.ConstructiveWave18
import TDLean.Audit.ConstructiveWave19
import TDLean.Audit.ConstructiveWave20
import TDLean.Audit.ConstructiveWave21
import TDLean.Audit.ConstructiveWave22
import TDLean.Audit.ConstructiveWave23
import TDLean.Audit.ConstructiveWave24
import TDLean.Audit.ConstructiveWave25
import TDLean.Audit.ConstructiveWave26
import TDLean.Audit.ConstructiveWave27
import TDLean.Audit.ConstructiveWave28
import TDLean.Audit.ConstructiveWave29
import TDLean.Audit.ConstructiveWave30
import TDLean.Audit.ConstructiveWave31
import TDLean.Audit.ConstructiveWave32
import TDLean.Audit.ConstructiveWave33
import TDLean.Audit.ConstructiveWave34
import TDLean.Audit.ConstructiveWave35
import TDLean.Audit.ConstructiveWave36
import TDLean.Audit.ConstructiveWave37
import TDLean.Audit.ConstructiveWave38
import TDLean.Audit.ConstructiveWave39
import TDLean.Audit.ConstructiveWave40
import TDLean.Audit.ConstructiveWave41
import TDLean.Audit.ConstructiveWave42
import TDLean.Audit.ConstructiveWave43
import TDLean.Audit.ConstructiveWave44
import TDLean.Audit.ConstructiveWave45
import TDLean.Audit.ConstructiveWave46
import TDLean.Audit.ConstructiveWave47
import TDLean.Audit.ConstructiveWave48
import TDLean.Audit.ConstructiveWave49
import TDLean.Audit.ConstructiveWave50
import TDLean.Audit.ConstructiveWave51
import TDLean.Audit.ConstructiveWave52
import TDLean.Audit.ConstructiveWave53
import TDLean.Audit.ConstructiveWave54
import TDLean.Audit.ConstructiveWave55
import TDLean.Audit.ConstructiveWave56
import TDLean.Audit.ConstructiveWave57
import TDLean.Audit.ConstructiveWave58
import TDLean.Audit.ConstructiveWave59
import TDLean.Audit.ConstructiveWave60
import TDLean.Audit.ConstructiveWave61
import TDLean.Audit.ConstructiveWave62
import TDLean.Audit.ConstructiveWave63
import TDLean.Audit.ConstructiveWave64
import TDLean.Audit.ConstructiveWave65
import TDLean.Audit.ConstructiveWave66
import TDLean.Audit.ConstructiveWave67
import TDLean.Audit.ConstructiveWave68
import TDLean.Audit.ConstructiveWave69
import TDLean.Audit.ConstructiveWave70
import TDLean.Audit.ConstructiveWave71
import TDLean.Audit.ConstructiveWave72
import TDLean.Audit.ConstructiveWave73
import TDLean.Audit.ConstructiveWave74
import TDLean.Audit.ConstructiveWave75
import TDLean.Audit.ConstructiveWave76
import TDLean.Audit.ConstructiveWave77
import TDLean.Audit.ConstructiveWave78
import TDLean.Audit.ConstructiveWave79
import TDLean.Audit.ConstructiveWave80
import TDLean.Audit.ConstructiveWave81
import TDLean.Audit.ConstructiveWave82
import TDLean.Audit.ConstructiveWave83
import TDLean.Audit.ConstructiveWave84
import TDLean.Audit.ConstructiveWave85
import TDLean.Audit.ConstructiveWave86
import TDLean.Audit.ConstructiveWave87
import TDLean.Audit.ConstructiveWave88
import TDLean.Audit.ConstructiveWave89
import TDLean.Audit.ConstructiveWave90
import TDLean.Audit.ConstructiveWave91
import TDLean.Audit.ConstructiveWave92
import TDLean.Audit.ConstructiveWave93
import TDLean.Audit.ConstructiveWave94
import TDLean.Audit.ConstructiveWave95
import TDLean.Audit.ConstructiveWave96
import TDLean.Audit.ConstructiveWave97
import TDLean.Audit.ConstructiveWave98
import TDLean.Audit.ConstructiveWave99
import TDLean.Audit.ConstructiveWave100
import TDLean.Audit.ConstructiveWave101
import TDLean.Audit.ConstructiveWave102
import TDLean.Audit.ConstructiveWave103
import TDLean.Audit.ConstructiveWave104
import TDLean.Audit.ConstructiveWave105
import TDLean.Audit.ConstructiveWave106
import TDLean.Audit.ConstructiveWave107
import TDLean.Audit.ConstructiveWave108
import TDLean.Audit.ConstructiveWave109
import TDLean.Audit.ConstructiveWave110
import TDLean.Audit.ConstructiveWave111
import TDLean.Audit.ConstructiveWave112
import TDLean.Audit.ConstructiveWave113
import TDLean.Audit.ConstructiveWave114
import TDLean.Audit.ConstructiveWave115
import TDLean.Audit.ConstructiveWave116
import TDLean.Audit.ConstructiveWave117
import TDLean.Audit.ConstructiveWave118
import TDLean.Audit.ConstructiveWave119
import TDLean.Audit.ConstructiveWave120
import TDLean.Audit.ConstructiveWave121
import TDLean.Audit.ConstructiveWave122
import TDLean.Audit.ConstructiveWave123
import TDLean.Audit.ConstructiveWave124
import TDLean.Audit.ConstructiveWave125
import TDLean.Audit.ConstructiveWave126
import TDLean.Audit.ConstructiveWave127
import TDLean.Audit.ConstructiveWave128
import TDLean.Audit.ConstructiveWave129
import TDLean.Audit.ConstructiveWave130
import TDLean.Audit.ConstructiveWave131
import TDLean.Audit.ConstructiveWave132
import TDLean.Audit.ConstructiveWave133
import TDLean.Audit.ConstructiveWave134
import TDLean.Audit.ConstructiveWave135
import TDLean.Audit.ConstructiveWave136
import TDLean.Audit.ConstructiveWave137
import TDLean.Audit.ConstructiveWave138
import TDLean.Audit.ConstructiveWave139
import TDLean.Audit.ConstructiveWave140
import TDLean.Audit.ConstructiveWave141
import TDLean.Audit.ConstructiveWave142
import TDLean.Audit.ConstructiveWave143
import TDLean.Audit.ConstructiveWave144
import TDLean.Audit.ConstructiveWave145
import TDLean.Audit.ConstructiveWave146
import TDLean.Audit.ConstructiveWave147
import TDLean.Audit.ConstructiveWave148
import TDLean.Audit.ConstructiveWave149
import TDLean.Audit.ConstructiveWave150
import TDLean.Audit.ConstructiveWave151
import TDLean.Audit.ConstructiveWave152
import TDLean.Audit.ConstructiveWave153
import TDLean.Audit.ConstructiveWave154
import TDLean.Audit.ConstructiveWave155
import TDLean.Audit.ConstructiveWave156
import TDLean.Audit.ConstructiveWave157
import TDLean.Audit.ConstructiveWave158
import TDLean.Audit.ConstructiveWave159
import TDLean.Audit.ConstructiveWave160
import TDLean.Audit.ConstructiveWave161
import TDLean.Audit.ConstructiveWave162
import TDLean.Audit.ConstructiveWave163
import TDLean.Audit.ConstructiveWave164
import TDLean.Audit.ConstructiveWave165
import TDLean.Audit.ConstructiveWave166
import TDLean.Audit.ConstructiveWave167
import TDLean.Audit.ConstructiveWave168
import TDLean.Audit.ConstructiveWave169
import TDLean.Audit.ConstructiveWave170
import TDLean.Audit.ConstructiveWave171
import TDLean.Audit.ConstructiveWave172
import TDLean.Audit.ConstructiveWave173
import TDLean.Audit.ConstructiveWave174
import TDLean.Audit.ConstructiveWave175
import TDLean.Audit.ConstructiveWave176
import TDLean.Audit.ConstructiveWave177
import TDLean.Audit.ConstructiveWave178
import TDLean.Audit.ConstructiveWave179
import TDLean.Audit.ConstructiveWave180
import TDLean.Audit.ConstructiveWave181
import TDLean.Audit.ConstructiveWave182
import TDLean.Audit.ConstructiveWave183
import TDLean.Audit.ConstructiveWave184
import TDLean.Audit.ConstructiveWave185
import TDLean.Audit.ConstructiveWave186
import TDLean.Audit.ConstructiveWave187
import TDLean.Audit.ConstructiveWave188
import TDLean.Audit.ConstructiveWave189
import TDLean.Audit.ConstructiveWave190
import TDLean.Audit.ConstructiveWave191
import TDLean.Audit.ConstructiveWave192
import TDLean.Audit.ConstructiveWave193
import TDLean.Audit.ConstructiveWave194
import TDLean.Audit.ConstructiveWave195
import TDLean.Audit.ConstructiveWave196
import TDLean.Audit.ConstructiveWave197
import TDLean.Audit.ConstructiveWave198
import TDLean.Audit.ConstructiveWave199
import TDLean.Audit.ConstructiveWave200
import TDLean.Audit.ConstructiveWave201
import TDLean.Audit.ConstructiveWave202
import TDLean.Audit.ConstructiveWave203
import TDLean.Audit.ConstructiveWave204
import TDLean.Audit.ConstructiveWave205
import TDLean.Audit.ConstructiveWave206
import TDLean.Audit.ConstructiveWave207
import TDLean.Audit.ConstructiveWave208
import TDLean.Audit.ConstructiveWave209
import TDLean.Audit.ConstructiveWave210
import TDLean.Audit.ConstructiveWave211
import TDLean.Audit.ConstructiveWave212
import TDLean.Audit.ConstructiveWave213
import TDLean.Audit.ConstructiveWave214
import TDLean.Audit.ConstructiveWave215
import TDLean.Audit.ConstructiveWave216
import TDLean.Audit.ConstructiveWave217
import TDLean.Audit.ConstructiveWave218
import TDLean.Audit.ConstructiveWave219
import TDLean.Audit.ConstructiveWave220
import TDLean.Audit.ConstructiveWave221
import TDLean.Audit.ConstructiveWave222
import TDLean.Audit.ConstructiveWave223
import TDLean.Audit.ConstructiveWave224
import TDLean.Audit.ConstructiveWave225
import TDLean.Audit.ConstructiveWave226
import TDLean.Audit.ConstructiveWave227
import TDLean.Audit.ConstructiveWave228
import TDLean.Audit.ConstructiveWave229
import TDLean.Audit.ConstructiveWave230
import TDLean.Audit.ConstructiveWave231
import TDLean.Audit.ConstructiveWave232
import TDLean.Audit.ConstructiveWave233
import TDLean.Audit.ConstructiveWave234
import TDLean.Audit.ConstructiveWave235
import TDLean.Audit.ConstructiveWave236
import TDLean.Audit.ConstructiveWave237
import TDLean.Audit.ConstructiveWave238
import TDLean.Audit.ConstructiveWave239
import TDLean.Audit.ConstructiveWave240
import TDLean.Audit.ConstructiveWave241
import TDLean.Audit.ConstructiveWave242
import TDLean.Audit.ConstructiveWave243
import TDLean.Audit.ConstructiveWave244
import TDLean.Audit.ConstructiveWave245
import TDLean.Audit.ConstructiveWave246
import TDLean.Audit.ConstructiveWave247
import TDLean.Audit.ConstructiveWave248
import TDLean.Audit.ConstructiveWave249
import TDLean.Audit.ConstructiveWave250
import TDLean.Audit.ConstructiveWave251
import TDLean.Audit.ConstructiveWave252
import TDLean.Audit.ConstructiveWave253
import TDLean.Audit.ConstructiveWave254
import TDLean.Audit.ConstructiveWave255
import TDLean.Audit.ConstructiveWave256
import TDLean.Audit.ConstructiveWave257
import TDLean.Audit.ConstructiveWave258
import TDLean.Audit.ConstructiveWave259
import TDLean.Audit.ConstructiveWave260
import TDLean.Audit.ConstructiveWave261
import TDLean.Audit.ConstructiveWave262
import TDLean.Audit.ConstructiveWave263
import TDLean.Audit.ConstructiveWave264
import TDLean.Audit.ConstructiveWave265
import TDLean.Audit.ConstructiveWave266
import TDLean.Audit.ConstructiveWave267
import TDLean.Audit.ConstructiveWave268
import TDLean.Audit.ConstructiveWave269
import TDLean.Audit.ConstructiveWave270
import TDLean.Audit.ConstructiveWave271
import TDLean.Audit.ConstructiveWave272
import TDLean.Audit.ConstructiveWave273
import TDLean.Audit.ConstructiveWave274
import TDLean.Audit.ConstructiveWave275
import TDLean.Audit.ConstructiveWave276
import TDLean.Audit.ConstructiveWave277
import TDLean.Audit.ConstructiveWave278
import TDLean.Audit.ConstructiveWave279
import TDLean.Audit.ConstructiveWave280
import TDLean.Audit.ConstructiveWave280b
import TDLean.Audit.ConstructiveWave280c
import TDLean.Audit.ConstructiveWave281
import TDLean.Audit.CoreWave6
import TDLean.Audit.CoreRing
import TDLean.Audit.FactorWave1
import TDLean.Audit.FactorWave2
import TDLean.Audit.FactorWave3
import TDLean.Audit.FactorWave4
import TDLean.Audit.FactorWave5
import TDLean.Audit.FactorWave6
import TDLean.Audit.FactorWave7
import TDLean.Audit.FactorWave8
import TDLean.Audit.FactorWave9
import TDLean.Audit.FactorWave10
import TDLean.Audit.FactorWave11
import TDLean.Audit.FactorWave12
import TDLean.Audit.FactorWave13
import TDLean.Audit.FactorWave14
import TDLean.Audit.FactorWave15
import TDLean.Audit.FactorWave16
import TDLean.Audit.FactorWave17
import TDLean.Audit.FactorWave18
import TDLean.Audit.FactorWave19
import TDLean.Audit.PureRealWave1
import TDLean.Audit.PureRealWave2
import TDLean.Audit.PureRealWave3
import TDLean.Audit.PureRealWave4
import TDLean.Audit.PureRealWave5
import TDLean.Audit.PureRealWave6
import TDLean.Audit.PureRealWave7
import TDLean.Audit.PureRealWave8
import TDLean.Audit.OneWave1
import TDLean.Audit.UncountableWave1
import TDLean.Audit.UncountableWave2
import TDLean.Audit.PureRealWave9
import TDLean.Audit.PureRealWave10
import TDLean.Audit.PureRealWave11
import TDLean.Audit.PureRealWave12
import TDLean.Audit.PureRealWave13
import TDLean.Audit.PureRealWave14
import TDLean.Audit.PureRealWave15
import TDLean.Audit.PureRealWave16
import TDLean.Audit.PureRealWave17
import TDLean.Audit.PureRealWave18
import TDLean.Audit.PureRealWave19
import TDLean.Audit.PureRealWave20
import TDLean.Audit.PureRealWave21
import TDLean.Audit.PureRealWave22
import TDLean.Audit.PureRealWave23
import TDLean.Audit.PureRealWave24
import TDLean.Audit.PureRealWave25
import TDLean.Audit.PureRealWave26
import TDLean.Audit.PureRealWave27
import TDLean.Audit.PureRealWave28
import TDLean.Audit.PureRealWave29
import TDLean.Audit.PureRealWave30
import TDLean.Audit.PureRealWave31
import TDLean.Audit.PureRealWave32
import TDLean.Audit.PureRealWave33
import TDLean.Audit.PureRealWave34
import TDLean.Audit.PureRealWave35
import TDLean.Audit.PureRealWave36
import TDLean.Audit.PureRealWave37
import TDLean.Audit.PureRealWave38
import TDLean.Audit.PureRealWave39
import TDLean.Audit.PureRealWave40
import TDLean.Audit.PureRealWave41
import TDLean.Audit.PureRealWave42
import TDLean.Audit.PureRealWave43
import TDLean.Audit.PureRealWave44
import TDLean.Audit.PureRealWave45
import TDLean.Audit.PureRealWave46
import TDLean.Audit.PureRealWave47
import TDLean.Audit.PureRealWave48
import TDLean.Audit.PureRealWave49
import TDLean.Audit.PureRealWave50
import TDLean.Audit.PureRealWave51
import TDLean.Audit.PureRealWave52
import TDLean.Audit.PureRealWave53
import TDLean.Audit.PureRealWave54
import TDLean.Audit.PureRealWave55
import TDLean.Audit.PureRealWave56
import TDLean.Audit.PureRealWave57
import TDLean.Audit.PureRealWave58
import TDLean.Audit.PureRealWave59
import TDLean.Audit.PureRealWave60
import TDLean.Audit.PureRealWave61
import TDLean.Audit.PureRealWave62
import TDLean.Audit.PureRealWave63
import TDLean.Audit.PureRealWave64
import TDLean.Audit.PureRealWave65
import TDLean.Audit.PureRealWave66
import TDLean.Audit.PureRealWave67
import TDLean.Audit.PureRealWave68
import TDLean.Audit.PureRealWave69
import TDLean.Audit.PureRealWave70
import TDLean.Audit.PureRealWave71
import TDLean.Audit.PureRealWave72
import TDLean.Audit.PureRealWave73
import TDLean.Audit.PureRealWave74
import TDLean.Audit.PureRealWave75
import TDLean.Audit.PureRealWave76
import TDLean.Audit.PureRealWave77
import TDLean.Audit.PureRealWave80
import TDLean.Audit.PureRealWave81
import TDLean.Audit.PureRealWave82
import TDLean.Audit.PureRealWave83
import TDLean.Audit.PureRealWave84
import TDLean.Audit.PureRealWave85
import TDLean.Audit.PureRealWave86
import TDLean.Audit.PureRealWave87
import TDLean.Audit.PureRealWave88
import TDLean.Audit.PureRealWave89
import TDLean.Audit.PureRealWave90
import TDLean.Audit.PureRealWave91
import TDLean.Audit.PureRealWave92
import TDLean.Audit.PureRealWave93
import TDLean.Audit.PureRealWave94
import TDLean.Audit.PureRealWave95
import TDLean.Audit.PureRealWave96
import TDLean.Audit.PureRealWave97
import TDLean.Audit.PureRealWave98
import TDLean.Audit.PureRealWave99
import TDLean.Audit.PureRealWave100
import TDLean.Audit.PureRealWave101
import TDLean.Audit.PureRealWave102
import TDLean.Audit.PureRealWave103
import TDLean.Audit.PureRealWave104
import TDLean.Audit.PureRealWave105
import TDLean.Audit.PureRealWave106
import TDLean.Audit.PureRealWave107
import TDLean.Audit.PureRealWave108
import TDLean.Audit.PureRealWave109
import TDLean.Audit.PureRealWave110
import TDLean.Audit.PureRealWave111
import TDLean.Audit.PureRealWave112
import TDLean.Audit.PureRealWave113
import TDLean.Audit.PureRealWave114
import TDLean.Audit.PureRealWave115
import TDLean.Audit.PureRealWave116
import TDLean.Audit.PureRealWave117
import TDLean.Audit.PureRealWave118
import TDLean.Audit.PureRealWave119
import TDLean.Audit.PureRealWave120
import TDLean.Audit.PureRealWave121
import TDLean.Audit.PureRealWave122
import TDLean.Audit.PureRealWave123
import TDLean.Audit.PureRealWave124
import TDLean.Audit.PureRealWave125
import TDLean.Audit.PureRealWave130
import TDLean.Audit.PureRealWave131
import TDLean.Audit.PureRealWave132
import TDLean.Audit.PureRealWave133
import TDLean.Audit.PureRealWave134
import TDLean.Audit.PureRealWave135
import TDLean.Audit.PureRealWave136
import TDLean.Audit.PureRealWave137
import TDLean.Audit.PureRealWave138
import TDLean.Audit.PureRealWave140
import TDLean.Audit.PureRealWave141
import TDLean.Audit.PureRealWave142
import TDLean.Audit.PureRealWave143
import TDLean.Audit.PureRealWave145
import TDLean.Audit.PureRealWave146
import TDLean.Audit.PureRealWave147
import TDLean.Audit.PureRealWave148
import TDLean.Audit.PureRealWave149
import TDLean.Audit.PureRealWave150
import TDLean.Audit.PureRealWave151
import TDLean.Audit.PureRealWave152
import TDLean.Audit.PureRealWave153
import TDLean.Audit.PureRealWave154
import TDLean.Audit.PureRealWave155
import TDLean.Audit.PureRealWave156
import TDLean.Audit.PureRealWave157
import TDLean.Audit.PureRealWave158
import TDLean.Audit.PureRealWave159
import TDLean.Audit.PureRealWave160
import TDLean.Audit.PureRealWave161
import TDLean.Audit.PureRealWave162
import TDLean.Audit.PureRealWave163
import TDLean.Audit.PureRealWave164
import TDLean.Audit.PureRealWave165
import TDLean.Audit.PureRealWave166
import TDLean.Audit.PureRealWave167
import TDLean.Audit.PureRealWave168
import TDLean.Audit.PureRealWave169
import TDLean.Audit.PureRealWave170
import TDLean.Audit.PureRealWave171
import TDLean.Audit.PureRealWave172
import TDLean.Audit.PureRealWave173
import TDLean.Audit.PureRealWave174
import TDLean.Audit.PureRealWave175
import TDLean.Audit.PureRealWave176
import TDLean.Audit.PureRealWave177
import TDLean.Audit.PureRealWave178
import TDLean.Audit.PureRealWave179
import TDLean.Audit.PureRealWave180
import TDLean.Audit.PureRealWave181
import TDLean.Audit.PureRealWave182
import TDLean.Audit.PureRealWave183
import TDLean.Audit.PureRealWave184
import TDLean.Audit.PureRealWave185
import TDLean.Audit.PureRealWave186
import TDLean.Audit.PureRealWave187
import TDLean.Audit.PureRealWave188
import TDLean.Audit.PureRealWave189
import TDLean.Audit.PureRealWave190
import TDLean.Audit.PureRealWave191
import TDLean.Audit.PureRealWave192
import TDLean.Audit.PureRealWave193
import TDLean.Audit.PureRealWave194
import TDLean.Audit.PureRealWave195
import TDLean.Audit.PureRealWave196
import TDLean.Audit.PureRealWave197
import TDLean.Audit.PureRealWave198
import TDLean.Audit.PureRealWave199
import TDLean.Audit.PureRealWave200
import TDLean.Audit.PureRealWave201
import TDLean.Audit.PureRealWave202
import TDLean.Audit.PureRealWave203
import TDLean.Audit.PureRealWave204
import TDLean.Audit.PureRealWave205
import TDLean.Audit.PureRealWave206
import TDLean.Audit.PureRealWave207
import TDLean.Audit.PureRealWave208
import TDLean.Audit.PureRealWave209
import TDLean.Audit.PureRealWave210
import TDLean.Audit.PureRealWave211
import TDLean.Audit.PureRealWave212
import TDLean.Audit.PureRealWave213
import TDLean.Audit.PureRealWave214
import TDLean.Audit.PureRealWave215
import TDLean.Audit.PureRealWave216
import TDLean.Audit.PureRealWave217
import TDLean.Audit.PureRealWave218
import TDLean.Audit.PureRealWave219
import TDLean.Audit.PureRealWave220
import TDLean.Audit.PureRealWave221
import TDLean.Audit.PureRealWave222
import TDLean.Audit.PureRealWave223
import TDLean.Audit.PureRealWave224
import TDLean.Audit.PureRealWave225
import TDLean.Audit.PureRealWave226
import TDLean.Audit.PureRealWave227
import TDLean.Audit.PureRealWave228
import TDLean.Audit.PureRealWave229
import TDLean.Audit.PureRealWave230
import TDLean.Audit.PureRealWave231
import TDLean.Audit.PureRealWave232
import TDLean.Audit.PureRealWave233
import TDLean.Audit.PureRealWave234
import TDLean.Audit.PureRealWave235
import TDLean.Audit.PureRealWave236
import TDLean.Audit.PureRealWave237
import TDLean.Audit.PureRealWave238
import TDLean.Audit.PureRealWave239
import TDLean.Audit.PureRealWave240
import TDLean.Audit.PureRealWave241
import TDLean.Audit.PureRealWave242
import TDLean.Audit.PureRealWave243
import TDLean.Audit.PureRealWave244
import TDLean.Audit.PureRealWave245
import TDLean.Audit.PureRealWave246
import TDLean.Audit.PureRealWave247
import TDLean.Audit.PureRealWave248
import TDLean.Audit.PureRealWave249
import TDLean.Audit.PureRealWave250
import TDLean.Audit.PureRealWave251
import TDLean.Audit.PureRealWave252
import TDLean.Audit.PureRealWave253
import TDLean.Audit.PureRealWave254
import TDLean.Audit.PureRealWave255
import TDLean.Audit.PureRealWave256
import TDLean.Audit.PureRealWave257
import TDLean.Audit.PureRealWave258
import TDLean.Audit.PureRealWave259
import TDLean.Audit.PureRealWave260
import TDLean.Audit.PureRealWave261
import TDLean.Audit.PureRealWave262
import TDLean.Audit.PureRealWave263
import TDLean.Audit.PureRealWave264
import TDLean.Audit.PureRealWave265
import TDLean.Audit.PureRealWave266
import TDLean.Audit.PureRealWave267
import TDLean.Audit.PureRealWave268
import TDLean.Audit.PureRealWave269
import TDLean.Audit.PureRealWave270
import TDLean.Audit.PureRealWave271
import TDLean.Audit.PureRealWave272
import TDLean.Audit.PureRealWave273
import TDLean.Audit.PureRealWave274
import TDLean.Audit.PureRealWave275
import TDLean.Audit.PureRealWave276
import TDLean.Audit.PureRealWave277
import TDLean.Audit.PureRealWave278
import TDLean.Audit.PureRealWave279
import TDLean.Audit.PureRealWave280
import TDLean.Audit.PureRealWave281
import TDLean.Audit.PureRealWave282
import TDLean.Audit.PureRealWave283
import TDLean.Audit.PureRealWave284
import TDLean.Audit.PureRealWave285
import TDLean.Audit.PureRealWave286
import TDLean.Audit.PureRealWave287
import TDLean.Audit.PureRealWave288
import TDLean.Audit.PureRealWave289
import TDLean.Audit.PureRealWave290
import TDLean.Audit.PureRealWave291
import TDLean.Audit.PureRealWave292
import TDLean.Audit.PureRealWave293
import TDLean.Audit.PureRealWave294
import TDLean.Audit.PureRealWave295
import TDLean.Audit.PureRealWave296
import TDLean.Audit.PureRealWave297
import TDLean.Audit.PureRealWave298
import TDLean.Audit.PureRealWave299
import TDLean.Audit.PureRealWave300
import TDLean.Audit.PureRealWave301
import TDLean.Audit.PureRealWave302
import TDLean.Audit.PureRealWave303
import TDLean.Audit.PureRealWave304
import TDLean.Audit.PureRealWave305
import TDLean.Audit.PureRealWave306
import TDLean.Audit.PureRealWave307
import TDLean.Audit.PureRealWave308
import TDLean.Audit.PureRealWave309
import TDLean.Audit.PureRealWave310
import TDLean.Audit.PureRealWave311
import TDLean.Audit.PureRealWave312
import TDLean.Audit.PureRealWave313
import TDLean.Audit.PureRealWave314
import TDLean.Audit.PureRealWave315
import TDLean.Audit.PureRealWave316
import TDLean.Audit.PureRealWave317
import TDLean.Audit.PureRealWave318
import TDLean.Audit.PureRealWave319
import TDLean.Audit.PureRealWave320
import TDLean.Audit.PureRealWave321
import TDLean.Audit.PureRealWave322
import TDLean.Audit.PureRealWave323
import TDLean.Audit.PureRealWave324
import TDLean.Audit.PureRealWave325
import TDLean.Audit.PureRealWave326
import TDLean.Audit.PureRealWave327
import TDLean.Audit.PureRealWave328
import TDLean.Audit.PureRealWave329
import TDLean.Audit.PureRealWave330
import TDLean.Audit.PureRealWave331
import TDLean.Audit.PureRealWave332
import TDLean.Audit.PureRealWave333
import TDLean.Audit.PureRealWave334
import TDLean.Audit.PureRealWave335
import TDLean.Audit.PureRealWave336
import TDLean.Audit.PureRealWave337
import TDLean.Audit.PureRealWave338
import TDLean.Audit.PureRealWave339
import TDLean.Audit.PureRealWave340
import TDLean.Audit.PureRealWave341
import TDLean.Audit.PureRealWave342
import TDLean.Audit.PureRealWave343
import TDLean.Audit.PureRealWave344
import TDLean.Audit.PureRealWave345
import TDLean.Audit.PureRealWave400
import TDLean.Audit.PureRealWave401
import TDLean.Audit.PureRealWave402
import TDLean.Audit.PureRealWave403
import TDLean.Audit.PureRealWave404
import TDLean.Audit.PureRealWave405
import TDLean.Audit.PureRealWave406
import TDLean.Audit.PureRealWave407
import TDLean.Audit.PureRealWave408
import TDLean.Audit.PureRealWave409
import TDLean.Audit.PureRealWave410
import TDLean.Audit.PureRealWave411
import TDLean.Audit.PureRealWave412
import TDLean.Audit.PureRealWave413
import TDLean.Audit.PureRealWave414
import TDLean.Audit.PureRealWave415
import TDLean.Audit.PureRealWave416
import TDLean.Audit.PureRealWave417
import TDLean.Audit.PureRealWave418
import TDLean.Audit.PureRealWave419
import TDLean.Audit.PureRealWave420
import TDLean.Audit.PureRealWave421
import TDLean.Audit.PureRealWave422
import TDLean.Audit.PureRealWave423
import TDLean.Audit.PureRealWave424
import TDLean.Audit.PureRealWave425
import TDLean.Audit.PureRealWave426
import TDLean.Audit.PureRealWave427
import TDLean.Audit.PureRealWave428
import TDLean.Audit.PureRealWave429
import TDLean.Audit.PureRealWave430
import TDLean.Audit.PureRealWave431
import TDLean.Audit.PureRealWave432
import TDLean.Audit.PureRealWave433
import TDLean.Audit.PureRealWave434
import TDLean.Audit.PureRealWave435
import TDLean.Audit.PureRealWave436
import TDLean.Audit.PureRealWave437
import TDLean.Audit.PureRealWave438
import TDLean.Audit.PureRealWave439
import TDLean.Audit.PureRealWave440
import TDLean.Audit.PureRealWave441
import TDLean.Audit.PureRealWave442
import TDLean.Audit.PureRealWave443
import TDLean.Audit.PureRealWave444
import TDLean.Audit.PureRealWave445
import TDLean.Audit.PureRealWave446
import TDLean.Audit.PureRealWave447
import TDLean.Audit.PureRealWave448
import TDLean.Audit.PureRealWave449
import TDLean.Audit.PureRealWave450
import TDLean.Audit.PureRealWave451
import TDLean.Audit.PureRealWave452
import TDLean.Audit.PureRealWave453
import TDLean.Audit.PureRealWave454
import TDLean.Audit.PureRealWave455
import TDLean.Audit.PureRealWave456
import TDLean.Audit.PureRealWave457
import TDLean.Audit.PureRealWave458
import TDLean.Audit.PureRealWave459
import TDLean.Audit.PureRealWave460
import TDLean.Audit.PureRealWave461
import TDLean.Audit.PureRealWave462
import TDLean.Audit.PureRealWave463
import TDLean.Audit.PureRealWave464
import TDLean.Audit.PureRealWave465
import TDLean.Audit.PureRealWave466
import TDLean.Audit.PureRealWave467
import TDLean.Audit.PureRealWave468
import TDLean.Audit.PureRealWave480
import TDLean.Audit.PureRealWave481
import TDLean.Audit.PureRealWave482
import TDLean.Audit.PureRealWave483
import TDLean.Audit.PureRealWave484
import TDLean.Audit.PureRealWave485
import TDLean.Audit.PureRealWave486
import TDLean.Audit.PureRealWave487
import TDLean.Audit.PureRealWave488
import TDLean.Audit.PureRealWave500
import TDLean.Audit.PureRealWave501
import TDLean.Audit.PureRealWave502
import TDLean.Audit.PureRealWave503
import TDLean.Audit.PureRealWave504
import TDLean.Audit.PureRealWave505
import TDLean.Audit.PureRealWave540
import TDLean.Audit.PureRealWave541
import TDLean.Audit.PureRealWave542
import TDLean.Audit.PureRealWave543
import TDLean.Audit.PureRealWave544
import TDLean.Audit.PureRealWave545
import TDLean.Audit.PureRealWave546
import TDLean.Audit.PureRealWave547
import TDLean.Audit.PureRealWave548
import TDLean.Audit.PureRealWave560
import TDLean.Audit.PureRealWave561
import TDLean.Audit.PureRealWave562
import TDLean.Audit.PureRealWave563
import TDLean.Audit.PureRealWave564
import TDLean.Audit.PureRealWave565
import TDLean.Audit.PureRealWave566
import TDLean.Audit.PureRealWave567
import TDLean.Audit.PureRealWave568
import TDLean.Audit.PureRealWave569
import TDLean.Audit.PureRealWave570
import TDLean.Audit.PureRealWave571
import TDLean.Audit.PureRealWave572
import TDLean.Audit.PureRealWave573
import TDLean.Audit.PureRealWave574
import TDLean.Audit.PureRealWave575
import TDLean.Audit.PureRealWave576
import TDLean.Audit.PureRealWave577
import TDLean.Audit.PureRealWave578
import TDLean.Audit.PureRealWave579
import TDLean.Audit.PureRealWave580
import TDLean.Audit.PureRealWave581
import TDLean.Audit.PureRealWave582
import TDLean.Audit.PureRealWave583
import TDLean.Audit.PureRealWave584
import TDLean.Audit.PureRealWave585
import TDLean.Audit.PureRealWave586
import TDLean.Audit.PureRealWave587
import TDLean.Audit.PureRealWave588
import TDLean.Audit.PureRealWave589
import TDLean.Audit.PureRealWave590
import TDLean.Audit.PureRealWave591
import TDLean.Audit.PureRealWave592
import TDLean.Audit.PureRealWave593
import TDLean.Audit.PureRealWave594
import TDLean.Audit.PureRealWave595
import TDLean.Audit.PureRealWave596
import TDLean.Audit.PureRealWave597
import TDLean.Audit.PureRealWave598
import TDLean.Audit.PureRealWave599
import TDLean.Audit.PureRealWave600
import TDLean.Audit.PureRealWave484
import TDLean.Audit.PureRealWave485
import TDLean.Audit.ConstructiveWave282
import TDLean.Audit.ConstructiveWave283
import TDLean.Audit.ConstructiveWave287
import TDLean.Audit.ConstructiveWave288
import TDLean.Audit.ConstructiveWave289
import TDLean.Audit.ConstructiveWave290
import TDLean.Audit.ConstructiveWave291
import TDLean.Audit.ConstructiveWave292
import TDLean.Audit.ConstructiveWave293
import TDLean.Audit.ConstructiveWave294
import TDLean.Audit.ConstructiveWave294b
import TDLean.Audit.ConstructiveWave294e
import TDLean.Audit.ConstructiveWave295
import TDLean.Audit.ConstructiveWave296
import TDLean.Audit.ConstructiveWave297
import TDLean.Audit.DualWave1
import TDLean.Audit.DualWave2
import TDLean.Audit.DualWave3
import TDLean.Audit.DualWave4
import TDLean.Audit.EmergeWave1
import TDLean.Audit.ConstructiveWave298
import TDLean.Audit.ConstructiveWave299
import TDLean.Audit.ConstructiveWave300
import TDLean.Audit.ConstructiveWave301
import TDLean.Audit.ConstructiveWave303
import TDLean.Audit.ConstructiveWave304
import TDLean.Audit.ConstructiveWave305
import TDLean.Audit.ConstructiveWave306
import TDLean.Audit.ConstructiveWave307
import TDLean.Audit.ConstructiveWave308
import TDLean.Audit.ConstructiveWave309
import TDLean.Audit.ConstructiveWave310
import TDLean.Audit.ConstructiveWave311
import TDLean.Audit.ConstructiveWave312
import TDLean.Audit.ConstructiveWave313
import TDLean.Audit.ConstructiveWave314
import TDLean.Audit.ConstructiveWave315
import TDLean.Audit.ConstructiveWave316
import TDLean.Audit.ConstructiveWave317
import TDLean.Audit.ConstructiveWave318
import TDLean.Audit.ConstructiveWave319
import TDLean.Audit.ConstructiveWave320
import TDLean.Audit.ConstructiveWave321
import TDLean.Audit.ConstructiveWave322
import TDLean.Audit.ConstructiveWave323
import TDLean.Audit.ConstructiveWave324
import TDLean.Audit.ConstructiveWave325
import TDLean.Audit.ConstructiveWave326
import TDLean.Audit.ConstructiveWave327
import TDLean.Audit.ConstructiveWave328
import TDLean.Audit.ConstructiveWave329
import TDLean.Audit.ConstructiveWave330
import TDLean.Audit.ConstructiveWave331
import TDLean.Audit.ConstructiveWave332
import TDLean.Audit.ConstructiveWave333
import TDLean.Audit.ConstructiveWave334
import TDLean.Audit.ConstructiveWave335
import TDLean.Audit.ConstructiveWave336
import TDLean.Audit.ConstructiveWave337
import TDLean.Audit.ConstructiveWave338
import TDLean.Audit.ConstructiveWave339
import TDLean.Audit.ConstructiveWave340
import TDLean.Audit.ConstructiveWave341
import TDLean.Audit.ConstructiveWave342
import TDLean.Audit.ConstructiveWave343
import TDLean.Audit.ConstructiveWave344
import TDLean.Audit.ConstructiveWave345
import TDLean.Audit.ConstructiveWave346
import TDLean.Audit.ConstructiveWave347
import TDLean.Audit.ConstructiveWave348
import TDLean.Audit.ConstructiveWave349
import TDLean.Audit.ConstructiveWave350
import TDLean.Audit.ConstructiveWave351
import TDLean.Audit.ConstructiveWave352
import TDLean.Audit.ConstructiveWave353
import TDLean.Audit.ConstructiveWave354
import TDLean.Audit.ConstructiveWave356
import TDLean.Audit.ConstructiveWave357
import TDLean.Audit.ConstructiveWave358
import TDLean.Audit.ConstructiveWave359
import TDLean.Audit.ConstructiveWave360
import TDLean.Audit.ConstructiveWave361
import TDLean.Audit.ConstructiveWave362
import TDLean.Audit.ConstructiveWave363
import TDLean.Audit.ConstructiveWave364
import TDLean.Audit.ConstructiveWave365
import TDLean.Audit.ConstructiveWave366
import TDLean.Audit.ConstructiveWave367
import TDLean.Audit.ConstructiveWave368
import TDLean.Audit.ConstructiveWave369
import TDLean.Audit.ConstructiveWave370
import TDLean.Audit.ConstructiveWave371
import TDLean.Audit.ConstructiveWave372
import TDLean.Audit.ConstructiveWave373
import TDLean.Audit.ConstructiveWave374
import TDLean.Audit.ConstructiveWave375
import TDLean.Audit.ConstructiveWave376
import TDLean.Audit.ConstructiveWave377
import TDLean.Audit.ConstructiveWave379
import TDLean.Audit.ConstructiveWave380
import TDLean.Audit.ConstructiveWave381
import TDLean.Audit.ConstructiveWave382
import TDLean.Audit.ConstructiveWave383
import TDLean.Audit.ConstructiveWave385
import TDLean.Audit.ConstructiveWave386
import TDLean.Audit.ConstructiveWave387
import TDLean.Audit.ConstructiveWave389
import TDLean.Audit.ConstructiveWave390
import TDLean.Audit.ConstructiveWave391
import TDLean.Audit.ConstructiveWave392
import TDLean.Audit.ConstructiveWave393
import TDLean.Audit.ConstructiveWave394
import TDLean.Audit.ConstructiveWave395
import TDLean.Audit.ConstructiveWave396
import TDLean.Audit.ConstructiveWave397
import TDLean.Audit.ConstructiveWave398
import TDLean.Audit.ConstructiveWave399
import TDLean.Audit.ConstructiveWave400
import TDLean.Audit.ConstructiveWave401
import TDLean.Audit.ConstructiveWave402
import TDLean.Audit.ConstructiveWave403
import TDLean.Audit.ConstructiveWave404
import TDLean.Audit.ConstructiveWave405
import TDLean.Audit.ConstructiveWave406
import TDLean.Audit.ConstructiveWave407
import TDLean.Audit.ConstructiveWave408
import TDLean.Audit.ConstructiveWave409
import TDLean.Audit.ConstructiveWave410
import TDLean.Audit.ConstructiveWave411
import TDLean.Audit.ConstructiveWave412
import TDLean.Audit.ConstructiveWave413
import TDLean.Audit.ConstructiveWave414
import TDLean.Audit.ConstructiveWave415
import TDLean.Audit.ConstructiveWave416
import TDLean.Audit.ConstructiveWave417
import TDLean.Audit.ConstructiveWave418
import TDLean.Audit.ConstructiveWave419
import TDLean.Audit.ConstructiveWave420
import TDLean.Audit.ConstructiveWave421
import TDLean.Audit.ConstructiveWave422
import TDLean.Audit.ConstructiveWave423
import TDLean.Audit.ConstructiveWave424
import TDLean.Audit.ConstructiveWave425
import TDLean.Audit.ConstructiveWave426
import TDLean.Audit.ConstructiveWave427
import TDLean.Audit.ConstructiveWave428
import TDLean.Audit.ConstructiveWave429
import TDLean.Audit.ConstructiveWave430
import TDLean.Audit.ConstructiveWave431
import TDLean.Audit.ConstructiveWave432
import TDLean.Audit.ConstructiveWave433
import TDLean.Audit.ConstructiveWave434
import TDLean.Audit.ConstructiveWave435
import TDLean.Audit.ConstructiveWave436
import TDLean.Audit.ConstructiveWave437
import TDLean.Audit.ConstructiveWave438
import TDLean.Audit.ConstructiveWave439
import TDLean.Audit.ConstructiveWave440
import TDLean.Audit.ConstructiveWave441
import TDLean.Audit.ConstructiveWave442
import TDLean.Audit.ConstructiveWave443
import TDLean.Audit.ConstructiveWave444
import TDLean.Audit.ConstructiveWave445
import TDLean.Audit.ConstructiveWave446
import TDLean.Audit.ConstructiveWave447
import TDLean.Audit.ConstructiveWave448
import TDLean.Audit.ConstructiveWave449
import TDLean.Audit.ConstructiveWave450
import TDLean.Audit.ConstructiveWave451
import TDLean.Audit.ConstructiveWave452
import TDLean.Audit.ConstructiveWave453
import TDLean.Audit.ConstructiveWave454a
import TDLean.Audit.ConstructiveWave454
import TDLean.Audit.ConstructiveWave455
import TDLean.Audit.ConstructiveWave456
import TDLean.Audit.ConstructiveWave457a
import TDLean.Audit.ConstructiveWave457
import TDLean.Audit.ConstructiveWave458
import TDLean.Audit.ConstructiveWave459
import TDLean.Audit.ConstructiveWave460
import TDLean.Audit.ConstructiveWave461
import TDLean.Audit.ConstructiveWave462
import TDLean.Audit.ConstructiveWave463
import TDLean.Audit.ConstructiveWave464
import TDLean.Audit.ConstructiveWave465
import TDLean.Audit.ConstructiveWave466
import TDLean.Audit.ConstructiveWave467
import TDLean.Audit.ConstructiveWave468
import TDLean.Audit.ConstructiveWave469
import TDLean.Audit.ConstructiveWave470
import TDLean.Audit.ConstructiveWave471
import TDLean.Audit.ConstructiveWave472
import TDLean.Audit.ConstructiveWave473
import TDLean.Audit.ConstructiveWave474
import TDLean.Audit.ConstructiveWave475
import TDLean.Audit.ConstructiveWave476
import TDLean.Audit.ConstructiveWave477
import TDLean.Audit.ConstructiveWave478
import TDLean.Audit.ConstructiveWave479
import TDLean.Audit.ConstructiveWave480
import TDLean.Audit.ConstructiveWave481
import TDLean.Audit.ConstructiveWave482
import TDLean.Audit.ConstructiveWave483
import TDLean.Audit.ConstructiveWave484
import TDLean.Audit.ConstructiveWave485
import TDLean.Audit.ConstructiveWave486
import TDLean.Audit.ConstructiveWave487
import TDLean.Audit.ConstructiveWave488
import TDLean.Audit.ConstructiveWave489
import TDLean.Audit.ConstructiveWave490
import TDLean.Audit.ConstructiveWave491
import TDLean.Audit.ConstructiveWave492
import TDLean.Audit.ConstructiveWave493
import TDLean.Audit.ConstructiveWave494
import TDLean.Audit.ConstructiveWave495
import TDLean.Audit.ConstructiveWave496
import TDLean.Audit.ConstructiveWave497
import TDLean.Audit.ConstructiveWave498
import TDLean.Audit.ConstructiveWave499
import TDLean.Audit.ConstructiveWave500
import TDLean.Audit.ConstructiveWave501
import TDLean.Audit.ConstructiveWave502
import TDLean.Audit.ConstructiveWave503
import TDLean.Audit.ConstructiveWave504
import TDLean.Audit.ConstructiveWave505
import TDLean.Audit.ConstructiveWave506
import TDLean.Audit.ConstructiveWave507
import TDLean.Audit.ConstructiveWave508
import TDLean.Audit.ConstructiveWave509
import TDLean.Audit.ConstructiveWave510
import TDLean.Audit.ConstructiveWave511
import TDLean.Audit.ConstructiveWave512
import TDLean.Audit.ConstructiveWave513
import TDLean.Audit.ConstructiveWave514
import TDLean.Audit.ConstructiveWave515
import TDLean.Audit.ConstructiveWave516
import TDLean.Audit.ConstructiveWave517
import TDLean.Audit.ConstructiveWave518
import TDLean.Audit.ConstructiveWave519
import TDLean.Audit.ConstructiveWave520
import TDLean.Audit.ConstructiveWave521
import TDLean.Audit.ConstructiveWave522
import TDLean.Audit.ConstructiveWave523
import TDLean.Audit.ConstructiveWave524
import TDLean.Audit.ConstructiveWave525
import TDLean.Audit.ConstructiveWave526
import TDLean.Audit.ConstructiveWave527
import TDLean.Audit.ConstructiveWave528
import TDLean.Audit.ConstructiveWave529
import TDLean.Audit.ConstructiveWave530
import TDLean.Audit.ConstructiveWave531
import TDLean.Audit.ConstructiveWave532
import TDLean.Audit.ConstructiveWave533
import TDLean.Audit.ConstructiveWave534
import TDLean.Audit.ConstructiveWave535
import TDLean.Audit.ConstructiveWave536
import TDLean.Audit.ConstructiveWave537
import TDLean.Audit.ConstructiveWave538
import TDLean.Audit.ConstructiveWave539
import TDLean.Audit.ConstructiveWave540
import TDLean.Audit.ConstructiveWave541
import TDLean.Audit.ConstructiveWave542
import TDLean.Audit.ConstructiveWave543
import TDLean.Audit.ConstructiveWave544
import TDLean.Audit.ConstructiveWave545
import TDLean.Audit.ConstructiveWave546
import TDLean.Audit.ConstructiveWave547
import TDLean.Audit.ConstructiveWave548
import TDLean.Audit.ConstructiveWave549
import TDLean.Audit.ConstructiveWave550
import TDLean.Audit.ConstructiveWave551
import TDLean.Audit.ConstructiveWave552
import TDLean.Audit.ConstructiveWave553
import TDLean.Audit.ConstructiveWave554
import TDLean.Audit.ConstructiveWave555
import TDLean.Audit.ConstructiveWave556
import TDLean.Audit.ConstructiveWave557
import TDLean.Audit.ConstructiveWave558
import TDLean.Audit.ConstructiveWave559
import TDLean.Audit.ConstructiveWave560
import TDLean.Audit.ConstructiveWave561
import TDLean.Audit.ConstructiveWave562
import TDLean.Audit.ConstructiveWave563
import TDLean.Audit.ConstructiveWave564
import TDLean.Audit.ConstructiveWave565
import TDLean.Audit.ConstructiveWave566
import TDLean.Audit.ConstructiveWave567
import TDLean.Audit.ConstructiveWave568
import TDLean.Audit.ConstructiveWave569
import TDLean.Audit.ConstructiveWave570
import TDLean.Audit.ConstructiveWave571
import TDLean.Audit.ConstructiveWave572
import TDLean.Audit.ConstructiveWave573
import TDLean.Audit.ConstructiveWave574
import TDLean.Audit.ConstructiveWave575
import TDLean.Audit.ConstructiveWave576
import TDLean.Audit.ConstructiveWave577
import TDLean.Audit.ConstructiveWave578
import TDLean.Audit.ConstructiveWave579
import TDLean.Audit.ConstructiveWave580
import TDLean.Audit.ConstructiveWave581
import TDLean.Audit.ConstructiveWave582
import TDLean.Audit.ConstructiveWave583
import TDLean.Audit.ConstructiveWave584
import TDLean.Audit.ConstructiveWave585
import TDLean.Audit.ConstructiveWave586
import TDLean.Audit.ConstructiveWave587
import TDLean.Audit.ConstructiveWave588
import TDLean.Audit.ConstructiveWave589
import TDLean.Audit.ConstructiveWave590
import TDLean.Audit.ConstructiveWave591
import TDLean.Audit.ConstructiveWave592
import TDLean.Audit.ConstructiveWave593
import TDLean.Audit.ConstructiveWave594
import TDLean.Audit.ConstructiveWave595
import TDLean.Audit.ConstructiveWave596
import TDLean.Audit.ConstructiveWave597
import TDLean.Audit.ConstructiveWave598
import TDLean.Audit.ConstructiveWave599
import TDLean.Audit.ConstructiveWave600
import TDLean.Audit.ConstructiveWave601
import TDLean.Audit.ConstructiveWave602
import TDLean.Audit.ConstructiveWave603
import TDLean.Audit.ConstructiveWave604
import TDLean.Audit.ConstructiveWave605
import TDLean.Audit.ConstructiveWave606
import TDLean.Audit.ConstructiveWave607
import TDLean.Audit.ConstructiveWave608
import TDLean.Audit.ConstructiveWave609
import TDLean.Audit.ConstructiveWave610
import TDLean.Audit.ConstructiveWave611
import TDLean.Audit.ConstructiveWave612
import TDLean.Audit.ConstructiveWave613
import TDLean.Audit.ConstructiveWave614
import TDLean.Audit.ConstructiveWave615
import TDLean.Audit.ConstructiveWave616
import TDLean.Audit.ConstructiveWave617
import TDLean.Audit.ConstructiveWave618
import TDLean.Audit.ConstructiveWave619
import TDLean.Audit.ConstructiveWave620
import TDLean.Audit.ConstructiveWave621
import TDLean.Audit.ConstructiveWave622
import TDLean.Audit.ConstructiveWave623
import TDLean.Audit.ConstructiveWave624
import TDLean.Audit.ConstructiveWave625
import TDLean.Audit.ConstructiveWave626
import TDLean.Audit.ConstructiveWave627
import TDLean.Audit.ConstructiveWave628
import TDLean.Audit.ConstructiveWave629
import TDLean.Audit.ConstructiveWave630
import TDLean.Audit.ConstructiveWave631
import TDLean.Audit.ConstructiveWave632
import TDLean.Audit.ConstructiveWave633
import TDLean.Audit.ConstructiveWave634
import TDLean.Audit.ConstructiveWave635
import TDLean.Audit.ConstructiveWave636
import TDLean.Audit.ConstructiveWave637
import TDLean.Audit.ConstructiveWave638
import TDLean.Audit.ConstructiveWave639
import TDLean.Audit.ConstructiveWave640
import TDLean.Audit.ConstructiveWave641
import TDLean.Audit.ConstructiveWave642
import TDLean.Audit.ConstructiveWave643
import TDLean.Audit.ConstructiveWave644
import TDLean.Audit.ConstructiveWave645
import TDLean.Audit.ConstructiveWave646
import TDLean.Audit.ConstructiveWave647
import TDLean.Audit.ConstructiveWave648
import TDLean.Audit.ConstructiveWave649
import TDLean.Audit.ConstructiveWave650
import TDLean.Audit.ConstructiveWave651
import TDLean.Audit.ConstructiveWave652
import TDLean.Audit.ConstructiveWave653
import TDLean.Audit.ConstructiveWave654
import TDLean.Audit.ConstructiveWave655
import TDLean.Audit.ConstructiveWave656
import TDLean.Audit.ConstructiveWave657
import TDLean.Audit.ConstructiveWave658
import TDLean.Audit.ConstructiveWave659
import TDLean.Audit.ConstructiveWave660
import TDLean.Audit.ConstructiveWave661
import TDLean.Audit.ConstructiveWave662
import TDLean.Audit.ConstructiveWave663
import TDLean.Audit.ConstructiveWave664
import TDLean.Audit.ConstructiveWave665
import TDLean.Audit.ConstructiveWave666
import TDLean.Audit.ConstructiveWave667
import TDLean.Audit.ConstructiveWave668
import TDLean.Audit.ConstructiveWave669
import TDLean.Audit.ConstructiveWave670
import TDLean.Audit.ConstructiveWave671
import TDLean.Audit.ConstructiveWave672
import TDLean.Audit.ConstructiveWave673
import TDLean.Audit.ConstructiveWave674
import TDLean.Audit.ConstructiveWave675
import TDLean.Audit.ConstructiveWave676
import TDLean.Audit.ConstructiveWave677
import TDLean.Audit.ConstructiveWave678
import TDLean.Audit.ConstructiveWave679
import TDLean.Audit.ConstructiveWave680
import TDLean.Audit.ConstructiveWave681
import TDLean.Audit.ConstructiveWave682
import TDLean.Audit.ConstructiveWave683
import TDLean.Audit.ConstructiveWave684
import TDLean.Audit.ConstructiveWave685
import TDLean.Audit.ConstructiveWave686
import TDLean.Audit.ConstructiveWave687
import TDLean.Audit.ConstructiveWave688
import TDLean.Audit.ConstructiveWave689
import TDLean.Audit.ConstructiveWave690
import TDLean.Audit.ConstructiveWave691
import TDLean.Audit.ConstructiveWave692
import TDLean.Audit.ConstructiveWave693
import TDLean.Audit.ConstructiveWave694
import TDLean.Audit.ConstructiveWave696
import TDLean.Audit.ConstructiveWave697
import TDLean.Audit.ConstructiveWave698
import TDLean.Audit.ConstructiveWave699
import TDLean.Audit.ConstructiveWave700
import TDLean.Audit.ConstructiveWave701
import TDLean.Audit.ConstructiveWave702
import TDLean.Audit.ConstructiveWave703
import TDLean.Audit.ConstructiveWave704
import TDLean.Audit.ConstructiveWave705
import TDLean.Audit.ConstructiveWave706
import TDLean.Audit.ConstructiveWave707
import TDLean.Audit.ConstructiveWave708
import TDLean.Audit.ConstructiveWave709
import TDLean.Audit.ConstructiveWave710
import TDLean.Audit.ConstructiveWave711
import TDLean.Audit.ConstructiveWave712
import TDLean.Audit.ConstructiveWave713
import TDLean.Audit.ConstructiveWave714
import TDLean.Audit.ConstructiveWave715
import TDLean.Audit.ConstructiveWave716
import TDLean.Audit.ConstructiveWave717
import TDLean.Audit.ConstructiveWave718
import TDLean.Audit.ConstructiveWave719
import TDLean.Audit.ConstructiveWave720
import TDLean.Audit.ConstructiveWave721
import TDLean.Audit.ConstructiveWave722
import TDLean.Audit.ConstructiveWave723
import TDLean.Audit.ConstructiveWave724
import TDLean.Audit.ConstructiveWave725
import TDLean.Audit.ConstructiveWave726
import TDLean.Audit.ConstructiveWave727
import TDLean.Audit.ConstructiveWave728
import TDLean.Audit.ConstructiveWave729
import TDLean.Audit.ConstructiveWave730
import TDLean.Audit.ConstructiveWave731
import TDLean.Audit.ConstructiveWave732
import TDLean.Audit.ConstructiveWave733
import TDLean.Audit.ConstructiveWave734
import TDLean.Audit.ConstructiveWave735
import TDLean.Audit.ConstructiveWave736
import TDLean.Audit.ConstructiveWave737
import TDLean.Audit.ConstructiveWave738
import TDLean.Audit.ConstructiveWave739
import TDLean.Audit.ConstructiveWave740
import TDLean.Audit.ConstructiveWave741
import TDLean.Audit.ConstructiveWave742
import TDLean.Audit.ConstructiveWave743
import TDLean.Audit.ConstructiveWave744
import TDLean.Audit.ConstructiveWave745
import TDLean.Audit.ConstructiveWave746
import TDLean.Audit.ConstructiveWave747
import TDLean.Audit.ConstructiveWave748
import TDLean.Audit.ConstructiveWave749
import TDLean.Audit.ConstructiveWave750
import TDLean.Audit.ConstructiveWave751
import TDLean.Audit.ConstructiveWave752
import TDLean.Audit.ConstructiveWave753
import TDLean.Audit.ConstructiveWave754
import TDLean.Audit.ConstructiveWave755
import TDLean.Audit.ConstructiveWave756
import TDLean.Audit.ConstructiveWave757
import TDLean.Audit.ConstructiveWave758
import TDLean.Audit.ConstructiveWave759
import TDLean.Audit.ConstructiveWave760
import TDLean.Audit.FactorWave20
import TDLean.Audit.ConstructiveWave761
import TDLean.Audit.ConstructiveWave762
import TDLean.Audit.ConstructiveWave763
import TDLean.Audit.ConstructiveWave764
import TDLean.Audit.ConstructiveWave765
import TDLean.Audit.ConstructiveWave766
import TDLean.Audit.ConstructiveWave767
import TDLean.Audit.ConstructiveWave768
import TDLean.Audit.ConstructiveWave769
import TDLean.Audit.ConstructiveWave770
import TDLean.Audit.ConstructiveWave771
import TDLean.Audit.ConstructiveWave772
import TDLean.Audit.ConstructiveWave773
import TDLean.Audit.ConstructiveWave774
import TDLean.Audit.ConstructiveWave775
import TDLean.Audit.ConstructiveWave776
import TDLean.Audit.ConstructiveWave777
import TDLean.Audit.ConstructiveWave778
import TDLean.Audit.ConstructiveWave779
import TDLean.Audit.ConstructiveWave780
import TDLean.Audit.ConstructiveWave781
import TDLean.Audit.ConstructiveWave782
import TDLean.Audit.ConstructiveWave783
import TDLean.Audit.ConstructiveWave784
import TDLean.Audit.ConstructiveWave785
import TDLean.Audit.ConstructiveWave786
import TDLean.Audit.ConstructiveWave787
import TDLean.Audit.ConstructiveWave788
import TDLean.Audit.ConstructiveWave789
import TDLean.Audit.ConstructiveWave790
import TDLean.Audit.ConstructiveWave791
import TDLean.Audit.ConstructiveWave792
import TDLean.Audit.ConstructiveWave793
import TDLean.Audit.ConstructiveWave794
import TDLean.Audit.ConstructiveWave795
import TDLean.Audit.ConstructiveWave796
import TDLean.Audit.ConstructiveWave797
import TDLean.Audit.ConstructiveWave798
import TDLean.Audit.ConstructiveWave799
import TDLean.Audit.ConstructiveWave800
import TDLean.Audit.ConstructiveWave801
import TDLean.Audit.ConstructiveWave802
import TDLean.Audit.ConstructiveWave803
import TDLean.Audit.ConstructiveWave804
import TDLean.Audit.ConstructiveWave805
import TDLean.Audit.ConstructiveWave806
import TDLean.Audit.ConstructiveWave807
import TDLean.Audit.ConstructiveWave808
import TDLean.Audit.ConstructiveWave809
import TDLean.Audit.ConstructiveWave810
import TDLean.Audit.ConstructiveWave811
import TDLean.Audit.ConstructiveWave812
import TDLean.Audit.ConstructiveWave813
import TDLean.Audit.ConstructiveWave814
import TDLean.Audit.ConstructiveWave815
import TDLean.Audit.ConstructiveWave816
import TDLean.Audit.ConstructiveWave817
import TDLean.Audit.ConstructiveWave818
import TDLean.Audit.ConstructiveWave819
import TDLean.Audit.ConstructiveWave820
import TDLean.Audit.ConstructiveWave821
import TDLean.Audit.ConstructiveWave822
import TDLean.Audit.ConstructiveWave823
import TDLean.Audit.ConstructiveWave824
import TDLean.Audit.ConstructiveWave825
import TDLean.Audit.ConstructiveWave830
import TDLean.Audit.ConstructiveWave831
import TDLean.Audit.ConstructiveWave832
import TDLean.Audit.ConstructiveWave833
import TDLean.Audit.ConstructiveWave834
import TDLean.Audit.ConstructiveWave835
import TDLean.Audit.ConstructiveWave840
import TDLean.Audit.ConstructiveWave841
import TDLean.Audit.ConstructiveWave842
import TDLean.Audit.ConstructiveWave843
import TDLean.Audit.ConstructiveWave844
import TDLean.Audit.ConstructiveWave845
import TDLean.Audit.ConstructiveWave846
import TDLean.Audit.ConstructiveWave847
import TDLean.Audit.ConstructiveWave848
import TDLean.Audit.ConstructiveWave849
import TDLean.Audit.ConstructiveWave850
import TDLean.Audit.ConstructiveWave851
import TDLean.Audit.ConstructiveWave852
import TDLean.Audit.ConstructiveWave860
import TDLean.Audit.ConstructiveWave861
import TDLean.Audit.ConstructiveWave862
import TDLean.Audit.ConstructiveWave863
import TDLean.Audit.ConstructiveWave864
import TDLean.Audit.ConstructiveWave865
import TDLean.Audit.ConstructiveWave866
import TDLean.Audit.ConstructiveWave867
import TDLean.Audit.ConstructiveWave868
import TDLean.Audit.ConstructiveWave869
import TDLean.Audit.ConstructiveWave870
import TDLean.Audit.ConstructiveWave871
import TDLean.Audit.ConstructiveWave872
import TDLean.Audit.ConstructiveWave873
import TDLean.Audit.ConstructiveWave874
import TDLean.Audit.ConstructiveWave875
import TDLean.Audit.ConstructiveWave876
import TDLean.Audit.ConstructiveWave877
import TDLean.Audit.ConstructiveWave878
import TDLean.Audit.ConstructiveWave879
import TDLean.Audit.ConstructiveWave880
import TDLean.Audit.ConstructiveWave881
import TDLean.Audit.ConstructiveWave882
import TDLean.Audit.ConstructiveWave883
import TDLean.Audit.ConstructiveWave884
import TDLean.Audit.ConstructiveWave885
import TDLean.Audit.ConstructiveWave890
import TDLean.Audit.ConstructiveWave891
import TDLean.Audit.ConstructiveWave892
import TDLean.Audit.ConstructiveWave893
import TDLean.Audit.ConstructiveWave894
import TDLean.Audit.ConstructiveWave895
import TDLean.Audit.ConstructiveWave896
import TDLean.Audit.ConstructiveWave897
import TDLean.Audit.ConstructiveWave898
import TDLean.Audit.ConstructiveWave899
import TDLean.Audit.ConstructiveWave900
import TDLean.Audit.ConstructiveWave901
import TDLean.Audit.ConstructiveWave902
import TDLean.Audit.ConstructiveWave903
import TDLean.Audit.ConstructiveWave904
import TDLean.Audit.ConstructiveWave905
import TDLean.Audit.ConstructiveWave906
import TDLean.Audit.ConstructiveWave907
import TDLean.Audit.ConstructiveWave908
import TDLean.Audit.ConstructiveWave909
import TDLean.Audit.ConstructiveWave910
import TDLean.Audit.ConstructiveWave911
import TDLean.Audit.ConstructiveWave912
import TDLean.Audit.ConstructiveWave913
import TDLean.Audit.ConstructiveWave914
import TDLean.Audit.ConstructiveWave915
import TDLean.Audit.ConstructiveWave916
import TDLean.Audit.ConstructiveWave917
import TDLean.Audit.ConstructiveWave918
import TDLean.Audit.ConstructiveWave919
import TDLean.Audit.ConstructiveWave920
import TDLean.Audit.ConstructiveWave921
import TDLean.Audit.ConstructiveWave922
import TDLean.Audit.ConstructiveWave923
import TDLean.Audit.ConstructiveWave924
import TDLean.Audit.ConstructiveWave925
import TDLean.Audit.ConstructiveWave926
import TDLean.Audit.ConstructiveWave927
import TDLean.Audit.ConstructiveWave928
import TDLean.Audit.ConstructiveWave929
import TDLean.Audit.ConstructiveWave930
import TDLean.Audit.ConstructiveWave931
import TDLean.Audit.ConstructiveWave932
import TDLean.Audit.ConstructiveWave933
import TDLean.Audit.ConstructiveWave934
import TDLean.Audit.ConstructiveWave935
import TDLean.Audit.ConstructiveWave936
import TDLean.Audit.ConstructiveWave937
import TDLean.Audit.ConstructiveWave938
import TDLean.Audit.ConstructiveWave939
import TDLean.Audit.ConstructiveWave940
import TDLean.Audit.ConstructiveWave941
import TDLean.Audit.ConstructiveWave942
import TDLean.Audit.ConstructiveWave943
import TDLean.Audit.ConstructiveWave944
import TDLean.Audit.ConstructiveWave945
import TDLean.Audit.ConstructiveWave946
import TDLean.Audit.ConstructiveWave947
import TDLean.Audit.ConstructiveWave948
import TDLean.Audit.ConstructiveWave949
import TDLean.Audit.ConstructiveWave950
import TDLean.Audit.ConstructiveWave951
import TDLean.Audit.ConstructiveWave952
import TDLean.Audit.ConstructiveWave953
import TDLean.Audit.ConstructiveWave954
import TDLean.Audit.ConstructiveWave955
import TDLean.Audit.ConstructiveWave956
import TDLean.Audit.ConstructiveWave957
import TDLean.Audit.ConstructiveWave958
import TDLean.Audit.ConstructiveWave959
import TDLean.Audit.ConstructiveWave960
import TDLean.Audit.ConstructiveWave961
import TDLean.Audit.ConstructiveWave962
import TDLean.Audit.ConstructiveWave963
import TDLean.Audit.ConstructiveWave964
import TDLean.Audit.ConstructiveWave965
import TDLean.Audit.ConstructiveWave966
import TDLean.Audit.ConstructiveWave967
import TDLean.Audit.ConstructiveWave968
import TDLean.Audit.ConstructiveWave969
import TDLean.Audit.ConstructiveWave970
import TDLean.Audit.ConstructiveWave971
import TDLean.Audit.ConstructiveWave972
import TDLean.Audit.ConstructiveWave973
import TDLean.Audit.ConstructiveWave974
import TDLean.Audit.ConstructiveWave975
import TDLean.Audit.ConstructiveWave976
import TDLean.Audit.ConstructiveWave977
import TDLean.Audit.ConstructiveWave978
import TDLean.Audit.ConstructiveWave979
import TDLean.Audit.ConstructiveWave980
import TDLean.Audit.ConstructiveWave981
import TDLean.Audit.ConstructiveWave982
import TDLean.Audit.ConstructiveWave983
import TDLean.Audit.ConstructiveWave984
import TDLean.Audit.ConstructiveWave985
import TDLean.Audit.ConstructiveWave986
import TDLean.Audit.ConstructiveWave987
import TDLean.Audit.ConstructiveWave988
import TDLean.Audit.ConstructiveWave989
import TDLean.Audit.ConstructiveWave990
import TDLean.Audit.ConstructiveWave991
import TDLean.Audit.ConstructiveWave992
import TDLean.Audit.ConstructiveWave993
import TDLean.Audit.ConstructiveWave994
import TDLean.Audit.ConstructiveWave1010
import TDLean.Audit.ConstructiveWave1011
import TDLean.Audit.ConstructiveWave1012
import TDLean.Audit.ConstructiveWave1013
import TDLean.Audit.ConstructiveWave1014
import TDLean.Audit.ConstructiveWave1015
import TDLean.Audit.ConstructiveWave1016
import TDLean.Audit.ConstructiveWave1017
import TDLean.Audit.ConstructiveWave1018
import TDLean.Audit.ConstructiveWave1019
import TDLean.Audit.ConstructiveWave1020
import TDLean.Audit.ConstructiveWave1021
import TDLean.Audit.ConstructiveWave1022
import TDLean.Audit.ConstructiveWave1023
import TDLean.Audit.ConstructiveWave1024
import TDLean.Audit.ConstructiveWave1025
import TDLean.Audit.ConstructiveWave1026
import TDLean.Audit.ConstructiveWave1027
import TDLean.Audit.ConstructiveWave1028
import TDLean.Audit.ConstructiveWave1029
import TDLean.Audit.ConstructiveWave1030
import TDLean.Audit.ConstructiveWave1031
import TDLean.Audit.ConstructiveWave1032
import TDLean.Audit.ConstructiveWave1033
import TDLean.Audit.ConstructiveWave1034
import TDLean.Audit.ConstructiveWave1035
import TDLean.Audit.ConstructiveWave1036
import TDLean.Audit.ConstructiveWave1037
import TDLean.Audit.ConstructiveWave1038
import TDLean.Audit.ConstructiveWave1039
import TDLean.Audit.ConstructiveWave1040
import TDLean.Audit.ConstructiveWave1041
import TDLean.Audit.ConstructiveWave1042
import TDLean.Audit.ConstructiveWave1043
import TDLean.Audit.ConstructiveWave1044
import TDLean.Audit.ConstructiveWave1045
import TDLean.Audit.ConstructiveWave1046
import TDLean.Audit.ConstructiveWave1047
import TDLean.Audit.ConstructiveWave1048
import TDLean.Audit.ConstructiveWave1049
import TDLean.Audit.ConstructiveWave1050
import TDLean.Audit.ConstructiveWave1051
import TDLean.Audit.ConstructiveWave1052
import TDLean.Audit.ConstructiveWave1053
import TDLean.Audit.ConstructiveWave1054
import TDLean.Audit.ConstructiveWave1055
import TDLean.Audit.ConstructiveWave1056
import TDLean.Audit.ConstructiveWave1057
import TDLean.Audit.ConstructiveWave1058
import TDLean.Audit.ConstructiveWave1059
import TDLean.Audit.ConstructiveWave1060
import TDLean.Audit.ConstructiveWave1061
import TDLean.Audit.ConstructiveWave1062
import TDLean.Audit.ConstructiveWave1063
import TDLean.Audit.ConstructiveWave1064
import TDLean.Audit.ConstructiveWave1065
import TDLean.Audit.ConstructiveWave1066
import TDLean.Audit.ConstructiveWave1067
import TDLean.Audit.ConstructiveWave1068
import TDLean.Audit.ConstructiveWave1069
import TDLean.Audit.ConstructiveWave1070
import TDLean.Audit.ConstructiveWave1071
import TDLean.Audit.ConstructiveWave1072
import TDLean.Audit.ConstructiveWave1073
import TDLean.Audit.ConstructiveWave1074
import TDLean.Audit.ConstructiveWave1075
import TDLean.Audit.ConstructiveWave1076
import TDLean.Audit.ConstructiveWave1077
import TDLean.Audit.ConstructiveWave1078
import TDLean.Audit.ConstructiveWave1079
import TDLean.Audit.ConstructiveWave1080
import TDLean.Audit.ConstructiveWave1081
import TDLean.Audit.ConstructiveWave1082
import TDLean.Audit.ConstructiveWave1083
import TDLean.Audit.ConstructiveWave1084
import TDLean.Audit.ConstructiveWave1085
import TDLean.Audit.ConstructiveWave1086
import TDLean.Audit.ConstructiveWave1088
import TDLean.Audit.ConstructiveWave1089
import TDLean.Audit.ConstructiveWave1090
import TDLean.Audit.ConstructiveWave1091
import TDLean.Audit.ConstructiveWave1092
import TDLean.Audit.ConstructiveWave1093
import TDLean.Audit.ConstructiveWave1094
import TDLean.Audit.ConstructiveWave1095
import TDLean.Audit.ConstructiveWave1096
import TDLean.Audit.ConstructiveWave1097
import TDLean.Audit.ConstructiveWave1098
import TDLean.Audit.ConstructiveWave1099
import TDLean.Audit.ConstructiveWave1100
import TDLean.Audit.ConstructiveWave1101
import TDLean.Audit.ConstructiveWave1102
import TDLean.Audit.ConstructiveWave1103
import TDLean.Audit.ConstructiveWave1104
import TDLean.Audit.ConstructiveWave1105
import TDLean.Audit.ConstructiveWave1106
import TDLean.Audit.ConstructiveWave1107
import TDLean.Audit.ConstructiveWave1108
import TDLean.Audit.ConstructiveWave1109
import TDLean.Audit.ConstructiveWave1110
import TDLean.Audit.ConstructiveWave1111
import TDLean.Audit.ConstructiveWave1112
import TDLean.Audit.ConstructiveWave1113
import TDLean.Audit.ConstructiveWave1114
import TDLean.Audit.ConstructiveWave1115
import TDLean.Audit.ConstructiveWave1116
import TDLean.Audit.ConstructiveWave1117
import TDLean.Audit.ConstructiveWave1118
import TDLean.Audit.ConstructiveWave1119
import TDLean.Audit.ConstructiveWave1120
import TDLean.Audit.ConstructiveWave1121
import TDLean.Audit.ConstructiveWave1122
import TDLean.Audit.ConstructiveWave1123
import TDLean.Audit.ConstructiveWave1124
import TDLean.Audit.ConstructiveWave1125
import TDLean.Audit.ConstructiveWave1126
import TDLean.Audit.ConstructiveWave1127
import TDLean.Audit.ConstructiveWave1128
import TDLean.Audit.ConstructiveWave1129
import TDLean.Audit.ConstructiveWave1140
import TDLean.Audit.ConstructiveWave1141
import TDLean.Audit.ConstructiveWave1142
import TDLean.Audit.ConstructiveWave1143
import TDLean.Audit.ConstructiveWave1144
import TDLean.Audit.ConstructiveWave1145
import TDLean.Audit.ConstructiveWave1146
import TDLean.Audit.ConstructiveWave1147
import TDLean.Audit.ConstructiveWave1148
import TDLean.Audit.ConstructiveWave1149
import TDLean.Audit.ConstructiveWave1150
import TDLean.Audit.ConstructiveWave1151
import TDLean.Audit.ConstructiveWave1152
import TDLean.Audit.ConstructiveWave1153
import TDLean.Audit.ConstructiveWave1154
import TDLean.Audit.ConstructiveWave1155
import TDLean.Audit.ConstructiveWave1156
import TDLean.Audit.ConstructiveWave1157
import TDLean.Audit.ConstructiveWave1158
import TDLean.Audit.ConstructiveWave1159
import TDLean.Audit.ConstructiveWave1160
import TDLean.Audit.ConstructiveWave1161
import TDLean.Audit.ConstructiveWave1162
import TDLean.Audit.ConstructiveWave1163
import TDLean.Audit.ConstructiveWave1164
import TDLean.Audit.ConstructiveWave1165
import TDLean.Audit.ConstructiveWave1166
import TDLean.Audit.ConstructiveWave1167
import TDLean.Audit.ConstructiveWave1168
import TDLean.Audit.ConstructiveWave1169
import TDLean.Audit.ConstructiveWave1170
import TDLean.Audit.ConstructiveWave1180
import TDLean.Audit.ConstructiveWave1181
import TDLean.Audit.ConstructiveWave1182
import TDLean.Audit.ConstructiveWave1183
import TDLean.Audit.ConstructiveWave1184
import TDLean.Audit.ConstructiveWave1185
import TDLean.Audit.ConstructiveWave1186
import TDLean.Audit.ConstructiveWave1187
import TDLean.Audit.ConstructiveWave1188
import TDLean.Audit.ConstructiveWave1189
import TDLean.Audit.ConstructiveWave1190
import TDLean.Audit.ConstructiveWave1191
import TDLean.Audit.ConstructiveWave1192
import TDLean.Audit.ConstructiveWave1193
import TDLean.Audit.ConstructiveWave1194
import TDLean.Audit.ConstructiveWave1195
import TDLean.Audit.ConstructiveWave1196
import TDLean.Audit.ConstructiveWave1197
import TDLean.Audit.ConstructiveWave1198
import TDLean.Audit.ConstructiveWave1199
import TDLean.Audit.ConstructiveWave1210
import TDLean.Audit.ConstructiveWave1211
import TDLean.Audit.ConstructiveWave1212
import TDLean.Audit.ConstructiveWave1213
import TDLean.Audit.ConstructiveWave1214
import TDLean.Audit.ConstructiveWave1215
import TDLean.Audit.ConstructiveWave1216
import TDLean.Audit.ConstructiveWave1217
import TDLean.Audit.ConstructiveWave1218
import TDLean.Audit.ConstructiveWave1219
import TDLean.Audit.ConstructiveWave1220
import TDLean.Audit.ConstructiveWave1221
import TDLean.Audit.ConstructiveWave1222
import TDLean.Audit.ConstructiveWave1223
import TDLean.Audit.ConstructiveWave1224
import TDLean.Audit.ConstructiveWave1225
import TDLean.Audit.ConstructiveWave1226
import TDLean.Audit.ConstructiveWave1227
import TDLean.Audit.ConstructiveWave1240
import TDLean.Audit.ConstructiveWave1241
import TDLean.Audit.ConstructiveWave1242
import TDLean.Audit.ConstructiveWave1243
import TDLean.Audit.ConstructiveWave1244
import TDLean.Audit.ConstructiveWave1245
import TDLean.Audit.ConstructiveWave1246
import TDLean.Audit.ConstructiveWave1247
import TDLean.Audit.ConstructiveWave1248
import TDLean.Audit.ConstructiveWave1249
import TDLean.Audit.ConstructiveWave1270
import TDLean.Audit.ConstructiveWave1271
import TDLean.Audit.ConstructiveWave1272
import TDLean.Audit.ConstructiveWave1273
import TDLean.Audit.ConstructiveWave1274
import TDLean.Audit.ConstructiveWave1275
import TDLean.Audit.ConstructiveWave1290
import TDLean.Audit.ConstructiveWave1291
import TDLean.Audit.ConstructiveWave1292
import TDLean.Audit.ConstructiveWave1293
import TDLean.Audit.ConstructiveWave1294
import TDLean.Audit.ConstructiveWave1295
import TDLean.Audit.ConstructiveWave1330
import TDLean.Audit.ConstructiveWave1331
import TDLean.Audit.ConstructiveWave1332
import TDLean.Audit.ConstructiveWave1333
import TDLean.Audit.ConstructiveWave1334
import TDLean.Audit.ConstructiveWave1335
import TDLean.Audit.ConstructiveWave1336
import TDLean.Audit.ConstructiveWave1337
import TDLean.Audit.ConstructiveWave1338
import TDLean.Audit.ConstructiveWave1339
import TDLean.Audit.ConstructiveWave1340
import TDLean.Audit.ConstructiveWave1341
import TDLean.Audit.ConstructiveWave1342
import TDLean.Audit.ConstructiveWave1343
import TDLean.Audit.ConstructiveWave1344
import TDLean.Audit.ConstructiveWave1345
import TDLean.Audit.ConstructiveWave1346
import TDLean.Audit.ConstructiveWave1347
import TDLean.Audit.ConstructiveWave1348
import TDLean.Audit.ConstructiveWave1349
import TDLean.Audit.ConstructiveWave1350
import TDLean.Audit.ConstructiveWave1351
import TDLean.Audit.ConstructiveWave1352
import TDLean.Audit.ConstructiveWave1353
import TDLean.Audit.ConstructiveWave1354
import TDLean.Audit.ConstructiveWave1355
import TDLean.Audit.ConstructiveWave1356
import TDLean.Audit.ConstructiveWave1357
import TDLean.Audit.ConstructiveWave1358
import TDLean.Audit.ConstructiveWave1359
import TDLean.Audit.ConstructiveWave1360
import TDLean.Audit.ConstructiveWave1361
import TDLean.Audit.ConstructiveWave1362
import TDLean.Audit.ConstructiveWave1363
import TDLean.Audit.ConstructiveWave1364
import TDLean.Audit.ConstructiveWave1365
import TDLean.Audit.ConstructiveWave1366
import TDLean.Audit.ConstructiveWave1367
import TDLean.Audit.ConstructiveWave1368
import TDLean.Audit.ConstructiveWave1369
import TDLean.Audit.ConstructiveWave1370
import TDLean.Audit.ConstructiveWave1371
import TDLean.Audit.ConstructiveWave1372
import TDLean.Audit.ConstructiveWave1373
import TDLean.Audit.ConstructiveWave1374
import TDLean.Audit.ConstructiveWave1375
import TDLean.Audit.ConstructiveWave1376
import TDLean.Audit.ConstructiveWave1377
import TDLean.Audit.ConstructiveWave1378
import TDLean.Audit.ConstructiveWave1379
import TDLean.Audit.ConstructiveWave1380
import TDLean.Audit.ConstructiveWave1381
import TDLean.Audit.ConstructiveWave1382
import TDLean.Audit.ConstructiveWave1383
import TDLean.Audit.ConstructiveWave1384
import TDLean.Audit.ConstructiveWave1385
import TDLean.Audit.ConstructiveWave1386
import TDLean.Audit.ConstructiveWave1387
import TDLean.Audit.ConstructiveWave1388
import TDLean.Audit.ConstructiveWave1389
import TDLean.Audit.ConstructiveWave1390
import TDLean.Audit.ConstructiveWave1391
import TDLean.Audit.ConstructiveWave1392
import TDLean.Audit.ConstructiveWave1393
import TDLean.Audit.ConstructiveWave1394
import TDLean.Audit.ConstructiveWave1395
import TDLean.Audit.ConstructiveWave1396
import TDLean.Audit.ConstructiveWave1397
import TDLean.Audit.ConstructiveWave1398
import TDLean.Audit.ConstructiveWave1399
import TDLean.Audit.ConstructiveWave1400
import TDLean.Audit.ConstructiveWave1401
import TDLean.Audit.ConstructiveWave1402
import TDLean.Audit.ConstructiveWave1403
import TDLean.Audit.TypeSysWave1
import TDLean.Audit.MillenniumWave1
import TDLean.Audit.MillenniumWave2
import TDLean.Audit.MillenniumWave3
import TDLean.Audit.MillenniumWave4
import TDLean.Audit.MillenniumWave5
import TDLean.Audit.MillenniumWave6
import TDLean.Audit.MillenniumWave7
import TDLean.Audit.MillenniumWave8
import TDLean.Audit.MillenniumWave9
import TDLean.Audit.MillenniumWave10
import TDLean.Audit.MillenniumYM1
import TDLean.Audit.MillenniumBSD3
import TDLean.Audit.MillenniumBSD4
import TDLean.Audit.MillenniumBSD5
import TDLean.Audit.MillenniumBSD6
import TDLean.Audit.MillenniumBSD7
import TDLean.Audit.MillenniumBSD8
import TDLean.Audit.MillenniumBSD9
import TDLean.Audit.MillenniumBSD10
import TDLean.Audit.BridgeBSDCx
import TDLean.Audit.BridgeBSD800
import TDLean.Audit.BridgeBSD800Final
import TDLean.Audit.BridgeBSD41Zero
import TDLean.Audit.BridgeBSD41
import TDLean.Audit.BridgeBSD41Final
import TDLean.Audit.BridgeBSDpRank
import TDLean.Audit.BridgeBSDpL
import TDLean.Audit.BridgeBSDpFinal
import TDLean.Audit.BridgeBSDp1Rank
import TDLean.Audit.BridgeBSDp1Final
import TDLean.Audit.BridgeBSDp1Family
import TDLean.Audit.BSDHyp
import TDLean.Audit.BSDCM
import TDLean.Audit.BSDLedger
import TDLean.Audit.BSDp1TunnellWave1
import TDLean.Audit.BridgeBSDp1Tunnell
import TDLean.Audit.BridgeBSDp1Small
import TDLean.Audit.BSDp1BCWave1
import TDLean.Audit.BridgeBSDp1BC
import TDLean.Audit.BridgeBSDp1Fast
import TDLean.Audit.BridgeBSDp1Digit
import TDLean.Audit.BridgeBSDp1Place
import TDLean.Audit.BridgeBSDnRank
import TDLean.Audit.BridgeBSDnL
import TDLean.Audit.BridgeBSDnTheta
import TDLean.Audit.BridgeBSDnBirch
import TDLean.Audit.BridgeBSDnFinal
import TDLean.Audit.BridgeBSDkRank
import TDLean.Audit.BridgeBSDkL
import TDLean.Audit.BridgeBSDkFinal
import TDLean.Audit.BridgeBSDeRank
import TDLean.Audit.BridgeBSDeL
import TDLean.Audit.BridgeBSDeFinal
import TDLean.Audit.BridgeCxGamma
import TDLean.Audit.BridgeCxInt
import TDLean.Audit.BridgeCxHolo
import TDLean.Audit.ConstructiveWave1404
import TDLean.Audit.ConstructiveWave1405
import TDLean.Audit.TypeSysWave2
import TDLean.Audit.TypeSysWave3
import TDLean.Audit.TypeSysWave3b
import TDLean.Audit.TypeSysWave4
import TDLean.Audit.TypeSysWave5a
import TDLean.Audit.TypeSysWave5b
import TDLean.Audit.TypeSysWave6
import TDLean.Audit.TypeSysWave7
import TDLean.Audit.TypeSysWave8
import TDLean.Audit.TypeSysWave9
import TDLean.Audit.TypeSysWave10
import TDLean.Audit.TypeSysWave11
import TDLean.Millennium.BSD800ThetaGlue
import TDLean.Millennium.BSD800Mellin3
import TDLean.Millennium.BSD800Mellin2
import TDLean.Millennium.BSD800Mellin1
import TDLean.Millennium.BSD800ThetaQ4
import TDLean.Millennium.BSD800ThetaQ3
import TDLean.Millennium.BSD800ThetaQ2
import TDLean.Millennium.BSD800ThetaQ1
import TDLean.Constructive.CxBSD800Ft
import TDLean.Constructive.CxBSD800Th
import TDLean.Constructive.CxBSD800Pe
import TDLean.Constructive.CxBSD800Pd
import TDLean.Constructive.CxBSD800Chi20
import TDLean.Constructive.CxBSD800Lat
import TDLean.Constructive.CxBSD800Pc
import TDLean.Audit.MillenniumBSD11
import TDLean.Audit.MillenniumBSD12
import TDLean.Audit.MillenniumBSD13
import TDLean.Audit.MillenniumBSD14
import TDLean.Audit.MillenniumBSD17
import TDLean.Audit.MillenniumBSD15
import TDLean.Audit.MillenniumBSD16
import TDLean.Audit.MillenniumBSD19
import TDLean.Constructive.CxBSD41Defs
import TDLean.Constructive.CxBSD41Cls1
import TDLean.Constructive.CxBSD41Cls2
import TDLean.Constructive.CxBSD41Cls3
import TDLean.Constructive.CxBSD41Cls4
import TDLean.Constructive.CxBSD41Cls5
import TDLean.Constructive.CxBSD41Cls6
import TDLean.Constructive.CxBSD41Four1
import TDLean.Constructive.CxBSD41Four2a
import TDLean.Constructive.CxBSD41Four2b
import TDLean.Constructive.CxBSD41Four2c
import TDLean.Constructive.CxBSD41Four3
import TDLean.Constructive.CxBSD41Four4
import TDLean.Constructive.CxBSD41Four5
import TDLean.Constructive.CxBSD41Ft
import TDLean.Constructive.CxBSD41Q1
import TDLean.Constructive.CxBSD41Q2
import TDLean.Constructive.CxBSD41Q3
import TDLean.Constructive.CxBSD41Q4
import TDLean.Millennium.BSD41ThetaQ1
import TDLean.Millennium.BSD41ThetaQ2
import TDLean.Millennium.BSD41ThetaQ3
import TDLean.Millennium.BSD41Mellin1
import TDLean.Millennium.BSD41Mellin2
import TDLean.Millennium.BSD41Mellin3
import TDLean.Millennium.BSD41ThetaGlue
import TDLean.Audit.MillenniumBSD20
import TDLean.Audit.MillenniumBSD21
import TDLean.Audit.MillenniumBSD18
import TDLean.Audit.MillenniumBSD22
import TDLean.Audit.MillenniumBSD23
import TDLean.Millennium.BSD41ZeroCx1
import TDLean.Millennium.BSD41ZeroCx2
import TDLean.Millennium.BSD41ZeroCx3
import TDLean.Millennium.BSD41ZeroCx4a
import TDLean.Millennium.BSD41ZeroCx4
import TDLean.Millennium.BSD41ZeroCx5
import TDLean.Millennium.BSD41ZeroCx6
import TDLean.Millennium.BSD41ZeroCx7
import TDLean.Millennium.BSD41ZeroCx8
import TDLean.Millennium.BSD41ZeroCx9
import TDLean.Millennium.BSD41ZeroCx9b
import TDLean.Millennium.BSD41ZeroCx9c
import TDLean.Millennium.BSD41ZeroCx9d
import TDLean.Millennium.BSD41ZeroCx10
import TDLean.Millennium.BSD41ZeroCx11
import TDLean.Millennium.BSD41ZeroCx12
import TDLean.Audit.MillenniumBSD24
import TDLean.Audit.MillenniumBSD25
import TDLean.Audit.MillenniumBSD26
import TDLean.Audit.MillenniumBSD27
import TDLean.Audit.MillenniumBSD28
import TDLean.Audit.MillenniumBSD29
import TDLean.Audit.MillenniumBSD30
import TDLean.Audit.MillenniumGRH1
import TDLean.Audit.MillenniumGRH2
import TDLean.Audit.MillenniumGRH3
import TDLean.Audit.MillenniumGRH4
import TDLean.Audit.MillenniumGRH5
import TDLean.Audit.MillenniumBSD31
import TDLean.Audit.MillenniumBSD32
import TDLean.Audit.MillenniumBSD33
import TDLean.Audit.MillenniumBSD34
import TDLean.Audit.MillenniumBSD35
import TDLean.Audit.MillenniumBSD37
import TDLean.Audit.MillenniumBSD39
import TDLean.Audit.MillenniumTheta1
import TDLean.Audit.MillenniumBSD36
import TDLean.Audit.MillenniumHecke1
import TDLean.Audit.MillenniumHecke2
import TDLean.Audit.MillenniumFricke1
import TDLean.Audit.MillenniumV2
import TDLean.Millennium.BSDp5Desc1
import TDLean.Millennium.BSDp5Desc2
import TDLean.Millennium.BSDp5Desc3
import TDLean.Millennium.BSDp5LOne1
import TDLean.Audit.BridgeBSDp5Curve
import TDLean.Audit.BridgeBSDp5Count
import TDLean.Audit.BridgeBSDp5L
import TDLean.Audit.BridgeBSDp5Trip
import TDLean.Audit.BridgeBSDp5Cover
import TDLean.Audit.BridgeBSDp5Height
import TDLean.Audit.BridgeBSDp5Rank
import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.BSDp5LOne2
import TDLean.Millennium.BSDp5LOne3
import TDLean.Millennium.BSDp5LOne4
import TDLean.Audit.BridgeBSDp5E13
import TDLean.Millennium.BSDp5Gen1
import TDLean.Millennium.BSDp5Gen2
import TDLean.Millennium.BSDp5E29a
import TDLean.Millennium.BSDp5E29b
import TDLean.Millennium.BSDp5E37a
import TDLean.Millennium.BSDp5E37b
import TDLean.Audit.BridgeBSDp5E29
import TDLean.Audit.BridgeBSDp5E37
import TDLean.Millennium.BSDp5Gen3
import TDLean.Millennium.BSDp5Gen4
import TDLean.Millennium.BSDp5E53a
import TDLean.Millennium.BSDp5E53b
import TDLean.Audit.BridgeBSDp5E53
import TDLean.Millennium.BSDp5E61a
import TDLean.Millennium.BSDp5E61b
import TDLean.Audit.BridgeBSDp5E61
import TDLean.Millennium.BSDp5E101a
import TDLean.Millennium.BSDp5E101b
import TDLean.Audit.BridgeBSDp5E101
import TDLean.Millennium.BSDp5E109a
import TDLean.Millennium.BSDp5E109b
import TDLean.Audit.BridgeBSDp5E109
import TDLean.Millennium.BSDp5E149a
import TDLean.Millennium.BSDp5E149b
import TDLean.Audit.BridgeBSDp5E149
import TDLean.Millennium.BSDp5E157a
import TDLean.Millennium.BSDp5E157b
import TDLean.Millennium.BSDp5E173a
import TDLean.Millennium.BSDp5E173b
import TDLean.Millennium.BSDp5E181a
import TDLean.Millennium.BSDp5E181b
import TDLean.Millennium.BSDp5E197a
import TDLean.Millennium.BSDp5E197b
import TDLean.Millennium.BSDp5E229a
import TDLean.Millennium.BSDp5E229b
import TDLean.Millennium.BSDp5E269a
import TDLean.Millennium.BSDp5E269b
import TDLean.Millennium.BSDp5E277a
import TDLean.Millennium.BSDp5E277b
import TDLean.Millennium.BSDp5E293a0
import TDLean.Millennium.BSDp5E293a
import TDLean.Millennium.BSDp5E293b
import TDLean.Millennium.BSDp5Gen5
import TDLean.Millennium.BSDp5E317a0
import TDLean.Millennium.BSDp5E317a1
import TDLean.Millennium.BSDp5E317a
import TDLean.Millennium.BSDp5E317b
import TDLean.Millennium.BSDp5E349a0
import TDLean.Millennium.BSDp5E349a1
import TDLean.Millennium.BSDp5E349a2
import TDLean.Millennium.BSDp5E349a3
import TDLean.Millennium.BSDp5E349a
import TDLean.Millennium.BSDp5E349b0
import TDLean.Millennium.BSDp5E349b
import TDLean.Millennium.BSDp5E373a0
import TDLean.Millennium.BSDp5E373a1
import TDLean.Millennium.BSDp5E373a2
import TDLean.Millennium.BSDp5E373a
import TDLean.Millennium.BSDp5E373b0
import TDLean.Millennium.BSDp5E373b
import TDLean.Millennium.BSDp5E389a0
import TDLean.Millennium.BSDp5E389a1
import TDLean.Millennium.BSDp5E389a2
import TDLean.Millennium.BSDp5E389a3
import TDLean.Millennium.BSDp5E389a
import TDLean.Millennium.BSDp5E389b0
import TDLean.Millennium.BSDp5E389b
import TDLean.Millennium.BSDp5E397a0
import TDLean.Millennium.BSDp5E397a1
import TDLean.Millennium.BSDp5E397a2
import TDLean.Millennium.BSDp5E397a3
import TDLean.Millennium.BSDp5E397a4
import TDLean.Millennium.BSDp5E397a
import TDLean.Millennium.BSDp5E397b0
import TDLean.Millennium.BSDp5E397b
import TDLean.Millennium.BSDp5E421a0
import TDLean.Millennium.BSDp5E421a1
import TDLean.Millennium.BSDp5E421a2
import TDLean.Millennium.BSDp5E421a3
import TDLean.Millennium.BSDp5E421a4
import TDLean.Millennium.BSDp5E421a
import TDLean.Millennium.BSDp5E421b0
import TDLean.Millennium.BSDp5E421b
import TDLean.Millennium.BSDp5E461a0
import TDLean.Millennium.BSDp5E461a1
import TDLean.Millennium.BSDp5E461a2
import TDLean.Millennium.BSDp5E461a3
import TDLean.Millennium.BSDp5E461a4
import TDLean.Millennium.BSDp5E461a
import TDLean.Millennium.BSDp5E461b0
import TDLean.Millennium.BSDp5E461b1
import TDLean.Millennium.BSDp5E461b
import TDLean.Audit.BridgeBSDp5E157
import TDLean.Audit.BridgeBSDp5E181
import TDLean.Audit.BridgeBSDp5E229
import TDLean.Audit.BridgeBSDp5E173
import TDLean.Audit.BridgeBSDp5E197
import TDLean.Audit.BridgeBSDp5E269
import TDLean.Audit.BridgeBSDp5E277
import TDLean.Audit.BridgeBSDp5E293
import TDLean.Audit.BridgeBSDp5E317
import TDLean.Audit.BridgeBSDp5E349
import TDLean.Audit.BridgeBSDp5E373
import TDLean.Audit.BridgeBSDp5E389
import TDLean.Audit.BridgeBSDp5E397
import TDLean.Audit.BridgeBSDp5E421
import TDLean.Audit.BridgeBSDp5E461
import TDLean.Audit.CxEllLiouvilleGuards
import TDLean.Audit.CxEllSymDerivAudit
import TDLean.Audit.CxEllWrAudit
import TDLean.Audit.CxDistWave1
import TDLean.Audit.MillenniumAuditGuards
import TDLean.Audit.CxDistLabelWave1
import TDLean.Audit.CxKgWave1
import TDLean.Audit.CxEllSpecialWave1
import TDLean.Audit.CxSplitHWave1
import TDLean.Audit.CxC1bWave1
import TDLean.Audit.CxSplitHWave2
import TDLean.Audit.HeckeC3QWave1
import TDLean.Audit.CxEllXWave1
import TDLean.Audit.EllLinkGuards
import TDLean.Audit.EllCMGuards
import TDLean.Audit.EllDistGuards
import TDLean.Audit.EllLinkGuards2
import TDLean.Audit.EllWpGuards
import TDLean.Audit.EllID4Guards
import TDLean.Audit.EllApartGuards
import TDLean.Audit.EllApart4Guards
import TDLean.Audit.Topology2DGuards
import TDLean.Audit.Topology3DGuards
import TDLean.Audit.Topology3DLinkGuards
import TDLean.Audit.HeckeC3CxGuards
import TDLean.Audit.HeckeC3CxEllGuards
import TDLean.Audit.HeckeC3CxWGuards
import TDLean.Audit.HeckeC3CxBGuards
import TDLean.Millennium.LemniscateOddTorsion
import TDLean.Millennium.HeckeC4Cocycle
import TDLean.Millennium.HeckeC4
import TDLean.Millennium.LocalNakayama
import TDLean.Millennium.LemniscateIntegral
import TDLean.Millennium.LemniscateIntegralMu4
import TDLean.Constructive.CxQ
import TDLean.Millennium.MonomialSpan
import TDLean.Millennium.V5Assembly
import TDLean.Millennium.V5BirchSum
import TDLean.Millennium.HeckeC5Split
import TDLean.Millennium.QRChoiceFree
import TDLean.Millennium.QRChoiceFreeC5
import TDLean.Constructive.CxClassLimit
import TDLean.Constructive.CxClassLimit2
import TDLean.Constructive.CxClassLimit3
import TDLean.Constructive.CxClassLimit4
import TDLean.Millennium.HeckeC5NT
import TDLean.Millennium.HeckeC5Orbit
import TDLean.Millennium.HeckeC5CRT
import TDLean.Millennium.HeckeC5Assembly
import TDLean.Millennium.HeckeC5NonVacuity
import TDLean.Millennium.HeckeC5Birch
import TDLean.Millennium.HeckeC3Transfer
import TDLean.Millennium.HeckeC3Norm
import TDLean.Millennium.HeckeC3Cx
import TDLean.Millennium.HeckeC3CxTor
import TDLean.Millennium.HeckeC3CxDup
import TDLean.Millennium.HeckeC3CxBirch
import TDLean.Millennium.HeckeC3CxOrb
import TDLean.Millennium.HeckeC3CxEll
import TDLean.Millennium.HeckeC3CxW
import TDLean.Millennium.HeckeC3CxB
import TDLean.Millennium.HeckeC3CxBW
import TDLean.Millennium.HeckeC3CxBFinal
import TDLean.Millennium.HeckeC3HeH
import TDLean.Millennium.HeckeC3Digit
import TDLean.Millennium.HeckeC3Conj
import TDLean.Millennium.HeckeC3Pair
import TDLean.Millennium.HeckeC3Place
import TDLean.Millennium.HeckeC3GaussSq
import TDLean.Millennium.HeckeC3Comb
import TDLean.Millennium.HeckeC3Delta
import TDLean.Millennium.HeckeC3PlaceFinal
import TDLean.Millennium.HeckeC5Relabel
import TDLean.Millennium.HeckeC3PairCong
import TDLean.Millennium.HeckeC3CxMul
import TDLean.Millennium.HeckeC3Label
import TDLean.Millennium.HeckeC3UnramLoc
import TDLean.Millennium.HeckeC3Unram
import TDLean.Millennium.HeckeC3UnramSep
import TDLean.Millennium.HeckeC3TorsorAlg
import TDLean.Millennium.HeckeC3TorsorRoots
import TDLean.Millennium.HeckeC3LocalPC
import TDLean.Millennium.HeckeC3TorsorApart
import TDLean.Millennium.HeckeC3TorBridge
import TDLean.Millennium.HeckeC3EdsRoot
import TDLean.Millennium.HeckeC3OddLoc
import TDLean.Millennium.HeckeC3PolyQuot
import TDLean.Millennium.HeckeC3Frob
import TDLean.Millennium.HeckeC3PseudoDiv
import TDLean.Millennium.HeckeC3GoodU
import TDLean.Millennium.HeckeC3GroupG
import TDLean.Millennium.HeckeC3TorU
import TDLean.Millennium.HeckeC3EDS
import TDLean.Millennium.HeckeC3PolyU
import TDLean.Millennium.HeckeC3FOff
import TDLean.Millennium.HeckeC3AxisZ
import TDLean.Millennium.HeckeC3RouteCLab
import TDLean.Millennium.HeckeC3Inertia
import TDLean.Millennium.HeckeC3PseudoInv
import TDLean.Millennium.HeckeC3Ladder
import TDLean.Millennium.HeckeC3AxisAn
import TDLean.Millennium.HeckeC3AxisRoute
import TDLean.Millennium.HeckeC3WLab
import TDLean.Millennium.HeckeC3TorBridgeU
import TDLean.Millennium.HeckeC3PairCongFamily
import TDLean.Millennium.BSDp1Leg
import TDLean.Millennium.BSDp1Kill
import TDLean.Millennium.BSDp1Descent
import TDLean.Millennium.BSDp1TunnellOrbit
import TDLean.Millennium.BSDp1Tunnell
import TDLean.Millennium.BSDp1TunnellSqrt
import TDLean.Millennium.BSDp1ZhaoCheck
import TDLean.Millennium.BSDp1ZhaoCheckA
import TDLean.Millennium.BSDp1ZhaoCheckB
import TDLean.Millennium.BSDp1ZhaoIff
import TDLean.Millennium.BSDp1SmallS
import TDLean.Millennium.BSDp1SmallS1
import TDLean.Millennium.BSDp1SmallS2
import TDLean.Millennium.BSDp1SmallS3
import TDLean.Millennium.BSDp1SmallS4
import TDLean.Millennium.BSDp1SmallS5
import TDLean.Millennium.BSDp1SmallS6
import TDLean.Millennium.BSDp1SmallS7
import TDLean.Millennium.BSDp1SmallS8
import TDLean.Millennium.BSDp1SmallS9
import TDLean.Millennium.BSDp1SmallS10
import TDLean.Millennium.BSDp1SmallS11
import TDLean.Millennium.BSDp1SmallS12
import TDLean.Millennium.BSDp1SmallS13
import TDLean.Millennium.BSDp1SmallSAll
import TDLean.Millennium.BSDp1BCCong
import TDLean.Millennium.BSDp1BCRep
import TDLean.Millennium.BSDp1BC
import TDLean.Millennium.BSDp1BCCurve
import TDLean.Millennium.BSDp1FastS
import TDLean.Millennium.BSDp1FastS1
import TDLean.Millennium.BSDp1FastS2
import TDLean.Millennium.BSDp1FastS3
import TDLean.Millennium.BSDp1FastS4
import TDLean.Millennium.BSDp1FastS5
import TDLean.Millennium.BSDp1FastS6
import TDLean.Millennium.BSDp1FastS7
import TDLean.Millennium.BSDp1FastS8
import TDLean.Millennium.BSDp1FastS9
import TDLean.Millennium.BSDp1FastS10
import TDLean.Millennium.BSDp1FastS11
import TDLean.Millennium.BSDp1FastS12
import TDLean.Millennium.BSDp1FastS13
import TDLean.Millennium.BSDp1FastS14
import TDLean.Millennium.BSDp1FastSAll
import TDLean.Constructive.CxClassLimit5
import TDLean.Constructive.CxClassLimit6
import TDLean.Constructive.CxClassLimit7
import TDLean.Constructive.CxClassLimit8
import TDLean.Constructive.CxEllTheta
import TDLean.Constructive.CxEllProd
import TDLean.Constructive.CxEllFejU
import TDLean.Constructive.CxEllCoef
import TDLean.Constructive.CxEllCore
import TDLean.Constructive.CxEllLiouville
import TDLean.Constructive.CxEllSym
import TDLean.Constructive.CxEllDeriv
import TDLean.Constructive.CxEllWr
import TDLean.Constructive.CxDist1
import TDLean.Constructive.CxDist2
import TDLean.Constructive.CxDist3
import TDLean.Constructive.CxDist4
import TDLean.Constructive.CxDistLabel
import TDLean.Constructive.CxC1Cls
import TDLean.Constructive.CxKg
import TDLean.Constructive.CxEllSpecial
import TDLean.Constructive.CxSplitH
import TDLean.Constructive.CxSplitH2
import TDLean.Constructive.CxC1Shell
import TDLean.Constructive.CxC1b
import TDLean.Constructive.CxThetaShift
import TDLean.Constructive.CxSplitH3
import TDLean.Constructive.CxSplitHSym
import TDLean.Constructive.CxEllX
import TDLean.Constructive.CxEllX2
import TDLean.Constructive.CxEllX3
import TDLean.Constructive.CxEllDup
import TDLean.Constructive.CxEllLinkD
import TDLean.Constructive.CxEllLinkB
import TDLean.Constructive.CxEllPer
import TDLean.Constructive.CxEllUniq
import TDLean.Constructive.CxEllThInt
import TDLean.Constructive.CxEllCM
import TDLean.Constructive.CxEllDist
import TDLean.Constructive.CxEllLinkF
import TDLean.Constructive.CxEllLinkN
import TDLean.Constructive.CxEllLinkJ
import TDLean.Constructive.CxEllLinkK
import TDLean.Constructive.CxEllLinkV
import TDLean.Constructive.CxEllLink
import TDLean.Constructive.CxEllWp
import TDLean.Constructive.CxEllID4
import TDLean.Constructive.CxEllID4b
import TDLean.Constructive.CxEllApart
import TDLean.Constructive.CxEllApart2
import TDLean.Constructive.CxEllApart3
import TDLean.Constructive.CxEllOrbit
import TDLean.Constructive.CxEllHInv
import TDLean.Constructive.CxEllApart4
import TDLean.Constructive.CxEllOrbTors
import TDLean.Constructive.EllMulAlg
import TDLean.Constructive.EllGoodModel
import TDLean.Constructive.CxHsConj
import TDLean.Constructive.CxLgHs
import TDLean.Constructive.CxLgHs2
import TDLean.Constructive.CxLgIsog

-- Synthesis and the symbol ladder -- one wave (06-synthesis/; 00-04 of the ladder completed)
import TDLean.Foundations.AxiomSets
import TDLean.Foundations.Diagonal
import TDLean.Foundations.Tables
import TDLean.Synthesis.Cores
import TDLean.Synthesis.Tower
import TDLean.Symbols.Polygon
import TDLean.Symbols.Refutations
import TDLean.Symbols.Square
import TDLean.Audit.FoundationsWave1
import TDLean.Audit.SynthesisWave1
import TDLean.Audit.SymbolsWave2

-- Unnamed-results wave (00-foundations/, 06-synthesis/): restatements of every unnamed Coq result
import TDLean.Foundations.CoqCover1
import TDLean.Foundations.CoqCover2
import TDLean.Foundations.CoqCover3
import TDLean.Foundations.CoqCover4
import TDLean.Foundations.CoqCover5
import TDLean.Foundations.CoqCover7
import TDLean.Foundations.CoqCover8
import TDLean.Foundations.CoqCover9
import TDLean.Synthesis.CoqCover1
import TDLean.Synthesis.CoqCover2
import TDLean.Synthesis.CoqCover4
import TDLean.Synthesis.CoqCover5
import TDLean.Synthesis.CoqCover6
import TDLean.Audit.FoundationsCover1
import TDLean.Audit.FoundationsCover2
import TDLean.Audit.FoundationsCover3
import TDLean.Audit.FoundationsCover4
import TDLean.Audit.FoundationsCover5
import TDLean.Audit.FoundationsCover7
import TDLean.Audit.FoundationsCover8
import TDLean.Audit.FoundationsCover9
import TDLean.Audit.SynthesisCover1
import TDLean.Audit.SynthesisCover2
import TDLean.Audit.SynthesisCover4
import TDLean.Audit.SynthesisCover5
import TDLean.Audit.SynthesisCover6

-- AI/ML, physics, cascade, experiments -- one wave (ai-ml/, physics/, cascade/, experiments/plddt_spectral/coq/)
import TDLean.AIML.Agents
import TDLean.AIML.AgentsProofLimits
import TDLean.AIML.Codec
import TDLean.AIML.ComputerBalanced
import TDLean.AIML.ComputerCodeGen
import TDLean.AIML.ComputerIso
import TDLean.AIML.Language
import TDLean.AIML.Learning
import TDLean.AIML.LearningDiamond
import TDLean.AIML.Memory
import TDLean.AIML.SAT3
import TDLean.AIML.SAT3English
import TDLean.AIML.SAT3Operations
import TDLean.AIML.Transformer
import TDLean.AIML.TransformerTemporal
import TDLean.Physics.Resonance
import TDLean.Physics.Tables
import TDLean.Physics.ThreeBody
import TDLean.Cascade.Observable
import TDLean.Cascade.Tower
import TDLean.Experiments.Gershgorin
import TDLean.Experiments.PLDDT
import TDLean.Audit.AIMLWave1
import TDLean.Audit.PhysicsWave1
import TDLean.Audit.CascadeWave1
import TDLean.Audit.ExperimentsWave1

-- ARC-AGI and biology -- one wave (arc-agi/, biology/)
import TDLean.Biology.Helix
import TDLean.Biology.HelixArith
import TDLean.Biology.Protein
import TDLean.Biology.Drug
import TDLean.Biology.GeneticCode
import TDLean.Biology.BioCategory
import TDLean.Biology.Spectral
import TDLean.Biology.Dirac
import TDLean.Audit.BiologyWave1
import TDLean.ARC.Grid
import TDLean.ARC.Geometry
import TDLean.ARC.GeometryBench
import TDLean.ARC.Fiber
import TDLean.ARC.Homomorphism
import TDLean.ARC.Gauge
import TDLean.ARC.Sphere
import TDLean.ARC.Grammar
import TDLean.ARC.Derivation
import TDLean.ARC.Components
import TDLean.ARC.ComponentRules
import TDLean.ARC.Categorical
import TDLean.ARC.TaskCategory
import TDLean.ARC.TwoCategory
import TDLean.ARC.Kleisli
import TDLean.ARC.Bench
import TDLean.ARC.BenchCompositional
import TDLean.ARC.Soundness
import TDLean.ARC.Lifting
import TDLean.ARC.Integrated
import TDLean.ARC.Reader
import TDLean.ARC.Landscape
import TDLean.ARC.GHSBridge
import TDLean.ARC.Semiprime
import TDLean.ARC.AIMO
import TDLean.ARC.Period6
import TDLean.ARC.Fredholm
import TDLean.Audit.ARCWave1
import TDLean.Audit.ARCWave2
-- arc-agi unnamed Coq results (phase 2)
import TDLean.ARC.CoqCover1
import TDLean.ARC.CoqCover2
import TDLean.ARC.CoqCover3
import TDLean.ARC.CoqCover4
import TDLean.ARC.CoqCover10
import TDLean.ARC.CoqCover11
import TDLean.ARC.CoqCover12
import TDLean.ARC.CoqCover20
import TDLean.ARC.CoqCover30
import TDLean.ARC.CoqCover31
import TDLean.ARC.CoqCover32
import TDLean.ARC.CoqCover33
import TDLean.ARC.CoqCover34
import TDLean.ARC.CoqCover40
import TDLean.Audit.ARCCover1
import TDLean.Audit.ARCCover2
import TDLean.Audit.ARCCover3
import TDLean.Audit.ARCCover4
import TDLean.Audit.ARCCover10
import TDLean.Audit.ARCCover11
import TDLean.Audit.ARCCover12
import TDLean.Audit.ARCCover20
import TDLean.Audit.ARCCover30
import TDLean.Audit.ARCCover31
import TDLean.Audit.ARCCover32
import TDLean.Audit.ARCCover33
import TDLean.Audit.ARCCover34
import TDLean.Audit.ARCCover40
import TDLean.PNT.NewmanBricks
import TDLean.Audit.SpectralNewmanWave1

-- Unnamed Coq results, symbol ladder (01-05 symbol dirs): restatement guards (TDLean.Symbols.CoqCover*)
import TDLean.Audit.SymbolsCover1
import TDLean.Audit.SymbolsCover2
import TDLean.Audit.SymbolsCover10
import TDLean.Audit.SymbolsCover11
import TDLean.Audit.SymbolsCover12
import TDLean.Audit.SymbolsCover20
import TDLean.Audit.SymbolsCover21
import TDLean.Audit.SymbolsCover22
import TDLean.Audit.SymbolsCover23
import TDLean.Audit.SymbolsCover24
import TDLean.Audit.SymbolsCover30
import TDLean.Audit.SymbolsCover31
import TDLean.Audit.SymbolsCover32
import TDLean.Audit.SymbolsCover33
import TDLean.Audit.SymbolsCover34
import TDLean.Audit.SymbolsCover35
import TDLean.Audit.SymbolsCover36
import TDLean.Audit.SymbolsCover37
import TDLean.Audit.SymbolsCover40
import TDLean.Audit.SymbolsCover41
import TDLean.Audit.SymbolsCover42
import TDLean.Audit.SymbolsCover43
import TDLean.Audit.SymbolsCover44
import TDLean.Audit.SymbolsCover45
import TDLean.Audit.SymbolsCover50
import TDLean.Audit.SymbolsCover51
import TDLean.Audit.SymbolsCover52
import TDLean.Audit.SymbolsCover60
import TDLean.Audit.SymbolsCover61
import TDLean.Audit.SymbolsCover62
import TDLean.Audit.SpectralZerosWave1
import TDLean.Audit.SpectralZerosWave2

-- Unnamed Coq results, category-topos/ and packages/ (agCP): restatements + guards
import TDLean.Category.CoqCover1
import TDLean.Category.CoqCover2
import TDLean.Category.CoqCover3
import TDLean.Category.CoqCover4
import TDLean.Category.CoqCover20
import TDLean.Category.CoqCover21
import TDLean.Category.CoqCover22
import TDLean.Category.CoqCover23
import TDLean.Category.CoqCover24
import TDLean.Category.CoqCover25
import TDLean.Category.CoqCover26
import TDLean.Packages.CoqCover1
import TDLean.Packages.CoqCover2
import TDLean.Packages.CoqCover3
import TDLean.Packages.CoqCover4
import TDLean.Audit.CategoryCover1
import TDLean.Audit.CategoryCover2
import TDLean.Audit.CategoryCover3
import TDLean.Audit.CategoryCover4
import TDLean.Audit.CategoryCover20
import TDLean.Audit.CategoryCover21
import TDLean.Audit.CategoryCover22
import TDLean.Audit.CategoryCover23
import TDLean.Audit.CategoryCover24
import TDLean.Audit.CategoryCover25
import TDLean.Audit.CategoryCover26
import TDLean.Audit.PackagesCover1
import TDLean.Audit.PackagesCover2
import TDLean.Audit.PackagesCover3
import TDLean.Audit.PackagesCover4
import TDLean.Millennium.CoqCover1
import TDLean.Millennium.CoqCover2
import TDLean.Millennium.CoqCover3
import TDLean.Complexity.CoqCover1
import TDLean.Complexity.CoqCover2
import TDLean.Complexity.CoqCover3
import TDLean.Complexity.CoqCover4
import TDLean.Geometry.CoqCover1
import TDLean.Geometry.CoqCover2
import TDLean.Geometry.CoqCover3
import TDLean.Geometry.CoqCover4
import TDLean.Geometry.CoqCover5
import TDLean.Geometry.CoqCover6
import TDLean.Geometry.CoqCover7
import TDLean.Geometry.CoqCover8
import TDLean.Geometry.CoqCover9
import TDLean.Geometry.CoqCover10
import TDLean.Geometry.CoqCover11
import TDLean.Audit.MillenniumCover1
import TDLean.Audit.MillenniumCover2
import TDLean.Audit.MillenniumCover3
import TDLean.Audit.ComplexityCover1
import TDLean.Audit.ComplexityCover2
import TDLean.Audit.ComplexityCover3
import TDLean.Audit.ComplexityCover4
import TDLean.Audit.GeometryCover1
import TDLean.Audit.GeometryCover2
import TDLean.Audit.GeometryCover3
import TDLean.Audit.GeometryCover4
import TDLean.Audit.GeometryCover5
import TDLean.Audit.GeometryCover6
import TDLean.Audit.GeometryCover7
import TDLean.Audit.GeometryCover8
import TDLean.Audit.GeometryCover9
import TDLean.Audit.GeometryCover10
import TDLean.Audit.BSDCubeIndex
import TDLean.Audit.GeometryCover11
import TDLean.Audit.ConstructiveNatLogSqrt
import TDLean.Core.ConstructiveRewordEnum
import TDLean.AIML.ConstructiveReword
import TDLean.ARC.ConstructiveReword
import TDLean.Category.ConstructiveReword
import TDLean.Complexity.ConstructiveReword
import TDLean.Experiments.ConstructiveReword
import TDLean.Foundations.ConstructiveReword
import TDLean.Millennium.ConstructiveReword
import TDLean.NumberTheory.ConstructiveReword
import TDLean.Packages.ConstructiveReword
import TDLean.Spectral.ConstructiveReword
import TDLean.Symbols.ConstructiveReword
import TDLean.Synthesis.ConstructiveReword
import TDLean.Audit.ConstructiveReword
import TDLean.Audit.ConstructiveA2
import TDLean.Core.FiniteList
import TDLean.Core.FiniteEnum
import TDLean.Core.FiniteRange
import TDLean.Core.CountingFinite
import TDLean.Core.FiniteBridge
import TDLean.NumberTheory.ZModEnumeration
import TDLean.Core.ConstructiveCount
import TDLean.AIML.ConstructiveCount
import TDLean.ARC.ConstructiveCount
import TDLean.Biology.ConstructiveCount
import TDLean.Category.ConstructiveCount
import TDLean.Complexity.ConstructiveCount
import TDLean.Experiments.ConstructiveCount
import TDLean.Millennium.ConstructiveCount
import TDLean.Packages.ConstructiveCount
import TDLean.Spectral.ConstructiveCount
import TDLean.Symbols.ConstructiveCount
import TDLean.Audit.CoreFinite
import TDLean.Audit.CoreFiniteBridge
import TDLean.Audit.ConstructiveCount
import TDLean.Core.QRat
import TDLean.NumberTheory.QRatBridge
import TDLean.Symbols.ConstructiveQ
import TDLean.Geometry.ConstructiveQ
import TDLean.Foundations.ConstructiveQ
import TDLean.Millennium.ConstructiveQ
import TDLean.NumberTheory.ConstructiveQ
import TDLean.Packages.ConstructiveQ
import TDLean.Complexity.ConstructiveQ
import TDLean.AIML.ConstructiveQ
import TDLean.ARC.ConstructiveQ
import TDLean.Biology.ConstructiveQ
import TDLean.Audit.CoreQRat
import TDLean.Audit.CoreQRatBridge
import TDLean.Audit.ConstructiveQ
import TDLean.Dynamics.Iterate
import TDLean.Algorithms.Matching.Basic
import TDLean.Algorithms.Matching.GaleShapley
import TDLean.Algorithms.Matching.Input
import TDLean.Algorithms.Matching.StrategyProof
import TDLean.Simulations.Matching
import TDLean.Audit.DynamicsMatching
import TDLean.Core.SetTac
import TDLean.NumberTheory.Sym3Core
import TDLean.Factor.PrimesCore
import TDLean.Factor.GraphCore
import TDLean.Factor.EvaluationCore
import TDLean.Factor.MobiusCore
import TDLean.Factor.PureBridgeCore
import TDLean.Core.CompileRec
import TDLean.Constructive.CxQPoly
import TDLean.Goals.PNT
import TDLean.Goals.Dirichlet
import TDLean.Constructive.CxMertens1
import TDLean.Constructive.CxD4Chi
import TDLean.Constructive.CxD4Exp
import TDLean.Constructive.CxD4Main
