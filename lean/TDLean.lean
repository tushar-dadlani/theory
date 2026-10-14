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

import TDLean.Audit
