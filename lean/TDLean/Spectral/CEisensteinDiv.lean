/-
  TDLean.Spectral.CEisensteinDiv

  ORACLE: spectral-theory/CEisensteinDiv.v

  WHAT THE ROCQ FILE PROVES. Euclidean division in `ℤ[ω]` (CEisenstein's `Eis`,
  `ω² = −1 − ω`, norm `N = a² − ab + b²`): the ring laws as a `ring_theory` record
  (`EisRing`, with `emul_distr_l`); rounding to nearest over `ℤ`,
  `rnd A n = (2A + n) / (2n)`, satisfies `−n ≤ 2(A − n·rnd A n) < n` for `n > 0`
  (`rnd_bound`); with `t = z·conj d`, `n = N d`, the quotient `equo z d` rounds `t/n`
  coordinatewise and `erem z d = z − d·equo z d` (`euclid_eq`); for `d ≠ 0`,
  `N (erem z d) < N d` (`euclid`, via `4 N(r) ≤ 3 N(d)`). Helpers: `enorm_scalar`,
  `emul_scalar`.

  MATHLIB IDENTIFICATIONS. Through `CEisenstein.toQA : Eis ≃+* QuadraticAlgebra ℤ (-1) (-1)`,
  `equo`/`erem` are the quotient and remainder of a `EuclideanDomain` structure on
  mathlib's `QuadraticAlgebra ℤ (-1) (-1)` (`instEuclideanDomain`, with
  `r a b := |N a| < |N b|`), and `toQA (equo z d) = toQA z / toQA d`,
  `toQA (erem z d) = toQA z % toQA d` (`toQA_equo`, `toQA_erem`). Consequently `ℤ[ω]` is a
  principal ideal ring and a unique factorisation domain (`isPrincipalIdealRing`,
  `uniqueFactorizationMonoid`) — neither is stated in Rocq. `EisRing` is the
  `ComplexField.RingTheory` record (the literal Rocq `ring_theory`); the commutative ring is
  mathlib's, transported by `toQA`. Rocq's `Z.div` (floor) is Lean's `Int` `/` here (the
  divisor `2n` is `≥ 0`; both give `0` at `n = 0`).

  FINDINGS. All true as stated. The proof's key step is `s = conj d · r` for the rounding
  error `s = t − n q`, so `N s = n N r` (Rocq goes through `d s = n r` and cancels `n`).
  At `d = 0` the definitions give `equo z 0 = 0`, `erem z 0 = z`, matching mathlib's
  `quotient_zero` convention.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEisensteinUnits
import TDLean.Spectral.ComplexField
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

namespace TDLean.Spectral.CEisensteinDiv

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinUnits

/-- Transcription of `esub`. -/
def esub (z w : Eis) : Eis := eadd z (eopp w)

/-! ## A. `ℤ[ω]` is a commutative ring -/

/-- ORACLE: spectral-theory/CEisensteinDiv.v : emul_distr_l. -/
theorem emul_distr_l (x y z : Eis) : emul (eadd x y) z = eadd (emul x z) (emul y z) := by
  ext <;> simp [emul, eadd] <;> ring

/-- ORACLE: spectral-theory/CEisensteinDiv.v : EisRing. The Rocq `ring_theory` record. (The
commutative ring itself is mathlib's `QuadraticAlgebra ℤ (-1) (-1)` via `toQA`.) -/
theorem EisRing : ComplexField.RingTheory ezero eone eadd emul esub eopp where
  Radd_0_l := eadd_0
  Radd_comm := eadd_comm
  Radd_assoc x y z := (eadd_assoc x y z).symm
  Rmul_1_l := emul_1
  Rmul_comm := emul_comm
  Rmul_assoc x y z := (emul_assoc x y z).symm
  Rdistr_l := emul_distr_l
  Rsub_def _ _ := rfl
  Ropp_def := eadd_opp

theorem toQA_esub (z w : Eis) : toQA (esub z w) = toQA z - toQA w := by
  rw [sub_eq_add_neg]; ext <;> simp [toQA, esub, eadd, eopp]

/-! ## B. rounding to nearest over `ℤ` -/

/-- Transcription of `rnd`: `(2A + n) / (2n)` (floor division for `n ≥ 0`). -/
def rnd (A n : ℤ) : ℤ := (2 * A + n) / (2 * n)

/-- ORACLE: spectral-theory/CEisensteinDiv.v : rnd_bound. -/
theorem rnd_bound (A n : ℤ) (hn : 0 < n) :
    -n ≤ 2 * (A - n * rnd A n) ∧ 2 * (A - n * rnd A n) < n := by
  unfold rnd
  have h1 := Int.emod_add_mul_ediv (2 * A + n) (2 * n)
  have h2 := Int.emod_nonneg (2 * A + n) (show 2 * n ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos (2 * A + n) (show 0 < 2 * n by omega)
  constructor <;> nlinarith

/-! ## C. quotient and remainder -/

/-- Transcription of `equo`: round `z·conj d / N d` coordinatewise. -/
def equo (z d : Eis) : Eis :=
  ⟨rnd (emul z (econj d)).ea (CEisenstein.enorm d), rnd (emul z (econj d)).eb (CEisenstein.enorm d)⟩

/-- Transcription of `erem`. -/
def erem (z d : Eis) : Eis := esub z (emul d (equo z d))

/-- ORACLE: spectral-theory/CEisensteinDiv.v : euclid_eq. -/
theorem euclid_eq (z d : Eis) : z = eadd (emul d (equo z d)) (erem z d) := by
  apply toQA.injective
  rw [toQA_eadd, erem, toQA_esub]; ring

/-- ORACLE: spectral-theory/CEisensteinDiv.v : enorm_scalar. -/
theorem enorm_scalar (n : ℤ) : CEisenstein.enorm ⟨n, 0⟩ = n * n := by simp [CEisenstein.enorm]

/-- ORACLE: spectral-theory/CEisensteinDiv.v : emul_scalar. -/
theorem emul_scalar (n : ℤ) (q : Eis) : emul ⟨n, 0⟩ q = ⟨n * q.ea, n * q.eb⟩ := by
  ext <;> simp [emul]

/-- The key identity: the rounding error `s = z·conj d − N(d)·q` is `conj d · r`. -/
theorem err_eq (z d q : Eis) :
    (⟨(emul z (econj d)).ea - CEisenstein.enorm d * q.ea,
      (emul z (econj d)).eb - CEisenstein.enorm d * q.eb⟩ : Eis)
      = emul (econj d) (esub z (emul d q)) := by
  ext <;> simp [emul, econj, esub, eadd, eopp, CEisenstein.enorm] <;> ring

/-- ORACLE: spectral-theory/CEisensteinDiv.v : euclid. The division theorem. -/
theorem euclid (z d : Eis) (hd : d ≠ ezero) :
    z = eadd (emul d (equo z d)) (erem z d) ∧
      CEisenstein.enorm (erem z d) < CEisenstein.enorm d := by
  refine ⟨euclid_eq z d, ?_⟩
  set n := CEisenstein.enorm d with hn_def
  have hn : 0 < n := lt_of_le_of_ne (enorm_nonneg d) (fun h => hd ((enorm_zero d).1 h.symm))
  set t := emul z (econj d)
  have hqa : (equo z d).ea = rnd t.ea n := rfl
  have hqb : (equo z d).eb = rnd t.eb n := rfl
  obtain ⟨ha1, ha2⟩ := rnd_bound t.ea n hn
  obtain ⟨hb1, hb2⟩ := rnd_bound t.eb n hn
  set sa := t.ea - n * (equo z d).ea with hsa
  set sb := t.eb - n * (equo z d).eb with hsb
  rw [← hqa, ← hsa] at ha1 ha2
  rw [← hqb, ← hsb] at hb1 hb2
  have hs : CEisenstein.enorm ⟨sa, sb⟩ = n * CEisenstein.enorm (erem z d) := by
    rw [hsa, hsb, hn_def, err_eq, enorm_mul, enorm_econj]; rfl
  have hns : CEisenstein.enorm ⟨sa, sb⟩ = sa * sa - sa * sb + sb * sb := rfl
  clear_value sa sb t
  have hbound : 4 * (n * CEisenstein.enorm (erem z d)) ≤ 3 * (n * n) := by
    rw [← hs, hns]
    nlinarith [mul_nonneg (show 0 ≤ n + 2 * sa by omega) (show 0 ≤ n + 2 * sb by omega),
      mul_nonneg (show 0 ≤ n - 2 * sa by omega) (show 0 ≤ n - 2 * sb by omega),
      mul_nonneg (show 0 ≤ n + 2 * sa by omega) (show 0 ≤ n - 2 * sa by omega),
      mul_nonneg (show 0 ≤ n + 2 * sb by omega) (show 0 ≤ n - 2 * sb by omega)]
  have h4 : 4 * CEisenstein.enorm (erem z d) ≤ 3 * n := by
    by_contra h
    push_neg at h
    nlinarith
  have := enorm_nonneg (erem z d)
  omega

/-! ## D. mathlib: `ℤ[ω]` is a Euclidean domain -/

theorem toQA_ezero : toQA ezero = 0 := rfl

theorem norm_nonneg' (x : EisQA) : 0 ≤ QuadraticAlgebra.norm x := by
  rw [show x = toQA (toQA.symm x) by simp, ← enorm_eq_norm]; exact enorm_nonneg _

/-- `ℤ[ω] = QuadraticAlgebra ℤ (-1) (-1)` is a Euclidean domain, with quotient `equo`,
remainder `erem` and the norm as Euclidean function. -/
instance instEuclideanDomain : EuclideanDomain EisQA where
  __ := inferInstanceAs (CommRing EisQA)
  exists_pair_ne := ⟨toQA ezero, toQA eone, fun h => absurd (toQA.injective h) (by decide)⟩
  quotient a b := toQA (equo (toQA.symm a) (toQA.symm b))
  quotient_zero a := by
    have h0 : toQA.symm (0 : EisQA) = ezero := rfl
    have h1 : equo (toQA.symm a) ezero = ezero := by
      ext <;> simp [equo, rnd, CEisenstein.enorm, ezero]
    rw [h0, h1]; rfl
  remainder a b := toQA (erem (toQA.symm a) (toQA.symm b))
  quotient_mul_add_remainder_eq a b := by
    have := congrArg toQA (euclid_eq (toQA.symm a) (toQA.symm b))
    rw [toQA_eadd, toQA_emul] at this
    simpa using this.symm
  r a b := (QuadraticAlgebra.norm a).natAbs < (QuadraticAlgebra.norm b).natAbs
  r_wellFounded := (measure fun a : EisQA => (QuadraticAlgebra.norm a).natAbs).wf
  remainder_lt a b hb := by
    have hb' : toQA.symm b ≠ ezero := by
      intro h; apply hb; rw [← toQA.apply_symm_apply b, h]; rfl
    have h := (euclid (toQA.symm a) (toQA.symm b) hb').2
    rw [enorm_eq_norm, enorm_eq_norm, RingEquiv.apply_symm_apply] at h
    have h0 := norm_nonneg' (toQA (erem (toQA.symm a) (toQA.symm b)))
    omega
  mul_left_not_lt a b hb := by
    have h1 : 1 ≤ QuadraticAlgebra.norm b := by
      have h0 := norm_nonneg' b
      have hne : QuadraticAlgebra.norm b ≠ 0 := by
        intro h
        have : CEisenstein.enorm (toQA.symm b) = 0 := by rw [enorm_eq_norm]; simpa using h
        rw [CEisenstein.enorm_zero] at this
        exact hb (by rw [← toQA.apply_symm_apply b, this]; rfl)
      omega
    have ha := norm_nonneg' a
    simp only [map_mul, not_lt]
    rw [Int.natAbs_mul]
    have : (QuadraticAlgebra.norm a).natAbs * 1 ≤
        (QuadraticAlgebra.norm a).natAbs * (QuadraticAlgebra.norm b).natAbs :=
      Nat.mul_le_mul_left _ (by omega)
    simpa using this

/-- Bridge: `equo` is mathlib's `/` of this Euclidean domain. -/
theorem toQA_equo (z d : Eis) : toQA (equo z d) = toQA z / toQA d := by
  change _ = toQA (equo (toQA.symm (toQA z)) (toQA.symm (toQA d))); simp

/-- Bridge: `erem` is mathlib's `%` of this Euclidean domain. -/
theorem toQA_erem (z d : Eis) : toQA (erem z d) = toQA z % toQA d := by
  change _ = toQA (erem (toQA.symm (toQA z)) (toQA.symm (toQA d))); simp

/-- `ℤ[ω]` is a principal ideal ring (not stated in Rocq). -/
theorem isPrincipalIdealRing : IsPrincipalIdealRing EisQA := inferInstance

/-- `ℤ[ω]` is a unique factorisation domain (not stated in Rocq). -/
theorem uniqueFactorizationMonoid : UniqueFactorizationMonoid EisQA := inferInstance

end TDLean.Spectral.CEisensteinDiv
