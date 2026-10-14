/-
  TDLean.Spectral.CGoursatLin

  ORACLE: spectral-theory/CGoursatLin.v

  What the Rocq file proves. Additivity in the integrand: of the Coq Riemann integral
  (`RInt_plus`, for `a ≤ b`, any witnesses), of the componentwise complex integral `Cintf`
  (`Cintf_add`, `a ≤ b`), of the segment integral (`seg_int_add`) and of the triangle
  boundary integral (`tri_int_add`); and `CcontC` is closed under pointwise `+`
  (`CcontC_add`).

  mathlib identification. All four are `intervalIntegral.integral_add`: `RiemannInt pr` is
  `∫ x in a..b, f x` for every witness (`RiemannInt.RiemannInt_eq`), `Cintf` is the
  interval integral (`CIntegral2.Cintf_eq`), and edges/triangles are `CTriangle.edge`,
  `CTriangle.tri_int` (bridge `CTriangle.tri_int_eq_seg_int`). `edgeₗ a b` and `tri_intₗ`
  bundle the edge and triangle integrals as `ℂ`-linear maps `C(ℂ, ℂ) →ₗ[ℂ] ℂ`
  (`tri_int_linear`).

  Findings. The hypothesis `a ≤ b` of `RInt_plus` and `Cintf_add` is unnecessary (Lean
  statements drop it). The witness `Hfg` (continuity of `f + g`) is derivable from `Hf`,
  `Hg` (`CcontC_add`) and is dropped. For the triangle, only continuity of `f`, `g` along
  the three edges is used; the Coq form with `CcontC` is `tri_int_add`.
  No `Admitted` in the Rocq file.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CTriangle
import Mathlib.Topology.ContinuousMap.Algebra

namespace TDLean.Spectral.CGoursatLin

open MeasureTheory TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral
  TDLean.Spectral.CSegInt TDLean.Spectral.CTriangle

/-- ORACLE: spectral-theory/CGoursatLin.v : RInt_plus.
    For every Coq witness; the hypothesis `a ≤ b` is not needed. -/
theorem RInt_plus (g1 g2 : ℝ → ℝ) (a b : ℝ) (pr1 : RiemannInt.Riemann_integrable g1 a b)
    (pr2 : RiemannInt.Riemann_integrable g2 a b)
    (pr : RiemannInt.Riemann_integrable (fun x => g1 x + g2 x) a b) :
    RiemannInt.RiemannInt pr = RiemannInt.RiemannInt pr1 + RiemannInt.RiemannInt pr2 := by
  rw [RiemannInt.RiemannInt_eq, RiemannInt.RiemannInt_eq, RiemannInt.RiemannInt_eq]
  exact intervalIntegral.integral_add pr1.intervalIntegrable pr2.intervalIntegrable

/-- ORACLE: spectral-theory/CGoursatLin.v : Cintf_add.
    The Coq hypotheses `Ccont f1`, `Ccont f2`; `a ≤ b` is not needed. -/
theorem Cintf_add (f1 f2 : ℝ → ℂ) (hf1 : Ccont f1) (hf2 : Ccont f2) (a b : ℝ) :
    Cintf (fun u => f1 u + f2 u) a b = Cintf f1 a b + Cintf f2 a b := by
  have h1 := (Ccont_iff f1).1 hf1
  have h2 := (Ccont_iff f2).1 hf2
  rw [Cintf_eq hf1, Cintf_eq hf2,
    Cintf_eq (f := fun u => f1 u + f2 u) ((Ccont_iff _).2 (h1.add h2))]
  exact intervalIntegral.integral_add (h1.intervalIntegrable a b) (h2.intervalIntegrable a b)

/-- ORACLE: spectral-theory/CGoursatLin.v : CcontC_add. -/
theorem CcontC_add (f g : ℂ → ℂ) (hf : CcontC f) (hg : CcontC g) :
    CcontC fun z => f z + g z := fun γ hγ =>
  (Ccont_iff _).2 (((Ccont_iff _).1 (hf γ hγ)).add ((Ccont_iff _).1 (hg γ hγ)))

/-- Edge additivity, assuming only continuity along the segment. -/
theorem edge_add (f g : ℂ → ℂ) (a b : ℂ) (hf : Continuous fun u => f (seg a b u))
    (hg : Continuous fun u => g (seg a b u)) :
    edge (fun z => f z + g z) a b = edge f a b + edge g a b := by
  simp only [edge, add_mul]
  exact intervalIntegral.integral_add ((hf.mul continuous_const).intervalIntegrable 0 1)
    ((hg.mul continuous_const).intervalIntegrable 0 1)

/-- ORACLE: spectral-theory/CGoursatLin.v : seg_int_add. (Coq `seg_int`; the witness for
    `f + g` is `CcontC_add`.) -/
theorem seg_int_add (f g : ℂ → ℂ) (hf : CcontC f) (hg : CcontC g) (a b : ℂ) :
    seg_int (fun z => f z + g z) a b = seg_int f a b + seg_int g a b := by
  have h1 := continuous_seg_of_CcontC hf a b
  have h2 := continuous_seg_of_CcontC hg a b
  rw [seg_int_eq h1, seg_int_eq h2, seg_int_eq (f := fun z => f z + g z) (h1.add h2)]
  exact edge_add f g a b h1 h2

/-- ORACLE: spectral-theory/CGoursatLin.v : tri_int_add. -/
theorem tri_int_add (f g : ℂ → ℂ) (hf : CcontC f) (hg : CcontC g) (v0 v1 v2 : ℂ) :
    tri_int (fun z => f z + g z) v0 v1 v2 = tri_int f v0 v1 v2 + tri_int g v0 v1 v2 := by
  simp only [tri_int]
  rw [edge_add f g v0 v1 (continuous_seg_of_CcontC hf _ _) (continuous_seg_of_CcontC hg _ _),
    edge_add f g v1 v2 (continuous_seg_of_CcontC hf _ _) (continuous_seg_of_CcontC hg _ _),
    edge_add f g v2 v0 (continuous_seg_of_CcontC hf _ _) (continuous_seg_of_CcontC hg _ _)]
  ring

/-- The edge integral as a `ℂ`-linear map on continuous functions. -/
noncomputable def edgeₗ (a b : ℂ) : C(ℂ, ℂ) →ₗ[ℂ] ℂ where
  toFun f := edge f a b
  map_add' f g := edge_add f g a b (f.continuous.comp (Ccont_seg a b))
    (g.continuous.comp (Ccont_seg a b))
  map_smul' c f := by
    simp only [edge, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
    exact intervalIntegral.integral_const_mul c _

/-- The triangle integral as a `ℂ`-linear map on continuous functions. -/
noncomputable def tri_intₗ (v0 v1 v2 : ℂ) : C(ℂ, ℂ) →ₗ[ℂ] ℂ :=
  edgeₗ v0 v1 + (edgeₗ v1 v2 + edgeₗ v2 v0)

theorem tri_intₗ_apply (v0 v1 v2 : ℂ) (f : C(ℂ, ℂ)) :
    tri_intₗ v0 v1 v2 f = tri_int f v0 v1 v2 := rfl

/-- `tri_int_add` through the linear map. -/
theorem tri_int_linear (v0 v1 v2 : ℂ) (f g : C(ℂ, ℂ)) :
    tri_int (⇑(f + g)) v0 v1 v2 = tri_int f v0 v1 v2 + tri_int g v0 v1 v2 :=
  (tri_intₗ v0 v1 v2).map_add f g

end TDLean.Spectral.CGoursatLin
