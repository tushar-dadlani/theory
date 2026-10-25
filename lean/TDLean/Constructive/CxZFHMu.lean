/-
  TDLean.Constructive.CxZFHMu -- **W416: the Perron contour for `1/ζ` in a zero-free half-plane**.

  * `Cx.gU`: `1/ζ = (s−1)/G` on a `GReg`, holomorphic on every disk with one modulus (`Cx.gfam_U`), equal to
    `Σ μ(n)n^{−s}` on `Re s > 1` (`Cx.gU_mu`);
  * on the contour data `Cx.ZFC`: `1/ζ` made total by clamping (`Cx.ZFC.ruT`), holomorphic on the rectangle
    (`Cx.ZFC.holo_ruT`), and **`∮ (1/ζ)·x^s/s ds = 0`** (`Cx.ZFC.contour_valM`: no pole, since `G(1) = 1` and the
    rectangle stays right of `0`); on the right edge `1/ζ = Σ μ(n)n^{−s}` (`Cx.ZFC.edge_mu`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFHSides
import TDLean.Constructive.CxMuContour

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section
variable (Rg : GReg)

/-- **`1/ζ = (s−1)/G`** on the region. -/
def gU (s : Cx) (h : Rg.D s) : Cx :=
  (s + -ofR (R.ofQ 1)) * inv (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta 1 Rg.S s (Rg.edom s h).1 (Rg.edom s h).2)
    ⟨Rg.K, Rg.apart s h⟩

theorem gU_resp {a b : Cx} (h : Eqv a b) (ha : Rg.D a) (hb : Rg.D b) : Eqv (gU Rg a ha) (gU Rg b hb) :=
  mul_respects (add_respects h (eqv_refl _)) (inv_resp (add_respects (eqv_refl _)
    (mul_respects (add_respects h (eqv_refl _)) (eta_eqv _ _ _ _ h))) _ _)

/-- **`(s−1)/G = Σ μ(n) n^{−s}`** on `Re s ≥ 1 + 1/(j₀+1)`. -/
theorem gU_mu {j0 : Nat} {s : Cx} (h : Rg.D s) (h0 : ZHalf j0 s) : Eqv (gU Rg s h) (muSer j0 s h0) := by
  have hE := Rg.edom s h
  have hZ := zeta_eqv_zetaC h0 hE.1 hE.2 ⟨j0, pdom_of_zhalf h0⟩
  have hG := G_zetaC hE.1 hE.2 ⟨j0, pdom_of_zhalf h0⟩
  have hU := zeta_muSer h0
  have hGU : Eqv ((ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta 1 Rg.S s hE.1 hE.2) * muSer j0 s h0)
      (s + -ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects (eqv_symm hG) (eqv_refl _)) (eqv_trans (assoc3' _ _ _)
      (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_symm hZ) (eqv_refl _)) hU)) (mone_alg _)))
  unfold gU
  exact eqv_trans (mul_respects (eqv_symm hGU) (eqv_refl _)) (eqv_trans (ru_alg _ _ _)
    (eqv_trans (mul_respects (eqv_refl _) (mul_inv _ _)) (mone_alg _)))

section
variable {w : Q} (hw : Q.Le 0 w) {m : Nat} (hDB : Q.Le (mq 4 * rho m) w)

include hw hDB in
/-- **`1/ζ` holomorphic on every disk, one modulus.** -/
theorem gfam_U : HoloFam (GDisk Rg (w := w) (m := m)) (fun i s hs => gU Rg s (gnd8 Rg hDB i hs)) :=
  fam_congr (fam_mul (gfam_sub1 Rg hDB) (fam_inv (fam_add (fam_const _ one_le_mq1)
      (fam_mul (gfam_sub1 Rg hDB) (gfam_eT Rg hw hDB))) (gqden_apart Rg hw hDB)))
    fun i _ hs => mul_respects (eqv_refl _) (inv_resp (add_respects (eqv_refl _)
      (mul_respects (eqv_refl _) (greT_eq Rg hw hDB i hs))) _ _)

end

end

namespace ZFC

variable (P : ZFC)

/-- `1/ζ`, total by clamping. -/
def ruT (s : Cx) : Cx := gU P.reg (P.gcl s) (P.gcl_in s)

theorem ruT_respects {a b : Cx} (h : Eqv a b) : Eqv (P.ruT a) (P.ruT b) :=
  gU_resp _ (P.gcl_respects h) _ _

theorem ruT_eq {s : Cx} (h : ZR P.σR P.Y s) : Eqv (P.ruT s) (gU P.reg s h) :=
  gU_resp _ (P.gcl_eqv h) _ _

/-- **One derivative modulus and bound for `1/ζ` on the rectangle.** -/
theorem ru_deriv :
    ∃ (G : (z : Cx) → P.rP.In z → Cx) (ω : Nat → Nat) (B B' : Nat),
      HasDerivOnD P.rP.In (fun z _ => P.ruT z) G ω ∧ (∀ z (_ : P.rP.In z), R.Le (norm (P.ruT z)) (R.ofQ (mq B))) ∧
        ∀ z hz, R.Le (norm (G z hz)) (R.ofQ (mq B')) := by
  obtain ⟨Gf, ω, B, B', hf⟩ := gfam_U P.reg (w4_nonneg P.mP) (m := P.mP) (Q.le_refl _)
  refine ⟨fun z hz => Gf (P.gIdx z hz) z (P.gIdx_mem z hz), fun k => ω k + (16 * P.mP + 15), B, B', ?_,
    fun z hz => R.le_of_eqv_of_le (norm_respects (eqv_trans (P.ruT_eq (P.rP_in hz))
      (gU_resp _ (eqv_refl _) _ _))) ((hf (P.gIdx z hz)).2.1 z (P.gIdx_mem z hz)),
    fun z hz => (hf (P.gIdx z hz)).2.2 z (P.gIdx_mem z hz)⟩
  intro k z h hz hzh hh
  have hh1 := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_right (ω k) _)))
  have hh2 := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_left _ (ω k))))
  have r := (hf (P.gIdx z hz)).1 k z h (P.gIdx_mem z hz) (P.gIdx_mem2 z h hz hh2) hh1
  have e1 : Eqv (P.ruT (z + h)) (gU P.reg (z + h)
      (gnd8 P.reg (Q.le_refl _) (P.gIdx z hz) (P.gIdx_mem2 z h hz hh2))) :=
    P.ruT_eq (P.rP_in hzh)
  have e0 : Eqv (P.ruT z) (gU P.reg z (gnd8 P.reg (Q.le_refl _) (P.gIdx z hz) (P.gIdx_mem z hz))) :=
    P.ruT_eq (P.rP_in hz)
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects e1 (neg_respects e0))
    (eqv_refl _))) r

theorem holo_ruT : HoloOn P.rP.In (fun z _ => P.ruT z) := by
  obtain ⟨G, ω, B, B', hd, hb, hb'⟩ := P.ru_deriv
  exact ⟨G, ω, B, B', hd, hb, hb'⟩

/-- **The contour integrand** `(1/ζ(s)) · x^s/s`. -/
def Fm (N : Nat) (z : Cx) : Cx := P.ruT z * Hx N z

theorem Fm_respects (N : Nat) {a b : Cx} (h : Eqv a b) : Eqv (P.Fm N a) (P.Fm N b) :=
  mul_respects (P.ruT_respects h) (Hx_respects N h)

/-- **`∮ (1/ζ) x^s/s ds = 0`**: no pole inside. -/
theorem contour_valM (N : Nat) {ω : Nat → Nat} (hF : UCS P.rP.In (P.Fm N) ω) :
    Eqv (rint (P.Fm N) P.rP hF P.rP_bd) (ofR (R.ofQ 0)) := by
  have hDe : ∀ {a b : Cx}, Eqv a b → P.rP.In a → P.rP.In b := fun h ha => Rct.In_respects h ha
  obtain ⟨G1, ω1, B1, B1', d1, b1, b1'⟩ := holo_mul P.holo_ruT (P.holo_Hx N)
  have hP1e : ∀ {a b : Cx}, Eqv a b → Eqv (P.ruT a * Hx N a) (P.ruT b * Hx N b) :=
    fun h => mul_respects (P.ruT_respects h) (Hx_respects N h)
  have hP1 := ucs_of_deriv hDe hP1e d1 b1'
  have c1 := rect_cauchy hP1e hP1 d1 (M := P.T + 4) (by omega) P.rP (fun _ h => h) P.rP_bd
  exact eqv_trans (rint_congr hF (hP1.mono fun _ h => h) P.rP_bd P.rP_bd fun z _ => eqv_refl _) c1

/-- **On the right edge, `1/ζ = Σ μ(n) n^{−s}`.** -/
theorem edge_mu (t : R) :
    Eqv (P.ruT (pz (cj P.jc) P.T t)) (muSer P.jc (pz (cj P.jc) P.T t) (hzj P.jc P.T t)) := by
  have hin : P.rP.In (pz (cj P.jc) P.T t) := vp_in P.rP (Q.le_of_lt P.hσc) (Q.le_refl _) t
  have hZ := P.rP_in hin
  exact eqv_trans (P.ruT_eq hZ) (gU_mu P.reg hZ (hzj P.jc P.T t))

end ZFC

end Cx

end TDLean.Constructive
