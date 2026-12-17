/-
  TDLean.Constructive.CxZetaLogDeriv -- **W393–394: step 2a, `G′/G` on the chain's disks and on the cover**.

  * `Cx.ChainHyp.chain_ld`: on a disk of the chain with `|G(centre)| ≥ 1/(k+1)` and `A·2(k+1) ≤ 2^t`,
    **`|G′(w)| ≤ 8(m′+1)(16(t+1)+2)·|G(w)|`** within `θR₀` of the centre (`m′ = 128(2m+1)+127`): Borel–Carathéodory
    bounds the disk's logarithm `L` by `16(t+1)+1` on a `3/4` disk, and Cauchy's estimate at `w` bounds `L′ = G′/G`.

  * `Cx.zeta1D`: `G′ = η + (s−1)η′`; `Cx.zeta_ld_gen`, `Cx.ld_upper`, `Cx.ld_lower` (conjugation, `Cx.zeta1D_conj_norm`);
  * **`Cx.zeta_ld_cover`** (W394, step 2a): under `ZeroFreeHalfPlaneU σ₀` there is `K₁` with
    **`|G′(s)| ≤ (K₁ + LTn(T))·|G(s)|`** on `σ_L + 4ρ + θ ≤ Re s ≤ 2`, `|Im s| ≤ T`, where `LTn(T)` is linear in the bit
    length `t(T)` of `A(T)·k_max(T)`; since `A`, `k_max` are fixed compositions of polynomials in `T`, this is `≪ log T`
    (that last step is not yet a lemma).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaCover
import TDLean.Constructive.CxCauchyLip
import TDLean.Constructive.CxIntHolo
import TDLean.Constructive.CxBudgetTools
import TDLean.Constructive.CxLogDerivHolo
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

abbrev q34 : Q := ⟨3, 4, by decide⟩
abbrev q13 : Q := ⟨1, 3, by decide⟩

/-- The Cauchy disk index at the target point: `4/(m′+1) = R₀/4`. -/
abbrev mD (m : Nat) : Nat := 128 * (2 * m + 1) + 127

theorem q_le1_of9 {e : Q} (h : Q.Le (e * mq (4 * (1 + 1) + 1)) 1) : Q.Le e 1 := by
  unfold Q.Le mq ofInt at *
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl] at *
  push_cast at *; omega

theorem lam_bd {L : R} {ε : Q} {t : Nat} (hL : R.Le L (R.ofQ (mq t))) (hε : Q.Le ε 1) :
    R.Le (R.ofQ (mq 4) * (L + R.ofQ ε) * R.ofQ (mq (3 + 1)) + R.ofQ ε) (R.ofQ (mq (16 * (t + 1) + 1))) := by
  refine R.le_trans (R.add_le_add (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 4))
    (R.add_le_add hL (R.ofQ_le hε))) (R.ofQ_le (ofInt_nonneg _))) (R.ofQ_le hε)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.mul (.mul (.const (mq 4)) (.add (.const (mq t)) (.const 1))) (.const (mq (3 + 1))))
    (.const 1)) (e2 := .const (mq (16 * (t + 1) + 1))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
      push_cast; iring

theorem nrm_ofR_inv_le (M : Nat) : R.Le (norm (ofR (R.ofQ (invSucc M)))) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _)))
    (R.ofQ_le (Q.le_trans (invSucc_anti (Nat.zero_le M)) (by unfold Q.Le mq ofInt invSucc; decide))))

theorem q_inv_mul_le (n : Nat) : Q.Le (invSucc n * mq n) (mq 1) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega

theorem scale_le {X : Cx} {n : Nat} (h : R.Le (norm X) (R.ofQ (mq n))) :
    R.Le (norm (ofR (R.ofQ (invSucc n)) * X)) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg
    (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg n)))) (norm_nonneg _))
    (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg n) h) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (invSucc n)) (.const (mq n))) (e2 := .const (invSucc n * mq n)) fun _ => Q.eqv_refl _))
      (R.ofQ_le (q_inv_mul_le n)))))

theorem unscale_le {X : Cx} {n : Nat} {B : R} (h : R.Le (norm (ofR (R.ofQ (invSucc n)) * X)) B) :
    R.Le (norm X) (R.ofQ (mq (n + 1)) * B) := by
  have h1 : R.Le (R.ofQ (invSucc n) * norm X) B :=
    R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (R.eqv_symm (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg n)))))
      (norm_nonneg _)) (R.le_of_eqv_of_le (R.eqv_symm (norm_ofR_mul _ _)) h)
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm X] (e1 := .var 0)
    (e2 := .mul (.const (mq (n + 1))) (.mul (.const (invSucc n)) (.var 0))) fun v => ?_))
    (R.mul_le_mul_ofQ (ofInt_nonneg _) h1)
  simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

theorem tri_sub_alg (z w c : Cx) : Eqv (z + -c) ((z + -w) + (w + -c)) :=
  ⟨RE.eqv [z.re, w.re, c.re] (e1 := .add (.var 0) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) fun v => by qrc,
    RE.eqv [z.im, w.im, c.im] (e1 := .add (.var 0) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) fun v => by qrc⟩

theorem norm_tri3 (z w c : Cx) : R.Le (norm (z + -c)) (norm (z + -w) + norm (w + -c)) :=
  R.le_of_eqv_of_le (norm_respects (tri_sub_alg z w c)) (norm_add_le _ _)

/-- `4ρ(m′) + R₀/2 = (3/4)R₀`. -/
theorem q_dD (m : Nat) : Q.Le (mq 4 * rho (mD m) + invSucc 1 * invSucc (8 * (2 * m + 1) + 7))
    (q34 * invSucc (8 * (2 * m + 1) + 7)) := by
  unfold Q.Le mq ofInt rho invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring_nf; omega

theorem q_34R (m : Nat) : Q.Le (q34 * invSucc (8 * (2 * m + 1) + 7)) (mq 4 * rho (2 * m + 1)) := by
  unfold Q.Le mq ofInt rho invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

theorem q_hc1 (M : Nat) : Q.Le ((1 + q13) * (mq (M + 1) * invSucc (4 * M + 3)) + -q13) 0 := by
  unfold Q.Le mq ofInt invSucc
  simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  push_cast; iring_nf; omega

theorem q_hc2 (M : Nat) :
    Q.Le ((1 + q13) * mq (M + 1) + (mq (2 * (M + 1)) * (mq (M + 1) * invSucc (4 * M + 3)) + -mq (2 * (M + 1)))) 0 := by
  unfold Q.Le mq ofInt invSucc
  simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  push_cast
  have h0 : (0 : Int) ≤ (M : Int) := Int.natCast_nonneg M
  have h2 := Int.mul_nonneg h0 h0
  have h3 := Int.mul_nonneg h2 h0
  iring_nf; iring_nf at h2 h3; omega

theorem mul_inv_mul (a b : Cx) (h : Apart0 b) : Eqv a ((a * inv b h) * b) :=
  eqv_symm (eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl a)
    (eqv_trans (mul_comm _ _) (mul_inv b h))) (mul_one a)))

namespace ChainHyp

variable (C : ChainHyp)

/-- **`G′/G` on a disk of the chain**: `|G′(w)| ≤ 8(m′+1)(16(t+1)+2)·|G(w)|` within `θR₀` of a centre with
`|G| ≥ 1/(k+1)`, `A·2(k+1) ≤ 2^t`. -/
theorem chain_ld (x : Q) (hlo : Q.Le (C.σL + mq 4 * rho C.m) x) (hhi : Q.Le (x + mq 4 * rho C.m) 3) {k t : Nat}
    (hk : R.Le (R.ofQ (invSucc k)) (norm (C.G (ctr x C.y0)))) (ht : C.A * (2 * (k + 1)) ≤ 2 ^ t) {w : Cx}
    (hw : R.Le (norm (w + -ctr x C.y0)) (R.ofQ C.st)) :
    R.Le (norm (C.G' w)) (R.ofQ (mq (16 * (t + 1) + 1 + 1)) * R.ofQ (mq (2 * (1 * 2)) * mq (2 * (mD C.m + 1)))
      * norm (C.G w)) := by
  have hD := C.hD_mk hlo hhi
  have hA1 : 1 ≤ C.A * (2 * (k + 1)) := Nat.le_trans C.hA1 (Nat.le_mul_of_pos_right _ (by omega))
  have hε0 : Q.Le 0 ((cR C.mT ((C.mkH x hlo hhi).LamL * 4) (C.Kt x hlo hhi + 1) +
      cR C.mT ((C.mkH x hlo hhi).LamL * 4) (C.Kt x hlo hhi + 1)) +
      (cR C.mT ((C.mkH x hlo hhi).LamL * 4) (C.Kt x hlo hhi + 1) +
      cR C.mT ((C.mkH x hlo hhi).LamL * 4) (C.Kt x hlo hhi + 1))) :=
    add_nonneg (add_nonneg (cR_nonneg _ _ _) (cR_nonneg _ _ _)) (add_nonneg (cR_nonneg _ _ _) (cR_nonneg _ _ _))
  -- the disk `DB w m′` lies in the `3/4` disk
  have hin34 : ∀ z, DB w (mD C.m) z → R.Le (norm (z + -ctr x C.y0)) (R.ofQ (q34 * C.R0)) := fun z hz =>
    R.le_trans (norm_tri3 z w _) (R.le_trans (R.add_le_add hz hw) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))
      (R.ofQ_le (q_dD C.m))))
  have hsub : ∀ z, DB w (mD C.m) z → DB (C.mkH x hlo hhi).c0 C.mT z := fun z hz =>
    R.le_trans (hin34 z hz) (R.ofQ_le (q_34R C.m))
  have hbc : ∀ z, DB w (mD C.m) z →
      R.Le (norm ((C.mkH x hlo hhi).lgT hD z)) (R.ofQ (mq (16 * (t + 1) + 1))) := fun z hz =>
    R.le_trans ((C.mkH x hlo hhi).log_bc' hD rfl C.aS_nonneg (mT := C.mT) (mB := 2 * C.Kt x hlo hhi + 1)
      (Kt := C.Kt x hlo hhi) (n := 3) (A := C.A) (BG := C.BG) (k0 := k) (C.hin_mk hlo hhi) C.G' C.hG'e
      (C.hder_mk hlo hhi) (fun w hw => C.g'bd w (C.disk_reg hlo hhi hw)) C.hA1
      (fun w hw => C.abd w (C.disk_reg hlo hhi hw)) hk (R0 := C.R0) (θ := q34) (invSucc_nonneg _) (q_R0 _)
      (by decide) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const q34) (.const (invSucc 3))) (e2 := .const 1)
        fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) (by decide) (two_lt_pow _)
      (R.le_trans (hin34 z hz) (R.le_of_eqv (RE.eqv [] (e1 := .const (q34 * C.R0))
        (e2 := .mul (.const q34) (.const C.R0)) fun _ => Q.eqv_refl _))))
      (lam_bd (lnat_le_pow2 (by omega)) (q_le1_of9 (q_eps _ _)))
  have hder0 := (C.mkH x hlo hhi).lgT_hasDeriv hD rfl C.aS_nonneg (C.hin_mk hlo hhi) C.G' C.hG'e (C.hder_mk hlo hhi)
  have hder1 := hasDerivOnD_mono hsub hder0
  have hderF := cmulD hder1 (ofR (R.ofQ (invSucc (16 * (t + 1) + 1)))) (nrm_ofR_inv_le _)
  have hG' : ∀ w, DB (C.mkH x hlo hhi).c0 (C.mkH x hlo hhi).m w → R.Le (norm (C.G' w)) (R.ofQ (mq C.BG)) :=
    fun w hw => C.g'bd w (C.disk_reg hlo hhi hw)
  have hc1 : R.Le (R.abs (R.ofQ (invSucc (16 * (t + 1) + 1)))) (R.ofQ (mq 1)) :=
    R.le_of_eqv_of_le (R.eqv_symm (norm_ofR _)) (nrm_ofR_inv_le _)
  have cd := cauchy_deriv (F := fun z => ofR (R.ofQ (invSucc (16 * (t + 1) + 1))) * (C.mkH x hlo hhi).lgT hD z)
    (F' := fun z => ofR (R.ofQ (invSucc (16 * (t + 1) + 1))) * (C.mkH x hlo hhi).lgTD hD C.G' z)
    (z0 := w) (m := mD C.m) (BF := 1) (BF' := C.BG * (2 * (C.K + 1))) hderF
    (fun h => mul_respects (eqv_refl _) ((C.mkH x hlo hhi).lgT_resp hD h))
    (fun h => mul_respects (eqv_refl _) ((C.mkH x hlo hhi).lgTD_resp hD C.hG'e h))
    (fun z hz => scale_le (hbc z hz))
    (fun z _ => norm_ofR_le_one hc1 ((C.mkH x hlo hhi).lgTD_bd hD hG' z))
    (fun z hz => scale_le (hbc z (ds_db_gen hz)))
    (r := invSucc (4 * mD C.m + 3)) (α := q13) (β := mq (2 * (mD C.m + 1))) (Q.le_refl _) (invSucc_nonneg _)
    (by decide) (ofInt_nonneg _) (q_hc1 _) (q_hc2 _) (z := w) (r1 := 0) (j := 4 * mD C.m + 3)
    (R.le_of_eqv (norm_zero_eqv (sub_self_zero w))) (Q.le_of_eqv (by
      unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring_nf))
  have hL := unscale_le cd
  -- `L′ = G′/G` at `w`
  have hwa : R.Le (norm (w + -ctr x C.y0)) (R.ofQ C.aS) := R.le_trans hw (R.ofQ_le (q_st_le C.m))
  have hfix := sqP_fix C.aS_nonneg hwa
  have e1 : Eqv (C.G' w) ((C.mkH x hlo hhi).lgTD hD C.G' w * C.G (sqP x C.y0 C.aS w)) :=
    eqv_trans (C.hG'e (eqv_symm hfix)) (mul_inv_mul _ _ _)
  refine R.le_of_eqv_of_le (norm_respects e1) (R.le_trans (norm_mul_le _ _) (R.le_trans
    (R.mul_le_mul_nonneg hL (norm_nonneg _)) (R.mul_le_mul_left' ?_ (R.le_of_eqv (norm_respects (C.hGe hfix))))))
  exact R.le_trans (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))))
    (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (16 * (t + 1) + 1 + 1) * (mq (2 * (1 * 2)) * mq (2 * (mD C.m + 1)))))
      (e2 := .mul (.const (mq (16 * (t + 1) + 1 + 1))) (.const (mq (2 * (1 * 2)) * mq (2 * (mD C.m + 1)))))
      fun _ => Q.eqv_refl _))

end ChainHyp

/-! ## Step 2: `ζ′/ζ` on the cover -/

/-- **`G′ = η + (s−1)η′`** for `G = (s−1)ζ = 1 + (s−1)η`. -/
abbrev zeta1D (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) : Cx :=
  ofR (R.ofQ 0) + (ofR (R.ofQ 1) * eta j S s hs hS + (s + -ofR (R.ofQ 1)) * etaD j S s hs hS)

theorem zeta1D_resp {j S j' S' : Nat} {a b : Cx} (ha : ZStrip j a) (hSa : R.Le (norm a) (R.ofQ (mq S)))
    (hb : ZStrip j' b) (hSb : R.Le (norm b) (R.ofQ (mq S'))) (h : Eqv a b) :
    Eqv (zeta1D j S a ha hSa) (zeta1D j' S' b hb hSb) :=
  add_respects (eqv_refl _) (add_respects (mul_respects (eqv_refl _) (eta_eqv _ _ _ _ h))
    (mul_respects (add_respects h (eqv_refl _)) (etaD_eqv _ _ _ _ h)))

theorem zeta1D_bd {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) :
    R.Le (norm (zeta1D j S s hs hS)) (R.ofQ (mq (0 + (1 * etaB j S + (S + 1) * etaDB j S)))) :=
  bd_add norm_zero_le (bd_add (bd_mul one_le_mq1 (eta_norm_le _ _)) (bd_mul (bd_add hS (bd_neg one_le_mq1))
    (etaD_norm_le _ _)))

theorem zD_conj_alg (s e d : Cx) :
    Eqv (conj (ofR (R.ofQ 0) + (ofR (R.ofQ 1) * e + (s + -ofR (R.ofQ 1)) * d)))
      (ofR (R.ofQ 0) + (ofR (R.ofQ 1) * conj e + (conj s + -ofR (R.ofQ 1)) * conj d)) :=
  eqv_trans (cj_add _ _) (add_respects (cj_ofR _) (eqv_trans (cj_add _ _) (add_respects
    (eqv_trans (cj_mul _ _) (mul_respects (cj_ofR _) (eqv_refl _)))
    (eqv_trans (cj_mul _ _) (mul_respects (eqv_trans (cj_add _ _) (add_respects (eqv_refl _)
      (eqv_trans (cj_neg _) (neg_respects (cj_ofR _))))) (eqv_refl _))))))

theorem zeta1D_conj_norm {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hs' : ZStrip j (conj s)) (hS' : R.Le (norm (conj s)) (R.ofQ (mq S))) :
    R.Eqv (norm (zeta1D j S (conj s) hs' hS')) (norm (zeta1D j S s hs hS)) :=
  R.eqv_trans (norm_respects (eqv_symm (eqv_trans (zD_conj_alg s _ _) (add_respects (eqv_refl _)
    (add_respects (mul_respects (eqv_refl _) (eta_conj hs hS hs' hS'))
      (mul_respects (eqv_refl _) (etaD_conj hs hS hs' hS'))))))) (cj_norm _)

theorem ofQ_mul_nn {a b : Q} (ha : Q.Le 0 a) (hb : Q.Le 0 b) : R.Le (R.ofQ 0) (R.ofQ a * R.ofQ b) :=
  R.le_trans (R.ofQ_le (Q.mul_nonneg ha hb)) (R.le_of_eqv (RE.eqv [] (e1 := .const (a * b))
    (e2 := .mul (.const a) (.const b)) fun _ => Q.eqv_refl _))

/-- **`|G′| ≤ L|G|` at the `J`-th centre's disk**, `L = 8(m′+1)(16(t+1)+2)`, `A·2(iterK 11 A J + 1) ≤ 2^t`. -/
theorem zeta_ld_gen {σ0 : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) {m0 j Sy m : Nat} {y0 : Q}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (h3 : Q.Le (σ0 + invSucc m0) 3)
    (hm : Q.Le (mq 4 * rho m) 1) (hy : Q.Le (Q.abs y0) (mq Sy)) {A : Nat} (hA1 : 1 ≤ A)
    (hA : ∀ w, Reg (σ0 + invSucc m0) y0 w → R.Le (norm (Gz hj h0 h3 hy w)) (R.ofQ (mq A))) (J : Nat)
    (hrange : ∀ i, i ≤ J → Q.Le ((σ0 + invSucc m0) + mq 4 * rho m) (2 + -(mq i * (invSucc 1 * invSucc (8 * (2 * m + 1) + 7)))) ∧
      Q.Le ((2 + -(mq i * (invSucc 1 * invSucc (8 * (2 * m + 1) + 7)))) + mq 4 * rho m) 3)
    {s : Cx} (hs : Reg (σ0 + invSucc m0) y0 s)
    (hsJ : R.Le (norm (s + -ctr (2 + -(mq J * (invSucc 1 * invSucc (8 * (2 * m + 1) + 7)))) y0))
      (R.ofQ (invSucc 1 * invSucc (8 * (2 * m + 1) + 7))))
    {t : Nat} (ht : A * (2 * (iterK 11 A J + 1)) ≤ 2 ^ t)
    {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))) :
    R.Le (norm (zeta1D j' S' s hs' hS')) (R.ofQ (mq (16 * (t + 1) + 1 + 1)) *
      R.ofQ (mq (2 * (1 * 2)) * mq (2 * (mD m + 1))) * norm (zeta1 j' S' s hs' hS')) := by
  obtain ⟨K, hK⟩ := hz m0 (Sy + 4)
  obtain ⟨ω, hd⟩ := zeta1_hasDerivE j (Sy + 4)
  have hder := Gz_der hj h0 h3 hy hd
  have low : ∀ w, Reg (σ0 + invSucc m0) y0 w → R.Le (R.ofQ (invSucc K)) (norm (Gz hj h0 h3 hy w)) := fun w _ =>
    hK j (Sy + 4) (clR (σ0 + invSucc m0) y0 w) (clR_strip hj w) (clR_norm h0 h3 hy w) (clR_norm h0 h3 hy w)
      (R.le_trans (R.le_of_eqv R.ofQ_add) (R.clampQ_lo _ _ _))
  have lip : ∀ w w', Reg (σ0 + invSucc m0) y0 w → Reg (σ0 + invSucc m0) y0 w' →
      R.Le (norm (Gz hj h0 h3 hy w + -Gz hj h0 h3 hy w'))
        (R.ofQ (mq (0 + (1 * etaB j (Sy + 4) + (Sy + 4 + 1) * etaDB j (Sy + 4)) + 1)) * norm (w + -w')) :=
    fun w w' hw hw' => reg_lip h0 (fun h => Gz_resp hj h0 h3 hy h)
      (fun a b ha hb hab => deriv_lip (fun h ha => reg_resp h ha) hder (fun z _ => Gz'_bd hj h0 h3 hy z)
        (fun h => Gz_resp hj h0 h3 hy h) ha hb hab) hw hw'
  let C : ChainHyp := ⟨Gz hj h0 h3 hy, Gz' hj h0 h3 hy, σ0 + invSucc m0, y0, m, K,
    0 + (1 * etaB j (Sy + 4) + (Sy + 4 + 1) * etaDB j (Sy + 4)) + 1, 0 + (1 * etaB j (Sy + 4) + (Sy + 4 + 1) * etaDB j (Sy + 4)),
    A, ω, fun h => Gz_resp hj h0 h3 hy h, fun h => Gz'_resp hj h0 h3 hy h, hm, hA1,
    low, lip, hA, fun w _ => Gz'_bd hj h0 h3 hy w, hder⟩
  have hc2 : Reg (σ0 + invSucc m0) y0 (ctr 2 y0) :=
    ⟨R.ofQ_le (Q.le_trans h1 (by decide)), R.ofQ_le (by decide), R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects
      (RE.eqv [] (e1 := .add (.const y0) (.neg (.const y0))) (e2 := .const 0) fun v => by qr2)) (R.abs_of_nonneg (R.le_refl _))))
      (R.ofQ_le (by decide))⟩
  have hk0 : R.Le (R.ofQ (invSucc 11)) (norm (C.G (ctr 2 y0))) :=
    R.le_of_le_of_eqv (zeta1_start (reg_edom hj h0 h3 hy hc2).1 (reg_edom hj h0 h3 hy hc2).2)
      (norm_respects (eqv_symm (Gz_eq hj h0 h3 hy hc2 _ _)))
  have hcJ := C.chain_low 2 hk0 J hrange J (Nat.le_succ J)
  obtain ⟨hlo, hhi⟩ := hrange J (Nat.le_refl J)
  have fin := C.chain_ld _ hlo hhi hcJ ht hsJ
  have e := reg_edom hj h0 h3 hy hs
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (zeta1D_resp hs' hS' e.1 e.2 (eqv_refl _))
    (eqv_symm (Gz'_eq hj h0 h3 hy hs)))) (R.le_trans fin (R.mul_le_mul_left'
      (ofQ_mul_nn (ofInt_nonneg _) (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)))
      (R.le_of_eqv (norm_respects (Gz_eq hj h0 h3 hy hs hs' hS')))))

/-- The bit length of the chain's rate at height `≤ T`: `t(T) = ⌊log₂(A(T)·2(k_max+1))⌋ + 1`. -/
abbrev tT (j m T : Nat) : Nat := Nat.log2 (Az j (T + 1) * (2 * (iterK 11 (Az j (T + 1)) (64 * m + 65) + 1))) + 1

/-- The log-derivative constant at height `≤ T`. -/
abbrev LTn (j m T : Nat) : Nat := (16 * (tT j m T + 1) + 1 + 1) * (2 * (1 * 2) * (2 * (mD m + 1)))

theorem lt_const_eqv (a b c : Nat) : R.Eqv (R.ofQ (mq a) * R.ofQ (mq b * mq c)) (R.ofQ (mq (a * (b * c)))) :=
  RE.eqv [] (e1 := .mul (.const (mq a)) (.const (mq b * mq c))) (e2 := .const (mq (a * (b * c)))) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-- **Above height `3`**: `|G′(s)| ≤ LTn(T)|G(s)|` for `σ_L + 4ρ + θ ≤ Re s ≤ 2`, `3 ≤ Im s ≤ T`. -/
theorem ld_upper {σ0 : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (T : Nat) {s : Cx} (hre : R.Le (R.ofQ (sLo σ0 m0 m)) s.re)
    (hre2 : R.Le s.re (R.ofQ 2)) (him : R.Le (R.ofQ 3) s.im) (him2 : R.Le s.im (R.ofQ (mq T)))
    {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))) :
    R.Le (norm (zeta1D j' S' s hs' hS')) (R.ofQ (mq (LTn j m T)) * norm (zeta1 j' S' s hs' hS')) := by
  obtain ⟨y, J, hy, hy2, hJb, hrange, hs, hsJ⟩ := upper_read h0 hm T hre hre2 him him2
  have hA1 : 1 ≤ Az j (T + 1) := Nat.mul_pos (by omega) (by omega)
  have ht : Az j (T + 1) * (2 * (iterK 11 (Az j (T + 1)) J + 1)) ≤ 2 ^ tT j m T :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (iterK_mono 11 _ hA1 hJb))))
      (Nat.le_of_lt Nat.lt_log2_self)
  have h3 : Q.Le (σ0 + invSucc m0) 3 := Q.le_trans h1 (by decide)
  have hc := zeta_ld_gen hz hj h0 h1 h3 hm hy hA1 (fun w hw => Gz_poly_bd hj h0 h3 hy hy2 hw) J hrange hs hsJ ht hs' hS'
  exact R.le_trans hc (R.mul_le_mul_nonneg (R.le_of_eqv (lt_const_eqv _ _ _)) (norm_nonneg _))

/-- **Below height `−3`**, by conjugation. -/
theorem ld_lower {σ0 : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (T : Nat) {s : Cx} (hre : R.Le (R.ofQ (sLo σ0 m0 m)) s.re)
    (hre2 : R.Le s.re (R.ofQ 2)) (him : R.Le s.im (R.ofQ (-3))) (him2 : R.Le (-s.im) (R.ofQ (mq T)))
    {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))) :
    R.Le (norm (zeta1D j' S' s hs' hS')) (R.ofQ (mq (LTn j m T)) * norm (zeta1 j' S' s hs' hS')) := by
  have hc' : ZStrip j' (conj s) := hs'
  have hC' : R.Le (norm (conj s)) (R.ofQ (mq S')) := R.le_trans (R.le_of_eqv (cj_norm s)) hS'
  have him' : R.Le (R.ofQ 3) (conj s).im := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 3)
    (e2 := .neg (.const (-3))) fun _ => by simp only [RE.ev]; decide)) (R.neg_le_neg him)
  have hc := ld_upper hz hj h0 h1 hm T (s := conj s) hre hre2 him' him2 hc' hC'
  exact R.le_of_eqv_of_le (R.eqv_symm (zeta1D_conj_norm hs' hS' hc' hC')) (R.le_trans hc
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (zeta1_conj_norm hs' hS' hc' hC'))))

/-- **Step 2a: `ζ′/ζ` on the cover.** Under a uniform zero-free half-plane `Re s > σ₀`: there is `K₁` with
**`|G′(s)| ≤ (K₁ + LTn(T))·|G(s)|`**, `G = (s−1)ζ`, on `σ_L + 4ρ + θ ≤ Re s ≤ 2`, `|Im s| ≤ T`; `LTn(T)` is linear in the
bit length `t(T)` of `A(T)·k_max(T)`. -/
theorem zeta_ld_cover {σ0 : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) :
    ∃ K1 : Nat, ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo σ0 m0 m)) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (norm (zeta1D j' S' s hs' hS')) (R.ofQ (mq (K1 + LTn j m T)) * norm (zeta1 j' S' s hs' hS')) := by
  obtain ⟨k0, hk0⟩ := hz m0 7
  refine ⟨(0 + (1 * etaB j 7 + (7 + 1) * etaDB j 7)) * (k0 + 1), fun T s j' S' hs' hS' hre hre2 hT => ?_⟩
  have hθ := q_th_nn m
  have h4 : Q.Le 0 (mq 4 * rho m) := mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have hσ : Q.Le (σ0 + invSucc m0) (sLo σ0 m0 m) :=
    Q.le_trans (le_add_of_nonneg_right h4) (le_add_of_nonneg_right hθ)
  have hmono : ∀ a b : Nat, a ≤ b → R.Le (R.ofQ (mq a) * norm (zeta1 j' S' s hs' hS'))
      (R.ofQ (mq b) * norm (zeta1 j' S' s hs' hS')) := fun a b hab =>
    R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr hab))) (norm_nonneg _)
  have ey := R.abs_sub_seq s.im 63
  generalize s.im.seq 63 = y at ey
  rcases q_le_total q193 y with hy | hy
  · have him : R.Le (R.ofQ 3) s.im := R.le_trans (R.ofQ_le (Q.le_trans (by decide : Q.Le 3 (q193 + -invSucc 63))
      (Q.add_le_add hy (Q.le_refl _)))) (lo_of_absQ ey)
    exact R.le_trans (ld_upper hz hj h0 h1 hm T hre hre2 him (R.le_trans (R.le_abs_self' _) hT) hs' hS')
      (hmono _ _ (Nat.le_add_left _ _))
  rcases q_le_total y (-q193) with hy' | hy'
  · have him : R.Le s.im (R.ofQ (-3)) := R.le_trans (hi_of_absQ ey)
      (R.ofQ_le (Q.le_trans (Q.add_le_add hy' (Q.le_refl _)) (by decide : Q.Le (-q193 + invSucc 63) (-3))))
    exact R.le_trans (ld_lower hz hj h0 h1 hm T hre hre2 him (R.le_trans (R.neg_le_abs _) hT) hs' hS')
      (hmono _ _ (Nat.le_add_left _ _))
  -- the low box `|Im s| ≤ 4`
  have hib : R.Le (R.abs s.im) (R.ofQ 4) := R.abs_le_of_both
    (R.le_trans (hi_of_absQ ey) (R.ofQ_le (Q.le_trans (Q.add_le_add hy (Q.le_refl _))
      (by decide : Q.Le (q193 + invSucc 63) 4))))
    (R.le_trans (R.neg_le_neg (lo_of_absQ ey)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (y + -invSucc 63)))
      (e2 := .const (-(y + -invSucc 63))) fun _ => Q.eqv_refl _))
      (R.ofQ_le (Q.le_trans (q_neg_box hy') (by decide : Q.Le (q193 + invSucc 63) 4)))))
  have hre0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le (Q.le_trans h0 hσ)) hre
  have hrb : R.Le (R.abs s.re) (R.ofQ 3) := R.abs_le_of_both (R.le_trans hre2 (R.ofQ_le (by decide)))
    (R.le_trans (R.neg_le_neg hre0) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0))
      (e2 := .const (-0)) fun _ => Q.eqv_refl _)) (R.ofQ_le (by decide))))
  have hn : R.Le (norm s) (R.ofQ (mq 7)) := R.le_trans (R.add_le_add hrb hib)
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 3) (.const 4)) (e2 := .const (mq 7))
      fun _ => by simp only [RE.ev]; decide))
  have hre1 : R.Le (R.ofQ σ0 + R.ofQ (invSucc m0)) s.re :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _))) (R.le_trans (R.ofQ_le hσ) hre)
  have lo := hk0 j' S' s hs' hS' hn hre1
  have hsj : ZStrip j s := R.le_trans (R.ofQ_le (Q.le_trans hj (Q.le_trans hσ (Q.le_refl _)))) hre
  have bd := zeta1D_bd hsj hn
  have one : R.Le (R.ofQ 1) (R.ofQ (mq (k0 + 1)) * norm (zeta1 j' S' s hs' hS')) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const (mq (k0 + 1))) (.const (invSucc k0)))
      fun _ => by simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring))
      (R.mul_le_mul_ofQ (ofInt_nonneg _) lo)
  refine R.le_of_eqv_of_le (norm_respects (zeta1D_resp hs' hS' hsj hn (eqv_refl _))) (R.le_trans bd ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (0 + (1 * etaB j 7 + (7 + 1) * etaDB j 7))))
    (e2 := .mul (.const (mq (0 + (1 * etaB j 7 + (7 + 1) * etaDB j 7)))) (.const 1)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; iring_nf))
    (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) one) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm (zeta1 j' S' s hs' hS')]
    (e1 := .mul (.const (mq (0 + (1 * etaB j 7 + (7 + 1) * etaDB j 7)))) (.mul (.const (mq (k0 + 1))) (.var 0)))
    (e2 := .mul (.const (mq ((0 + (1 * etaB j 7 + (7 + 1) * etaDB j 7)) * (k0 + 1)))) (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)) ?_
  exact hmono _ _ (Nat.le_add_right _ _)

end Cx

end TDLean.Constructive
