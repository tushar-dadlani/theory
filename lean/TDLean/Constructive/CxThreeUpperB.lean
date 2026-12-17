/-
  TDLean.Constructive.CxThreeUpperB -- **W422: `ζ ≪ T^ε` from the three-circles chain**.

  The other half of `Cx.TChain.nsq_bound`: along the same chain, `|G(z)|² ≤ |G(c₀)|² e^{2S}`, and at `c₀ = 2 + iy`
  `|G(c₀)|² ≤ 500|s − 1|²` (`Cx.upper_end`, `|ζ(c₀)| ≤ 5`). So under a uniform zero-free half-plane:
  * `Cx.zeta_three_upperB`: `|(s−1)ζ(s)|² ≤ 500 |s−1|² e^{2N(β)}` on `sLo₃ ≤ Re s ≤ 2`, `3 ≤ Im s ≤ T`;
  * **`Cx.zeta_eps_upperB`**: `|(s−1)ζ(s)|² ≤ C·2^{log₂(T+7)/(n+1)}|s−1|²`, i.e. **`ζ ≪ T^ε`** there.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaEps

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qrpN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
    show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; try iring))


theorem nsq_sub1_ge {s : Cx} (h : R.Le (R.ofQ 3) s.im) : R.Le (R.ofQ 1) (normSq (s + -ofR (R.ofQ 1))) := by
  have h3 : R.Le (R.ofQ 3) (s.im + -R.ofQ 0) := R.le_trans h (R.le_of_eqv (RE.eqv [s.im] (e1 := .var 0)
    (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qr2))
  have h9 := rmul_le2 h3 h3 (R.le_trans (R.ofQ_le (show Q.Le 0 3 by decide)) h3) (R.ofQ_le (show Q.Le 0 3 by decide))
  have hr := R.mul_self_nonneg (s.re + -R.ofQ 1)
  have e : R.Eqv (normSq (s + -ofR (R.ofQ 1)))
      ((s.re + -R.ofQ 1) * (s.re + -R.ofQ 1) + (s.im + -R.ofQ 0) * (s.im + -R.ofQ 0)) := R.eqv_refl _
  refine R.le_trans ?_ (R.le_trans (R.add_le_add hr h9) (R.le_of_eqv (R.eqv_symm e)))
  exact R.le_trans (R.ofQ_le (show Q.Le 1 9 by decide)) (R.le_of_eqv (RE.eqv [] (e1 := .const 9)
    (e2 := .add (.const 0) (.mul (.const 3) (.const 3))) fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide))

/-- **The upper end ratio**: `|G(c)|² ≤ 500|s − 1|²` for `c = 2 + iy₀`, `0 ≤ Re s ≤ 2`, `|Im s − y₀| ≤ 1`,
`|s − 1| ≥ 1`. -/
theorem upper_end {σL y0 : Q} {j Sy : Nat} (hj : Q.Le (invSucc j) σL) (h0 : Q.Le 0 σL) (h3 : Q.Le σL 3)
    (hy : Q.Le (Q.abs y0) (mq Sy)) (h1 : Q.Le σL 1) {c s : Cx} (hc : Eqv c (ctr 2 y0))
    (hs0 : R.Le (R.ofQ 0) s.re) (hs2 : R.Le s.re (R.ofQ 2)) (hsi : R.Le (R.abs (s.im + -R.ofQ y0)) (R.ofQ 1))
    (hs1 : R.Le (R.ofQ 1) (normSq (s + -ofR (R.ofQ 1)))) :
    R.Le (normSq (Gz hj h0 h3 hy c)) (R.ofQ (mq 500) * normSq (s + -ofR (R.ofQ 1))) := by
  have hc2 : Reg σL y0 (ctr 2 y0) :=
    ⟨R.ofQ_le (Q.le_trans h1 (by decide)), R.ofQ_le (by decide), R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects
      (RE.eqv [] (e1 := .add (.const y0) (.neg (.const y0))) (e2 := .const 0) fun v => by qr2)) (R.abs_of_nonneg (R.le_refl _))))
      (R.ofQ_le (by decide))⟩
  have hRc : Reg σL y0 c := reg_resp (eqv_symm hc) hc2
  have hzc : ZHalf 0 c := R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' 1 (invSucc 0))))
    (R.le_trans (R.ofQ_le (by decide : Q.Le (1 + invSucc 0) 2)) (R.le_of_eqv (R.eqv_symm hc.1)))
  have hkc : R.Le (R.ofQ (invSucc 0)) (norm (c + -ofR (R.ofQ 1))) := by
    refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (abs_re_le _))
    show R.Le _ (c.re + -R.ofQ 1)
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0)) (e2 := .add (.const 2) (.neg (.const 1)))
      fun _ => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) (R.add_le_add (R.le_of_eqv (R.eqv_symm hc.1)) (R.le_refl _))
  have ec := (reg_edom hj h0 h3 hy hRc)
  have nC : R.Eqv (normSq (Gz hj h0 h3 hy c)) (normSq (c + -ofR (R.ofQ 1)) * normSq (zeta 0 c hzc)) :=
    R.eqv_trans (normSq_respects (eqv_trans (Gz_eq hj h0 h3 hy hRc ec.1 ec.2) (zeta1_mul_eq hzc hkc _ _))) (normSq_mul _ _)
  have hz5 : R.Le (norm (zeta 0 c hzc)) (R.ofQ (mq 5)) := zeta_norm_le hzc
  have hZc : R.Le (normSq (zeta 0 c hzc)) (R.ofQ (mq 5) * R.ofQ (mq 5)) :=
    R.le_trans (normSq_le_norm_sq _) (rmul_le2 hz5 hz5 (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
  -- `|c − s| ≤ 3`
  have hre : R.Le (R.abs (s.re + -c.re)) (R.ofQ 2) := by
    refine R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects hc.1)))) ?_
    show R.Le (R.abs (s.re + -R.ofQ 2)) _
    refine R.abs_le_of_both (R.le_trans (R.add_le_add hs2 (R.le_refl _)) (R.le_of_eqv_of_le (RE.eqv []
      (e1 := .add (.const 2) (.neg (.const 2))) (e2 := .const 0) fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide)
      (R.ofQ_le (by decide)))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [s.re] (e1 := .neg (.add (.var 0) (.neg (.const 2))))
      (e2 := .add (.const 2) (.neg (.var 0))) fun v => by qr2)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hs0))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 2) (.neg (.const 0))) (e2 := .const 2) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; decide)))
  have him : R.Le (R.abs (s.im + -c.im)) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects hc.2)))) hsi
  have hn : R.Le (norm (s + -c)) (R.ofQ 3) :=
    R.le_trans (R.add_le_add hre him) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 2) (.const 1)) (e2 := .const 3)
      fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide))
  have hcs : R.Le (normSq (c + -s)) (R.ofQ (mq 9)) := by
    have e : R.Eqv (normSq (c + -s)) (normSq (s + -c)) := by
      change R.Eqv ((c.re + -s.re) * (c.re + -s.re) + (c.im + -s.im) * (c.im + -s.im))
        ((s.re + -c.re) * (s.re + -c.re) + (s.im + -c.im) * (s.im + -c.im))
      exact RE.eqv [c.re, s.re, c.im, s.im]
        (e1 := .add (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1))))
          (.mul (.add (.var 2) (.neg (.var 3))) (.add (.var 2) (.neg (.var 3)))))
        (e2 := .add (.mul (.add (.var 1) (.neg (.var 0))) (.add (.var 1) (.neg (.var 0))))
          (.mul (.add (.var 3) (.neg (.var 2))) (.add (.var 3) (.neg (.var 2))))) fun v => by qr2
    refine R.le_of_eqv_of_le e (R.le_trans (normSq_le_norm_sq _) (R.le_trans (rmul_le2 hn hn (R.ofQ_le (by decide))
      (norm_nonneg _)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 3) (.const 3)) (e2 := .const (mq 9))
        fun _ => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide))))
  have hA : R.Le (normSq (c + -ofR (R.ofQ 1)))
      (R.ofQ 2 * (normSq (s + -ofR (R.ofQ 1)) + normSq (c + -s))) :=
    R.le_trans (R.le_of_eqv (normSq_respects (sub_split c s _))) (nsq_add_le _ _)
  have hP0 : R.Le (R.ofQ 0) (normSq (s + -ofR (R.ofQ 1))) := nsq_nonneg _
  generalize normSq (s + -ofR (R.ofQ 1)) = P at hA hs1 hP0 ⊢
  have hC1 : R.Le (normSq (c + -ofR (R.ofQ 1))) (R.ofQ (mq 20) * P) := by
    refine R.le_trans hA (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) (R.add_le_add (R.le_refl _)
      (R.le_trans hcs (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 9)) (e2 := .mul (.const (mq 9)) (.const 1))
        fun _ => by qr2)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hs1))))) (R.le_of_eqv ?_))
    exact RE.eqv [P] (e1 := .mul (.const 2) (.add (.var 0) (.mul (.const (mq 9)) (.var 0))))
      (e2 := .mul (.const (mq 20)) (.var 0)) fun v => by qrp
  refine R.le_trans (R.le_of_eqv nC) (R.le_trans (rmul_le2 hC1 hZc (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hP0)
    (nsq_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [P] (e1 := .mul (.mul (.const (mq 20)) (.var 0)) (.mul (.const (mq 5)) (.const (mq 5))))
    (e2 := .mul (.const (mq 500)) (.var 0)) fun v => by qrpN

theorem zeta_three_upperB {σ0 : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) :
    ∃ K0 : Nat, ∀ (T β : Nat), β0 m ≤ β → Az j (T + 1) * (2 * (K0 + kCov j m (T + 1) + 1)) ≤ 2 ^ (2 ^ β - 1) →
      ∀ {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo3 σ0 m0 m)) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.ofQ 3) s.im → R.Le s.im (R.ofQ (mq T)) →
      R.Le (normSq (zeta1 j' S' s hs' hS'))
        (R.ofQ (mq 500) * (normSq (s + -ofR (R.ofQ 1)) * R.exp (R.ofQ (mq (Nexp m β)) + R.ofQ (mq (Nexp m β))))) := by
  obtain ⟨K0, hK0⟩ := zeta_cover hz hj h0 h1 hm
  refine ⟨K0, fun T β hβ hlamβ s j' S' hs' hS' hre hre2 him him2 => ?_⟩
  have h3 : Q.Le (σ0 + invSucc m0) 3 := Q.le_trans h1 (by decide)
  have h4 : Q.Le 0 (mq 4 * rho m) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have hθ := q_th_nn m
  have hσs : Q.Le (σ0 + invSucc m0) (sLo σ0 m0 m) :=
    Q.le_trans (le_add_of_nonneg_right h4) (le_add_of_nonneg_right hθ)
  have hs1 : Q.Le (sLo σ0 m0 m) (sLo σ0 m0 m + invSucc m0) := le_add_of_nonneg_right (invSucc_nonneg _)
  have hs2 : Q.Le (sLo σ0 m0 m + invSucc m0) ((sLo σ0 m0 m + invSucc m0) + mq 4 * rho (8 * m + 7)) :=
    le_add_of_nonneg_right (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  have h0' : Q.Le 0 (sLo σ0 m0 m + invSucc m0) := Q.le_trans h0 (Q.le_trans hσs hs1)
  obtain ⟨y, J, hy, hy2, hJb, hrange', hsR, hsJ⟩ :=
    upper_read (σ0 := sLo σ0 m0 m) (m0 := m0) (m := 8 * m + 7) h0' (q_rho87 m) T hre hre2 him him2
  have hσ' : Q.Le ((σ0 + invSucc m0) + mq 4 * rho m) ((sLo σ0 m0 m + invSucc m0) + mq 4 * rho (8 * m + 7)) :=
    Q.le_trans (le_add_of_nonneg_right hθ) (Q.le_trans hs1 hs2)
  have hrange := chain_hrange hσ' hm (fun i hi => (hrange' i hi).1)
  -- the chain of `(s−1)ζ(s)` on the strip piece at height `y`
  obtain ⟨K, hK⟩ := hz m0 (T + 1 + 4)
  obtain ⟨ω, hd⟩ := zeta1_hasDerivE j (T + 1 + 4)
  have hder := Gz_der hj h0 h3 hy hd
  have low : ∀ w, Reg (σ0 + invSucc m0) y w → R.Le (R.ofQ (invSucc K)) (norm (Gz hj h0 h3 hy w)) := fun w _ =>
    hK j (T + 1 + 4) (clR (σ0 + invSucc m0) y w) (clR_strip hj w) (clR_norm h0 h3 hy w) (clR_norm h0 h3 hy w)
      (R.le_trans (R.le_of_eqv R.ofQ_add) (R.clampQ_lo _ _ _))
  have lip : ∀ w w', Reg (σ0 + invSucc m0) y w → Reg (σ0 + invSucc m0) y w' →
      R.Le (norm (Gz hj h0 h3 hy w + -Gz hj h0 h3 hy w'))
        (R.ofQ (mq (0 + (1 * etaB j (T + 1 + 4) + (T + 1 + 4 + 1) * etaDB j (T + 1 + 4)) + 1)) * norm (w + -w')) :=
    fun w w' hw hw' => reg_lip h0 (fun h => Gz_resp hj h0 h3 hy h)
      (fun a b ha hb hab => deriv_lip (fun h ha => reg_resp h ha) hder (fun z _ => Gz'_bd hj h0 h3 hy z)
        (fun h => Gz_resp hj h0 h3 hy h) ha hb hab) hw hw'
  let C : ChainHyp := ⟨Gz hj h0 h3 hy, Gz' hj h0 h3 hy, σ0 + invSucc m0, y, m, K,
    0 + (1 * etaB j (T + 1 + 4) + (T + 1 + 4 + 1) * etaDB j (T + 1 + 4)) + 1,
    0 + (1 * etaB j (T + 1 + 4) + (T + 1 + 4 + 1) * etaDB j (T + 1 + 4)),
    Az j (T + 1), ω, fun h => Gz_resp hj h0 h3 hy h, fun h => Gz'_resp hj h0 h3 hy h, hm, Nat.mul_pos (by omega) (by omega),
    low, lip, fun w hw => Gz_poly_bd hj h0 h3 hy hy2 hw, fun w _ => Gz'_bd hj h0 h3 hy w, hder⟩
  -- the centre bounds from the cover
  have hyy : R.Le (R.abs (R.ofQ y + -R.ofQ y)) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const y) (.neg (.const y)))
      (e2 := .const 0) fun v => by qr2)) (R.abs_of_nonneg (R.le_refl _)))) (R.ofQ_le (by decide))
  have hk : ∀ i, i ≤ J → R.Le (R.ofQ (invSucc (K0 + kCov j m (T + 1))))
      (norm (C.G (ctr (2 + -(mq i * (mq 2 * C.R1C))) C.y0))) := fun i hi => by
    have hr := hrange i hi
    have hxi : Q.Le (sLo σ0 m0 m) (2 + -(mq i * (mq 2 * invSucc (256 * (2 * m + 1) + 255)))) :=
      Q.le_of_le_of_eqv (Q.le_trans (Q.le_trans hs1 hs2) (hrange' i hi).1) (q_xi m i)
    have hreg : Reg (σ0 + invSucc m0) y (ctr (2 + -(mq i * (mq 2 * invSucc (256 * (2 * m + 1) + 255)))) y) :=
      ⟨R.ofQ_le (Q.le_trans (le_add_of_nonneg_right h4) hr.1), R.ofQ_le (Q.le_trans (le_add_of_nonneg_right h4) hr.2), hyy⟩
    have e := reg_edom hj h0 h3 hy hreg
    exact R.le_of_le_of_eqv (hK0 (T + 1) e.1 e.2 (R.ofQ_le hxi) (abs_ofQ_le hy))
      (norm_respects (eqv_symm (Gz_eq hj h0 h3 hy hreg e.1 e.2)))
  -- the parameters
  have hε1 := C.εC_le_one
  have hJ14 : 14 ≤ gaps (β - 4) J := Nat.le_trans (gaps_big hβ) (gaps_anti _ hJb)
  have hβ4 : 4 ≤ β := Nat.le_trans (Nat.le_add_left _ _) hβ
  have hlam := lam_le (A := C.A) (k := K0 + kCov j m (T + 1)) hε1
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hlamβ
  have ha0 := a0_le hε1 hβ4
  -- the start bound
  have hc0 : Eqv (ctr (C.xT 2 J 0) C.y0) (ctr 2 y) := q_x0 (mq 2 * C.R1C) y (min 0 J) (Nat.zero_min J)
  have hM : ∀ w, R.Le (norm (w + -(C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).c 0))
      (R.ofQ (mq 2 * (C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).R1)) →
      R.Le (normSq ((C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).G w))
        (R.ofQ (mq (14111 + 1)) * normSq ((C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).G
          ((C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).c 0))) := fun w hw =>
    start_ratio hj h0 h3 hy h1 hc0 (R.le_trans hw (R.ofQ_le (q_R1_3 m)))
  have hA0 := (C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).re0_le hM
  -- `s` is near the last centre
  have hz4 : R.Le (norm (s + -ctr (C.xT 2 J J) C.y0)) (R.ofQ (mq 4 * C.R1C)) := by
    show R.Le (norm (s + -ctr (2 + -(mq (min J J) * (mq 2 * C.R1C))) y)) _
    rw [Nat.min_self]
    exact R.le_trans (R.le_of_eqv (norm_respects (add_respects (eqv_refl _) (neg_respects (ChainHyp.ctr_eqv y (Q.eqv_symm (q_xi m J)))))))
      (R.le_trans hsJ (R.ofQ_le (q_th4 m)))
  have key := ((C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).nsq_bound (R.lnat_nonneg 14111) hA0 J s hz4).1
  have hS := (C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).S_bits (ε := C.εC)
    (lam := R.lnat (C.A * (2 * (K0 + kCov j m (T + 1) + 1)) - 1)) (β := β) (D := β - 4) (J := J)
    (a0 := R.lnat 14111) C.εC_nonneg hε1 (R.lnat_nonneg _) (fun i α => rfl) hlam (Nat.sub_le β 4) hJ14
    (R.lnat_nonneg _) ha0 J (Nat.le_refl J)
  have hSN := R.le_trans hS (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr (S_to_Nexp (β := β) hJb))))
  -- `G` at `s`
  have hRs : Reg (σ0 + invSucc m0) y s := ⟨R.le_trans (R.ofQ_le (Q.le_trans hσs hs1)) hsR.1, hsR.2.1, hsR.2.2⟩
  have eG : Eqv (C.G s) (zeta1 j' S' s hs' hS') := Gz_eq hj h0 h3 hy hRs hs' hS'
  have hup := upper_end hj h0 h3 hy h1 hc0 (R.le_trans (R.ofQ_le h0') hsR.1) hre2 hsR.2.2 (nsq_sub1_ge him)
  refine R.le_trans (R.le_of_eqv (normSq_respects (eqv_symm eG))) (R.le_trans key ?_)
  refine R.le_trans (R.mul_le_mul_nonneg hup (R.exp_nonneg _)) (R.le_trans (R.le_of_eqv (RE.eqv
    [normSq (s + -ofR (R.ofQ 1)), R.exp ((C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).S
      (R.lnat 14111) J + (C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).S (R.lnat 14111) J)]
    (e1 := .mul (.mul (.const (mq 500)) (.var 0)) (.var 1)) (e2 := .mul (.const (mq 500)) (.mul (.var 0) (.var 1)))
    fun v => by qr2)) ?_)
  exact R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left' (nsq_nonneg _)
    (R.exp_mono (R.add_le_add hSN hSN)))

theorem zeta_eps_upperB {σ0 : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) :
    ∃ C : Nat, ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo3 σ0 m0 m)) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.ofQ 3) s.im → R.Le s.im (R.ofQ (mq T)) →
      R.Le (normSq (zeta1 j' S' s hs' hS'))
        (R.ofQ (mq (C * 2 ^ (Nat.log2 (T + 7) / (n + 1)))) * normSq (s + -ofR (R.ofQ 1))) := by
  obtain ⟨K0, hK⟩ := zeta_three_upperB hz hj h0 h1 hm
  obtain ⟨Z, hZ⟩ := eps_bits m (cTe j m K0) n (by unfold cTe; omega)
  refine ⟨500 * 2 ^ Z, fun T s j' S' hs' hS' hre hre2 him him2 => ?_⟩
  have htc := t_log j m K0 T
  generalize hV : Az j (T + 1) * (2 * (K0 + kCov j m (T + 1) + 1)) = V at htc
  have hβ : β0 m ≤ βT m (Nat.log2 V + 1) := by unfold βT; omega
  have hlam : V ≤ 2 ^ (2 ^ βT m (Nat.log2 V + 1) - 1) := by
    have h1 : V < 2 ^ (Nat.log2 V + 1) := Nat.lt_log2_self
    have h2 : Nat.log2 V + 1 < 2 ^ (Nat.log2 (Nat.log2 V + 1) + 1) := Nat.lt_log2_self
    have h3 : 2 ^ (Nat.log2 (Nat.log2 V + 1) + 1) ≤ 2 ^ βT m (Nat.log2 V + 1) :=
      Nat.pow_le_pow_right (by decide) (by unfold βT; omega)
    exact Nat.le_trans (Nat.le_of_lt h1) (Nat.pow_le_pow_right (by decide) (by omega))
  have key := hK T (βT m (Nat.log2 V + 1)) hβ (hV ▸ hlam) hs' hS' hre hre2 him him2
  have hNZ := hZ (Nat.log2 V + 1) (Nat.log2 (T + 7)) (by omega) htc
  generalize Nexp m (βT m (Nat.log2 V + 1)) = N at key hNZ
  have hE := R.le_trans (exp_bits N) (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hNZ))))
  refine R.le_trans key (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.mul_le_mul_left' (nsq_nonneg _) hE)) (R.le_of_eqv ?_))
  rw [Nat.pow_add]
  exact RE.eqv [normSq (s + -ofR (R.ofQ 1))]
    (e1 := .mul (.const (mq 500)) (.mul (.var 0) (.const (mq (2 ^ (Nat.log2 (T + 7) / (n + 1)) * 2 ^ Z)))))
    (e2 := .mul (.const (mq (500 * 2 ^ Z * 2 ^ (Nat.log2 (T + 7) / (n + 1))))) (.var 0)) fun v => by qrpN

end Cx

end TDLean.Constructive
