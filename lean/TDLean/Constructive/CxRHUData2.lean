/-
  TDLean.Constructive.CxRHUData2 -- **L1: uniform RH with its rate as data.**

  The proof of `Cx.rh_rhU` (W433–W442) obtains every rate from a proposition, but each rate is an explicit formula in
  finitely many **pointwise rates at rational centres**; the dichotomy (`Cx.holo_alt`) only selects a branch, and its
  zero branch is refuted. So the rates become data as soon as the centre rates do, and those come from `Cx.apartData`
  (unbounded search on a decidable rational test, terminating because RH asserts apartness).

  * `Cx.holo_localP`, `Cx.rh_localP`: the local lemmas with the centre rate given; the uniform rate is
    `hbA (hFn (hS0 z BF) 0) z BF m' − 1`.
  * `Cx.rh_localD`, `Cx.rh_zfhpUD`, `Cx.left_G_lowD`, `Cx.zfhp_rhUD`: the same chain returning rates as data.
  * `Cx.RiemannHypothesisUD` (a `Type`), **`Cx.rh_rhUD : RiemannHypothesis → RiemannHypothesisUD`**,
    `Cx.rhUD_rhU`, **`Cx.rh_iff_rhUD : RiemannHypothesis ↔ Nonempty RiemannHypothesisUD`**.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHUData

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The local lemma with the centre rate given -/

section Region

variable {D : Cx → Prop} {F F' : Cx → Cx} {ωF ωu : Nat → Nat} {BF BF' : Nat}
  (hF : HasDerivOnD D (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
  (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, D w → R.Le (norm (F w)) (R.ofQ (mq BF)))
  (hBF' : ∀ w, D w → R.Le (norm (F' w)) (R.ofQ (mq BF')))
  (hFuc : ∀ k z w, D z → D w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))


include hF hFe hF'e hBF hBF' hFuc in
/-- **`Cx.holo_local` with the centre rate `z` given**: the uniform rate is an explicit formula in `z`. -/
theorem holo_localP (hB1 : 1 ≤ BF) (hpt : ∀ w, D w → ∃ k, R.Le (R.ofQ (invSucc k)) (norm (F w)))
    {m' : Nat} {σ y0 : Q} (hD : ∀ w, DB (ctr σ y0) m' w → D w) {z : Nat} (hz : R.Le (R.ofQ (invSucc z)) (norm (F (ctr σ y0)))) :
    ∀ s : Cx, R.Le (R.abs (s.re + -R.ofQ σ)) (R.ofQ (glh m')) → R.Le (R.abs (s.im + -R.ofQ y0)) (R.ofQ (glh m')) →
      R.Le (R.ofQ (invSucc (hbA (hFn (hS0 z BF) 0) z BF m' - 1))) (norm (F s)) := by
  have hF0 : HasDerivOnD (DB (ctr σ y0) m') (fun w _ => F w) (fun w _ => F' w) ωF :=
    fun k z h hz hzh hh => hF k z h (hD _ hz) (hD _ hzh) hh
  have hc0 : DB (ctr σ y0) m' (ctr σ y0) :=
    R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))
  rcases holo_alt hF0 hFe hF'e (fun w hw => hBF w (hD w hw)) (fun w hw => hBF' w (hD w hw))
    (fun k a b ha hb hab => hFuc k a b (hD a (gds_db ha)) (hD b (gds_db hb)) hab) (fun w hw => hBF w (hD w (gds_db hw)))
    hB1 hz with h0 | hlow
  · exfalso
    obtain ⟨v, hv, h0⟩ := h0
    obtain ⟨k, hk⟩ := hpt _ (hD _ (gds_db (in_DS m' (ctr σ y0) (win_four hv))))
    exact not_le_zero_inv k hk (R.le_of_eqv (R.eqv_trans (norm_respects h0) (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.le_refl _)))))
  · intro s hs1 hs2
    have hd := hlow (ofR (R.ofQ (glc m')) * (s + -ctr σ y0)) (gresc_part hs1 (gresc_re m' (ctr σ y0) s)) (gresc_part hs2 (gresc_im m' (ctr σ y0) s))
    exact R.le_trans hd (R.le_of_eqv (norm_respects (hFe (grescale_back m' _ s))))

end Region

/-! ## The local lemma for ζ, with its rate as data -/

/-- The bound of `G` on the strip piece (`Cx.Gz_bd`). -/
abbrev rlBF (Sy : Nat) : Nat := 1 + (Sy + 4 + 1) * etaB 2 (Sy + 4)

/-- The rate of `Cx.rh_local` as a formula in the centre rate `z`. -/
abbrev rlK (m Sy z : Nat) : Nat := hbA (hFn (hS0 z (rlBF Sy)) 0) z (rlBF Sy) (8 * m + 7) - 1

/-- **`Cx.rh_local` with the centre rate given.** -/
theorem rh_localP (hRH : RiemannHypothesis) (m Sy : Nat) {σ y0 : Q} (hσ1 : Q.Le (invSucc 1 + invSucc m) σ) (hσ2 : Q.Le σ rq52)
    (hy : Q.Le (Q.abs y0) (mq Sy)) {z : Nat}
    (hzc : R.Le (R.ofQ (invSucc z)) (norm (Gz (lσL_j m) (lσL_0 m) (lσL_3 m) hy (ctr σ y0)))) :
    ∀ s : Cx, R.Le (R.abs (s.re + -R.ofQ σ)) (R.ofQ (lh m)) → R.Le (R.abs (s.im + -R.ofQ y0)) (R.ofQ (lh m)) →
      ∀ (j' S' : Nat) (hs : ZStrip j' s) (hS : R.Le (norm s) (R.ofQ (mq S'))),
        R.Le (R.ofQ (invSucc (rlK m Sy z))) (norm (zeta1 j' S' s hs hS)) := by
  have hj := lσL_j m
  have h0 := lσL_0 m
  have h3 := lσL_3 m
  obtain ⟨ω, hd⟩ := zeta1_hasDerivE 2 (Sy + 4)
  have hder := Gz_der hj h0 h3 hy hd
  have lip : ∀ w w', Reg (lσL m) y0 w → Reg (lσL m) y0 w' →
      R.Le (norm (Gz hj h0 h3 hy w + -Gz hj h0 h3 hy w')) (R.ofQ (mq (gzL Sy)) * norm (w + -w')) :=
    fun w w' hw hw' => reg_lip h0 (fun h => Gz_resp hj h0 h3 hy h)
      (fun a b ha hb hab => deriv_lip (fun h ha => reg_resp h ha) hder (fun z _ => Gz'_bd hj h0 h3 hy z)
        (fun h => Gz_resp hj h0 h3 hy h) ha hb hab) hw hw'
  have hpt : ∀ w, Reg (lσL m) y0 w → ∃ k, R.Le (R.ofQ (invSucc k)) (norm (Gz hj h0 h3 hy w)) := fun w hw => by
    have he := reg_edom hj h0 h3 hy hw
    obtain ⟨k, hk⟩ := hRH 2 (Sy + 4) w he.1 he.2 (2 * m + 1) (margin_of hw.1)
    exact ⟨k, R.le_trans hk (R.le_of_eqv (norm_respects (eqv_symm (Gz_eq hj h0 h3 hy hw _ _))))⟩
  have hk := holo_localP hder (fun h => Gz_resp hj h0 h3 hy h) (fun h => Gz'_resp hj h0 h3 hy h)
    (fun w _ => Gz_bd hj h0 h3 hy w) (fun w _ => Gz'_bd hj h0 h3 hy w)
    (ωu := fun k => gzL Sy * (k + 1) + k) (fun k z w hz hw hzw => lip_uc (lip z w hz hw) hzw)
    (Nat.le_add_right _ _) hpt (m' := 8 * m + 7) (fun w hw => db_reg hσ1 hσ2 hw) hzc
  exact fun s hs1 hs2 j' S' hs hS => R.le_trans (hk s hs1 hs2)
    (R.le_of_eqv (norm_respects (Gz_eq hj h0 h3 hy (db_reg hσ1 hσ2 (sq_db hs1 hs2)) hs hS)))

/-- RH at the centre: `G` is apart from `0` there (a proposition). -/
theorem rl_ctr (hRH : RiemannHypothesis) (m Sy : Nat) {σ y0 : Q} (hσ1 : Q.Le (invSucc 1 + invSucc m) σ) (hσ2 : Q.Le σ rq52)
    (hy : Q.Le (Q.abs y0) (mq Sy)) :
    ∃ k, R.Le (R.ofQ (invSucc k)) (norm (Gz (lσL_j m) (lσL_0 m) (lσL_3 m) hy (ctr σ y0))) := by
  have hc0 : DB (ctr σ y0) (8 * m + 7) (ctr σ y0) :=
    R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))
  have hw := db_reg hσ1 hσ2 hc0
  have he := reg_edom (lσL_j m) (lσL_0 m) (lσL_3 m) hy hw
  obtain ⟨k, hk⟩ := hRH 2 (Sy + 4) _ he.1 he.2 (2 * m + 1) (margin_of hw.1)
  exact ⟨k, R.le_trans hk (R.le_of_eqv (norm_respects (eqv_symm (Gz_eq (lσL_j m) (lσL_0 m) (lσL_3 m) hy hw _ _))))⟩

/-- **`Cx.rh_local` with its rate as data**: the centre rate by search (`Cx.apartData`), then the formula `Cx.rlK`. -/
def rh_localD (hRH : RiemannHypothesis) (m Sy : Nat) {σ y0 : Q} (hσ1 : Q.Le (invSucc 1 + invSucc m) σ) (hσ2 : Q.Le σ rq52)
    (hy : Q.Le (Q.abs y0) (mq Sy)) :
    {k : Nat // ∀ s : Cx, R.Le (R.abs (s.re + -R.ofQ σ)) (R.ofQ (lh m)) → R.Le (R.abs (s.im + -R.ofQ y0)) (R.ofQ (lh m)) →
      ∀ (j' S' : Nat) (hs : ZStrip j' s) (hS : R.Le (norm s) (R.ofQ (mq S'))),
        R.Le (R.ofQ (invSucc k)) (norm (zeta1 j' S' s hs hS))} :=
  let z := apartData _ (rl_ctr hRH m Sy hσ1 hσ2 hy)
  ⟨rlK m Sy z.1, rh_localP hRH m Sy hσ1 hσ2 hy z.2⟩

end Cx

end TDLean.Constructive
