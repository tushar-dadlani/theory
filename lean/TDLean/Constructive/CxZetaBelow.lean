/-
  TDLean.Constructive.CxZetaBelow -- **`ζ` bounded below along a well-chosen line, under a numeric budget**.

  At `c = σ + iT₀` take the monic approximant `p = mon K (gpoly c N₀ D)` of `G(s) = (s − 1)ζ_E(s)`, with
  `‖G(c + u) − η p(u)‖ ≤ e` on the box (`Cx.zeta_taylor`, budget `zErr ≤ e`).  The samples give
  `|p(R₁ω^j)|² ≤ ((K+1)((S+1)z_EB(S) + e))²` (`Cx.zetaE_bd` at the cut-off `S`, via `Cx.zetaE_indep`), the centre `|p(0)|² ≥ ½((K+1)(g₀ − e))²`
  (`Cx.zetaE_centre_low`), and `Cx.poly_line` picks a height.  If the polynomial lower bound beats `(2e)²`,
  then **`e ≤ (S+1)·|ζ_E(c + x)|`** on that whole line segment (`Cx.zeta_below`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEMShift
import TDLean.Constructive.CxZetaLowMu
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem le_add_sub {a b : Cx} {e : R} (h : R.Le (norm (a + -b)) e) : R.Le (norm b) (norm a + e) :=
  R.le_of_eqv_of_le (norm_respects (show Eqv b (a + -(a + -b)) from
    ⟨RE.eqv [a.re, b.re] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qringc,
     RE.eqv [a.im, b.im] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qringc⟩))
    (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (norm_neg _) h)))

theorem sub_le_norm {a b : Cx} {e : R} (h : R.Le (norm (a + -b)) e) : R.Le (norm b + -e) (norm a) :=
  R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg (le_add_sub h)) (RE.eqv [norm a, norm b, e]
    (e1 := .add (.add (.var 0) (.var 2)) (.neg (.var 1))) (e2 := .add (.var 0) (.neg (.add (.var 1) (.neg (.var 2)))))
    fun v => by qringc))

theorem nsub_comm (a b : Cx) : R.Eqv (norm (a + -b)) (norm (b + -a)) :=
  R.eqv_trans (R.eqv_symm (norm_neg _)) (norm_respects
    ⟨RE.eqv [a.re, b.re] (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qringc,
     RE.eqv [a.im, b.im] (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qringc⟩)

/-- The sample bound `M_b` (independent of the cut-off `N₀`, by `Cx.zetaE_indep`). -/
abbrev zMb (Kη S j : Nat) (e : Q) : R :=
  (R.ofQ (mq (Kη + 1)) * (R.ofQ (mq ((S + 1) * zEB S 0 j S)) + R.ofQ e)) *
    (R.ofQ (mq (Kη + 1)) * (R.ofQ (mq ((S + 1) * zEB S 0 j S)) + R.ofQ e))

/-- The lower bound `κ` of `Cx.poly_line`. -/
abbrev zκ (lam0 : R) (nθ : Nat) : R :=
  R.ofQ (invSucc 1) * ((R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1))))) *
    (R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1))))))

/-- **`ζ` bounded below along a well-chosen line**, under a numeric budget. -/
theorem zeta_below {σ T0 : Q} {Rr N0 D Kη S j i k' : Nat} {R1 e : Q}
    (hσ8 : R.Le (R.ofQ 1 + R.ofQ (invSucc 7)) (R.ofQ σ)) (hT1 : R.Le (R.ofQ 1) (R.ofQ T0))
    (hc0 : R.Le (R.ofQ 0) (ctr σ T0).re) (hc1 : R.Le (R.ofQ 0) (ctr σ T0 + -ofR (R.ofQ 1)).re)
    (hc2 : R.Le (R.ofQ 0) (ctr σ T0 + ofR (R.ofQ 1)).re)
    (hR10 : Q.Le 0 R1) (he : 0 < e.num)
    (hR1u : R.Le (R.ofQ (mq 2) * R.ofQ R1) (R.ofQ (mq Rr)))
    (hSbox : R.Le (R.abs (R.ofQ σ) + R.abs (R.ofQ T0) + R.ofQ (mq 2) * R.ofQ R1) (R.ofQ (mq S)))
    (hTbox : R.Le (R.ofQ 1 + R.ofQ (mq 2) * R.ofQ R1) (R.ofQ T0))
    (hσbox : R.Le (R.ofQ 1 + R.ofQ (invSucc j) + R.ofQ (invSucc i)) (R.ofQ σ + -(R.ofQ (mq 2) * R.ofQ R1) + R.ofQ (mq 4)))
    (hN0 : S ≤ N0) (hErr : R.Le (zErr Rr N0 D S j i k' Kη (gpoly (ctr σ T0) N0 D).length) (R.ofQ e))
    (hge : R.Le (R.ofQ e) (R.ofQ (invSucc (2 * zK 7 + 1))))
    {m K nθ mq_ k N B Sh N2 : Nat} (hM : (gpoly (ctr σ T0) N0 D).length + 1 ≤ 2 ^ m)
    {τ ρn Rs q θ cf m0 y0 : Q} (hR1 : 0 < R1.num) (hρn : 0 < ρn.num) (hρR : R.Le (R.ofQ ρn) (R.ofQ R1))
    (hg : 0 < ((R1 + -ρn) * (R1 + -ρn)).num) (hg1 : R.Le (R.ofQ ((R1 + -ρn) * (R1 + -ρn))) (R.ofQ 1))
    (hρ1 : R.Le (R.ofQ 1) (R.ofQ ρn * R.ofQ ρn))
    (hτ : R.Le (R.ofQ τ + R.ofQ (invSucc N)) (R.ofQ ρn * R.ofQ ρn)) (hτc : R.Le (R.ofQ cf) (R.ofQ τ + -R.ofQ (invSucc N)))
    (hRs0 : Q.Le 0 Rs) (hRsR : R.Le (R.ofQ Rs * R.ofQ Rs) (R.ofQ R1 * R.ofQ R1))
    (hcf : 0 < cf.num) (hq : 0 < q.num) (hck : R.Le (R.ofQ (invSucc k)) (R.ofQ cf)) (hm0p : 0 < m0.num)
    (hm0r : R.Le (R.ofQ m0) (R.ofQ (invSucc 1) * ((R.ofQ (mq (Kη + 1)) * (R.ofQ (invSucc (2 * zK 7 + 1)) + -R.ofQ e)) *
      (R.ofQ (mq (Kη + 1)) * (R.ofQ (invSucc (2 * zK 7 + 1)) + -R.ofQ e)))))
    (hB : R.Lt (R.pw (R.ofQ ρn * R.ofQ ρn) (B + 1) * (R.pw (R.ofQ R1 * R.ofQ R1) (B + 1) * zMb Kη S j e))
      (R.pw (R.ofQ R1 * R.ofQ R1 * (R.ofQ R1 * R.ofQ R1)) (B + 1) * R.ofQ m0))
    (hq0 : Q.Le 0 q) (hqm : R.Le (R.ofQ q + R.ofQ (invSucc mq_)) (R.ofQ 1))
    (hε : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) (gpoly (ctr σ T0) N0 D).length + -R.ofQ 1) (R.ofQ (invSucc 1)))
    (hK : 2 * K < 2 ^ m) (hθ0 : Q.Le 0 θ) (hθ : R.Le (R.ofQ θ + R.ofQ (invSucc nθ)) (R.ofQ 1))
    (hus : R.Le (R.ofQ (mq 2) * (R.ofQ Rs * R.ofQ Rs)) (R.ofQ q * R.ofQ q * R.ofQ cf))
    {lam0 : R} (hl0 : R.Le (R.ofQ 0) lam0)
    (hlam : R.Le (R.ofQ (mq 2) * (R.pw (R.ofQ ρn * R.ofQ ρn) B * (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * zMb Kη S j e)))
      (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) B * m0) * (R.exp lam0 * R.exp lam0)))
    (hδ0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1 * invSucc Sh) + -R.ofQ (invSucc N2)))
    (hδ1 : R.Le ((R.ofQ (invSucc 1 * invSucc Sh) + -R.ofQ (invSucc N2)) * (R.ofQ (invSucc 1 * invSucc Sh) + -R.ofQ (invSucc N2)))
      (R.ofQ 1))
    (hθRs : R.Le (R.ofQ θ * R.ofQ Rs) (R.ofQ (mq 2) * R.ofQ R1))
    (hdom : R.Le (R.ofQ (mq 2 * e) * R.ofQ (mq 2 * e) * R.ofQ (qpw (ρn * ρn) B))
      (R.ofQ (invSucc Kη) * R.ofQ (invSucc Kη) * (R.pw ((R.ofQ (invSucc 1 * invSucc Sh) + -R.ofQ (invSucc N2)) *
        (R.ofQ (invSucc 1 * invSucc Sh) + -R.ofQ (invSucc N2))) B * (R.ofQ m0 * zκ lam0 nθ)))) :
    ∃ iy, iy ≤ B ∧ ∀ x : Cx, R.Eqv x.im (R.ofQ (y0 + mq iy * invSucc Sh)) → R.Le (norm x) (R.ofQ θ * R.ofQ Rs) →
      R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q * R.ofQ q * R.ofQ cf) →
      ∀ (hS' : R.Le (norm (ctr σ T0 + x)) (R.ofQ (mq S)))
        (hk' : R.Le (R.ofQ (invSucc 0)) (norm (ctr σ T0 + x + -ofR (R.ofQ 1))))
        (hσx : R.Le (R.ofQ 1 + R.ofQ (invSucc j)) ((ctr σ T0 + x).re + R.ofQ (mq 4))),
        R.Le (R.ofQ e) (R.ofQ (mq (S + 1)) * norm (zetaE N0 (ctr σ T0 + x) ⟨0, hk'⟩
          (emtail_dbound hS' hk' (by omega) hσx))) := by
  have hR1r : R.Le (R.ofQ 0) (R.ofQ R1) := R.ofQ_le hR10
  -- the box conditions at any `u` with `‖u‖ ≤ 2R₁`
  have bS : ∀ u : Cx, R.Le (norm u) (R.ofQ (mq 2) * R.ofQ R1) → R.Le (norm (ctr σ T0 + u)) (R.ofQ (mq S)) :=
    fun u hu => R.le_trans (box_norm hu) hSbox
  have bk : ∀ u : Cx, R.Le (norm u) (R.ofQ (mq 2) * R.ofQ R1) →
      R.Le (R.ofQ (invSucc 0)) (norm (ctr σ T0 + u + -ofR (R.ofQ 1))) := fun u hu => box_im hu hTbox
  have bσ : ∀ u : Cx, R.Le (norm u) (R.ofQ (mq 2) * R.ofQ R1) →
      R.Le (R.ofQ 1 + R.ofQ (invSucc j) + R.ofQ (invSucc i)) ((ctr σ T0 + u).re + R.ofQ (mq 4)) :=
    fun u hu => R.le_trans hσbox (R.add_le_add (box_re hu) (R.le_refl _))
  have bσ' : ∀ u : Cx, R.Le (norm u) (R.ofQ (mq 2) * R.ofQ R1) →
      R.Le (R.ofQ 1 + R.ofQ (invSucc j)) ((ctr σ T0 + u).re + R.ofQ (mq 4)) := fun u hu =>
    R.le_trans (R.le_of_eqv_of_le (RE.eqv [R.ofQ 1 + R.ofQ (invSucc j)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
      fun v => by qringc) (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg i)))) (bσ u hu)
  have tay : ∀ u : Cx, ∀ hu : R.Le (norm u) (R.ofQ (mq 2) * R.ofQ R1),
      R.Le (norm ((ctr σ T0 + u + -ofR (R.ofQ 1)) * zetaE N0 (ctr σ T0 + u) ⟨0, bk u hu⟩
        (emtail_dbound (bS u hu) (bk u hu) (by omega) (bσ' u hu)) +
        -(ofR (R.ofQ (invSucc Kη)) * peval (mon Kη (gpoly (ctr σ T0) N0 D)) u))) (R.ofQ e) := fun u hu =>
    R.le_trans (zeta_taylor hc0 hc1 hc2 (R.le_trans hu hR1u) (bS u hu) (bk u hu) (by omega) (bσ u hu) k') hErr
  -- the samples
  have hMb : ∀ jj, jj < 2 ^ m → R.Le (normSq (peval (mon Kη (gpoly (ctr σ T0) N0 D)) (ofR (R.ofQ R1) * pow (ωm m) jj)))
      (zMb Kη S j e) := fun jj _ => by
    have hu := norm_ωpt_le m hR1r jj
    have e := zetaE_indep (N0 := S) (N0' := N0) hN0 ⟨0, bk _ hu⟩
      (emtail_dbound (bS _ hu) (bk _ hu) (by omega) (bσ' _ hu)) (emtail_dbound (bS _ hu) (bk _ hu) (by omega) (bσ' _ hu))
    have hz := R.le_of_eqv_of_le (norm_respects (eqv_symm e)) (zetaE_bd (N0 := S) (bS _ hu) (bk _ hu) (bσ' _ hu) (Nat.le_refl S))
    have hG : R.Le (norm ((ctr σ T0 + ofR (R.ofQ R1) * pow (ωm m) jj + -ofR (R.ofQ 1)) *
        zetaE N0 (ctr σ T0 + ofR (R.ofQ R1) * pow (ωm m) jj) ⟨0, bk _ hu⟩ (emtail_dbound (bS _ hu) (bk _ hu) (by omega) (bσ' _ hu))))
        (R.ofQ (mq ((S + 1) * zEB S 0 j S))) :=
      R.le_trans (norm_mul_le _ _) (R.le_of_le_of_eqv (rmul_le2 (norm_sm1_le (bS _ hu)) hz (R.ofQ_le (ofInt_nonneg _))
        (norm_nonneg _)) (lq_mul_eqv _ _))
    exact eta_up (R.le_trans (le_add_sub (tay _ hu)) (R.add_le_add hG (R.le_refl _)))
  -- the centre
  have hu0 : R.Le (norm (ofR (R.ofQ 0))) (R.ofQ (mq 2) * R.ofQ R1) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.le_refl _)))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hR1r)
  have hm0 : R.Le (R.ofQ m0) (normSq (peval (mon Kη (gpoly (ctr σ T0) N0 D)) (ofR (R.ofQ 0)))) := by
    have hc := zetaE_centre_low (N0 := N0) hσ8 hT1 (bS _ hu0) (bk _ hu0) (by omega) (bσ' _ hu0)
    have h1 := R.le_trans (R.add_le_add hc (R.le_refl _)) (sub_le_norm (R.le_of_eqv_of_le (nsub_comm _ _) (tay _ hu0)))
    exact R.le_trans hm0r (eta_low (R.sub_nonneg hge) h1)
  have hlen := mon_length Kη (gpoly (ctr σ T0) N0 D)
  obtain ⟨iy, hiy, hline⟩ := poly_line (S := Sh) (N2 := N2) (y0 := y0) hlen (mon_lead Kη _) hM hR1 hρn hρR hg hg1 hρ1 hτ hτc
    hRs0 hRsR hcf hq hck hm0p (R.mul_self_nonneg _) hMb hm0 hB hq0 hqm hε hK hθ0 hθ hus hl0 hlam hδ0 hδ1
  refine ⟨iy, hiy, fun x hxim hx hxs hS' hk' hσx => ?_⟩
  have hx2 : R.Le (norm x) (R.ofQ (mq 2) * R.ofQ R1) := R.le_trans hx hθRs
  have hl := hline x hxim hx hxs
  have hρq : R.Eqv (R.pw (R.ofQ ρn * R.ofQ ρn) B) (R.ofQ (qpw (ρn * ρn) B)) :=
    R.eqv_trans (R.pw_respects (ofQ_mulE _ _) B) (pw_ofQc _ _)
  have hη0 : R.Le (R.ofQ 0) (R.ofQ (invSucc Kη) * R.ofQ (invSucc Kη)) := R.mul_self_nonneg _
  have h2e : R.Le (R.ofQ (qpw (ρn * ρn) B) * (R.ofQ (mq 2 * e) * R.ofQ (mq 2 * e)))
      (R.ofQ (qpw (ρn * ρn) B) * normSq (ofR (R.ofQ (invSucc Kη)) * peval (mon Kη (gpoly (ctr σ T0) N0 D)) x)) := by
    refine R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans hdom (R.le_trans (R.mul_le_mul_left' hη0 hl) (R.le_of_eqv ?_)))
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects hρq (R.eqv_refl _))) (R.eqv_trans ?_
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (ns_eta _ _))))
    exact RE.eqv [R.ofQ (invSucc Kη) * R.ofQ (invSucc Kη), normSq (peval (mon Kη (gpoly (ctr σ T0) N0 D)) x)]
      (e1 := .mul (.var 0) (.mul (.const (qpw (ρn * ρn) B)) (.var 1)))
      (e2 := .mul (.const (qpw (ρn * ρn) B)) (.mul (.var 0) (.var 1))) fun v => by qringc
  have hpos : 0 < (mq 2 * e).num := qmul_pos (by show (0 : Int) < 2; decide) he
  have h2 := R.ge_of_sq_ge_q hpos (norm_nonneg _) (R.le_trans (cancel_qmul (qpw_posN (qmul_pos hρn hρn) B) h2e)
    (normSq_le_norm_sq _))
  have hG := R.le_trans (R.add_le_add h2 (R.le_refl _)) (sub_le_norm (tay x hx2))
  refine R.le_trans (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const e) (e2 := .add (.const (mq 2 * e)) (.neg (.const e)))
    fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt]; push_cast; iring) hG) (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg (norm_sm1_le (bS x hx2)) (norm_nonneg _)))

end Cx

end TDLean.Constructive
