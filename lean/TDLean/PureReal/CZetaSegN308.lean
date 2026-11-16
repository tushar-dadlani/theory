/-
  TDLean.PureReal.CZetaSegN308 -- **H226: a rational box for `ζ(x + iτ)` uniformly over a σ-interval, with no axioms at
  all** (the part of `TDLean.Constructive.CxZetaSeg` the height-308 chain uses, `Cx.zseg_box`, on the tower's
  certificate of F9–F10).

  The certificate `C.ZOKN` of F10 already carries everything: the term boxes summed (`C.sumBN`), the three corrections
  (`C.corrBoxN`) and the tail bound `K_q/(N₀+1)` in both parts. So instead of the constructive interval arithmetic of
  `CxZetaSeg` (`zbMul`, `zbInv`, `tdM2`, …), the head box plus the square tail box is a box of `ζ_E(x + iτ)` for every
  real `x ∈ [σ₁, σ₂]` (**`C.zcertBoxN`**). Every existing piece `ZE308Pk`, `ZE344Pk` (terms and `zok`) therefore gives a
  value box without new kernel checks of its terms.

  Guards: `TDLean/Audit/PureRealWave266.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.ZCertN

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem R.le_abs_selfZ (x : R) : R.Le x (R.abs x) := fun n =>
  Q.le_trans (Q.le_abs_self _) (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)))

/-- The square box `[−K, K]²` of the tail. -/
def tailBoxN (K : Q) : TC.PBox := ((-K, K), (-K, K))

/-- **The value box** of `ζ_E` over the σ-interval: head (terms and corrections) plus the tail box. -/
def zBoxN (σ1 σ2 τ p2 : Q) (N0 J : Nat) (bs : Nat → TC.PBox) : TC.PBox :=
  normB (pbAdd (pbAdd (sumBN bs (N0 + 1)) (corrBoxN σ1 σ2 τ N0 (bs (N0 + 1)))) (tailBoxN (KqOfN σ1 σ2 τ p2 N0 J * invSucc N0)))

/-- **The certificate gives a box**: for every real `x ∈ [σ₁, σ₂]` and any apartness datum, `ζ_E(x + iτ)` with the cut
`N₀` lies in `zBoxN`. -/
theorem zcertBoxN {σ1 σ2 τ p2 c : Q} {N0 J : Nat} {bs : Nat → TC.PBox} {ds : Nat → TC.TDP}
    (hterms : ∀ n, n ≤ N0 + 1 → TC.TermOK σ1 σ2 τ n (ds n) (bs n)) (hp2 : (ds (N0 + 1)).p2 = p2)
    (hok : ZOKN σ1 σ2 τ p2 N0 J bs c) {x : R} (hx1 : R.Le (R.ofQ σ1) x) (hx2 : R.Le x (R.ofQ σ2))
    (a : CApart ((⟨x, R.ofQ τ⟩ : C) + -one)) :
    TC.InPB (zetaE ⟨x, R.ofQ τ⟩ (zokN_h0 hok) (zokN_hS hok hx1 hx2) (zokN_hσ hok hx1) a N0 (zokN_hN hok))
      (zBoxN σ1 σ2 τ p2 N0 J bs) := by
  obtain ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩ := hok
  have hs : TC.InPB (⟨x, R.ofQ τ⟩ : C) (sBox σ1 σ2 τ) := ⟨hx1, hx2, R.le_refl _, R.le_refl _⟩
  have hz : TC.InPB ((⟨x, R.ofQ τ⟩ : C) + -one) (zBox σ1 σ2 τ) := inPB_add hs (inPB_neg (inPB_q 1))
  have hiv := inPB_normB (inPB_inv hz a hinv)
  have hι := n1_of_box hiv
  have hSb : ∀ k, R.Le (n1 (emS ⟨x, R.ofQ τ⟩ k)) (R.ofQ (SbOfN (sBox σ1 σ2 τ) k)) := fun k => n1_emS_boxN hs k
  have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le h1) hx1
  have hpN : R.Le (R.exp (-(x * R.lnatP (N0 + 1)))) (R.ofQ p2) := hp2 ▸ TC.mod_of_ok (hterms (N0 + 1) (Nat.le_refl _)) hx1
  have hS := zokN_hS ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩ hx1 hx2
  -- the tail
  have hb : ∀ m, R.Le (n1 (emterm ⟨x, R.ofQ τ⟩ a (N0 + 1 + m)))
      (R.ofQ (KqOfN σ1 σ2 τ p2 N0 J * (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m)))) := fun m =>
    emterm_sharp (zokN_h0 ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩) hS a hι hSb J N0 hρ (Nat.le_add_right _ m)
      (R.le_trans (exp_mono_n hx0 (Nat.le_add_right (N0 + 1) m)) hpN)
  have hp20 : Q.Le 0 p2 := hp2 ▸ (hterms (N0 + 1) (Nat.le_refl _)).2.2.2.2.2.2.2.2.2.2.1
  have hKq : Q.Le 0 (KqOfN σ1 σ2 τ p2 N0 J) := by
    unfold KqOfN
    refine Q.mul_nonneg (pbN1_nonneg _) (Q.mul_nonneg (Q.mul_nonneg hp20 (by decide)) (Q.mul_nonneg (Q.mul_nonneg
      (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.ofNat_nonneg _)) (Q.ofNat_nonneg _)) (Q.add_nonneg (T5B_nonneg (fun _ => pbN1_nonneg _)
        (Q.invSucc_nonneg _) J) ?_)))
    have hc2 : Q.Le 0 (σ2 + τ + 2) := Q.add_nonneg (zokN_h0 ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩) (by decide)
    have hr0 : Q.Le 0 ((σ2 + τ + 2) * invSucc (N0 + 1)) := Q.mul_nonneg hc2 (Q.invSucc_nonneg _)
    exact Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.le_trans (aB_nn (zokN_h0 ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩) hS)
      (le_cB_A (zokN_h0 ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩) hS)) (by decide)) (by decide)) (Q.mul_nonneg hr0 (tm_nonneg_of hr0 _))
  have htt := (tailC_bound (emtail_hu (zokN_h0 ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩) hS (zokN_hσ ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩ hx1) a
    (zokN_hN ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩)) hKq hb)
  -- the head
  have hterm : ∀ n, n < N0 + 1 → TC.InPB (zt ⟨x, R.ofQ τ⟩ n) (bs n) := fun n hn =>
    TC.term_spec (hterms n (Nat.le_trans (Nat.le_of_lt hn) (Nat.le_refl _))) hx1 hx2
  have hzp := zp_boxN (s := ⟨x, R.ofQ τ⟩) (f := bs) (N0 + 1) hterm
  have hbN : TC.InPB (zt ⟨x, R.ofQ τ⟩ (N0 + 1)) (bs (N0 + 1)) := TC.term_spec (hterms (N0 + 1) (Nat.le_refl _)) hx1 hx2
  have hcorr : TC.InPB (corrE ⟨x, R.ofQ τ⟩ a N0) (corrBoxN σ1 σ2 τ N0 (bs (N0 + 1))) :=
    inPB_normB <| inPB_add (inPB_add (inPB_mul (inPB_eqv (zt_sub1 _ (N0 + 1)) (inPB_mul hbN (inPB_q _))) hiv)
      (inPB_mul (inPB_q _) hbN)) (inPB_mul (inPB_mul hs (inPB_q _)) (inPB_eqv (zt_add1 _ (N0 + 1)) (inPB_mul hbN (inPB_q _))))
  have hhead := inPB_add hzp hcorr
  have htail : TC.InPB (tailC ⟨x, R.ofQ τ⟩ a N0 _ (emtail_hu (zokN_h0 ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩) hS
      (zokN_hσ ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩ hx1) a (zokN_hN ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩)))
      (tailBoxN (KqOfN σ1 σ2 τ p2 N0 J * invSucc N0)) :=
    ⟨neg_le_of_abs htt.1, R.le_trans (R.le_abs_selfZ _) htt.1, neg_le_of_abs htt.2, R.le_trans (R.le_abs_selfZ _) htt.2⟩
  exact inPB_normB (inPB_add hhead htail)

end C

end TDLean.PureReal
