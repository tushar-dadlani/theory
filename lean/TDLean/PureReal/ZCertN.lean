/-
  TDLean.PureReal.ZCertN -- **F10: the certificate of F9 with normalized rationals, with no axioms at all.**

  The rationals of the tower are pairs, never reduced; the box evaluation of `S_k` multiplies denominators at every
  step (the check of piece 53 needed 28 GB). Here every box is **reduced by a checked gcd**: `Q.normC q` divides
  numerator and denominator by `gcd` (computed by the kernel) and keeps the result only when `Q.Eqv` with `q` is
  decided true, so `Q.normC q = q` up to `Q.Eqv` with no lemma about division (`Q.normC_eqv`; the core lemmas on
  `Nat.div` and `Nat.gcd` depend on `propext`). Normalized box evaluation (`CE.boxN`), sums (`C.sumBN`), the
  certificate `C.ZOKN` and its soundness `C.zcertN`, as in F9.

  Guards: `TDLean/Audit/PureRealWave37.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.ZCert

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- `|a|` of an integer, as a natural. -/
def Z.absN (a : Z) : Nat := if a.n ≤ a.p then a.p - a.n else a.n - a.p

/-- **The checked normal form**: `q` with numerator and denominator divided by their gcd, when that is decided equal
to `q`; `q` itself otherwise. -/
def Q.normC (q : Q) : Q :=
  match Nat.decLe (Nat.gcd (Z.absN q.num) (Z.absN q.den)) 1 with
  | isTrue _ => q
  | isFalse _ =>
    let g := Nat.gcd (Z.absN q.num) (Z.absN q.den)
    let a := Z.absN q.num / g
    let num' : Z := if q.num.n ≤ q.num.p then ⟨a, 0⟩ else ⟨0, a⟩
    let den' : Z := ⟨Z.absN q.den / g, 0⟩
    match Z.decLt 0 den' with
    | isTrue h =>
      match Q.decEqv ⟨num', den', h⟩ q with
      | isTrue _ => ⟨num', den', h⟩
      | isFalse _ => q
    | isFalse _ => q

theorem Q.normC_eqv (q : Q) : Q.Eqv (Q.normC q) q := by
  unfold Q.normC
  cases Nat.decLe (Nat.gcd (Z.absN q.num) (Z.absN q.den)) 1 with
  | isTrue _ => exact Q.eqv_refl' q
  | isFalse _ =>
    dsimp only
    split
    · split
      · assumption
      · exact Q.eqv_refl' q
    · exact Q.eqv_refl' q

namespace C

def normB (b : TC.PBox) : TC.PBox := ((Q.normC b.1.1, Q.normC b.1.2), (Q.normC b.2.1, Q.normC b.2.2))

theorem inPB_normB {z : C} {b : TC.PBox} (h : TC.InPB z b) : TC.InPB z (normB b) :=
  ⟨R.le_of_eqv_of_le (R.ofQ_eqv (Q.normC_eqv _)) h.1, R.le_of_le_of_eqv h.2.1 (R.ofQ_eqv (Q.eqv_symm' (Q.normC_eqv _))),
   R.le_of_eqv_of_le (R.ofQ_eqv (Q.normC_eqv _)) h.2.2.1, R.le_of_le_of_eqv h.2.2.2 (R.ofQ_eqv (Q.eqv_symm' (Q.normC_eqv _)))⟩

/-- `Σ_{n < N} f n`, boxwise, reduced at every step. -/
def sumBN (f : Nat → TC.PBox) : Nat → TC.PBox
  | 0 => pbZero
  | N + 1 => normB (pbAdd (sumBN f N) (f N))

theorem zp_boxN {s : C} {f : Nat → TC.PBox} : ∀ N, (∀ n, n < N → TC.InPB (zt s n) (f n)) → TC.InPB (zp s N) (sumBN f N)
  | 0, _ => inPB_zero
  | N + 1, h => inPB_normB (inPB_add (zp_boxN N fun n hn => h n (Nat.lt_succ_of_lt hn)) (h N (Nat.lt_succ_self N)))

end C

namespace CE

/-- Box evaluation, reduced at every node. -/
def boxN (bs : List TC.PBox) : CE → TC.PBox
  | .var i => getB bs i
  | .ofQ q => C.pbQ q
  | .I => ((0, 0), (1, 1))
  | .add a b => C.normB (C.pbAdd (boxN bs a) (boxN bs b))
  | .neg a => C.pbNeg (boxN bs a)
  | .mul a b => C.normB (C.pbMul (boxN bs a) (boxN bs b))
  | .conj a => C.pbConj (boxN bs a)

theorem boxN_sound (l : List C) (bs : List TC.PBox) (h : ∀ i, TC.InPB (get l i) (getB bs i)) :
    ∀ e : CE, TC.InPB (e.toC l) (boxN bs e)
  | .var i => h i
  | .ofQ q => C.inPB_q q
  | .I => ⟨R.le_refl _, R.le_refl _, R.le_refl _, R.le_refl _⟩
  | .add a b => C.inPB_normB (C.inPB_add (boxN_sound l bs h a) (boxN_sound l bs h b))
  | .neg a => C.inPB_neg (boxN_sound l bs h a)
  | .mul a b => C.inPB_normB (C.inPB_mul (boxN_sound l bs h a) (boxN_sound l bs h b))
  | .conj a => C.inPB_conj (boxN_sound l bs h a)

end CE

namespace C

theorem n1_emS_boxN {s : C} {sb : TC.PBox} (hs : TC.InPB s sb) (k : Nat) :
    R.Le (n1 (emS s k)) (R.ofQ (pbN1 (CE.boxN [sb] (emSCE k)))) := by
  have h := CE.boxN_sound [s] [sb] (CE.in1 hs) (emSCE k)
  rw [emSCE_toC] at h
  exact n1_of_box h

def SbOfN (sb : TC.PBox) (k : Nat) : Q := pbN1 (CE.boxN [sb] (emSCE k))

def KqOfN (σ1 σ2 τ p2 : Q) (N0 J : Nat) : Q :=
  pbN1 (normB (invBox (zBox σ1 σ2 τ))) * (p2 * 2 * (qn (N0 + 2) * qn (N0 + 2) * qn (N0 + 2) *
    (T5B (SbOfN (sBox σ1 σ2 τ)) (invSucc (N0 + 1)) J + RemC (σ2 + τ) * (((σ2 + τ + 2) * invSucc (N0 + 1)) *
      tm ((σ2 + τ + 2) * invSucc (N0 + 1)) (J + 4)))))

def corrBoxN (σ1 σ2 τ : Q) (N0 : Nat) (b : TC.PBox) : TC.PBox :=
  normB (pbAdd (pbAdd (pbMul (pbMul b (pbQ (qn (N0 + 1 + 1)))) (normB (invBox (zBox σ1 σ2 τ)))) (pbMul (pbQ (invSucc 1)) b))
    (pbMul (pbMul (sBox σ1 σ2 τ) (pbQ (invSucc 11))) (pbMul b (pbQ (invSucc (N0 + 1))))))

def zLowN (σ1 σ2 τ p2 : Q) (N0 J : Nat) (bs : Nat → TC.PBox) : Q :=
  (pbAdd (sumBN bs (N0 + 1)) (corrBoxN σ1 σ2 τ N0 (bs (N0 + 1)))).1.1 + -(KqOfN σ1 σ2 τ p2 N0 J * invSucc N0)

abbrev ZOKN (σ1 σ2 τ p2 : Q) (N0 J : Nat) (bs : Nat → TC.PBox) (c : Q) : Prop :=
  Q.Le 0 σ1 ∧ Q.Le σ1 σ2 ∧ Q.Le 0 τ ∧ Q.Le (σ2 + τ + 2) (qn (N0 + 2)) ∧ Q.Le ((σ2 + τ + 2) * invSucc (N0 + 1)) 1 ∧
  InvOK (zBox σ1 σ2 τ) ∧ Q.Le c (zLowN σ1 σ2 τ p2 N0 J bs)

section CertN
variable {σ1 σ2 τ p2 c : Q} {N0 J : Nat} {bs : Nat → TC.PBox} (hok : ZOKN σ1 σ2 τ p2 N0 J bs c)
include hok

theorem zokN_h0 : Q.Le 0 (σ2 + τ) := Q.add_nonneg (Q.le_trans hok.1 hok.2.1) hok.2.2.1

theorem zokN_hS {x : R} (hx1 : R.Le (R.ofQ σ1) x) (hx2 : R.Le x (R.ofQ σ2)) :
    R.Le (n1 (⟨x, R.ofQ τ⟩ : C)) (R.ofQ (σ2 + τ)) :=
  R.le_of_le_of_eqv (R.add_le_add (R.abs_le_of_two (R.le_trans (R.ofQ_le (Q.le_trans (Q.neg_nonpos_of
    (Q.le_trans hok.1 hok.2.1)) hok.1)) hx1) hx2) (R.le_of_eqv (R.eqv_trans (R.abs_ofQ_eqv τ) (R.ofQ_eqv (Q.abs_of_nonneg hok.2.2.1)))))
    (RE.eqv [] (e1 := .add (.const σ2) (.const τ)) (e2 := .const (σ2 + τ)) fun _ => Q.eqv_refl' _)

theorem zokN_hσ {x : R} (hx1 : R.Le (R.ofQ σ1) x) : R.Le (R.ofQ 0) (⟨x, R.ofQ τ⟩ : C).re := R.le_trans (R.ofQ_le hok.1) hx1

theorem zokN_hN : Q.Le (σ2 + τ + 2) (qn (N0 + 2)) := hok.2.2.2.1

end CertN

/-- **The certificate is sound**: for every real `x ∈ [σ₁, σ₂]` and any apartness datum,
`c ≤ Re ζ_E(x + iτ)` with the cut `N₀`. -/
theorem zcertN {σ1 σ2 τ p2 c : Q} {N0 J : Nat} {bs : Nat → TC.PBox} {ds : Nat → TC.TDP}
    (hterms : ∀ n, n ≤ N0 + 1 → TC.TermOK σ1 σ2 τ n (ds n) (bs n)) (hp2 : (ds (N0 + 1)).p2 = p2)
    (hok : ZOKN σ1 σ2 τ p2 N0 J bs c) {x : R} (hx1 : R.Le (R.ofQ σ1) x) (hx2 : R.Le x (R.ofQ σ2))
    (a : CApart ((⟨x, R.ofQ τ⟩ : C) + -one)) :
    R.Le (R.ofQ c) (zetaE ⟨x, R.ofQ τ⟩ (zokN_h0 hok) (zokN_hS hok hx1 hx2) (zokN_hσ hok hx1) a N0 (zokN_hN hok)).re := by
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
  have ht := (tailC_bound (emtail_hu (zokN_h0 ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩) hS (zokN_hσ ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩ hx1) a
    (zokN_hN ⟨h1, h12, hτ, hN, hρ, hinv, hc⟩)) hKq hb).1
  -- the head
  have hterm : ∀ n, n < N0 + 1 → TC.InPB (zt ⟨x, R.ofQ τ⟩ n) (bs n) := fun n hn =>
    TC.term_spec (hterms n (Nat.le_trans (Nat.le_of_lt hn) (Nat.le_refl _))) hx1 hx2
  have hzp := zp_boxN (s := ⟨x, R.ofQ τ⟩) (f := bs) (N0 + 1) hterm
  have hbN : TC.InPB (zt ⟨x, R.ofQ τ⟩ (N0 + 1)) (bs (N0 + 1)) := TC.term_spec (hterms (N0 + 1) (Nat.le_refl _)) hx1 hx2
  have hcorr : TC.InPB (corrE ⟨x, R.ofQ τ⟩ a N0) (corrBoxN σ1 σ2 τ N0 (bs (N0 + 1))) :=
    inPB_normB <| inPB_add (inPB_add (inPB_mul (inPB_eqv (zt_sub1 _ (N0 + 1)) (inPB_mul hbN (inPB_q _))) hiv)
      (inPB_mul (inPB_q _) hbN)) (inPB_mul (inPB_mul hs (inPB_q _)) (inPB_eqv (zt_add1 _ (N0 + 1)) (inPB_mul hbN (inPB_q _))))
  have hhead := inPB_add hzp hcorr
  refine R.le_trans (R.ofQ_le hc) ?_
  exact ofQ_add_le hhead.1 (neg_le_of_abs ht)

end C

end TDLean.PureReal
