/-
  TDLean.PureReal.CEMBridge308 -- **H228: the Euler–Maclaurin `ζ` of F6 is the continuation `ζ_C`, with no axioms at
  all** (the bridge between the pure `C.zetaE` of the certificates F9–F11, `ZE308*`, `ZE344*`, and the sharp
  `C.zetaEK` / continuation `C.zetaC` of the height-308 chain).

  Both are the same Euler–Maclaurin expression at a cut `N₀`: the partial sum (`C.zp_zsum`), the three corrections at
  `N₀ + 1` (`zt` against `npowN`, `C.npowN_eqv_zt`; `inv` against `invA`, `C.inv_invA`), and the tail of the same terms
  (`C.emterm_eqvK`, via `C.cterm_identity`), summed by the two Cauchy constructions of the tail (`C.tailC`, `C.dLim`),
  which agree (`C.lim_eqv_of`, `C.tailC_eqv_dLim`). Hence **`C.zetaE_eqv_zetaEK`** at every cut, and with
  `C.zetaE_eqv_zetaC` (H215) **`C.zetaE_eqv_zetaC'`**: `ζ_E(s) = ζ_C(s)` for any strip data.

  Guards: `TDLean/Audit/PureRealWave268.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CEMAgree308
import TDLean.PureReal.CZetaBox308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- A limit is any value the terms approach with a modulus. -/
theorem lim_eqv_of (X : CauchySeq) {L : R} {μ' : Nat → Nat}
    (h : ∀ k N, μ' k ≤ N → R.Le (R.abs (X.xs N + -L)) (R.ofQ (invSucc k + invSucc k))) : R.Eqv X.lim L := by
  have hz : R.Le (R.abs (X.lim + -L)) (R.ofQ 0) := R.le_of_le_add_small (c := 3) fun j => by
    have nx := CauchySeq.lim_spec X j (X.μ j + μ' j) (Nat.le_add_right _ _)
    have dx := R.abs_sub_le_of (R.le_of_near (R.near_symm nx)) (R.le_of_near nx)
    have dy := h j (X.μ j + μ' j) (Nat.le_add_left _ _)
    generalize X.μ j + μ' j = i at dx dy
    have t : R.Le (R.abs (X.lim + -L)) (R.abs (X.lim + -X.xs i) + R.abs (X.xs i + -L)) :=
      RE.le [X.lim, X.xs i, L] (e1 := .abs (.add (.var 0) (.neg (.var 2))))
        (e2 := .add (.abs (.add (.var 0) (.neg (.var 1)))) (.abs (.add (.var 1) (.neg (.var 2))))) fun v => by
          show Q.Le (Q.abs (v 0 + -v 2)) (Q.abs (v 0 + -v 1) + Q.abs (v 1 + -v 2))
          exact Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv ((v 0 + -v 1) + (v 1 + -v 2)) (v 0 + -v 2) by
            generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; pring)) (Q.abs_add_le _ _)
    refine R.le_trans t (R.le_trans (R.add_le_add dx dy) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.const (invSucc j)) (.add (.const (invSucc j)) (.const (invSucc j))))
      (e2 := .add (.const 0) (.mul (.const (qn 3)) (.const (invSucc j)))) fun _ =>
        show Q.Eqv (invSucc j + (invSucc j + invSucc j)) (0 + qn 3 * invSucc j) by pring
  have z := R.eqv_zero_of_abs_le hz
  exact R.eqv_trans (RE.eqv [X.lim, L] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by
      show Q.Eqv (v 0) (v 0 + -v 1 + v 1); generalize v 0 = a; generalize v 1 = b; pring)
    (R.eqv_trans (R.add_respects z (R.eqv_refl _)) (RE.eqv [L] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
      show Q.Eqv (0 + v 0) (v 0); generalize v 0 = a; pring))

namespace C

theorem zero_add_eqvB (x : C) : Eqv (zero + x) x :=
  ⟨RE.eqv [x.re] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
      show Q.Eqv (0 + v 0) (v 0); generalize v 0 = a; pring,
   RE.eqv [x.im] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
      show Q.Eqv (0 + v 0) (v 0); generalize v 0 = a; pring⟩

/-- `Σ_{n < N+1} = Σ_{n ≤ N}`. -/
theorem zp_zsum (s : C) : ∀ N, Eqv (zp s (N + 1)) (zsum s N)
  | 0 => eqv_trans (zero_add_eqvB _) (eqv_symm (npowN_eqv_zt s 0))
  | N + 1 => add_respects (zp_zsum s N) (eqv_symm (npowN_eqv_zt s (N + 1)))

theorem esum_dsum (f : Nat → C) : ∀ M, Eqv (esum f (M + 1)) (dsum f M)
  | 0 => zero_add_eqvB _
  | M + 1 => add_respects (esum_dsum f M) (eqv_refl _)

/-- The two inverses of `s − 1`. -/
theorem inv_invA (s : C) (a : CApart (s + -one)) (a' : Apart0 (s + -ofR (R.ofQ 1))) :
    Eqv (inv (s + -one) a) (invA (s + -ofR (R.ofQ 1)) a') :=
  inv_unique (mul_inv _ a) (mul_invA _ a')

/-- **The Euler–Maclaurin terms agree.** -/
theorem emterm_eqvK (s : C) (a : CApart (s + -one)) (a' : Apart0 (s + -ofR (R.ofQ 1))) (n : Nat) :
    Eqv (emterm s a n) (emtermK s n) := by
  have e1 : Eqv (zt s n + -((zt (s + -one) n + -zt (s + -one) (n + 1)) * inv (s + -one) a)) (cterm s n) :=
    eqv_trans (add_respects (eqv_symm (npowN_eqv_zt s n)) (neg_respects (mul_respects
      (add_respects (eqv_symm (npowN_eqv_zt _ n)) (neg_respects (eqv_symm (npowN_eqv_zt _ (n + 1))))) (inv_invA s a a'))))
      (eqv_symm (cterm_identity s a' n))
  exact add_respects (add_respects e1 (neg_respects (mul_respects (eqv_refl _)
      (add_respects (eqv_symm (npowN_eqv_zt s n)) (neg_respects (eqv_symm (npowN_eqv_zt s (n + 1))))))))
    (neg_respects (mul_respects (eqv_refl _)
      (add_respects (eqv_symm (npowN_eqv_zt _ n)) (neg_respects (eqv_symm (npowN_eqv_zt _ (n + 1)))))))

/-- **The two tails agree.** -/
theorem tailC_eqv_dLim (s : C) (a : CApart (s + -one)) (a' : Apart0 (s + -ofR (R.ofQ 1))) (N0 K0 : Nat)
    (hu : ∀ m, R.Le (n1 (emterm s a (N0 + 1 + m))) (R.ofQ (qn K0 * (invSucc m * invSucc m))))
    {K j : Nat} (hD : DBound (fun m => emtermK s (N0 + 1 + m)) K j) :
    Eqv (tailC s a N0 K0 hu) (dLim (K := K) (j := j) (fun m => emtermK s (N0 + 1 + m)) hD) := by
  have key : ∀ k N, dμ K j k + 1 ≤ N →
      R.Le (n1 (esum (fun m => emterm s a (N0 + 1 + m)) N + -dLim (K := K) (j := j) (fun m => emtermK s (N0 + 1 + m)) hD))
        (R.ofQ (invSucc k + invSucc k)) := by
    intro k N hN
    cases N with
    | zero => exact absurd hN (Nat.not_succ_le_zero _)
    | succ M =>
      have e : Eqv (esum (fun m => emterm s a (N0 + 1 + m)) (M + 1)) (dsum (fun m => emtermK s (N0 + 1 + m)) M) :=
        eqv_trans (esum_dsum _ M) (dsum_respects (fun m => emterm_eqvK s a a' (N0 + 1 + m)) M)
      exact R.le_of_eqv_of_le (n1_respects (add_respects e (eqv_refl _)))
        (dLim_spec hD k M (Nat.le_of_succ_le_succ hN))
  have hre := lim_eqv_of (R.telSeqK (P := fun M => (esum (fun m => emterm s a (N0 + 1 + m)) M).re)
      (u := fun m => (emterm s a (N0 + 1 + m)).re) (fun _ => R.eqv_refl _) (fun m => R.le_trans (re_le_n1 _) (hu m)))
      (L := (dLim (K := K) (j := j) (fun m => emtermK s (N0 + 1 + m)) hD).re) (μ' := fun k => dμ K j k + 1)
      fun k N hN => R.le_trans (abs_re_le (esum (fun m => emterm s a (N0 + 1 + m)) N +
        -dLim (K := K) (j := j) (fun m => emtermK s (N0 + 1 + m)) hD)) (key k N hN)
  have him := lim_eqv_of (R.telSeqK (P := fun M => (esum (fun m => emterm s a (N0 + 1 + m)) M).im)
      (u := fun m => (emterm s a (N0 + 1 + m)).im) (fun _ => R.eqv_refl _) (fun m => R.le_trans (im_le_n1 _) (hu m)))
      (L := (dLim (K := K) (j := j) (fun m => emtermK s (N0 + 1 + m)) hD).im) (μ' := fun k => dμ K j k + 1)
      fun k N hN => R.le_trans (abs_im_le (esum (fun m => emterm s a (N0 + 1 + m)) N +
        -dLim (K := K) (j := j) (fun m => emtermK s (N0 + 1 + m)) hD)) (key k N hN)
  exact ⟨hre, him⟩

theorem br_alg (Z A B Cc T : C) : Eqv ((Z + ((A + B) + Cc)) + T) ((((Z + A) + B) + Cc) + T) :=
  ⟨RE.eqv [Z.re, A.re, B.re, Cc.re, T.re] (e1 := .add (.add (.var 0) (.add (.add (.var 1) (.var 2)) (.var 3))) (.var 4))
      (e2 := .add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) fun v => by
      show Q.Eqv ((v 0 + ((v 1 + v 2) + v 3)) + v 4) ((((v 0 + v 1) + v 2) + v 3) + v 4)
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; generalize v 4 = e; pring,
   RE.eqv [Z.im, A.im, B.im, Cc.im, T.im] (e1 := .add (.add (.var 0) (.add (.add (.var 1) (.var 2)) (.var 3))) (.var 4))
      (e2 := .add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) fun v => by
      show Q.Eqv ((v 0 + ((v 1 + v 2) + v 3)) + v 4) ((((v 0 + v 1) + v 2) + v 3) + v 4)
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; generalize v 4 = e; pring⟩

/-- **`ζ_E` (F6) is the sharp `ζ_EK` at every cut.** -/
theorem zetaE_eqv_zetaEK (s : C) {σS : Q} (h0 : Q.Le 0 σS) (hS : R.Le (n1 s) (R.ofQ σS)) (hσ : R.Le (R.ofQ 0) s.re)
    (a : CApart (s + -one)) (N0 : Nat) (hN : Q.Le (σS + 2) (qn (N0 + 2))) (a' : Apart0 (s + -ofR (R.ofQ 1)))
    {K j : Nat} (hD : DBound (fun m => emtermK s (N0 + 1 + m)) K j) :
    Eqv (zetaE s h0 hS hσ a N0 hN) (zetaEK N0 s a' hD) := by
  have hc : Eqv (corrE s a N0) ((npowN (s + -ofR (R.ofQ 1)) (N0 + 1) * invA (s + -ofR (R.ofQ 1)) a' +
      ofR (R.ofQ (invSucc 1)) * npowN s (N0 + 1)) + (s * ofR (R.ofQ (invSucc 11))) * npowN (s + ofR (R.ofQ 1)) (N0 + 1)) :=
    add_respects (add_respects (mul_respects (eqv_symm (npowN_eqv_zt _ _)) (inv_invA s a a'))
      (mul_respects (eqv_refl _) (eqv_symm (npowN_eqv_zt _ _)))) (mul_respects (eqv_refl _) (eqv_symm (npowN_eqv_zt _ _)))
  exact eqv_trans (add_respects (add_respects (zp_zsum s N0) hc) (tailC_eqv_dLim s a a' N0 _ _ hD)) (br_alg _ _ _ _ _)

/-- **`ζ_E(s) = ζ_C(s)`** for any strip data. -/
theorem zetaE_eqv_zetaC' {j S N0 K j' : Nat} {s : C} {σS : Q} (h0 : Q.Le 0 σS) (hS : R.Le (n1 s) (R.ofQ σS))
    (hσ : R.Le (R.ofQ 0) s.re) (a : CApart (s + -one)) (hN : Q.Le (σS + 2) (qn (N0 + 2)))
    (hs : ZStrip j s) (hS' : R.Le (n1 s) (R.ofQ (qn S))) (a' : Apart s (ofR (R.ofQ 1)))
    (hD : DBound (fun m => emtermK s (N0 + 1 + m)) K j') :
    Eqv (zetaE s h0 hS hσ a N0 hN) (zetaC j S s hs hS' a') :=
  eqv_trans (zetaE_eqv_zetaEK s h0 hS hσ a N0 hN a' hD) (eqv_symm (zetaE_eqv_zetaC hs hS' a' hD))

end C

end TDLean.PureReal
