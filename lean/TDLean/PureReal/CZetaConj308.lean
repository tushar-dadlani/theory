/-
  TDLean.PureReal.CZetaConj308 -- **H229: `ζ(s̄) = conj ζ(s)` and `ζ` real on the real axis, with no axioms at all** (the
  parts of `TDLean.Constructive.CxZetaConj`, `CxEFConj` and `CxCountLog` the height-308 chain uses).

  The conjugate passes through `n^{−s}` (`C.cj_npow`), power series with real coefficients (`C.cj_psum`), the terms
  `cₙ(s)` of `η` (`C.cj_cterm`) and limits (`C.cj_lim`, CXi), so `conj η(s) = η(s̄)` (`C.eta_conj`) and
  `conj ζ_C(s) = ζ_C(s̄)` (**`C.zetaC_conj`**); for real `s`, `Im ζ_C(s) = 0` (**`C.zetaC_im_real`**).

  Guards: `TDLean/Audit/PureRealWave269.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CEMBridge308
import TDLean.PureReal.CXi
import TDLean.PureReal.CMisc308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem cj_add1 (s : C) : Eqv (conj (s + ofR (R.ofQ 1))) (conj s + ofR (R.ofQ 1)) :=
  eqv_trans (cj_add _ _) (add_respects (eqv_refl _) (cj_ofR _))

theorem cj_sub1 (s : C) : Eqv (conj (s + -ofR (R.ofQ 1))) (conj s + -ofR (R.ofQ 1)) :=
  eqv_trans (cj_sub _ _) (add_respects (eqv_refl _) (neg_respects (cj_ofR _)))

theorem cj_npow (s : C) (n : Nat) : Eqv (conj (npowN s n)) (npowN (conj s) n) :=
  eqv_trans (eqv_symm (exp_conj (-(s * ofR (R.lnat n))))) (cexp_respects (eqv_trans (cj_neg _) (neg_respects (cj_mulR _ _))))

theorem cj_inv (z : C) (a : Apart0 z) (a' : Apart0 (conj z)) : Eqv (conj (invA z a)) (invA (conj z) a') :=
  inv_unique (eqv_trans (eqv_symm (conj_mul _ _)) (eqv_trans (conj_respects (mul_invA z a)) ru_conj1)) (mul_invA _ a')

theorem cj_psumN (a : Nat → C) (ha : ∀ n, Eqv (conj (a n)) (a n)) (z : C) :
    ∀ N, Eqv (conj (psumN a z N)) (psumN a (conj z) N)
  | 0 => eqv_trans (conj_mul _ _) (mul_respects (ha 0) (conj_pow z 0))
  | N + 1 => eqv_trans (cj_add _ _) (add_respects (cj_psumN a ha z N)
      (eqv_trans (conj_mul _ _) (mul_respects (ha _) (conj_pow z _))))

theorem cj_psum (a : Nat → C) {B : Nat} (hA : ExpCoeffs a B) (ha : ∀ n, Eqv (conj (a n)) (a n)) (z : C) :
    Eqv (conj (psum a B hA z)) (psum a B hA (conj z)) :=
  cj_lim (psumμ B (cxM z)) (psumμ B (cxM (conj z))) (fun k N h => psum_spec hA z k N h)
    (fun k N h => psum_spec hA (conj z) k N h) (fun N => eqv_symm (cj_psumN a ha z N))

theorem cj_phi (w : C) : Eqv (conj (phi w)) (phi (conj w)) := cj_psum phiCoef phi_exp (fun _ => cj_ofR _) w

theorem cj_wgap (s : C) (n : Nat) : Eqv (conj (wgap s n)) (wgap (conj s) n) :=
  eqv_trans (cj_Rmul _ _) (mul_respects (eqv_refl _) (cj_sub1 s))

theorem cj_bracket (s : C) (n : Nat) : Eqv (conj (bracket s n)) (bracket (conj s) n) := by
  have h1 : Eqv (conj (ofR (xgap n) * phi (wgap s n))) (ofR (xgap n) * phi (wgap (conj s) n)) :=
    eqv_trans (cj_Rmul _ _) (mul_respects (eqv_refl _) (eqv_trans (cj_phi _) (phi_respects (cj_wgap s n))))
  exact eqv_trans (cj_add _ _) (add_respects (cj_ofR _) (eqv_trans (cj_neg _) (neg_respects h1)))

theorem cj_cterm (s : C) (n : Nat) : Eqv (conj (cterm s n)) (cterm (conj s) n) :=
  eqv_trans (conj_mul _ _) (mul_respects (cj_npow s n) (cj_bracket s n))

theorem cj_npow1 (s : C) (n : Nat) : Eqv (conj (npowN (s + ofR (R.ofQ 1)) n)) (npowN (conj s + ofR (R.ofQ 1)) n) :=
  eqv_trans (cj_npow _ n) (npowN_respects (cj_add1 s) n)

theorem cj_emterm (s : C) (n : Nat) : Eqv (conj (emtermK s n)) (emtermK (conj s) n) := by
  have hA : Eqv (conj (ofR (R.ofQ (invSucc 1)) * (npowN s n + -npowN s (n + 1))))
      (ofR (R.ofQ (invSucc 1)) * (npowN (conj s) n + -npowN (conj s) (n + 1))) :=
    eqv_trans (cj_Rmul _ _) (mul_respects (eqv_refl _) (eqv_trans (cj_sub _ _)
      (add_respects (cj_npow s n) (neg_respects (cj_npow s (n + 1))))))
  have hB : Eqv (conj ((s * ofR (R.ofQ (invSucc 11))) * (npowN (s + ofR (R.ofQ 1)) n + -npowN (s + ofR (R.ofQ 1)) (n + 1))))
      ((conj s * ofR (R.ofQ (invSucc 11))) * (npowN (conj s + ofR (R.ofQ 1)) n + -npowN (conj s + ofR (R.ofQ 1)) (n + 1))) :=
    eqv_trans (conj_mul _ _) (mul_respects (cj_mulR _ _) (eqv_trans (cj_sub _ _)
      (add_respects (cj_npow1 s n) (neg_respects (cj_npow1 s (n + 1))))))
  exact eqv_trans (cj_add _ _) (add_respects (eqv_trans (cj_add _ _) (add_respects (cj_cterm s n)
    (eqv_trans (cj_neg _) (neg_respects hA)))) (eqv_trans (cj_neg _) (neg_respects hB)))

theorem cj_zsum (s : C) : ∀ N, Eqv (conj (zsum s N)) (zsum (conj s) N)
  | 0 => cj_npow s 0
  | N + 1 => eqv_trans (cj_add _ _) (add_respects (cj_zsum s N) (cj_npow s (N + 1)))

/-- **`η(s̄) = conj η(s)`.** -/
theorem eta_conj {j S : Nat} {s : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S)))
    (hs' : ZStrip j (conj s)) (hS' : R.Le (n1 (conj s)) (R.ofQ (qn S))) :
    Eqv (conj (eta j S s hs hS)) (eta j S (conj s) hs' hS') :=
  cj_lim (fun k => dμ (2 * Kb S) j k) (fun k => dμ (2 * Kb S) j k) (fun k N h => eta_spec hs hS k N h)
    (fun k N h => eta_spec hs' hS' k N h)
    (fun N => eqv_symm (eqv_trans (cj_dsum _ N) (dsum_respects (fun n => cj_cterm s n) N)))

theorem conj_one : Eqv (conj (ofR (R.ofQ 1))) (ofR (R.ofQ 1)) := ru_conj1

/-- Apartness from `0` passes to the conjugate. -/
def apConj {z : C} (a : Apart0 z) : Apart0 (conj z) :=
  ⟨a.k, R.le_of_le_of_eqv a.bound (R.eqv_symm (n1_conj z))⟩

/-- **`conj (1/z) = 1/conj z`.** -/
theorem inv_conj {z : C} (a : Apart0 z) (a' : Apart0 (conj z)) : Eqv (conj (invA z a)) (invA (conj z) a') :=
  cj_inv z a a'

theorem conj_sub_one (s : C) : Eqv (conj s + -ofR (R.ofQ 1)) (conj (s + -ofR (R.ofQ 1))) := eqv_symm (cj_sub1 s)

/-- **`ζ_C(s̄) = conj ζ_C(s)`.** -/
theorem zetaC_conj {j S : Nat} {s : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S)))
    (a : Apart s (ofR (R.ofQ 1))) (hs' : ZStrip j (conj s)) (hS' : R.Le (n1 (conj s)) (R.ofQ (qn S)))
    (a' : Apart (conj s) (ofR (R.ofQ 1))) :
    Eqv (conj (zetaC j S s hs hS a)) (zetaC j S (conj s) hs' hS' a') :=
  eqv_trans (cj_add _ _) (add_respects (eqv_trans (inv_conj a (apConj a))
    (inv_resp (eqv_symm (conj_sub_one s)) _ _)) (eta_conj hs hS hs' hS'))

/-- **`ζ_C` is real on the real axis.** -/
theorem zetaC_im_real {j S k : Nat} {s : C} (hs : CDom j S k s) (h0 : R.Eqv s.im (R.ofQ 0)) :
    R.Eqv (zetaC j S s hs.1.1 hs.1.2 ⟨k, hs.2⟩).im (R.ofQ 0) := by
  have hc : Eqv (conj s) s := ⟨R.eqv_refl _, R.eqv_trans (R.neg_respects h0)
    (R.eqv_trans (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by show Q.Eqv (-0) 0; decide)
      (R.eqv_symm h0))⟩
  have hs' : CDom j S k (conj s) := CDom_respects (eqv_symm hc) hs
  have e := eqv_trans (zetaC_conj hs.1.1 hs.1.2 ⟨k, hs.2⟩ hs'.1.1 hs'.1.2 ⟨k, hs'.2⟩) (zetaC_resp hs' hs hc)
  exact eqv_zero_of_neg (R.eqv_symm e.2)

end C

end TDLean.PureReal
