/-
  TDLean.PureReal.CTheta2 -- **H72: the `θ` transformation at real arguments, with no axioms at all** (the parts of
  `TDLean.Constructive.CxTheta2` the RH chain uses): the series `Ψ(s) = Σ_{m≥0} e^{−π(m+1)²s}` for real `s > 0` (`C.pt`),
  the identity `r(1 + 2Ψ(r²)) = 1 + 2Ψ(1/r²)` for rational `r > 0` (`C.theta_rat`), continuity of `Ψ` in `s`
  (`C.psi_close`), and **`C.theta_real`**: `y θ(y²) = θ(1/y²)` for real `y ∈ [1/(L+1), L+1]`.

  `exp` is Lipschitz on `[−M, M]` with constant `eB M` here (`R.exp_lipP`, by the mean value inequality), replacing the
  constructive `Cbd (M + 2)` in the index `C.psD`.

  Guards: `TDLean/Audit/PureRealWave112.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CTheta1

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- **`exp` is Lipschitz** on `[−M, M]`: `|exp y − exp x| ≤ e^M |y − x|`. -/
theorem R.exp_lipP {M : Nat} (hM : 1 ≤ M) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (qn M))) (hy : R.Le (R.abs y) (R.ofQ (qn M))) :
    R.Le (R.abs (R.exp y + -R.exp x)) (R.ofQ (qn (C.eB M)) * R.abs (y + -x)) :=
  R.mean_value_le (R.exp_hasDerivR M) (fun h => R.exp_respects h)
    (fun z hz => R.le_of_eqv_of_le (R.abs_of_nonneg' (R.exp_nonneg z)) (C.rexp_le_eB' (R.le_trans (R.le_abs_self' z) hz))) (Q.ofNat_nonneg _) hM hx hy

theorem R.abs_mul_leT {u v : R} {c : Q} (hu : R.Le (R.abs u) (R.ofQ c)) : R.Le (R.abs (u * v)) (R.ofQ c * R.abs v) :=
  R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.mul_le_mul_right_r hu (R.abs_nonneg v))

theorem R.abs_sub_commR (a b : R) : R.Eqv (R.abs (a + -b)) (R.abs (b + -a)) :=
  R.eqv_trans (R.abs_respects (RE.eqv [a, b] (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by
    show Q.Eqv (v 0 + -v 1) (-(v 1 + -v 0))
    generalize v 0 = x; generalize v 1 = y; pring)) (R.abs_neg_eqv _)

theorem Z.pos_ofNat {z : Z} (h : Z.Lt 0 z) : ∃ k : Nat, Z.Eqv z (Z.ofNat (k + 1)) := by
  have h' : z.n < z.p := by
    have e : (0 : Z).p + z.n < z.p + (0 : Z).n := h
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.zero_add _).symm) e) (Nat.le_of_eq (Nat.add_zero _))
  have w := TDLean.Factor.Pure.add_sub_of_le' h'
  refine ⟨z.p - (z.n + 1), ?_⟩
  show z.p + 0 = z.p - (z.n + 1) + 1 + z.n
  rw [Nat.add_zero]
  have e : z.p - (z.n + 1) + 1 + z.n = z.n + 1 + (z.p - (z.n + 1)) := by generalize z.p - (z.n + 1) = m; nring
  rw [e]; exact w.symm

namespace C

def therr_algL : CE := (.add (.mul (.var 0) (.add (.ofQ 1) (.add (.var 2) (.var 2)))) (.neg (.add (.ofQ 1) (.add (.var 5) (.var 5)))))
def therr_algR : CE := (.add (.mul (.add (.var 0) (.neg (.var 1))) (.add (.ofQ 1) (.add (.var 2) (.var 2)))) (.add (.mul (.var 1) (.add (.add (.var 2) (.neg (.var 3))) (.add (.var 2) (.neg (.var 3))))) (.add (.add (.mul (.var 1) (.add (.ofQ 1) (.add (.var 3) (.var 3)))) (.neg (.add (.ofQ 1) (.add (.var 4) (.var 4))))) (.add (.add (.var 4) (.neg (.var 5))) (.add (.var 4) (.neg (.var 5)))))))

theorem therr_alg (Y Rr PY PR PP PZ : C) : Eqv ((Y * ((ofR (R.ofQ 1)) + (PY + PY))) + (-(((ofR (R.ofQ 1)) + (PZ + PZ))))) (((Y + (-Rr)) * ((ofR (R.ofQ 1)) + (PY + PY))) + ((Rr * ((PY + (-PR)) + (PY + (-PR)))) + (((Rr * ((ofR (R.ofQ 1)) + (PR + PR))) + (-(((ofR (R.ofQ 1)) + (PP + PP))))) + ((PP + (-PZ)) + (PP + (-PZ)))))) := by
  have e : Eqv (therr_algL.toC [Y, Rr, PY, PR, PP, PZ]) (therr_algR.toC [Y, Rr, PY, PR, PP, PZ]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fgsplit_algL : CE := (.add (.var 0) (.neg (.var 1)))
def fgsplit_algR : CE := (.add (.neg (.add (.var 2) (.neg (.var 0)))) (.add (.add (.var 2) (.neg (.var 3))) (.add (.var 3) (.neg (.var 1)))))

theorem fgsplit_alg (F G A B : C) : Eqv (F + (-G)) ((-((A + (-F)))) + ((A + (-B)) + (B + (-G)))) := by
  have e : Eqv (fgsplit_algL.toC [F, G, A, B]) (fgsplit_algR.toC [F, G, A, B]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


theorem ofR_negL (x : R) : Eqv (-ofR x) (ofR (-x)) := ⟨R.eqv_refl _, R.neg_zero_eqv'⟩

/-- The terms `e^{−π(m+1)²s}` of `Ψ(s)`. -/
abbrev pt (s : R) (m : Nat) : C := ofR (R.exp (-(R.pi * (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1))) * s)))

theorem pt_respects {s s' : R} (h : R.Eqv s s') (m : Nat) : Eqv (pt s m) (pt s' m) :=
  ofR_respects' (R.exp_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) h)))

theorem pt_coef_nonneg (m : Nat) : R.Le (R.ofQ 0) (R.pi * (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1)))) :=
  R.mul_nonneg (R.le_trans (R.ofQ_le (by decide)) R.two_le_piM) (R.sq_nonneg _)

theorem pt_norm (s : R) (m : Nat) : R.Eqv (n1 (pt s m)) (R.exp (-(R.pi * (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1))) * s))) :=
  R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.exp_nonneg _))

/-- `Ψ` is decreasing termwise. -/
theorem pt_mono {s0 s : R} (h : R.Le s0 s) (m : Nat) : R.Le (n1 (pt s m)) (n1 (pt s0 m)) :=
  R.le_trans (R.le_of_eqv (pt_norm s m)) (R.le_trans (R.exp_mono (R.neg_le_neg (R.mul_le_mul_left (pt_coef_nonneg m) h))) (R.le_of_eqv (R.eqv_symm (pt_norm s0 m))))

theorem gG_pt (p' q m : Nat) : Eqv (gG p' q (R.ofQ (qn (m + 1)))) (pt (R.ofQ (gx p' q)) m) :=
  eqv_trans (gG_real p' q _) (ofR_respects' (R.exp_respects (by
    show R.Eqv (-(R.pi * R.ofQ (gx p' q) * (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1))))) _
    generalize R.pi = P; generalize R.ofQ (gx p' q) = G; generalize R.ofQ (qn (m + 1)) = M
    exact RE.eqv [P, G, M] (e1 := .neg (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 2)))) (e2 := .neg (.mul (.mul (.var 0) (.mul (.var 2) (.var 2))) (.var 1)))
      fun v => by
        show Q.Eqv (-(v 0 * v 1 * (v 2 * v 2))) (-(v 0 * (v 2 * v 2) * v 1))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)))

theorem gC_pt (p' q i : Nat) : Eqv (gC p' q (i + 1)) (pt (R.ofQ (qr (q + 1) p')) i) := by
  refine eqv_trans (cexp_respects (show Eqv (-ofR (ga p' q * (R.ofQ (gb p' q (i + 1)) * R.ofQ (gb p' q (i + 1))))) (ofR (-(ga p' q * (R.ofQ (gb p' q (i + 1)) * R.ofQ (gb p' q (i + 1))))))
    from ⟨R.eqv_refl _, R.neg_zero_eqv'⟩)) (eqv_trans (cexp_ofR _) (ofR_respects' (R.exp_respects ?_)))
  show R.Eqv (-(R.pi * R.ofQ (gx p' q) * (R.ofQ (gb p' q (i + 1)) * R.ofQ (gb p' q (i + 1))))) _
  generalize R.pi = P
  exact RE.eqv [P] (e1 := .neg (.mul (.mul (.var 0) (.const (gx p' q))) (.mul (.const (gb p' q (i + 1))) (.const (gb p' q (i + 1))))))
    (e2 := .neg (.mul (.mul (.var 0) (.mul (.const (qn (i + 1))) (.const (qn (i + 1))))) (.const (qr (q + 1) p')))) fun v => by
      show Q.Eqv (-(v 0 * (qn (p' + 1) * invSucc q) * (qn (i + 1) * (qn (q + 1) * invSucc p') * (qn (i + 1) * (qn (q + 1) * invSucc p')))))
        (-(v 0 * (qn (i + 1) * qn (i + 1)) * (qn (q + 1) * invSucc p')))
      generalize v 0 = a; pring

/-- Domination by the series at `s₀ = 1/(L+1)`. -/
theorem pt_dbound (L : Nat) {s : R} (hs : R.Le (R.ofQ (gx 0 L)) s) : DBound (pt s) (gHK (4 * (0 + 1)) 0 L) 0 := fun n =>
  R.le_trans (pt_mono hs n) (R.le_of_eqv_of_le (R.eqv_symm (n1_respects (gG_pt 0 L n))) (dbA1 0 L n))

/-- `F(0) = 1 + 2Ψ(x)` (any domination). -/
theorem gPer_pt (p' q : Nat) {K j : Nat} (hd : DBound (pt (R.ofQ (gx p' q))) K j) :
    Eqv (gPer p' q (R.ofQ 0)) (ofR (R.ofQ 1) + (dLim _ hd + dLim _ hd)) := by
  have hDa := dbA1 p' q
  have cA : Eqv (dLim _ hDa) (dLim _ hd) := dLim_congr _ _ fun n => gG_pt p' q n
  generalize dLim _ hd = Da at cA ⊢
  refine eqv_trans (gPer_zero p' q) ?_
  have sA := dLim_succ (dbA p' q) hDa
  have cB : Eqv (dLim _ (dbB1 p' q)) (dLim _ hDa) := dLim_congr _ _ fun n => gG_even p' q _
  exact eqv_trans (add_respects (eqv_trans sA (add_respects (gG_zero p' q) cA)) (eqv_trans cB cA)) (th1_alg _)

/-- `W = 1 + 2Ψ(1/x)` (any domination). -/
theorem gWW_pt (p' q : Nat) {K j : Nat} (hd : DBound (pt (R.ofQ (qr (q + 1) p'))) K j) : Eqv (gWW p' q) (ofR (R.ofQ 1) + (dLim _ hd + dLim _ hd)) := by
  have c : Eqv (gD p' q) (dLim _ hd) := dLim_congr _ _ fun i => gC_pt p' q i
  exact add_respects (eqv_refl _) (add_respects c c)

/-- **`r(1 + 2Ψ(r²)) = 1 + 2Ψ(1/r²)`** for `r = (P+1)/(Qn+1)`. -/
theorem theta_rat (P Qn : Nat) {K j K' j' : Nat} (h1 : DBound (pt (R.ofQ (qr (P + 1) Qn * qr (P + 1) Qn))) K j)
    (h2 : DBound (pt (R.ofQ (qr (Qn + 1) P * qr (Qn + 1) P))) K' j') :
    Eqv (ofR (R.ofQ (qr (P + 1) Qn)) * (ofR (R.ofQ 1) + (dLim _ h1 + dLim _ h1))) (ofR (R.ofQ 1) + (dLim _ h2 + dLim _ h2)) := by
  have h1' : DBound (pt (R.ofQ (gx (P * P + 2 * P) (Qn * Qn + 2 * Qn)))) K j := fun n =>
    R.le_of_eqv_of_le (n1_respects (pt_respects (R.ofQ_eqv (gx_sq P Qn)) n)) (h1 n)
  have h2' : DBound (pt (R.ofQ (qr (Qn * Qn + 2 * Qn + 1) (P * P + 2 * P)))) K' j' := fun n =>
    R.le_of_eqv_of_le (n1_respects (pt_respects (R.ofQ_eqv (gx_sq Qn P)) n)) (h2 n)
  have c1 : Eqv (dLim _ h1') (dLim _ h1) := dLim_congr _ _ fun n => pt_respects (R.ofQ_eqv (gx_sq P Qn)) n
  have c2 : Eqv (dLim _ h2') (dLim _ h2) := dLim_congr _ _ fun n => pt_respects (R.ofQ_eqv (gx_sq Qn P)) n
  have e1 := gPer_pt _ _ h1'
  have e2 := gWW_pt _ _ h2'
  have t := theta_sq P Qn
  exact eqv_trans (mul_respects (eqv_refl _) (eqv_symm (eqv_trans e1 (add_respects (eqv_refl _) (add_respects c1 c1)))))
    (eqv_trans t (eqv_trans e2 (add_respects (eqv_refl _) (add_respects c2 c2))))

/-- `π(m+1)² ≤ 4(N+1)²` for `m ≤ N`. -/
abbrev psC (N : Nat) : Nat := 4 * (N + 1) * (N + 1)

theorem pt_coef_le {m N : Nat} (hm : m ≤ N) : R.Le (R.abs (R.pi * (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1))))) (R.ofQ (qn (psC N))) := by
  have h1 : m + 1 ≤ N + 1 := Nat.succ_le_succ hm
  refine R.le_of_eqv_of_le (R.abs_of_nonneg' (pt_coef_nonneg m)) (R.le_trans (R.mul_le_mul_right_r R.pi_le_fourM (R.sq_nonneg _))
    (R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.ofQ_mulE _ _)) (R.ofQ_mulE _ _)))
      (R.ofQ_le (Q.le_trans (Q.le_of_eqv' (show Q.Eqv (4 * (qn (m + 1) * qn (m + 1))) (qn (4 * (m + 1) * (m + 1))) by pring))
        (Q.ofZ_le (Z.ofNat_le (Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) h1)))))))

/-- Termwise Lipschitz bound. -/
theorem pt_diff_aux {N S : Nat} {c : R} (hc : R.Le (R.abs c) (R.ofQ (qn (psC N)))) {s s' : R} (hs : R.Le (R.abs s) (R.ofQ (qn S)))
    (hs' : R.Le (R.abs s') (R.ofQ (qn S))) :
    R.Le (n1 (ofR (R.exp (-(c * s))) + -ofR (R.exp (-(c * s'))))) (R.ofQ (qn (eB (psC N * S + 1))) * (R.ofQ (qn (psC N)) * R.abs (s + -s'))) := by
  have hb : ∀ {t : R}, R.Le (R.abs t) (R.ofQ (qn S)) → R.Le (R.abs (-(c * t))) (R.ofQ (qn (psC N * S + 1))) := fun ht =>
    R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.le_trans (R.abs_mul_leT hc) (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) ht)
      (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le (Q.le_trans (Q.le_of_eqv' (show Q.Eqv (qn (psC N) * qn S) (qn (psC N * S)) by pring))
        (Q.ofZ_le (Z.ofNat_le (Nat.le_succ _))))))))
  have e : Eqv (ofR (R.exp (-(c * s))) + -ofR (R.exp (-(c * s')))) (ofR (R.exp (-(c * s)) + -R.exp (-(c * s')))) :=
    eqv_trans (add_respects (eqv_refl _) (ofR_negL _)) (eqv_symm (ofR_add _ _))
  refine R.le_of_eqv_of_le (R.eqv_trans (n1_respects e) (n1_ofR _)) (R.le_trans (R.exp_lipP (Nat.le_add_left 1 _) (hb hs') (hb hs))
    (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) ?_))
  refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [c, s, s'] (e1 := .add (.neg (.mul (.var 0) (.var 1))) (.neg (.neg (.mul (.var 0) (.var 2)))))
    (e2 := .mul (.var 0) (.add (.var 2) (.neg (.var 1)))) fun v => by
      show Q.Eqv (-(v 0 * v 1) + -(-(v 0 * v 2))) (v 0 * (v 2 + -v 1))
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; pring)) (R.le_trans (R.abs_mul_leT hc) (R.mul_le_mul_ofQ (Q.ofNat_nonneg _)
        (R.le_of_eqv (R.abs_sub_commR s' s))))

theorem pt_diff {m N S : Nat} (hm : m ≤ N) {s s' : R} (hs : R.Le (R.abs s) (R.ofQ (qn S))) (hs' : R.Le (R.abs s') (R.ofQ (qn S))) :
    R.Le (n1 (pt s m + -pt s' m)) (R.ofQ (qn (eB (psC N * S + 1))) * (R.ofQ (qn (psC N)) * R.abs (s + -s'))) :=
  pt_diff_aux (pt_coef_le hm) hs hs'

theorem qsmall (a k : Nat) : Q.Le (qn a * invSucc (a * (k + 1))) (invSucc k) := Q.ofNat_mul_invSucc_le (Nat.le_succ _)

theorem dsum_sub' (f g : Nat → C) (N : Nat) : Eqv (dsum f N + -dsum g N) (dsum (fun n => f n + -g n) N) := dsum_subL f g N

/-- The index `δ` for `Ψ` at precision `k`, with domination `(K, j)` and `|s| ≤ S`. -/
abbrev psD (K j S k : Nat) : Nat := (dμ K j k + 1) * eB (psC (dμ K j k) * S + 1) * psC (dμ K j k) * (k + 1)

theorem psd_c (N E P k : Nat) : R.Eqv (R.ofQ (qn (N + 1)) * (R.ofQ (qn E) * (R.ofQ (qn P) * R.ofQ (invSucc ((N + 1) * E * P * (k + 1))))))
    (R.ofQ (qn ((N + 1) * E * P) * invSucc ((N + 1) * E * P * (k + 1)))) :=
  RE.eqv [] (e1 := .mul (.const (qn (N + 1))) (.mul (.const (qn E)) (.mul (.const (qn P)) (.const (invSucc ((N + 1) * E * P * (k + 1)))))))
    (e2 := .const (qn ((N + 1) * E * P) * invSucc ((N + 1) * E * P * (k + 1)))) fun _ => by
      show Q.Eqv (qn (N + 1) * (qn E * (qn P * invSucc ((N + 1) * E * P * (k + 1))))) (qn ((N + 1) * E * P) * invSucc ((N + 1) * E * P * (k + 1)))
      generalize invSucc ((N + 1) * E * P * (k + 1)) = i; pring

theorem five_k (k : Nat) : R.Eqv (R.ofQ (invSucc k) + R.ofQ (invSucc k) + (R.ofQ (invSucc k) + (R.ofQ (invSucc k) + R.ofQ (invSucc k)))) (R.ofQ (qn 5 * invSucc k)) :=
  RE.eqv [] (e1 := .add (.add (.const (invSucc k)) (.const (invSucc k))) (.add (.const (invSucc k)) (.add (.const (invSucc k)) (.const (invSucc k)))))
    (e2 := .const (qn 5 * invSucc k)) fun _ => by
      show Q.Eqv (invSucc k + invSucc k + (invSucc k + (invSucc k + invSucc k))) (qn 5 * invSucc k)
      generalize invSucc k = i; pring

/-- **Continuity of `Ψ`**: `n1 (Ψ(s) − Ψ(s')) ≤ 5/(k+1)` when `|s − s'| ≤ 1/(δ+1)`. -/
theorem psi_close {K j S k : Nat} {s s' : R} (hf : DBound (pt s) K j) (hg : DBound (pt s') K j) (hs : R.Le (R.abs s) (R.ofQ (qn S)))
    (hs' : R.Le (R.abs s') (R.ofQ (qn S))) (hd : R.Le (R.abs (s + -s')) (R.ofQ (invSucc (psD K j S k)))) :
    R.Le (n1 (dLim _ hf + -dLim _ hg)) (R.ofQ (qn 5 * invSucc k)) := by
  have e1 := dLim_spec hf k (dμ K j k) (Nat.le_refl _)
  have e2 := dLim_spec hg k (dμ K j k) (Nat.le_refl _)
  generalize hN : dμ K j k = N at e1 e2 hd
  have hD : psD K j S k = (N + 1) * eB (psC N * S + 1) * psC N * (k + 1) := by rw [← hN]
  rw [hD] at hd
  have hX : R.Le (n1 (dsum (fun n => pt s n + -pt s' n) N)) (R.ofQ (invSucc k)) := by
    refine R.le_trans (dsum_norm_const N fun n hn => pt_diff hn hs hs') ?_
    refine R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) hd))) ?_
    exact R.le_trans (R.le_of_eqv (psd_c _ _ _ _)) (R.ofQ_le (qsmall _ k))
  have hX2 := R.le_of_eqv_of_le (n1_respects (dsum_sub' (pt s) (pt s') N)) hX
  generalize dsum (pt s) N = A at e1 hX2
  generalize dsum (pt s') N = B at e2 hX2
  generalize dLim _ hf = F at e1 ⊢
  generalize dLim _ hg = G at e2 ⊢
  refine R.le_of_eqv_of_le (n1_respects (fgsplit_alg F G A B)) (R.le_trans (n1_add_le _ _) (R.le_trans
    (R.add_le_add (R.le_of_eqv_of_le (n1_neg _) e1) (R.le_trans (n1_add_le _ _) (R.add_le_add hX2 e2))) (R.le_of_eqv ?_)))
  exact R.eqv_trans (R.add_respects (R.eqv_symm R.ofQ_add) (R.add_respects (R.eqv_refl _) (R.eqv_symm R.ofQ_add))) (five_k k)


/-- `(M+1)q` as `(P+1)/(Qn+1)` for rational `q > 0`. -/
theorem rat_qr {q : Q} (hq : Q.Lt 0 q) (M : Nat) : ∃ P Qn : Nat, Q.Eqv (qn (M + 1) * q) (qr (P + 1) Qn) := by
  have hn : Z.Lt 0 q.num := Z.lt_respects (by pring) (by pring) hq
  obtain ⟨a, ha⟩ := Z.pos_ofNat hn
  obtain ⟨d, hd⟩ := Z.pos_ofNat q.pos
  refine ⟨(M + 1) * (a + 1) - 1, d, ?_⟩
  have hq' : Q.Eqv q (qn (a + 1) * invSucc d) := by
    show Z.Eqv (q.num * (1 * Z.ofNat (d + 1))) ((Z.ofNat (a + 1) * 1) * q.den)
    have m : Z.Eqv (Z.ofNat (a + 1) * (1 * Z.ofNat (d + 1))) ((Z.ofNat (a + 1) * 1) * Z.ofNat (d + 1)) := by zring
    exact Z.eqv_trans (Z.mul_respects ha (Z.eqv_refl _)) (Z.eqv_trans m (Z.eqv_symm (Z.mul_respects (Z.eqv_refl _) hd)))
  have e : (M + 1) * (a + 1) - 1 + 1 = (M + 1) * (a + 1) := by
    have e2 : (M + 1) * (a + 1) = ((M + 1) * a + M) + 1 := by nring
    rw [e2, sub1P]
  rw [e]
  exact Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) hq') (show Q.Eqv (qn (M + 1) * (qn (a + 1) * invSucc d)) (qn ((M + 1) * (a + 1)) * invSucc d) by
    generalize invSucc d = i; pring)

/-- A rational `(P+1)/(Qn+1)` within `1/(E+1)` of `y ∈ [0, L+1]`. -/
theorem rat_near (L E : Nat) {y : R} (hy0 : R.Le (R.ofQ 0) y) (hy1 : R.Le y (R.ofQ (qn (L + 1)))) :
    ∃ P Qn : Nat, R.Le (R.abs (y + -R.ofQ (qr (P + 1) Qn))) (R.ofQ (invSucc E)) := by
  have hL : Q.Le 0 (invSucc L) := Q.invSucc_nonneg L
  have hY0 : R.Le (R.ofQ 0) (R.ofQ (invSucc L) * y) := R.mul_nonneg (R.ofQ_le hL) hy0
  have hY1 : R.Le (R.ofQ (invSucc L) * y) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_ofQ hL hy1) (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le (Q.le_of_eqv' (by pring))))
  obtain ⟨q, hq0, _, hq⟩ := R.exists_rat_near hY0 hY1 ((L + 1) * (E + 1))
  obtain ⟨P, Qn, hPQ⟩ := rat_qr hq0 L
  refine ⟨P, Qn, ?_⟩
  have e : R.Eqv (y + -R.ofQ (qr (P + 1) Qn)) (R.ofQ (qn (L + 1)) * (R.ofQ (invSucc L) * y + -R.ofQ q)) := by
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.ofQ_eqv (Q.eqv_symm' hPQ)))) ?_
    exact RE.eqv [y] (e1 := .add (.var 0) (.neg (.const (qn (L + 1) * q)))) (e2 := .mul (.const (qn (L + 1))) (.add (.mul (.const (invSucc L)) (.var 0)) (.neg (.const q))))
      fun v => by
        show Q.Eqv (v 0 + -(qn (L + 1) * q)) (qn (L + 1) * (invSucc L * v 0 + -q))
        generalize v 0 = x; generalize q = z; pring
  exact R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_mul_leT (R.le_of_eqv (R.abs_of_nonneg' (R.ofQ_le (Q.ofNat_nonneg _)))))
    (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) hq) (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le (qsmall _ _)))))

theorem near_lo {a e : Q} {y r : R} (ha : R.Le (R.ofQ a) y) (h : R.Le (R.abs (y + -r)) (R.ofQ e)) : R.Le (R.ofQ (a + -e)) r :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (a + -e)) (e2 := .add (.const a) (.neg (.const e))) fun _ => Q.eqv_refl' _))
    (R.le_trans (R.add_le_add ha (R.neg_le_neg (R.le_trans (R.le_abs_self' _) h))) (R.le_of_eqv (RE.eqv [y, r]
      (e1 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) (e2 := .var 1) fun v => by
        show Q.Eqv (v 0 + -(v 0 + -v 1)) (v 1)
        generalize v 0 = x; generalize v 1 = z; pring)))

theorem near_hi {b e : Q} {y r : R} (hb : R.Le y (R.ofQ b)) (h : R.Le (R.abs (y + -r)) (R.ofQ e)) : R.Le r (R.ofQ (b + e)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [y, r] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by
      show Q.Eqv (v 1) (v 0 + -(v 0 + -v 1))
      generalize v 0 = x; generalize v 1 = z; pring))
    (R.le_trans (R.add_le_add hb (R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_neg_eqv _) h))) (R.le_of_eqv R.ofQ_add))

/-- Bounds pass to the inverse: `xw = 1`, `c ≤ x ≤ B`, `cB = 1`, `w ≥ 0` give `c ≤ w ≤ B`. -/
theorem inv_bounds {x w c B : R} (hxw : R.Eqv (x * w) (R.ofQ 1)) (hcB : R.Eqv (c * B) (R.ofQ 1)) (hc0 : R.Le (R.ofQ 0) c) (hB0 : R.Le (R.ofQ 0) B)
    (hw : R.Le (R.ofQ 0) w) (h1 : R.Le c x) (h2 : R.Le x B) : R.Le c w ∧ R.Le w B := by
  constructor
  · refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.mul_one_eqv c))) (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm hxw)))
      (R.le_trans (R.mul_le_mul_left hc0 (R.mul_le_mul_right_r h2 hw)) (R.le_of_eqv ?_)))
    exact R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _)) (R.eqv_trans (R.mul_respects hcB (R.eqv_refl _)) (R.one_mulR w))
  · refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.mul_one_eqv w))) (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm hcB)))
      (R.le_trans (R.mul_le_mul_left hw (R.mul_le_mul_right_r h1 hB0)) (R.le_of_eqv ?_)))
    exact R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _)) (R.eqv_trans (R.mul_respects (R.eqv_trans (R.mul_comm _ _) hxw) (R.eqv_refl _)) (R.one_mulR B))

/-- `|a² − b²| ≤ 2B|a − b|`. -/
theorem sq_close {a b : R} {B : Q} (ha : R.Le (R.abs a) (R.ofQ B)) (hb : R.Le (R.abs b) (R.ofQ B)) :
    R.Le (R.abs (a * a + -(b * b))) (R.ofQ (B + B) * R.abs (a + -b)) := by
  have hs : R.Le (R.abs (a + b)) (R.ofQ (B + B)) := R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add ha hb) (R.le_of_eqv R.ofQ_add))
  exact R.le_of_eqv_of_le (R.abs_respects (RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))
    (e2 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.neg (.var 1)))) fun v => by
      show Q.Eqv (v 0 * v 0 + -(v 1 * v 1)) ((v 0 + v 1) * (v 0 + -v 1))
      generalize v 0 = x; generalize v 1 = z; pring)) (R.abs_mul_leT hs)

/-- `z − ρ' = zρ'(ρ − y)` when `zy = 1 = ρρ'`. -/
theorem inv_close {y z r r' : R} {B : Q} (hB : Q.Le 0 B) (hzy : R.Eqv (z * y) (R.ofQ 1)) (hr : R.Eqv (r * r') (R.ofQ 1)) (hz : R.Le (R.abs z) (R.ofQ B))
    (hr' : R.Le (R.abs r') (R.ofQ B)) : R.Le (R.abs (z + -r')) (R.ofQ B * (R.ofQ B * R.abs (y + -r))) := by
  have e : R.Eqv (z + -r') (z * (r' * (r + -y))) := by
    refine R.eqv_trans ?_ (RE.eqv [z, r', r, y] (e1 := .add (.mul (.var 0) (.mul (.var 2) (.var 1))) (.neg (.mul (.var 1) (.mul (.var 0) (.var 3)))))
      (e2 := .mul (.var 0) (.mul (.var 1) (.add (.var 2) (.neg (.var 3))))) fun v => by
        show Q.Eqv (v 0 * (v 2 * v 1) + -(v 1 * (v 0 * v 3))) (v 0 * (v 1 * (v 2 + -v 3)))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring)
    exact R.eqv_trans (R.add_respects (R.eqv_symm (R.mul_one_eqv z)) (R.neg_respects (R.eqv_symm (R.mul_one_eqv r'))))
      (R.add_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm hr)) (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm hzy))))
  exact R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_mul_leT hz) (R.mul_le_mul_ofQ hB (R.le_trans (R.abs_mul_leT hr')
    (R.mul_le_mul_ofQ hB (R.le_of_eqv (R.abs_sub_commR r y))))))

/-- `θ = 1 + 2Ψ`. -/
abbrev Th (Ψ : C) : C := ofR (R.ofQ 1) + (Ψ + Ψ)

/-- The error split `yθ(y²) − θ(z²)` around the rational identity `rθ(r²) = θ(1/r²)`. -/
theorem theta_err (y r : R) (ΨY ΨR ΨP ΨZ : C) (hrat : Eqv (ofR r * Th ΨR) (Th ΨP)) :
    R.Le (n1 (ofR y * Th ΨY + -Th ΨZ)) (R.abs (y + -r) * n1 (Th ΨY) + (R.abs r * (n1 (ΨY + -ΨR) + n1 (ΨY + -ΨR)) + (n1 (ΨP + -ΨZ) + n1 (ΨP + -ΨZ)))) := by
  have hyr : Eqv (ofR y + -ofR r) (ofR (y + -r)) := eqv_trans (add_respects (eqv_refl _) (ofR_negL _)) (eqv_symm (ofR_add _ _))
  have alg := eqv_trans (therr_alg (ofR y) (ofR r) ΨY ΨR ΨP ΨZ) (add_respects (mul_respects hyr (eqv_refl _)) (eqv_refl _))
  have h0 : R.Le (n1 (ofR r * Th ΨR + -Th ΨP)) (R.ofQ 0) := R.le_of_eqv (n1_zero_eqv (eqv_trans (add_respects hrat (eqv_refl _)) (sub_self_zero _)))
  exact R.le_of_eqv_of_le (n1_respects alg) (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_of_eqv (n1_ofR_mul_eqv _ _))
    (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (n1_ofR_mul_eqv _ _) (R.mul_le_mul_left (R.abs_nonneg _) (n1_add_le _ _)))
      (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add h0 (n1_add_le _ _)) (R.le_of_eqv (zero_add_r _))))))))

theorem qsmall' {a t E : Nat} (h : a * (t + 1) ≤ E) : Q.Le (qn a * invSucc E) (invSucc t) := Q.ofNat_mul_invSucc_le (Nat.le_succ_of_le h)

/-- The constants of the real `θ` identity at `y ∈ [1/(L+1), L+1]`. -/
abbrev thBL (L : Nat) : Nat := 2 * L + 2
abbrev thL0 (L : Nat) : Nat := 4 * L * L + 8 * L + 3
abbrev thK0 (L : Nat) : Nat := gHK (4 * (0 + 1)) 0 (thL0 L)
abbrev thTB (L : Nat) : Nat := thK0 L * (0 + 2) + 2
abbrev thD (L k : Nat) : Nat := psD (thK0 L) 0 (thBL L * thBL L) (thBL L * (k + 1))
abbrev thE (L k : Nat) : Nat := (2 * thBL L * thBL L * thBL L) * (thD L k + 1) * ((2 * thTB L + 1) * (k + 1)) * (2 * L + 2)

theorem thE_pos (L k : Nat) : 0 < thE L k :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.succ_pos _))
    (Nat.succ_pos _)) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))) (Nat.succ_pos _)

theorem thE_split1 (L k : Nat) : thE L k = ((thBL L + thBL L) * (thD L k + 1)) * (thBL L * thBL L * ((2 * thTB L + 1) * (k + 1)) * (2 * L + 2)) := by
  show (2 * thBL L * thBL L * thBL L) * (thD L k + 1) * ((2 * thTB L + 1) * (k + 1)) * (2 * L + 2) = _
  generalize thBL L = B; generalize thD L k = D; generalize thTB L = T; nring

theorem thE_split2 (L k : Nat) : thE L k = ((thBL L + thBL L) * thBL L * thBL L * (thD L k + 1)) * (((2 * thTB L + 1) * (k + 1)) * (2 * L + 2)) := by
  show (2 * thBL L * thBL L * thBL L) * (thD L k + 1) * ((2 * thTB L + 1) * (k + 1)) * (2 * L + 2) = _
  generalize thBL L = B; generalize thD L k = D; generalize thTB L = T; nring

theorem thE_split3 (L k : Nat) : thE L k = ((2 * thTB L + 1) * (k + 1)) * ((2 * thBL L * thBL L * thBL L) * (thD L k + 1) * (2 * L + 2)) := by
  show (2 * thBL L * thBL L * thBL L) * (thD L k + 1) * ((2 * thTB L + 1) * (k + 1)) * (2 * L + 2) = _
  generalize thBL L = B; generalize thD L k = D; generalize thTB L = T; nring

theorem thE_split4 (L k : Nat) : thE L k = (2 * L + 2) * ((2 * thBL L * thBL L * thBL L) * (thD L k + 1) * ((2 * thTB L + 1) * (k + 1))) := by
  show (2 * thBL L * thBL L * thBL L) * (thD L k + 1) * ((2 * thTB L + 1) * (k + 1)) * (2 * L + 2) = _
  generalize thBL L = B; generalize thD L k = D; generalize thTB L = T; nring

theorem le_of_split {E a b : Nat} (h : E = a * b) (hE : 0 < E) : a ≤ E := by
  cases b with
  | zero => rw [h] at hE; exact absurd hE (Nat.lt_irrefl 0)
  | succ b' => rw [h]; exact Nat.le_mul_of_pos_right a (Nat.succ_pos b')

theorem th_hD1 (L k : Nat) {y r : R} (ay : R.Le (R.abs y) (R.ofQ (qn (thBL L)))) (ar : R.Le (R.abs r) (R.ofQ (qn (thBL L))))
    (hρ : R.Le (R.abs (y + -r)) (R.ofQ (invSucc (thE L k)))) : R.Le (R.abs (y * y + -(r * r))) (R.ofQ (invSucc (thD L k))) :=
  R.le_trans (sq_close ay ar) (R.le_trans (R.mul_le_mul_ofQ (Q.add_nonneg (Q.ofNat_nonneg _) (Q.ofNat_nonneg _)) hρ)
    (R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (show Q.Eqv ((qn (thBL L) + qn (thBL L)) * invSucc (thE L k)) (qn (thBL L + thBL L) * invSucc (thE L k)) by
      generalize invSucc (thE L k) = i; generalize thBL L = B; pring))))
      (R.ofQ_le (qsmall' (le_of_split (thE_split1 L k) (thE_pos L k))))))

theorem th_hD2 (L k : Nat) {y z r r' : R} (hzy : R.Eqv (z * y) (R.ofQ 1)) (hrr : R.Eqv (r * r') (R.ofQ 1)) (az : R.Le (R.abs z) (R.ofQ (qn (thBL L))))
    (ar' : R.Le (R.abs r') (R.ofQ (qn (thBL L)))) (hρ : R.Le (R.abs (y + -r)) (R.ofQ (invSucc (thE L k)))) :
    R.Le (R.abs (r' * r' + -(z * z))) (R.ofQ (invSucc (thD L k))) := by
  have hBL0 : Q.Le 0 (qn (thBL L)) := Q.ofNat_nonneg _
  have ic := inv_close hBL0 hzy hrr az ar'
  refine R.le_trans (sq_close ar' az) (R.le_trans (R.mul_le_mul_ofQ (Q.add_nonneg hBL0 hBL0) (R.le_of_eqv_of_le (R.abs_sub_commR _ _)
    (R.le_trans ic (R.mul_le_mul_ofQ hBL0 (R.mul_le_mul_ofQ hBL0 hρ))))) ?_)
  refine R.le_trans (R.le_of_eqv ?_) (R.ofQ_le (qsmall' (le_of_split (thE_split2 L k) (thE_pos L k))))
  generalize thE L k = E; generalize thBL L = B
  exact RE.eqv [] (e1 := .mul (.const (qn B + qn B)) (.mul (.const (qn B)) (.mul (.const (qn B)) (.const (invSucc E)))))
    (e2 := .const (qn ((B + B) * B * B) * invSucc E)) fun _ => by
      show Q.Eqv ((qn B + qn B) * (qn B * (qn B * invSucc E))) (qn ((B + B) * B * B) * invSucc E)
      generalize invSucc E = i; pring

theorem th_T {Ψ : C} {B : Nat} (b : R.Le (n1 Ψ) (R.ofQ (qn B))) : R.Le (n1 (Th Ψ)) (R.ofQ (qn (2 * B + 1))) :=
  R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.ofQ_le (by decide)))))
    (R.le_trans (n1_add_le _ _) (R.add_le_add b b))) (R.le_of_eqv (R.eqv_trans (R.add_respects (R.eqv_refl _) R.ofQ_add) (R.eqv_trans R.ofQ_add
      (R.ofQ_eqv (show Q.Eqv (1 + (qn B + qn B)) (qn (2 * B + 1)) by pring))))))

theorem th_n1 (L k : Nat) {a T : R} (ha : R.Le a (R.ofQ (invSucc (thE L k)))) (hT0 : R.Le (R.ofQ 0) T) (hT : R.Le T (R.ofQ (qn (2 * thTB L + 1)))) :
    R.Le (a * T) (R.ofQ (invSucc k)) :=
  R.le_trans (R.mul_le_mul_right_r ha hT0) (R.le_trans (R.mul_le_mul_ofQ (Q.invSucc_nonneg _) hT) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _)
    (R.ofQ_eqv (Q.mul_comm _ _)))) (R.ofQ_le (qsmall' (le_of_split (thE_split3 L k) (thE_pos L k))))))

theorem th_n2 (L k : Nat) {a d : R} (ha : R.Le a (R.ofQ (qn (thBL L)))) (hd0 : R.Le (R.ofQ 0) d) (hd : R.Le d (R.ofQ (qn 5 * invSucc (thBL L * (k + 1))))) :
    R.Le (a * (d + d)) (R.ofQ (qn 10 * invSucc k)) := by
  refine R.le_trans (R.mul_le_mul_right_r ha (R.add_nonneg2 hd0 hd0)) (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (R.add_le_add hd hd)) ?_)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) R.ofQ_add) (R.ofQ_mulE _ _))) ?_
  refine R.le_trans (R.ofQ_le (Q.le_of_eqv' (show Q.Eqv (qn (thBL L) * (qn 5 * invSucc (thBL L * (k + 1)) + qn 5 * invSucc (thBL L * (k + 1))))
    (qn 10 * (qn (thBL L) * invSucc (thBL L * (k + 1)))) by generalize invSucc (thBL L * (k + 1)) = i; generalize thBL L = B; pring)))
    (R.ofQ_le (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (qsmall _ k)))

theorem th_n3 (L k : Nat) {d : R} (hd : R.Le d (R.ofQ (qn 5 * invSucc (thBL L * (k + 1))))) : R.Le (d + d) (R.ofQ (qn 10 * invSucc k)) := by
  have hk : k ≤ thBL L * (k + 1) := Nat.le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_left (k + 1) (Nat.succ_pos _))
  refine R.le_trans (R.add_le_add hd hd) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (Q.le_trans (Q.le_of_eqv' (show Q.Eqv (qn 5 * invSucc (thBL L * (k + 1)) + qn 5 * invSucc (thBL L * (k + 1)))
    (qn 10 * invSucc (thBL L * (k + 1))) by generalize invSucc (thBL L * (k + 1)) = i; pring)) (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (Q.invSucc_anti hk)))))

theorem th_sum21 {a b c : R} {k : Nat} (ha : R.Le a (R.ofQ (invSucc k))) (hb : R.Le b (R.ofQ (qn 10 * invSucc k))) (hc : R.Le c (R.ofQ (qn 10 * invSucc k))) :
    R.Le (a + (b + c)) (R.ofQ 0 + R.ofQ (qn 21 * invSucc k)) :=
  R.le_trans (R.add_le_add ha (R.add_le_add hb hc)) (R.le_of_eqv (R.eqv_trans (R.add_respects (R.eqv_refl _) R.ofQ_add) (R.eqv_trans R.ofQ_add
    (R.eqv_trans (R.ofQ_eqv (show Q.Eqv (invSucc k + (qn 10 * invSucc k + qn 10 * invSucc k)) (0 + qn 21 * invSucc k) by generalize invSucc k = i; pring)) (R.eqv_symm R.ofQ_add)))))


theorem abs_sq_le {x : R} {B : Nat} (ax : R.Le (R.abs x) (R.ofQ (qn B))) : R.Le (R.abs (x * x)) (R.ofQ (qn (B * B))) :=
  R.le_trans (R.abs_mul_leT ax) (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) ax) (R.le_of_eqv (qmul_nat _ _)))

/-- **The `θ` transformation at a real point**: for `y ∈ [1/(L+1), L+1]` and `z = 1/y`, `y θ(y²) = θ(z²)`, where
`θ(s) = Σ_{n∈ℤ} e^{−πn²s} = 1 + 2Ψ(s)`. -/
theorem theta_real (L : Nat) {y z : R} (hzy : R.Eqv (z * y) (R.ofQ 1)) (hz0 : R.Le (R.ofQ 0) z) (hy0 : R.Le (R.ofQ (invSucc L)) y)
    (hy1 : R.Le y (R.ofQ (qn (L + 1)))) {K j K' j' : Nat} (h1 : DBound (pt (y * y)) K j) (h2 : DBound (pt (z * z)) K' j') :
    Eqv (ofR y * Th (dLim _ h1)) (Th (dLim _ h2)) := by
  have hBL0 : Q.Le 0 (qn (thBL L)) := Q.ofNat_nonneg _
  have hc0 : Q.Le 0 (invSucc (2 * L + 1)) := Q.invSucc_nonneg _
  have hcB : R.Eqv (R.ofQ (invSucc (2 * L + 1)) * R.ofQ (qn (thBL L))) (R.ofQ 1) :=
    R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (show Q.Eqv (invSucc (2 * L + 1) * qn (2 * L + 2)) 1 by pring))
  have hcL : Q.Le (invSucc (2 * L + 1)) (invSucc L) := Q.invSucc_anti (Nat.le_trans (Nat.le_add_left L L) (Nat.le_trans (Nat.le_of_eq (Nat.two_mul L).symm) (Nat.le_succ _)))
  have hLB : Q.Le (qn (L + 1)) (qn (thBL L)) := Q.ofZ_le (Z.ofNat_le (show L + 1 ≤ 2 * L + 2 by
    have e : 2 * L + 2 = L + 1 + (L + 1) := by nring
    rw [e]; exact Nat.le_add_right _ _))
  have sqb : ∀ {x : R}, R.Le (R.ofQ (invSucc (2 * L + 1))) x → R.Le x (R.ofQ (qn (thBL L))) →
      R.Le (R.ofQ (gx 0 (thL0 L))) (x * x) ∧ R.Le (R.abs (x * x)) (R.ofQ (qn (thBL L * thBL L))) ∧ R.Le (R.abs x) (R.ofQ (qn (thBL L))) := by
    intro x hx0 hx1
    have hxn : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le hc0) hx0
    have ax : R.Le (R.abs x) (R.ofQ (qn (thBL L))) := R.le_of_eqv_of_le (R.abs_of_nonneg' hxn) hx1
    refine ⟨?_, abs_sq_le ax, ax⟩
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (show Q.Eqv (gx 0 (thL0 L)) (invSucc (2 * L + 1) * invSucc (2 * L + 1)) by
      show Q.Eqv (qn (0 + 1) * invSucc (4 * L * L + 8 * L + 3)) (invSucc (2 * L + 1) * invSucc (2 * L + 1))
      pring)) (R.eqv_symm (R.ofQ_mulE _ _)))) ?_
    exact R.le_trans (R.mul_le_mul_right_r hx0 (R.ofQ_le hc0)) (R.mul_le_mul_left hxn hx0)
  refine eqv_of_n1_sub (R.le_of_le_add_small (c := 21) fun k => ?_)
  obtain ⟨P, Qn, hρ⟩ := rat_near L (thE L k) (R.le_trans (R.ofQ_le (Q.invSucc_nonneg L)) hy0) hy1
  have hrr : R.Eqv (R.ofQ (qr (P + 1) Qn) * R.ofQ (qr (Qn + 1) P)) (R.ofQ 1) :=
    R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (show Q.Eqv (qn (P + 1) * invSucc Qn * (qn (Qn + 1) * invSucc P)) 1 by pring))
  have hη := R.le_trans hρ (R.ofQ_le (Q.invSucc_anti (show 2 * L + 1 ≤ thE L k from
    Nat.le_trans (Nat.le_succ _) (le_of_split (thE_split4 L k) (thE_pos L k)))))
  have by0 : R.Le (R.ofQ (invSucc (2 * L + 1))) y := R.le_trans (R.ofQ_le hcL) hy0
  have by1 : R.Le y (R.ofQ (qn (thBL L))) := R.le_trans hy1 (R.ofQ_le hLB)
  have br0 : R.Le (R.ofQ (invSucc (2 * L + 1))) (R.ofQ (qr (P + 1) Qn)) :=
    R.le_trans (R.le_of_eqv (R.ofQ_eqv (show Q.Eqv (invSucc (2 * L + 1)) (invSucc L + -invSucc (2 * L + 1)) by pring))) (near_lo hy0 hη)
  have br1 : R.Le (R.ofQ (qr (P + 1) Qn)) (R.ofQ (qn (thBL L))) :=
    R.le_trans (near_hi hy1 hη) (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.le_trans (Q.invSucc_le_one _) (one_le_mq_succ' L)))
      (Q.le_of_eqv' (show Q.Eqv (qn (L + 1) + qn (L + 1)) (qn (2 * L + 2)) by pring))))
  have hyz : R.Eqv (y * z) (R.ofQ 1) := R.eqv_trans (R.mul_comm _ _) hzy
  obtain ⟨bz0, bz1⟩ := inv_bounds hyz hcB (R.ofQ_le hc0) (R.ofQ_le hBL0) hz0 by0 by1
  have hr'0 : R.Le (R.ofQ 0) (R.ofQ (qr (Qn + 1) P)) := R.ofQ_le (qr_nonneg _ _)
  obtain ⟨br'0, br'1⟩ := inv_bounds hrr hcB (R.ofQ_le hc0) (R.ofQ_le hBL0) hr'0 br0 br1
  obtain ⟨sy0, sy1, ay⟩ := sqb by0 by1
  obtain ⟨sr0, sr1, ar⟩ := sqb br0 br1
  obtain ⟨sz0, sz1, az⟩ := sqb bz0 bz1
  obtain ⟨sr'0, sr'1, ar'⟩ := sqb br'0 br'1
  have hsq1 : R.Eqv (R.ofQ (qr (P + 1) Qn * qr (P + 1) Qn)) (R.ofQ (qr (P + 1) Qn) * R.ofQ (qr (P + 1) Qn)) := R.eqv_symm (R.ofQ_mulE _ _)
  have hsq2 : R.Eqv (R.ofQ (qr (Qn + 1) P * qr (Qn + 1) P)) (R.ofQ (qr (Qn + 1) P) * R.ofQ (qr (Qn + 1) P)) := R.eqv_symm (R.ofQ_mulE _ _)
  have hY := pt_dbound (thL0 L) sy0
  have hZ := pt_dbound (thL0 L) sz0
  have hR1 := pt_dbound (thL0 L) (R.le_of_le_of_eqv sr0 (R.eqv_symm hsq1))
  have hR2 := pt_dbound (thL0 L) (R.le_of_le_of_eqv sr'0 (R.eqv_symm hsq2))
  have hrat := theta_rat P Qn hR1 hR2
  have c1 : Eqv (dLim _ h1) (dLim _ hY) := dLim_congr _ _ fun n => eqv_refl _
  have c2 : Eqv (dLim _ h2) (dLim _ hZ) := dLim_congr _ _ fun n => eqv_refl _
  have hD1 := R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl (y * y)) (R.neg_respects hsq1))) (th_hD1 L k ay ar hρ)
  have hD2 := R.le_of_eqv_of_le (R.abs_respects (R.add_respects hsq2 (R.eqv_refl (-(z * z))))) (th_hD2 L k hzy hrr az ar' hρ)
  have d1 := psi_close hY hR1 sy1 (R.le_of_eqv_of_le (R.abs_respects hsq1) sr1) hD1
  have d2 := psi_close hR2 hZ (R.le_of_eqv_of_le (R.abs_respects hsq2) sr'1) sz1 hD2
  refine R.le_of_eqv_of_le (n1_respects (add_respects (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (add_respects c1 c1)))
    (neg_respects (add_respects (eqv_refl _) (add_respects c2 c2))))) (R.le_trans (theta_err y _ _ _ _ _ hrat) ?_)
  exact th_sum21 (th_n1 L k hρ (n1_nonneg _) (th_T (dLim_bd hY))) (th_n2 L k ar (n1_nonneg _) d1) (th_n3 L k d2)

end C

end TDLean.PureReal
