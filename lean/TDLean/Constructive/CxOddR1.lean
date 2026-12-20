/-
  TDLean.Constructive.CxOddR1 -- **W1357: the weighted odd `Ψ₁`, its domination and continuity, and the rational odd
  theta identity in `Ψ₁` form** (Dirichlet L-function layer, odd characters, rung L3g).

  UNCONDITIONAL. For integer weights `|w| ≤ 1` and real `s > 0`:
  * `Ψ₁,w(s) = Σ_{m≥0} w(m+1) (m+1) e^{−π(m+1)²s}` (terms `Cx.ptw1`), dominated for `s ≥ 1/(L+1)`
    (`Cx.ptw1_dbound`, via `(m+1) e^{−π(m+1)²s/2} ≤ L + 1`);
  * **`Cx.psiw1_close`**: `‖Ψ₁(s) − Ψ₁(s')‖ ≤ 5/(k+1)` once `|s − s'| ≤ 1/(δ₁+1)` (explicit `δ₁`, `Cx.psD1`);
  * `Cx.thetaO_psi1`, `Cx.thetaOD_psi1`: the odd theta series of W1355–W1356 are `Ψ₁(x/N²)` and `Ψ₁(1/x)`;
  * **`Cx.theta_odd_rat`**: for `r = (S+1)/(T+1)` and an odd character table,
    `r³ Ψ₁(r²/N²) = N τ' Ψ₁(1/r²)` with `τ' = −iτ` (`Cx.tauO`) — the rational case of the odd theta transformation,
    from `Cx.theta_oddC` after cancelling `2π` and using `r A(r²) = 1`.
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddT2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

macro "qrw" : tactic => `(tactic| (simp only [RE.ev]; unfold Q.Eqv; (try simp only [add_num, add_den, neg_num,
  neg_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, Int.natCast_add, show (0 : Q).num = 0 from rfl,
  show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
  show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]); (try push_cast); (try iring)))

/-- `t e^{−t} ≤ 1` for `t ≥ 0`. -/
theorem R.texp_le1 {t : R} (ht : R.Le (R.ofQ 0) t) : R.Le (t * R.exp (-t)) (R.ofQ 1) :=
  R.le_trans (R.mul_le_mul_nonneg (R.le_exp_self ht) (R.exp_nonneg _))
    (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects
      (RE.eqv [t] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qrv)) R.exp_zero)))

namespace Cx

/-! ## The weighted terms -/

/-- `(m+1) e^{−π(m+1)²s}`. -/
abbrev pto (s : R) (m : Nat) : Cx := ofR (R.ofQ (mq (m + 1))) * pt s m

/-- `w(m+1) (m+1) e^{−π(m+1)²s}`. -/
abbrev ptw1 (w : Nat → Int) (s : R) (m : Nat) : Cx := ofZ (w (m + 1)) * pto s m

theorem gx0_nonneg (L : Nat) : Q.Le 0 (gx 0 L) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)

/-- `(m+1) ≤ (L+1) π(m+1)² (s/2)` for `s ≥ 1/(L+1)`. -/
theorem wt_le_T (L m : Nat) {s : R} (hs : R.Le (R.ofQ (gx 0 L)) s) :
    R.Le (R.ofQ (mq (m + 1)))
      (R.ofQ (mq (L + 1)) * ((R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)))) * (s * R.ofQ (invSucc 1)))) := by
  generalize hX : R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) = X
  have hX0 : R.Le (R.ofQ 0) X := hX ▸ R.mul_self_nonneg _
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi
  have hh : R.Le (R.ofQ 0) (R.ofQ (gx 0 L) * R.ofQ (invSucc 1)) :=
    R.mul_nonneg (R.ofQ_le (gx0_nonneg L)) (R.ofQ_le (invSucc_nonneg _))
  have h1 : R.Le (R.ofQ (gx 0 L) * R.ofQ (invSucc 1)) (s * R.ofQ (invSucc 1)) :=
    R.mul_le_mul_nonneg hs (R.ofQ_le (invSucc_nonneg _))
  have h2a : R.Le (R.ofQ 2 * X) (R.pi * X) := R.mul_le_mul_nonneg R.two_le_pi hX0
  have h2 : R.Le ((R.ofQ 2 * X) * (R.ofQ (gx 0 L) * R.ofQ (invSucc 1))) ((R.pi * X) * (s * R.ofQ (invSucc 1))) :=
    R.le_trans (R.mul_le_mul_nonneg h2a hh) (R.mul_le_mul_left' (R.mul_nonneg hpi0 hX0) h1)
  have h3 : R.Le (R.ofQ (mq (L + 1)) * ((R.ofQ 2 * X) * (R.ofQ (gx 0 L) * R.ofQ (invSucc 1))))
      (R.ofQ (mq (L + 1)) * ((R.pi * X) * (s * R.ofQ (invSucc 1)))) :=
    R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h2
  refine R.le_trans ?_ h3
  have e : R.Eqv (R.ofQ (mq (L + 1)) * ((R.ofQ 2 * X) * (R.ofQ (gx 0 L) * R.ofQ (invSucc 1)))) X :=
    RE.eqv [X] (e1 := .mul (.const (mq (L + 1))) (.mul (.mul (.const 2) (.var 0))
      (.mul (.const (gx 0 L)) (.const (invSucc 1))))) (e2 := .var 0) fun v => by
        simp only [RE.ev]; unfold gx qr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
          show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e))
  rw [← hX]
  refine R.le_trans (R.ofQ_le (show Q.Le (mq (m + 1)) (mq ((m + 1) * (m + 1))) from
    ofInt_le (Int.ofNat_le.2 (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .const (mq ((m + 1) * (m + 1)))) (e2 := .mul (.const (mq (m + 1))) (.const (mq (m + 1))))
    fun v => by qrv

theorem pto_le_gen {L : Nat} {A c s : R} (hA0 : R.Le (R.ofQ 0) A) (hc0 : R.Le (R.ofQ 0) c)
    (hs0 : R.Le (R.ofQ 0) s) (hT : R.Le A (R.ofQ (mq (L + 1)) * (c * (s * R.ofQ (invSucc 1))))) :
    R.Le (norm (ofR A * ofR (R.exp (-(c * s)))))
      (R.ofQ (mq (L + 1)) * norm (ofR (R.exp (-(c * (s * R.ofQ (invSucc 1))))))) := by
  have hT0 : R.Le (R.ofQ 0) (c * (s * R.ofQ (invSucc 1))) :=
    R.mul_nonneg hc0 (R.mul_nonneg hs0 (R.ofQ_le (invSucc_nonneg _)))
  have k1 : R.Le (A * R.exp (-(c * (s * R.ofQ (invSucc 1))))) (R.ofQ (mq (L + 1))) :=
    R.le_trans (R.mul_le_mul_nonneg hT (R.exp_nonneg _)) (R.le_trans (R.le_of_eqv (R.mul_assoc _ _ _))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.texp_le1 hT0)) (R.le_of_eqv
        (RE.eqv [] (e1 := .mul (.const (mq (L + 1))) (.const 1)) (e2 := .const (mq (L + 1)))
          fun v => by qrv))))
  have e1 : R.Eqv (norm (ofR A * ofR (R.exp (-(c * s))))) (A * R.exp (-(c * s))) :=
    R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg hA0)
      (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _))))
  have e2 : R.Eqv (R.exp (-(c * s)))
      (R.exp (-(c * (s * R.ofQ (invSucc 1)))) * R.exp (-(c * (s * R.ofQ (invSucc 1))))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [c, s] (e1 := .neg (.mul (.var 0) (.var 1)))
      (e2 := .add (.neg (.mul (.var 0) (.mul (.var 1) (.const (invSucc 1)))))
        (.neg (.mul (.var 0) (.mul (.var 1) (.const (invSucc 1)))))) fun v => by qrv)) (R.exp_add _ _)
  have e3 : R.Eqv (norm (ofR (R.exp (-(c * (s * R.ofQ (invSucc 1))))))) (R.exp (-(c * (s * R.ofQ (invSucc 1))))) :=
    R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans e1 (R.mul_respects (R.eqv_refl _) e2))) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.mul_assoc _ _ _))) ?_
  exact R.le_trans (R.mul_le_mul_nonneg k1 (R.exp_nonneg _))
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (R.eqv_symm e3)))

/-- **Domination of the weighted terms**: `(m+1) e^{−π(m+1)²s} ≤ (L+1) e^{−π(m+1)²s/2}`. -/
theorem pto_le (L m : Nat) {s : R} (hs : R.Le (R.ofQ (gx 0 L)) s) :
    R.Le (norm (pto s m)) (R.ofQ (mq (L + 1)) * norm (pt (s * R.ofQ (invSucc 1)) m)) :=
  pto_le_gen (A := R.ofQ (mq (m + 1))) (c := R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)))) (R.ofQ_le (ofInt_nonneg _)) (pt_coef_nonneg m) (R.le_trans (R.ofQ_le (gx0_nonneg L)) hs)
    (wt_le_T L m hs)

theorem gx_half (L : Nat) : R.Le (R.ofQ (gx 0 (2 * L + 1))) (R.ofQ (gx 0 L) * R.ofQ (invSucc 1)) :=
  R.le_of_eqv (RE.eqv [] (e1 := .const (gx 0 (2 * L + 1))) (e2 := .mul (.const (gx 0 L)) (.const (invSucc 1)))
    fun v => by simp only [RE.ev]; unfold gx qr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring)

/-- The domination constant of `Ψ₁` at `s ≥ 1/(L+1)`. -/
abbrev p1K (L : Nat) : Nat := (L + 1) * gHK (4 * (0 + 1)) 0 (2 * L + 1)

theorem pto_dbound (L : Nat) {s : R} (hs : R.Le (R.ofQ (gx 0 L)) s) : DBound (pto s) (p1K L) 0 := fun n => by
  have d := pt_dbound (2 * L + 1) (R.le_trans (gx_half L) (R.mul_le_mul_nonneg hs (R.ofQ_le (invSucc_nonneg _)))) n
  refine R.le_trans (pto_le L n hs) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) d)
    (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
    (e1 := .mul (.const (mq (L + 1))) (.mul (.const (mq (gHK (4 * (0 + 1)) 0 (2 * L + 1)))) (.var 0)))
    (e2 := .mul (.const (mq (p1K L))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = z; unfold p1K; generalize gHK (4 * (0 + 1)) 0 (2 * L + 1) = G
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem ptw1_dbound {w : Nat → Int} (hw : ∀ i, -1 ≤ w i ∧ w i ≤ 1) (L : Nat) {s : R}
    (hs : R.Le (R.ofQ (gx 0 L)) s) : DBound (ptw1 w s) (p1K L) 0 :=
  dbound_ofZ_mul (z := fun i => w (i + 1)) (fun i => hw (i + 1)) (pto_dbound L hs)

/-! ## Continuity -/

theorem ptw1_diff {w : Nat → Int} (hw : ∀ i, -1 ≤ w i ∧ w i ≤ 1) (s s' : R) {n N : Nat} (hn : n ≤ N) :
    R.Le (norm (ptw1 w s n + -ptw1 w s' n)) (R.ofQ (mq (N + 1)) * norm (pt s n + -pt s' n)) := by
  have hA : R.Le (R.abs (R.ofQ (mq (n + 1)))) (R.ofQ (mq (N + 1))) :=
    R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (by omega))))
  refine R.le_of_eqv_of_le (norm_respects (mul_sub_alg _ _ _)) (R.le_trans
    (norm_mul_le_of (ofZ_le1 (hw (n + 1)).1 (hw (n + 1)).2)) ?_)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv_of_le
    (R.eqv_trans (norm_respects (mul_sub_alg _ _ _)) (norm_ofR_mul _ _))
    (R.mul_le_mul_nonneg hA (norm_nonneg _)))) (R.le_of_eqv ?_)
  exact RE.eqv [norm (pt s n + -pt s' n)] (e1 := .mul (.const (mq 1)) (.mul (.const (mq (N + 1))) (.var 0)))
    (e2 := .mul (.const (mq (N + 1))) (.var 0)) fun v => by qrv

/-- The index `δ₁` for `Ψ₁` at precision `k`. -/
abbrev psD1 (K j S k : Nat) : Nat :=
  (dμ K j k + 1) * (dμ K j k + 1) * Cbd (psC (dμ K j k) * S + 2) * psC (dμ K j k) * (k + 1)

/-- **Continuity of `Ψ₁`**. -/
theorem psiw1_close {w : Nat → Int} (hw : ∀ i, -1 ≤ w i ∧ w i ≤ 1) {K j S k : Nat} {s s' : R}
    (hf : DBound (ptw1 w s) K j) (hg : DBound (ptw1 w s') K j)
    (hs : R.Le (R.abs s) (R.ofQ (mq S))) (hs' : R.Le (R.abs s') (R.ofQ (mq S)))
    (hd : R.Le (R.abs (s + -s')) (R.ofQ (invSucc (psD1 K j S k)))) :
    R.Le (norm (dLim _ hf + -dLim _ hg)) (R.ofQ (mq 5 * invSucc k)) := by
  refine dLim_near hf hg k ?_
  generalize hN : dμ K j k = N
  have hD : psD1 K j S k = (N + 1) * (N + 1) * Cbd (psC N * S + 2) * psC N * (k + 1) := by rw [← hN]
  rw [hD] at hd
  have h0 : Q.Le 0 (mq (N + 1)) := ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))
  refine R.le_trans (dsum_norm_const N fun n hn => R.le_trans (ptw1_diff hw s s' hn)
    (R.mul_le_mul_ofQ h0 (pt_diff hn hs hs'))) ?_
  refine R.le_trans (R.mul_le_mul_ofQ h0 (R.mul_le_mul_ofQ h0 (R.mul_le_mul_ofQ
    (ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))) (R.mul_le_mul_ofQ (ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))) hd))))
    ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (N + 1))) (.mul (.const (mq (N + 1)))
      (.mul (.const (mq (Cbd (psC N * S + 2)))) (.mul (.const (mq (psC N)))
        (.const (invSucc ((N + 1) * (N + 1) * Cbd (psC N * S + 2) * psC N * (k + 1))))))))
    (e2 := .const (mq ((N + 1) * (N + 1) * Cbd (psC N * S + 2) * psC N) *
      invSucc ((N + 1) * (N + 1) * Cbd (psC N * S + 2) * psC N * (k + 1)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))
    (R.ofQ_le (qsmall _ k))

/-! ## The odd theta series in `Ψ₁` form -/

theorem oT_pto (p' q2 n : Nat) : Eqv (oT p' q2 (R.ofQ (mq (n + 1)))) (pto (R.ofQ (gx p' q2)) n) := by
  show Eqv (ofR (R.ofQ (mq (n + 1)) * R.exp (-(R.pi * R.ofQ (gx p' q2) * (R.ofQ (mq (n + 1)) *
    R.ofQ (mq (n + 1))))))) (ofR (R.ofQ (mq (n + 1))) * ofR (R.exp (-(R.pi * (R.ofQ (mq (n + 1)) *
      R.ofQ (mq (n + 1))) * R.ofQ (gx p' q2)))))
  exact eqv_trans (ofR_mul' _ _) (mul_respects (eqv_refl _) (ofR_respects' (R.exp_respects
    (RE.eqv [R.pi, R.ofQ (gx p' q2), R.ofQ (mq (n + 1))]
      (e1 := .neg (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 2))))
      (e2 := .neg (.mul (.mul (.var 0) (.mul (.var 2) (.var 2))) (.var 1))) fun v => by qring))))

section
variable (p' q P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)

/-- `Θ₁(x) = Ψ₁(x/N²)`. -/
theorem thetaO_psi1 (h0 : v 0 = 0) {K j : Nat} (h : DBound (ptw1 (vN P v) (R.ofQ (gx p' (qSq q P)))) K j) :
    Eqv (thetaO p' q P v hb) (dLim _ h) := by
  unfold thetaO
  refine dLim_drop0 _ h ?_ fun n => mul_respects (eqv_refl _) (oT_pto p' (qSq q P) n)
  rw [vN_zero P v h0]; exact ofZ_zero_mul _

/-- `Θ₁*(x) = Ψ₁(1/x)`. -/
theorem thetaOD_psi1 {K j : Nat} (h : DBound (ptw1 (vN P v) (R.ofQ (qr (q + 1) p'))) K j) :
    Eqv (thetaOD p' q P v hb) (dLim _ h) :=
  dLim_congr _ _ fun i => mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (gC_pt p' q i))

end

/-! ## The rational identity -/

/-- `τ' = −iτ`. -/
def tauO (P : Nat) (v : Nat → Int) : Cx := -(I * tauGc P v)

/-- `2π`, apart from `0`. -/
def twoPi_ap : Apart0 (ofR (R.ofQ 2 * R.pi)) where
  k := 0
  bound := by
    have h2 : R.Le (R.ofQ 0) (R.ofQ 2 * R.pi) := R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide))
      (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi)
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg h2))))
    refine R.le_trans (R.ofQ_le (show Q.Le (invSucc 0) (2 * invSucc 0) by unfold Q.Le invSucc; decide)) ?_
    exact R.le_trans (R.le_of_eqv (ofQ_mulO _ _))
      (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) R.one_le_pi)

theorem c2pi_eq : Eqv c2pi (ofR (R.ofQ 2 * R.pi) * I) := by
  unfold c2pi I
  exact ⟨RE.eqv [R.pi] (e1 := .const 0) (e2 := .add (.mul (.mul (.const 2) (.var 0)) (.const 0))
      (.neg (.mul (.const 0) (.const 1)))) fun v => by qrv,
    RE.eqv [R.pi] (e1 := .mul (.const 2) (.var 0)) (e2 := .add (.mul (.mul (.const 2) (.var 0)) (.const 1))
      (.mul (.const 0) (.const 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
      push_cast; iring⟩

theorem ga2_eq (S T : Nat) : Eqv (ofR (-(ga (S * S + 2 * S) (T * T + 2 * T) + ga (S * S + 2 * S) (T * T + 2 * T))))
    (-(ofR (R.ofQ 2 * R.pi) * (ofR (R.ofQ (qr (S + 1) T)) * ofR (R.ofQ (qr (S + 1) T))))) := by
  refine eqv_trans (ofR_neg_eqv _) (neg_respects (eqv_trans (ofR_respects' ?_) (eqv_trans (ofR_mul' _ _)
    (mul_respects (eqv_refl _) (ofR_mul' _ _)))))
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (gx_sq S T)))
    (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (gx_sq S T)))) ?_
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (ofQ_mulO _ _))
    (R.mul_respects (R.eqv_refl _) (ofQ_mulO _ _))) ?_
  exact RE.eqv [R.pi, R.ofQ (qr (S + 1) T)] (e1 := .add (.mul (.var 0) (.mul (.var 1) (.var 1)))
      (.mul (.var 0) (.mul (.var 1) (.var 1))))
    (e2 := .mul (.mul (.const 2) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qrw

/-- **The rational odd theta identity in `Ψ₁` form**: `r³ Ψ₁(r²/N²) = N τ' Ψ₁(1/r²)`, `r = (S+1)/(T+1)`,
`τ' = −iτ`. -/
theorem theta_odd_rat (S T P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
    (h0 : v 0 = 0) (hodd : ∀ r, r < P → v (P - r) = -v (r + 1))
    (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
    (hnegO : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = -v m) {K j K' j' : Nat}
    (h1 : DBound (ptw1 (vN P v) (R.ofQ (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P)))) K j)
    (h2 : DBound (ptw1 (vN P v) (R.ofQ (qr (T + 1) S * qr (T + 1) S))) K' j') :
    Eqv (ofR (R.ofQ (qr (S + 1) T)) * (ofR (R.ofQ (qr (S + 1) T)) * (ofR (R.ofQ (qr (S + 1) T)) * dLim _ h1)))
      (ofR (R.ofQ (mq (P + 1))) * (tauO P v * dLim _ h2)) := by
  have c1 : ∀ n, Eqv (ptw1 (vN P v) (R.ofQ (gx (S * S + 2 * S) (qSq (T * T + 2 * T) P))) n)
      (ptw1 (vN P v) (R.ofQ (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P))) n) := fun n =>
    mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (pt_respects (R.ofQ_eqv (gx_chi S T P)) n))
  have c2 : ∀ n, Eqv (ptw1 (vN P v) (R.ofQ (qr (T * T + 2 * T + 1) (S * S + 2 * S))) n)
      (ptw1 (vN P v) (R.ofQ (qr (T + 1) S * qr (T + 1) S)) n) := fun n =>
    mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (pt_respects (R.ofQ_eqv (gx_sq T S)) n))
  have h1' : DBound (ptw1 (vN P v) (R.ofQ (gx (S * S + 2 * S) (qSq (T * T + 2 * T) P)))) K j := fun n =>
    R.le_of_eqv_of_le (norm_respects (c1 n)) (h1 n)
  have h2' : DBound (ptw1 (vN P v) (R.ofQ (qr (T * T + 2 * T + 1) (S * S + 2 * S)))) K' j' := fun n =>
    R.le_of_eqv_of_le (norm_respects (c2 n)) (h2 n)
  have eC := eqv_trans (thetaO_psi1 (S * S + 2 * S) (T * T + 2 * T) P v hb h0 h1') (dLim_congr _ h1 c1)
  have eD := eqv_trans (thetaOD_psi1 (S * S + 2 * S) (T * T + 2 * T) P v hb h2') (dLim_congr _ h2 c2)
  have th := theta_oddC (S * S + 2 * S) (T * T + 2 * T) P v hb h0 hodd hfib hnegO
  have gi := gA_inv S T
  generalize thetaO (S * S + 2 * S) (T * T + 2 * T) P v hb = Th at eC th
  generalize thetaOD (S * S + 2 * S) (T * T + 2 * T) P v hb = ThD at eD th
  generalize gA (S * S + 2 * S) (T * T + 2 * T) = A at gi th
  rw [show ofR (-(ga (S * S + 2 * S) (T * T + 2 * T) + ga (S * S + 2 * S) (T * T + 2 * T))) =
    ofR (-(ga (S * S + 2 * S) (T * T + 2 * T) + ga (S * S + 2 * S) (T * T + 2 * T))) from rfl] at th
  have th2 := eqv_trans (eqv_symm (mul_respects (ga2_eq S T) (eqv_refl _))) (eqv_trans th
    (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects c2pi_eq (eqv_refl _)))))
  refine cancel_ap twoPi_ap ?_
  generalize ofR (R.ofQ 2 * R.pi) = a at th2 ⊢
  generalize ofR (R.ofQ (qr (S + 1) T)) = r at gi th2 ⊢
  generalize ofR (R.ofQ (mq (P + 1))) = Nn at th2 ⊢
  generalize dLim _ h1 = D1 at eC ⊢
  generalize dLim _ h2 = D2 at eD ⊢
  unfold tauO
  generalize tauGc P v = τ at th2 ⊢
  generalize I = i at th2 ⊢
  have s1 : Eqv (a * (r * (r * (r * Th)))) (-(r * ((-(a * (r * r))) * Th))) :=
    CE.eqv [a, r, Th] (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.var 2)))))
      (e2 := .neg (.mul (.var 1) (.mul (.neg (.mul (.var 0) (.mul (.var 1) (.var 1)))) (.var 2))))
      (fun v => by cering) (fun v => by cering)
  have s3 : Eqv (-(r * (Nn * (τ * ((a * i) * (A * ThD)))))) (a * (Nn * ((-(i * τ)) * ((r * A) * ThD)))) :=
    CE.eqv [a, r, Nn, τ, i, A, ThD]
      (e1 := .neg (.mul (.var 1) (.mul (.var 2) (.mul (.var 3) (.mul (.mul (.var 0) (.var 4))
        (.mul (.var 5) (.var 6)))))))
      (e2 := .mul (.var 0) (.mul (.var 2) (.mul (.neg (.mul (.var 4) (.var 3)))
        (.mul (.mul (.var 1) (.var 5)) (.var 6))))) (fun v => by cering) (fun v => by cering)
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (eqv_symm eC))))) (eqv_trans s1 (eqv_trans (neg_respects (mul_respects
      (eqv_refl _) th2)) (eqv_trans s3 ?_)))
  exact mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (eqv_trans (mul_respects gi (eqv_refl _)) (eqv_trans (one_mul_eqv' _) eD))))

end Cx

end TDLean.Constructive
