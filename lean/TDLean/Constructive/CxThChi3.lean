/-
  TDLean.Constructive.CxThChi3 -- **W1342: the weighted `Ψ` of a character, its continuity, and the rational
  identity in `Ψ` form** (Dirichlet L-function layer, rung L2g).

  UNCONDITIONAL. For integer weights `|w| ≤ 1` and real `s > 0`:
  * `Ψ_w(s) = Σ_{m≥0} w(m+1) e^{−π(m+1)²s}` (terms `Cx.ptw`), dominated whenever `Ψ` is (`Cx.ptw_dbound`);
  * **`Cx.psiw_close`**: `‖Ψ_w(s) − Ψ_w(s')‖ ≤ 5/(k+1)` once `|s − s'| ≤ 1/(δ+1)`, with the same explicit `δ`
    as for `Ψ` (`Cx.psD`);
  * `Cx.thetaC_psi`, `Cx.thetaD_psi`: the character theta series of W1341 are `Ψ_w(x/N²)` and `Ψ_w(1/x)` for
    `w(n) = v(n mod N)`, `v(0) = 0`;
  * **`Cx.theta_chi_rat`**: for `r = (S+1)/(T+1)` and an even character table,
    `r Ψ_w(r²/N²) = τ Ψ_w(1/r²)` — the rational case of `θ_χ(y) = τ (Ny)^{−1/2} θ_χ(1/(N²y))`, with `A(r²) = 1/r`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThChi2
import TDLean.Constructive.CxTheta2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The weighted series -/

/-- The terms `w(m+1) e^{−π(m+1)²s}`. -/
abbrev ptw (w : Nat → Int) (s : R) (m : Nat) : Cx := ofZ (w (m + 1)) * pt s m

theorem ptw_dbound {w : Nat → Int} (hw : ∀ i, -1 ≤ w i ∧ w i ≤ 1) {s : R} {K j : Nat}
    (h : DBound (pt s) K j) : DBound (ptw w s) K j :=
  dbound_ofZ_mul (z := fun i => w (i + 1)) (fun i => hw (i + 1)) h

theorem mul_sub_alg (a x y : Cx) : Eqv (a * x + -(a * y)) (a * (x + -y)) :=
  ⟨RE.eqv [a.re, a.im, x.re, x.im, y.re, y.im]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
        (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
      (e2 := .add (.mul (.var 0) (.add (.var 2) (.neg (.var 4))))
        (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5)))))) fun v => by qring,
    RE.eqv [a.re, a.im, x.re, x.im, y.re, y.im]
      (e1 := .add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
        (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
      (e2 := .add (.mul (.var 0) (.add (.var 3) (.neg (.var 5))))
        (.mul (.var 1) (.add (.var 2) (.neg (.var 4))))) fun v => by qring⟩

theorem ptw_diff {w : Nat → Int} (hw : ∀ i, -1 ≤ w i ∧ w i ≤ 1) (s s' : R) (n : Nat) :
    R.Le (norm (ptw w s n + -ptw w s' n)) (norm (pt s n + -pt s' n)) :=
  R.le_of_eqv_of_le (norm_respects (mul_sub_alg _ _ _)) (R.le_trans
    (norm_mul_le_of (ofZ_le1 (hw (n + 1)).1 (hw (n + 1)).2))
    (R.le_of_eqv (RE.eqv [norm (pt s n + -pt s' n)] (e1 := .mul (.const (mq 1)) (.var 0))
      (e2 := .var 0) fun v => by qringc)))

/-- Two dominated series whose partial sums at the modulus are close have close limits. -/
theorem dLim_near {f g : Nat → Cx} {K j : Nat} (hf : DBound f K j) (hg : DBound g K j) (k : Nat)
    (hX : R.Le (norm (dsum (fun n => f n + -g n) (dμ K j k))) (R.ofQ (invSucc k))) :
    R.Le (norm (dLim _ hf + -dLim _ hg)) (R.ofQ (mq 5 * invSucc k)) := by
  have e1 := dLim_spec hf k (dμ K j k) (Nat.le_refl _)
  have e2 := dLim_spec hg k (dμ K j k) (Nat.le_refl _)
  have hX2 := R.le_of_eqv_of_le (norm_respects (dsum_sub' f g _)) hX
  generalize dsum f (dμ K j k) = A at e1 hX2
  generalize dsum g (dμ K j k) = B at e2 hX2
  generalize dLim _ hf = F at e1 ⊢
  generalize dLim _ hg = G at e2 ⊢
  have alg : Eqv (F + -G) (-(A + -F) + ((A + -B) + (B + -G))) :=
    ⟨RE.eqv [F.re, G.re, A.re, B.re] (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .add (.neg (.add (.var 2) (.neg (.var 0)))) (.add (.add (.var 2) (.neg (.var 3)))
          (.add (.var 3) (.neg (.var 1))))) fun v => by qring,
      RE.eqv [F.im, G.im, A.im, B.im] (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .add (.neg (.add (.var 2) (.neg (.var 0)))) (.add (.add (.var 2) (.neg (.var 3)))
          (.add (.var 3) (.neg (.var 1))))) fun v => by qring⟩
  refine R.le_of_eqv_of_le (norm_respects alg) (R.le_trans (norm_add_le _ _) (R.le_trans
    (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) e1) (R.le_trans (norm_add_le _ _)
      (R.add_le_add hX2 e2))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.const (invSucc k)) (.const (invSucc k)))
      (.add (.const (invSucc k)) (.add (.const (invSucc k)) (.const (invSucc k)))))
    (e2 := .const (mq 5 * invSucc k)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]
      push_cast; iring

/-- **Continuity of `Ψ_w`**, with the modulus of `Ψ`. -/
theorem psiw_close {w : Nat → Int} (hw : ∀ i, -1 ≤ w i ∧ w i ≤ 1) {K j S k : Nat} {s s' : R}
    (hf : DBound (ptw w s) K j) (hg : DBound (ptw w s') K j)
    (hs : R.Le (R.abs s) (R.ofQ (mq S))) (hs' : R.Le (R.abs s') (R.ofQ (mq S)))
    (hd : R.Le (R.abs (s + -s')) (R.ofQ (invSucc (psD K j S k)))) :
    R.Le (norm (dLim _ hf + -dLim _ hg)) (R.ofQ (mq 5 * invSucc k)) := by
  refine dLim_near hf hg k ?_
  generalize hN : dμ K j k = N
  have hD : psD K j S k = (N + 1) * Cbd (psC N * S + 2) * psC N * (k + 1) := by rw [← hN]
  rw [hD] at hd
  refine R.le_trans (dsum_norm_const N fun n hn => R.le_trans (ptw_diff hw s s' n) (pt_diff hn hs hs')) ?_
  refine R.le_trans (R.mul_le_mul_ofQ (ofInt_le (Int.ofNat_le.2 (Nat.zero_le _)))
    (R.mul_le_mul_ofQ (ofInt_le (Int.ofNat_le.2 (Nat.zero_le _)))
      (R.mul_le_mul_ofQ (ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))) hd))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (N + 1))) (.mul
    (.const (mq (Cbd (psC N * S + 2)))) (.mul (.const (mq (psC N)))
      (.const (invSucc ((N + 1) * Cbd (psC N * S + 2) * psC N * (k + 1)))))))
    (e2 := .const (mq ((N + 1) * Cbd (psC N * S + 2) * psC N) *
      invSucc ((N + 1) * Cbd (psC N * S + 2) * psC N * (k + 1)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))
    (R.ofQ_le (qsmall _ k))

/-! ## The character theta series in `Ψ` form -/

theorem dbound_succ {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) : DBound (fun i => f (i + 1)) K j :=
  fun i => R.le_trans (hf (i + 1)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.rpow_mono_n (rpowj_nonneg' j) (Nat.le_succ i)))

/-- Dropping a vanishing first term. -/
theorem dLim_drop0 {f g : Nat → Cx} {K j K' j' : Nat} (hf : DBound f K j) (hg : DBound g K' j')
    (h0 : Eqv (f 0) (ofR (R.ofQ 0))) (hc : ∀ n, Eqv (f (n + 1)) (g n)) : Eqv (dLim f hf) (dLim g hg) :=
  eqv_trans (dLim_succ hf (dbound_succ hf)) (eqv_trans (add_respects h0 (dLim_congr _ hg hc)) (zero_add' _))

section
variable (p' q P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)

include hb in
theorem vN_bd' : ∀ i, -1 ≤ vN P v i ∧ vN P v i ≤ 1 := vN_bd P v hb

theorem vN_zero (h0 : v 0 = 0) : vN P v 0 = 0 := by
  show v (0 % (P + 1)) = 0
  rw [Nat.zero_mod]; exact h0

/-- `θ_v(x) = Ψ_w(x/N²)`. -/
theorem thetaC_psi (h0 : v 0 = 0) {K j : Nat} (h : DBound (ptw (vN P v) (R.ofQ (gx p' (qSq q P)))) K j) :
    Eqv (thetaC p' q P v hb) (dLim _ h) := by
  unfold thetaC
  refine dLim_drop0 _ h ?_ fun n => mul_respects (eqv_refl _) (gG_pt p' (qSq q P) n)
  rw [vN_zero P v h0]; exact ofZ_zero_mul _

/-- `θ*_v(x) = Ψ_w(1/x)`. -/
theorem thetaD_psi (h0 : v 0 = 0) {K j : Nat} (h : DBound (ptw (vN P v) (R.ofQ (qr (q + 1) p'))) K j) :
    Eqv (thetaD p' q P v hb) (dLim _ h) := by
  unfold thetaD
  refine dLim_drop0 _ h ?_ fun n => mul_respects (eqv_refl _) (gC_pt p' q n)
  rw [vN_zero P v h0]; exact ofZ_zero_mul _

end

/-- `r A(r²) = 1`. -/
theorem gA_inv (S T : Nat) : Eqv (ofR (R.ofQ (qr (S + 1) T)) * gA (S * S + 2 * S) (T * T + 2 * T)) (ofR (R.ofQ 1)) :=
  eqv_trans (gA_scale S T) gA_one

theorem rearr4 (r t g D : Cx) : Eqv (r * (t * (g * D))) (t * ((r * g) * D)) :=
  eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (mul_comm _ _) (eqv_refl _))
    (eqv_trans (mul_assoc _ _ _) (mul_respects (eqv_refl _) (eqv_symm (mul_assoc _ _ _)))))

/-- `x/N²` at `x = r²` is `(r/N)²`. -/
theorem gx_chi (S T P : Nat) :
    Q.Eqv (gx (S * S + 2 * S) (qSq (T * T + 2 * T) P)) (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P)) := by
  unfold gx qr qSq Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

/-- **The rational theta identity in `Ψ` form**: `r Ψ_w(r²/N²) = τ Ψ_w(1/r²)`, `r = (S+1)/(T+1)`. -/
theorem theta_chi_rat (S T P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
    (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
    (hev : ∀ r, r < P → v (P - r) = v (r + 1))
    (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
    (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m) {K j K' j' : Nat}
    (h1 : DBound (ptw (vN P v) (R.ofQ (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P)))) K j)
    (h2 : DBound (ptw (vN P v) (R.ofQ (qr (T + 1) S * qr (T + 1) S))) K' j') :
    Eqv (ofR (R.ofQ (qr (S + 1) T)) * dLim _ h1) (tauGc P v * dLim _ h2) := by
  have c1 : ∀ n, Eqv (ptw (vN P v) (R.ofQ (gx (S * S + 2 * S) (qSq (T * T + 2 * T) P))) n)
      (ptw (vN P v) (R.ofQ (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P))) n) := fun n =>
    mul_respects (eqv_refl _) (pt_respects (R.ofQ_eqv (gx_chi S T P)) n)
  have c2 : ∀ n, Eqv (ptw (vN P v) (R.ofQ (qr (T * T + 2 * T + 1) (S * S + 2 * S))) n)
      (ptw (vN P v) (R.ofQ (qr (T + 1) S * qr (T + 1) S)) n) := fun n =>
    mul_respects (eqv_refl _) (pt_respects (R.ofQ_eqv (gx_sq T S)) n)
  have h1' : DBound (ptw (vN P v) (R.ofQ (gx (S * S + 2 * S) (qSq (T * T + 2 * T) P)))) K j := fun n =>
    R.le_of_eqv_of_le (norm_respects (c1 n)) (h1 n)
  have h2' : DBound (ptw (vN P v) (R.ofQ (qr (T * T + 2 * T + 1) (S * S + 2 * S)))) K' j' := fun n =>
    R.le_of_eqv_of_le (norm_respects (c2 n)) (h2 n)
  have eC := thetaC_psi (S * S + 2 * S) (T * T + 2 * T) P v hb h0 h1'
  have eD := thetaD_psi (S * S + 2 * S) (T * T + 2 * T) P v hb h0 h2'
  have th := theta_char (S * S + 2 * S) (T * T + 2 * T) P v hb h0 hz hev hfib hneg
  have k1 : Eqv (dLim _ h1') (dLim _ h1) := dLim_congr _ _ c1
  have k2 : Eqv (dLim _ h2') (dLim _ h2) := dLim_congr _ _ c2
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_symm (eqv_trans eC k1))) (eqv_trans
    (mul_respects (eqv_refl _) th) (eqv_trans (rearr4 _ _ _ _) (mul_respects (eqv_refl _)
      (eqv_trans (mul_respects (gA_inv S T) (eqv_trans eD k2)) (one_mul_eqv' _)))))

end Cx

end TDLean.Constructive
