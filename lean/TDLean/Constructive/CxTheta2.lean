/-
  TDLean.Constructive.CxTheta2 -- **the `θ` transformation at real arguments**: the series
  `Ψ(s) = Σ_{m≥0} e^{−π(m+1)²s}` for real `s > 0`, the identity `r(1 + 2Ψ(r²)) = 1 + 2Ψ(1/r²)`
  for rational `r > 0` in this form, and continuity of `Ψ` in `s`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTheta1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The terms `e^{−π(m+1)²s}` of `Ψ(s)`. -/
abbrev pt (s : R) (m : Nat) : Cx :=
  ofR (R.exp (-(R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) * s)))

theorem pt_respects {s s' : R} (h : R.Eqv s s') (m : Nat) : Eqv (pt s m) (pt s' m) :=
  ofR_respects' (R.exp_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) h)))

theorem pt_coef_nonneg (m : Nat) :
    R.Le (R.ofQ 0) (R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)))) :=
  R.mul_nonneg (R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide)) R.one_le_pi)
    (R.mul_self_nonneg _)

theorem pt_norm (s : R) (m : Nat) :
    R.Eqv (norm (pt s m)) (R.exp (-(R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) * s))) :=
  R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _))

/-- `Ψ` is decreasing termwise. -/
theorem pt_mono {s0 s : R} (h : R.Le s0 s) (m : Nat) : R.Le (norm (pt s m)) (norm (pt s0 m)) :=
  R.le_trans (R.le_of_eqv (pt_norm s m)) (R.le_trans (R.exp_mono (R.neg_le_neg
    (R.mul_le_mul_left' (pt_coef_nonneg m) h))) (R.le_of_eqv (R.eqv_symm (pt_norm s0 m))))

theorem gG_pt (p' q m : Nat) : Eqv (gG p' q (R.ofQ (mq (m + 1)))) (pt (R.ofQ (gx p' q)) m) :=
  eqv_trans (gG_real p' q _) (ofR_respects' (R.exp_respects (RE.eqv [R.pi, R.ofQ (gx p' q),
    R.ofQ (mq (m + 1))] (e1 := .neg (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 2))))
    (e2 := .neg (.mul (.mul (.var 0) (.mul (.var 2) (.var 2))) (.var 1))) fun v => by qring)))

theorem gC_pt (p' q i : Nat) : Eqv (gC p' q (i + 1)) (pt (R.ofQ (qr (q + 1) p')) i) := by
  refine eqv_trans (exp_respects (z' := ofR (-(ga p' q * (R.ofQ (gb p' q (i + 1)) *
    R.ofQ (gb p' q (i + 1)))))) ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
      fun v => by qr2⟩) (eqv_trans (exp_ofR _) (ofR_respects' (R.exp_respects ?_)))
  exact RE.eqv [R.pi] (e1 := .neg (.mul (.mul (.var 0) (.const (gx p' q))) (.mul (.const (gb p' q (i + 1)))
      (.const (gb p' q (i + 1))))))
    (e2 := .neg (.mul (.mul (.var 0) (.mul (.const (mq (i + 1))) (.const (mq (i + 1)))))
      (.const (qr (q + 1) p')))) fun v => by
    simp only [RE.ev]; unfold gx gb Q.Eqv qr mq ofInt invSucc
    simp only [neg_num, neg_den, mul_num, mul_den]; first | iring | (push_cast; iring)

/-- Domination by the series at `s₀ = 1/(L+1)`. -/
theorem pt_dbound (L : Nat) {s : R} (hs : R.Le (R.ofQ (gx 0 L)) s) :
    DBound (pt s) (gHK (4 * (0 + 1)) 0 L) 0 := fun n =>
  R.le_trans (pt_mono hs n) (R.le_of_eqv_of_le (R.eqv_symm (norm_respects (gG_pt 0 L n))) (dbA1 0 L n))

/-- `F(0) = 1 + 2Ψ(x)` (any domination). -/
theorem gPer_pt (p' q : Nat) {K j : Nat} (hd : DBound (pt (R.ofQ (gx p' q))) K j) :
    Eqv (gPer p' q (R.ofQ 0)) (ofR (R.ofQ 1) + (dLim _ hd + dLim _ hd)) := by
  have hDa := dbA1 p' q
  have cA : Eqv (dLim _ hDa) (dLim _ hd) := dLim_congr _ _ fun n => gG_pt p' q n
  generalize dLim _ hd = Da at cA ⊢
  refine eqv_trans (gPer_zero p' q) ?_
  have sA := dLim_succ (dbA p' q) hDa
  have cB : Eqv (dLim _ (dbB1 p' q)) (dLim _ hDa) := dLim_congr _ _ fun n => gG_even p' q _
  refine eqv_trans (add_respects (eqv_trans sA (add_respects (gG_zero p' q) cA))
    (eqv_trans cB cA)) ?_
  exact ⟨RE.eqv [Da.re] (e1 := .add (.add (.const 1) (.var 0)) (.var 0))
      (e2 := .add (.const 1) (.add (.var 0) (.var 0))) fun v => by qring,
    RE.eqv [Da.im] (e1 := .add (.add (.const 0) (.var 0)) (.var 0))
      (e2 := .add (.const 0) (.add (.var 0) (.var 0))) fun v => by qring⟩

/-- `W = 1 + 2Ψ(1/x)` (any domination). -/
theorem gWW_pt (p' q : Nat) {K j : Nat} (hd : DBound (pt (R.ofQ (qr (q + 1) p'))) K j) :
    Eqv (gWW p' q) (ofR (R.ofQ 1) + (dLim _ hd + dLim _ hd)) := by
  have c : Eqv (gD p' q) (dLim _ hd) := dLim_congr _ _ fun i => gC_pt p' q i
  exact add_respects (eqv_refl _) (add_respects c c)

/-- **`r(1 + 2Ψ(r²)) = 1 + 2Ψ(1/r²)`** for `r = (P+1)/(Qn+1)`. -/
theorem theta_rat (P Qn : Nat) {K j K' j' : Nat}
    (h1 : DBound (pt (R.ofQ (qr (P + 1) Qn * qr (P + 1) Qn))) K j)
    (h2 : DBound (pt (R.ofQ (qr (Qn + 1) P * qr (Qn + 1) P))) K' j') :
    Eqv (ofR (R.ofQ (qr (P + 1) Qn)) * (ofR (R.ofQ 1) + (dLim _ h1 + dLim _ h1)))
      (ofR (R.ofQ 1) + (dLim _ h2 + dLim _ h2)) := by
  have h1' : DBound (pt (R.ofQ (gx (P * P + 2 * P) (Qn * Qn + 2 * Qn)))) K j := fun n =>
    R.le_of_eqv_of_le (norm_respects (pt_respects (R.ofQ_eqv (gx_sq P Qn)) n)) (h1 n)
  have h2' : DBound (pt (R.ofQ (qr (Qn * Qn + 2 * Qn + 1) (P * P + 2 * P)))) K' j' := fun n =>
    R.le_of_eqv_of_le (norm_respects (pt_respects (R.ofQ_eqv (gx_sq Qn P)) n)) (h2 n)
  have c1 : Eqv (dLim _ h1') (dLim _ h1) := dLim_congr _ _ fun n =>
    pt_respects (R.ofQ_eqv (gx_sq P Qn)) n
  have c2 : Eqv (dLim _ h2') (dLim _ h2) := dLim_congr _ _ fun n =>
    pt_respects (R.ofQ_eqv (gx_sq Qn P)) n
  have e1 := gPer_pt _ _ h1'
  have e2 := gWW_pt _ _ h2'
  have t := theta_sq P Qn
  exact eqv_trans (mul_respects (eqv_refl _) (eqv_symm (eqv_trans e1 (add_respects (eqv_refl _)
    (add_respects c1 c1))))) (eqv_trans t (eqv_trans e2 (add_respects (eqv_refl _)
      (add_respects c2 c2))))

/-- `π(m+1)² ≤ 4(N+1)²` for `m ≤ N`. -/
abbrev psC (N : Nat) : Nat := 4 * (N + 1) * (N + 1)

theorem pt_coef_le {m N : Nat} (hm : m ≤ N) :
    R.Le (R.abs (R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))))) (R.ofQ (mq (psC N))) := by
  refine R.le_of_eqv_of_le (R.abs_of_nonneg (pt_coef_nonneg m)) (R.le_trans
    (R.mul_le_mul_nonneg R.pi_le_four (R.mul_self_nonneg _)) (R.le_trans (R.le_of_eqv ?_)
      (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (show 4 * (m + 1) * (m + 1) ≤ psC N from
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)))))))
  exact RE.eqv [] (e1 := .mul (.const 4) (.mul (.const (mq (m + 1))) (.const (mq (m + 1)))))
    (e2 := .const (mq (4 * (m + 1) * (m + 1)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]
      rw [show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- Termwise Lipschitz bound. -/
theorem pt_diff_aux {N S : Nat} {c : R} (hc : R.Le (R.abs c) (R.ofQ (mq (psC N)))) {s s' : R}
    (hs : R.Le (R.abs s) (R.ofQ (mq S))) (hs' : R.Le (R.abs s') (R.ofQ (mq S))) :
    R.Le (norm (ofR (R.exp (-(c * s))) + -ofR (R.exp (-(c * s'))))) (R.ofQ (mq (Cbd (psC N * S + 2))) *
      (R.ofQ (mq (psC N)) * R.abs (s + -s'))) := by
  have hC : Q.Le 0 (mq (psC N)) := ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))
  have hb : ∀ {t : R}, R.Le (R.abs t) (R.ofQ (mq S)) →
      R.Le (R.abs (-(c * t))) (R.ofQ (mq (psC N * S))) := fun ht =>
    R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.le_trans (R.abs_mul_le_of hC hc) (R.le_trans
      (R.mul_le_mul_ofQ hC ht) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (psC N)))
        (.const (mq S))) (e2 := .const (mq (psC N * S))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)))))
  have e : Eqv (ofR (R.exp (-(c * s))) + -ofR (R.exp (-(c * s')))) (ofR (R.exp (-(c * s)) + -R.exp (-(c * s')))) :=
    ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0)
      fun v => by qr2⟩
  refine R.le_of_eqv_of_le (R.eqv_trans (norm_respects e) (norm_ofR _)) (R.le_trans
    (R.exp_lip (hb hs) (hb hs')) (R.mul_le_mul_ofQ (ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))) ?_))
  refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [c, s, s'] (e1 := .add (.neg (.mul (.var 0)
    (.var 1))) (.neg (.neg (.mul (.var 0) (.var 2))))) (e2 := .mul (.var 0) (.add (.var 2)
      (.neg (.var 1)))) fun v => by qring)) (R.le_trans (R.abs_mul_le_of hC hc)
        (R.mul_le_mul_ofQ hC (R.le_of_eqv (R.abs_sub_comm' s s'))))

theorem pt_diff {m N S : Nat} (hm : m ≤ N) {s s' : R} (hs : R.Le (R.abs s) (R.ofQ (mq S)))
    (hs' : R.Le (R.abs s') (R.ofQ (mq S))) :
    R.Le (norm (pt s m + -pt s' m)) (R.ofQ (mq (Cbd (psC N * S + 2))) *
      (R.ofQ (mq (psC N)) * R.abs (s + -s'))) :=
  pt_diff_aux (pt_coef_le hm) hs hs'

theorem qsmall (a k : Nat) : Q.Le (mq a * invSucc (a * (k + 1))) (invSucc k) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]
  generalize ha : a * (k + 1) = b
  have : (a : Int) * ((k : Int) + 1) = (b : Int) := by rw [← ha]; first | iring | (push_cast; iring)
  push_cast; simp only [Int.one_mul, Int.mul_one]; rw [this]; omega

theorem dsum_sub' (f g : Nat → Cx) (N : Nat) :
    Eqv (dsum f N + -dsum g N) (dsum (fun n => f n + -g n) N) :=
  eqv_symm (eqv_trans (dsum_add' f (fun n => -g n) N) (add_respects (eqv_refl _) (dsum_neg' g N)))

/-- The index `δ` for `Ψ` at precision `k`, with domination `(K, j)` and `|s| ≤ S`. -/
abbrev psD (K j S k : Nat) : Nat :=
  (dμ K j k + 1) * Cbd (psC (dμ K j k) * S + 2) * psC (dμ K j k) * (k + 1)

/-- **Continuity of `Ψ`**: `‖Ψ(s) − Ψ(s')‖ ≤ 5/(k+1)` when `|s − s'| ≤ 1/(δ+1)`. -/
theorem psi_close {K j S k : Nat} {s s' : R} (hf : DBound (pt s) K j) (hg : DBound (pt s') K j)
    (hs : R.Le (R.abs s) (R.ofQ (mq S))) (hs' : R.Le (R.abs s') (R.ofQ (mq S)))
    (hd : R.Le (R.abs (s + -s')) (R.ofQ (invSucc (psD K j S k)))) :
    R.Le (norm (dLim _ hf + -dLim _ hg)) (R.ofQ (mq 5 * invSucc k)) := by
  have e1 := dLim_spec hf k (dμ K j k) (Nat.le_refl _)
  have e2 := dLim_spec hg k (dμ K j k) (Nat.le_refl _)
  generalize hN : dμ K j k = N at e1 e2 hd
  have hD : psD K j S k = (N + 1) * Cbd (psC N * S + 2) * psC N * (k + 1) := by rw [← hN]
  rw [hD] at hd
  have hX : R.Le (norm (dsum (fun n => pt s n + -pt s' n) N)) (R.ofQ (invSucc k)) := by
    refine R.le_trans (dsum_norm_const N fun n hn => pt_diff hn hs hs') ?_
    refine R.le_trans (R.mul_le_mul_ofQ (ofInt_le (Int.ofNat_le.2 (Nat.zero_le _)))
      (R.mul_le_mul_ofQ (ofInt_le (Int.ofNat_le.2 (Nat.zero_le _)))
        (R.mul_le_mul_ofQ (ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))) hd))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (N + 1))) (.mul
      (.const (mq (Cbd (psC N * S + 2)))) (.mul (.const (mq (psC N)))
        (.const (invSucc ((N + 1) * Cbd (psC N * S + 2) * psC N * (k + 1)))))))
      (e2 := .const (mq ((N + 1) * Cbd (psC N * S + 2) * psC N) *
        invSucc ((N + 1) * Cbd (psC N * S + 2) * psC N * (k + 1)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)))
      (R.ofQ_le (qsmall _ k))
  have hX2 := R.le_of_eqv_of_le (norm_respects (dsum_sub' (pt s) (pt s') N)) hX
  generalize dsum (pt s) N = A at e1 hX2
  generalize dsum (pt s') N = B at e2 hX2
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
      first | iring | (push_cast; iring)

/-- `(M+1)q` as `(P+1)/(Qn+1)` for rational `q > 0`. -/
theorem rat_qr {q : Q} (hq : Q.Lt 0 q) (M : Nat) : ∃ P Qn : Nat, Q.Eqv (mq (M + 1) * q) (qr (P + 1) Qn) := by
  have hn : 0 < q.num := by
    unfold Q.Lt at hq; simpa [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] using hq
  have hpos : 0 < (M + 1) * q.num.toNat := Nat.mul_pos (by omega) (by omega)
  refine ⟨(M + 1) * q.num.toNat - 1, q.den - 1, ?_⟩
  have h1 : (M + 1) * q.num.toNat - 1 + 1 = (M + 1) * q.num.toNat := by omega
  have h2 : q.den - 1 + 1 = q.den := by have := q.den_pos; omega
  have h3 : ((q.num.toNat : Nat) : Int) = q.num := Int.toNat_of_nonneg (Int.le_of_lt hn)
  rw [h1]; unfold qr mq ofInt invSucc Q.Eqv; simp only [mul_num, mul_den, h2]; push_cast
  rw [h3]; iring

/-- A rational `(P+1)/(Qn+1)` within `1/(E+1)` of `y ∈ [0, L+1]`. -/
theorem rat_near (L E : Nat) {y : R} (hy0 : R.Le (R.ofQ 0) y) (hy1 : R.Le y (R.ofQ (mq (L + 1)))) :
    ∃ P Qn : Nat, R.Le (R.abs (y + -R.ofQ (qr (P + 1) Qn))) (R.ofQ (invSucc E)) := by
  have hc : Q.Eqv (mq (L + 1) * invSucc L) 1 := by
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  have hL : Q.Le 0 (invSucc L) := invSucc_nonneg L
  have hY0 : R.Le (R.ofQ 0) (R.ofQ (invSucc L) * y) := R.ofQ_mul_nonneg hL hy0
  have hY1 : R.Le (R.ofQ (invSucc L) * y) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_ofQ hL hy1) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc L))
      (.const (mq (L + 1)))) (e2 := .const 1) fun v => by
        simp only [RE.ev]; exact Q.eqv_trans (Q.mul_comm _ _) hc))
  obtain ⟨q, hq0, -, hq⟩ := R.exists_rat_near hY0 hY1 ((L + 1) * (E + 1))
  obtain ⟨P, Qn, hPQ⟩ := rat_qr hq0 L
  refine ⟨P, Qn, ?_⟩
  have e : R.Eqv (y + -R.ofQ (qr (P + 1) Qn)) (R.ofQ (mq (L + 1)) * (R.ofQ (invSucc L) * y + -R.ofQ q)) := by
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.ofQ_eqv (Q.eqv_symm hPQ)))) ?_
    exact RE.eqv [y] (e1 := .add (.var 0) (.neg (.const (mq (L + 1) * q))))
      (e2 := .mul (.const (mq (L + 1))) (.add (.mul (.const (invSucc L)) (.var 0)) (.neg (.const q))))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; first | iring | (push_cast; iring)
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_mul_le_of
    (ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))) (R.le_of_eqv (R.abs_of_nonneg
      (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))))))) (R.le_trans
        (R.mul_le_mul_ofQ (ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))) hq) (R.le_trans (R.le_of_eqv
          (RE.eqv [] (e1 := .mul (.const (mq (L + 1))) (.const (invSucc ((L + 1) * (E + 1)))))
            (e2 := .const (mq (L + 1) * invSucc ((L + 1) * (E + 1)))) fun v => Q.eqv_refl _))
          (R.ofQ_le (qsmall _ _)))))

theorem near_lo {a e : Q} {y r : R} (ha : R.Le (R.ofQ a) y) (h : R.Le (R.abs (y + -r)) (R.ofQ e)) :
    R.Le (R.ofQ (a + -e)) r :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (a + -e)) (e2 := .add (.const a) (.neg (.const e)))
    fun _ => Q.eqv_refl _)) (R.le_trans (R.add_le_add ha (R.neg_le_neg (R.le_trans
      (R.le_abs_self' _) h))) (R.le_of_eqv (RE.eqv [y, r] (e1 := .add (.var 0) (.neg (.add (.var 0)
        (.neg (.var 1))))) (e2 := .var 1) fun v => by qring)))

theorem near_hi {b e : Q} {y r : R} (hb : R.Le y (R.ofQ b)) (h : R.Le (R.abs (y + -r)) (R.ofQ e)) :
    R.Le r (R.ofQ (b + e)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [y, r] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0)
      (.neg (.var 1))))) fun v => by qring)) (R.le_trans (R.add_le_add hb (R.le_trans
        (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_neg_eqv _) h))) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const b) (.const e)) (e2 := .const (b + e)) fun _ => Q.eqv_refl _)))

/-- Bounds pass to the inverse: `xw = 1`, `c ≤ x ≤ B`, `cB = 1`, `w ≥ 0` give `c ≤ w ≤ B`. -/
theorem inv_bounds {x w c B : R} (hxw : R.Eqv (x * w) (R.ofQ 1)) (hcB : R.Eqv (c * B) (R.ofQ 1))
    (hc0 : R.Le (R.ofQ 0) c) (hB0 : R.Le (R.ofQ 0) B) (hw : R.Le (R.ofQ 0) w)
    (h1 : R.Le c x) (h2 : R.Le x B) : R.Le c w ∧ R.Le w B := by
  constructor
  · -- `c = c·(xw) ≤ c·(Bw) = w`
    refine R.le_trans (R.le_of_eqv (RE.eqv [c] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
      fun v => by qringc)) (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm hxw)))
        (R.le_trans (R.mul_le_mul_left' hc0 (R.mul_le_mul_nonneg h2 hw)) (R.le_of_eqv ?_)))
    refine R.eqv_trans (RE.eqv [c, B, w] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qring) (R.eqv_trans
        (R.mul_respects hcB (R.eqv_refl _)) (RE.eqv [w] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
          fun v => by qringc))
  · -- `w = w·(cB) ≤ w·(xB) = B`
    refine R.le_trans (R.le_of_eqv (RE.eqv [w] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
      fun v => by qringc)) (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm hcB)))
        (R.le_trans (R.mul_le_mul_left' hw (R.mul_le_mul_nonneg h1 hB0)) (R.le_of_eqv ?_)))
    refine R.eqv_trans (RE.eqv [w, x, B] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2)) fun v => by qring) (R.eqv_trans
        (R.mul_respects hxw (R.eqv_refl _)) (RE.eqv [B] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
          fun v => by qringc))

/-- `|a² − b²| ≤ 2B|a − b|`. -/
theorem sq_close {a b : R} {B : Q} (hB : Q.Le 0 B) (ha : R.Le (R.abs a) (R.ofQ B))
    (hb : R.Le (R.abs b) (R.ofQ B)) :
    R.Le (R.abs (a * a + -(b * b))) (R.ofQ (B + B) * R.abs (a + -b)) := by
  have hs : R.Le (R.abs (a + b)) (R.ofQ (B + B)) :=
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add ha hb) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const B) (.const B)) (e2 := .const (B + B)) fun _ => Q.eqv_refl _)))
  exact R.le_of_eqv_of_le (R.abs_respects (RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.var 0))
    (.neg (.mul (.var 1) (.var 1)))) (e2 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.neg (.var 1))))
    fun v => by qring)) (R.abs_mul_le_of (add_nonneg hB hB) hs)

/-- `z − ρ' = zρ'(ρ − y)` when `zy = 1 = ρρ'`. -/
theorem inv_close {y z r r' : R} {B : Q} (hB : Q.Le 0 B) (hzy : R.Eqv (z * y) (R.ofQ 1))
    (hr : R.Eqv (r * r') (R.ofQ 1)) (hz : R.Le (R.abs z) (R.ofQ B)) (hr' : R.Le (R.abs r') (R.ofQ B)) :
    R.Le (R.abs (z + -r')) (R.ofQ B * (R.ofQ B * R.abs (y + -r))) := by
  have e : R.Eqv (z + -r') (z * (r' * (r + -y))) := by
    refine R.eqv_trans ?_ (RE.eqv [z, r', r, y] (e1 := .add (.mul (.var 0) (.mul (.var 2) (.var 1)))
      (.neg (.mul (.var 1) (.mul (.var 0) (.var 3))))) (e2 := .mul (.var 0) (.mul (.var 1)
        (.add (.var 2) (.neg (.var 3))))) fun v => by qring)
    refine R.eqv_trans (RE.eqv [z, r'] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.mul (.var 0) (.const 1)) (.neg (.mul (.var 1) (.const 1)))) fun v => by qringc)
      (R.add_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm hr))
        (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm hzy))))
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_mul_le_of hB hz)
    (R.mul_le_mul_ofQ hB (R.le_trans (R.abs_mul_le_of hB hr') (R.mul_le_mul_ofQ hB
      (R.le_of_eqv (R.abs_sub_comm' y r))))))

/-- `θ = 1 + 2Ψ`. -/
abbrev Th (Ψ : Cx) : Cx := ofR (R.ofQ 1) + (Ψ + Ψ)

/-- The error split `yθ(y²) − θ(z²)` around the rational identity `rθ(r²) = θ(1/r²)`. -/
theorem theta_err (y r : R) (ΨY ΨR ΨP ΨZ : Cx) (hrat : Eqv (ofR r * Th ΨR) (Th ΨP)) :
    R.Le (norm (ofR y * Th ΨY + -Th ΨZ)) (R.abs (y + -r) * norm (Th ΨY) +
      (R.abs r * (norm (ΨY + -ΨR) + norm (ΨY + -ΨR)) + (norm (ΨP + -ΨZ) + norm (ΨP + -ΨZ)))) := by
  have alg : Eqv (ofR y * Th ΨY + -Th ΨZ) (ofR (y + -r) * Th ΨY + (ofR r * ((ΨY + -ΨR) + (ΨY + -ΨR)) +
      ((ofR r * Th ΨR + -Th ΨP) + ((ΨP + -ΨZ) + (ΨP + -ΨZ))))) := ⟨
    RE.eqv [y, r, ΨY.re, ΨY.im, ΨR.re, ΨR.im, ΨP.re, ΨP.im, ΨZ.re, ΨZ.im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.const 1) (.add (.var 2) (.var 2)))) (.neg (.mul (.const 0) (.add (.const 0) (.add (.var 3) (.var 3)))))) (.neg (.add (.const 1) (.add (.var 8) (.var 8))))))
      (e2 := (.add (.add (.mul (.add (.var 0) (.neg (.var 1))) (.add (.const 1) (.add (.var 2) (.var 2)))) (.neg (.mul (.const 0) (.add (.const 0) (.add (.var 3) (.var 3)))))) (.add (.add (.mul (.var 1) (.add (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4))))) (.neg (.mul (.const 0) (.add (.add (.var 3) (.neg (.var 5))) (.add (.var 3) (.neg (.var 5))))))) (.add (.add (.add (.mul (.var 1) (.add (.const 1) (.add (.var 4) (.var 4)))) (.neg (.mul (.const 0) (.add (.const 0) (.add (.var 5) (.var 5)))))) (.neg (.add (.const 1) (.add (.var 6) (.var 6))))) (.add (.add (.var 6) (.neg (.var 8))) (.add (.var 6) (.neg (.var 8)))))))) fun v => by qringc,
    RE.eqv [y, r, ΨY.re, ΨY.im, ΨR.re, ΨR.im, ΨP.re, ΨP.im, ΨZ.re, ΨZ.im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.const 0) (.add (.var 3) (.var 3)))) (.mul (.const 0) (.add (.const 1) (.add (.var 2) (.var 2))))) (.neg (.add (.const 0) (.add (.var 9) (.var 9))))))
      (e2 := (.add (.add (.mul (.add (.var 0) (.neg (.var 1))) (.add (.const 0) (.add (.var 3) (.var 3)))) (.mul (.const 0) (.add (.const 1) (.add (.var 2) (.var 2))))) (.add (.add (.mul (.var 1) (.add (.add (.var 3) (.neg (.var 5))) (.add (.var 3) (.neg (.var 5))))) (.mul (.const 0) (.add (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))))) (.add (.add (.add (.mul (.var 1) (.add (.const 0) (.add (.var 5) (.var 5)))) (.mul (.const 0) (.add (.const 1) (.add (.var 4) (.var 4))))) (.neg (.add (.const 0) (.add (.var 7) (.var 7))))) (.add (.add (.var 7) (.neg (.var 9))) (.add (.var 7) (.neg (.var 9)))))))) fun v => by qringc⟩
  have h0 : R.Le (norm (ofR r * Th ΨR + -Th ΨP)) (R.ofQ 0) :=
    R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects hrat (eqv_refl _))
      ⟨RE.eqv [(Th ΨP).re] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qringc,
       RE.eqv [(Th ΨP).im] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qringc⟩))
  refine R.le_of_eqv_of_le (norm_respects alg) (R.le_trans (norm_add_le _ _) (R.add_le_add
    (R.le_of_eqv (norm_ofR_mul _ _)) (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.mul_le_mul_left' (R.abs_nonneg _) (norm_add_le _ _)))
      (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add h0 (norm_add_le _ _))
        (R.le_of_eqv (RE.eqv [norm (ΨP + -ΨZ)] (e1 := .add (.const 0) (.add (.var 0) (.var 0)))
          (e2 := .add (.var 0) (.var 0)) fun v => by qringc))))))))

theorem qsmall' {a t E : Nat} (h : a * (t + 1) ≤ E) : Q.Le (mq a * invSucc E) (invSucc t) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]
  have h' : ((a * (t + 1) : Nat) : Int) ≤ (E : Int) := Int.ofNat_le.2 h
  push_cast at h' ⊢; simp only [Int.one_mul, Int.mul_one]; omega

/-- The constants of the real `θ` identity at `y ∈ [1/(L+1), L+1]`. -/
abbrev thBL (L : Nat) : Nat := 2 * L + 2
abbrev thL0 (L : Nat) : Nat := 4 * L * L + 8 * L + 3
abbrev thK0 (L : Nat) : Nat := gHK (4 * (0 + 1)) 0 (thL0 L)
abbrev thTB (L : Nat) : Nat := thK0 L * (0 + 2) + 2
abbrev thD (L k : Nat) : Nat := psD (thK0 L) 0 (thBL L * thBL L) (thBL L * (k + 1))
abbrev thE (L k : Nat) : Nat :=
  (2 * thBL L * thBL L * thBL L) * (thD L k + 1) * ((2 * thTB L + 1) * (k + 1)) * (2 * L + 2)

theorem thE_pos (L k : Nat) : 0 < thE L k := by
  have hB : 0 < thBL L := by unfold thBL; omega
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (by omega) hB) hB) hB) (Nat.succ_pos _)) (Nat.mul_pos (Nat.succ_pos _)
      (Nat.succ_pos _))) (by omega)

theorem th_hD1 (L k : Nat) {y r : R} (ay : R.Le (R.abs y) (R.ofQ (mq (thBL L))))
    (ar : R.Le (R.abs r) (R.ofQ (mq (thBL L)))) (hρ : R.Le (R.abs (y + -r)) (R.ofQ (invSucc (thE L k)))) :
    R.Le (R.abs (y * y + -(r * r))) (R.ofQ (invSucc (thD L k))) := by
  have hBL0 : Q.Le 0 (mq (thBL L)) := ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))
  exact R.le_trans (sq_close hBL0 ay ar) (R.le_trans (R.mul_le_mul_ofQ (add_nonneg hBL0 hBL0) hρ)
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (thBL L) + mq (thBL L)))
      (.const (invSucc (thE L k)))) (e2 := .const (mq (thBL L + thBL L) * invSucc (thE L k)))
        fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
          simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)))
      (R.ofQ_le (qsmall' (Nat.le_of_dvd (thE_pos L k) ⟨thBL L * thBL L * ((2 * thTB L + 1) * (k + 1)) *
        (2 * L + 2), by unfold thE; rw [← Nat.two_mul]; ac_rfl⟩)))))

theorem th_hD2 (L k : Nat) {y z r r' : R} (hzy : R.Eqv (z * y) (R.ofQ 1)) (hrr : R.Eqv (r * r') (R.ofQ 1))
    (az : R.Le (R.abs z) (R.ofQ (mq (thBL L)))) (ar' : R.Le (R.abs r') (R.ofQ (mq (thBL L))))
    (hρ : R.Le (R.abs (y + -r)) (R.ofQ (invSucc (thE L k)))) :
    R.Le (R.abs (r' * r' + -(z * z))) (R.ofQ (invSucc (thD L k))) := by
  have hBL0 : Q.Le 0 (mq (thBL L)) := ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))
  have ic := inv_close hBL0 hzy hrr az ar'
  exact R.le_trans (sq_close hBL0 ar' az) (R.le_trans (R.mul_le_mul_ofQ (add_nonneg hBL0 hBL0)
    (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) (R.le_trans ic (R.mul_le_mul_ofQ hBL0
      (R.mul_le_mul_ofQ hBL0 hρ))))) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq (thBL L) + mq (thBL L))) (.mul (.const (mq (thBL L)))
          (.mul (.const (mq (thBL L))) (.const (invSucc (thE L k))))))
        (e2 := .const (mq ((thBL L + thBL L) * thBL L * thBL L) * invSucc (thE L k))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
          simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)))
      (R.ofQ_le (qsmall' (Nat.le_of_dvd (thE_pos L k) ⟨((2 * thTB L + 1) * (k + 1)) * (2 * L + 2),
        by unfold thE; rw [← Nat.two_mul]; ac_rfl⟩)))))

theorem th_T {Ψ : Cx} {B : Nat} (b : R.Le (norm Ψ) (R.ofQ (mq B))) :
    R.Le (norm (Th Ψ)) (R.ofQ (mq (2 * B + 1))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans
    (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (by unfold Q.Le; decide))))) (R.le_trans
      (norm_add_le _ _) (R.add_le_add b b))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const 1) (.add (.const (mq B)) (.const (mq B)))) (e2 := .const (mq (2 * B + 1)))
          fun v => by
            simp only [RE.ev]; unfold Q.Eqv mq ofInt
            simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
              show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))))

theorem th_n1 (L k : Nat) {a T : R} (ha : R.Le a (R.ofQ (invSucc (thE L k)))) (hT0 : R.Le (R.ofQ 0) T)
    (hT : R.Le T (R.ofQ (mq (2 * thTB L + 1)))) : R.Le (a * T) (R.ofQ (invSucc k)) :=
  R.le_trans (R.mul_le_mul_nonneg ha hT0) (R.le_trans (R.mul_le_mul_ofQ
    (invSucc_nonneg _) hT) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const
      (invSucc (thE L k))) (.const (mq (2 * thTB L + 1))))
        (e2 := .const (mq (2 * thTB L + 1) * invSucc (thE L k))) fun v => by
          simp only [RE.ev]; exact Q.mul_comm _ _))
      (R.ofQ_le (qsmall' (Nat.le_of_dvd (thE_pos L k) ⟨(2 * thBL L * thBL L * thBL L) * (thD L k + 1) *
        (2 * L + 2), by unfold thE; ac_rfl⟩)))))

theorem th_n2 (L k : Nat) {a d : R} (ha : R.Le a (R.ofQ (mq (thBL L)))) (hd0 : R.Le (R.ofQ 0) d)
    (hd : R.Le d (R.ofQ (mq 5 * invSucc (thBL L * (k + 1))))) :
    R.Le (a * (d + d)) (R.ofQ (mq 10 * invSucc k)) := by
  have hBL0 : Q.Le 0 (mq (thBL L)) := ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))
  exact R.le_trans (R.mul_le_mul_nonneg ha (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .add (.const 0) (.const 0)) fun v => by qr2)) (R.add_le_add hd0 hd0)))
    (R.le_trans (R.mul_le_mul_ofQ hBL0 (R.add_le_add hd hd)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (thBL L))) (.add (.const (mq 5 * invSucc (thBL L * (k + 1))))
        (.const (mq 5 * invSucc (thBL L * (k + 1))))))
      (e2 := .mul (.const (mq 10)) (.const (mq (thBL L) * invSucc (thBL L * (k + 1))))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
        simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)))
      (R.le_trans (R.mul_le_mul_ofQ (ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))) (R.ofQ_le (qsmall _ k)))
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 10)) (.const (invSucc k)))
          (e2 := .const (mq 10 * invSucc k)) fun v => Q.eqv_refl _)))))

theorem th_n3 (L k : Nat) {d : R} (hd : R.Le d (R.ofQ (mq 5 * invSucc (thBL L * (k + 1))))) :
    R.Le (d + d) (R.ofQ (mq 10 * invSucc k)) :=
  R.le_trans (R.add_le_add hd hd) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (mq 5 * invSucc (thBL L * (k + 1)))) (.const (mq 5 * invSucc (thBL L * (k + 1)))))
    (e2 := .const (mq 10 * invSucc (thBL L * (k + 1)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)))
    (R.ofQ_le (Q.mul_le_mul_left' (ofInt_le (Int.ofNat_le.2 (Nat.zero_le _)))
      (invSucc_anti (show k ≤ thBL L * (k + 1) by
        have := Nat.mul_le_mul_right (k + 1) (show 1 ≤ thBL L by unfold thBL; omega)
        rw [Nat.one_mul] at this; exact Nat.le_trans (Nat.le_succ k) this)))))

theorem th_sum21 {a b c : R} {k : Nat} (ha : R.Le a (R.ofQ (invSucc k)))
    (hb : R.Le b (R.ofQ (mq 10 * invSucc k))) (hc : R.Le c (R.ofQ (mq 10 * invSucc k))) :
    R.Le (a + (b + c)) (R.ofQ 0 + R.ofQ (ofInt ((21 : Nat) : Int) * invSucc k)) :=
  R.le_trans (R.add_le_add ha (R.add_le_add hb hc)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (invSucc k)) (.add (.const (mq 10 * invSucc k)) (.const (mq 10 * invSucc k))))
    (e2 := .add (.const 0) (.const (ofInt ((21 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))

/-- **The `θ` transformation at a real point**: for `y ∈ [1/(L+1), L+1]` and `z = 1/y`,
`y θ(y²) = θ(z²)`, where `θ(s) = Σ_{n∈ℤ} e^{−πn²s} = 1 + 2Ψ(s)`. -/
theorem theta_real (L : Nat) {y z : R} (hzy : R.Eqv (z * y) (R.ofQ 1)) (hz0 : R.Le (R.ofQ 0) z)
    (hy0 : R.Le (R.ofQ (invSucc L)) y) (hy1 : R.Le y (R.ofQ (mq (L + 1))))
    {K j K' j' : Nat} (h1 : DBound (pt (y * y)) K j) (h2 : DBound (pt (z * z)) K' j') :
    Eqv (ofR y * Th (dLim _ h1)) (Th (dLim _ h2)) := by
  have hBL0 : Q.Le 0 (mq (thBL L)) := ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))
  have hc0 : Q.Le 0 (invSucc (2 * L + 1)) := invSucc_nonneg _
  have hcB : R.Eqv (R.ofQ (invSucc (2 * L + 1)) * R.ofQ (mq (thBL L))) (R.ofQ 1) :=
    RE.eqv [] (e1 := .mul (.const (invSucc (2 * L + 1))) (.const (mq (thBL L)))) (e2 := .const 1)
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc thBL; simp only [mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  have hcL : Q.Le (invSucc (2 * L + 1)) (invSucc L) := invSucc_anti (by omega)
  have hLB : Q.Le (mq (L + 1)) (mq (thBL L)) := ofInt_le (Int.ofNat_le.2 (by unfold thBL; omega))
  have sqb : ∀ {x : R}, R.Le (R.ofQ (invSucc (2 * L + 1))) x → R.Le x (R.ofQ (mq (thBL L))) →
      R.Le (R.ofQ (gx 0 (thL0 L))) (x * x) ∧ R.Le (R.abs (x * x)) (R.ofQ (mq (thBL L * thBL L))) ∧
        R.Le (R.abs x) (R.ofQ (mq (thBL L))) := by
    intro x hx0 hx1
    have hxn : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le hc0) hx0
    have ax : R.Le (R.abs x) (R.ofQ (mq (thBL L))) := R.le_of_eqv_of_le (R.abs_of_nonneg hxn) hx1
    refine ⟨?_, R.le_trans (R.abs_mul_le_sq ax ax) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (thBL L))) (.const (mq (thBL L)))) (e2 := .const (mq (thBL L * thBL L)))
        fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; first | iring | (push_cast; iring))), ax⟩
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (gx 0 (thL0 L)))
      (e2 := .mul (.const (invSucc (2 * L + 1))) (.const (invSucc (2 * L + 1)))) fun v => by
        simp only [RE.ev]; unfold gx qr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]
        first | iring | (push_cast; iring))) ?_
    exact R.le_trans (R.mul_le_mul_nonneg hx0 (R.ofQ_le hc0)) (R.mul_le_mul_left' hxn hx0)
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 21) fun k => ?_)
  have hEpos := thE_pos L k
  have hB : 0 < thBL L := by unfold thBL; omega
  obtain ⟨P, Qn, hρ⟩ := rat_near L (thE L k) (R.le_trans (R.ofQ_le (invSucc_nonneg L)) hy0) hy1
  have hrr : R.Eqv (R.ofQ (qr (P + 1) Qn) * R.ofQ (qr (Qn + 1) P)) (R.ofQ 1) :=
    RE.eqv [] (e1 := .mul (.const (qr (P + 1) Qn)) (.const (qr (Qn + 1) P))) (e2 := .const 1)
      fun v => by
        simp only [RE.ev]; unfold qr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  have hη := R.le_trans hρ (R.ofQ_le (invSucc_anti (show 2 * L + 1 ≤ thE L k by
    have : 2 * L + 2 ∣ thE L k := ⟨(2 * thBL L * thBL L * thBL L) * (thD L k + 1) *
      ((2 * thTB L + 1) * (k + 1)), by unfold thE; ac_rfl⟩
    have := Nat.le_of_dvd hEpos this; omega)))
  -- bounds on `y, r, z, r'`
  have by0 : R.Le (R.ofQ (invSucc (2 * L + 1))) y := R.le_trans (R.ofQ_le hcL) hy0
  have by1 : R.Le y (R.ofQ (mq (thBL L))) := R.le_trans hy1 (R.ofQ_le hLB)
  have br0 : R.Le (R.ofQ (invSucc (2 * L + 1))) (R.ofQ (qr (P + 1) Qn)) :=
    R.le_trans (R.le_of_eqv (R.ofQ_eqv (show Q.Eqv (invSucc (2 * L + 1))
      (invSucc L + -invSucc (2 * L + 1)) by
        unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]; first | iring | (push_cast; iring))))
      (near_lo hy0 hη)
  have br1 : R.Le (R.ofQ (qr (P + 1) Qn)) (R.ofQ (mq (thBL L))) :=
    R.le_trans (near_hi hy1 hη) (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _)
      (Q.le_trans (invSucc_le_one _) (ofInt_le (Int.ofNat_le.2 (show 1 ≤ L + 1 by omega)))))
      (Q.le_of_eqv (show Q.Eqv (mq (L + 1) + mq (L + 1)) (mq (thBL L)) by
        unfold Q.Eqv mq ofInt thBL; simp only [add_num, add_den]; first | iring | (push_cast; iring)))))
  have hyz : R.Eqv (y * z) (R.ofQ 1) := R.eqv_trans (R.mul_comm _ _) hzy
  obtain ⟨bz0, bz1⟩ := inv_bounds hyz hcB (R.ofQ_le hc0) (R.ofQ_le hBL0) hz0 by0 by1
  have hr'0 : R.Le (R.ofQ 0) (R.ofQ (qr (Qn + 1) P)) := R.ofQ_le (by
    unfold Q.Le qr mq ofInt invSucc; simp only [mul_num, mul_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega)
  obtain ⟨br'0, br'1⟩ := inv_bounds hrr hcB (R.ofQ_le hc0) (R.ofQ_le hBL0) hr'0 br0 br1
  obtain ⟨sy0, sy1, ay⟩ := sqb by0 by1
  obtain ⟨sr0, sr1, ar⟩ := sqb br0 br1
  obtain ⟨sz0, sz1, az⟩ := sqb bz0 bz1
  obtain ⟨sr'0, sr'1, ar'⟩ := sqb br'0 br'1
  -- canonical dominations and the rational identity
  have hsq1 : R.Eqv (R.ofQ (qr (P + 1) Qn * qr (P + 1) Qn)) (R.ofQ (qr (P + 1) Qn) * R.ofQ (qr (P + 1) Qn)) :=
    RE.eqv [] (e1 := .const (qr (P + 1) Qn * qr (P + 1) Qn))
      (e2 := .mul (.const (qr (P + 1) Qn)) (.const (qr (P + 1) Qn))) fun _ => Q.eqv_refl _
  have hsq2 : R.Eqv (R.ofQ (qr (Qn + 1) P * qr (Qn + 1) P)) (R.ofQ (qr (Qn + 1) P) * R.ofQ (qr (Qn + 1) P)) :=
    RE.eqv [] (e1 := .const (qr (Qn + 1) P * qr (Qn + 1) P))
      (e2 := .mul (.const (qr (Qn + 1) P)) (.const (qr (Qn + 1) P))) fun _ => Q.eqv_refl _
  have hY := pt_dbound (thL0 L) sy0
  have hZ := pt_dbound (thL0 L) sz0
  have hR1 := pt_dbound (thL0 L) (R.le_of_le_of_eqv sr0 (R.eqv_symm hsq1))
  have hR2 := pt_dbound (thL0 L) (R.le_of_le_of_eqv sr'0 (R.eqv_symm hsq2))
  have hrat := theta_rat P Qn hR1 hR2
  have c1 : Eqv (dLim _ h1) (dLim _ hY) := dLim_congr _ _ fun n => eqv_refl _
  have c2 : Eqv (dLim _ h2) (dLim _ hZ) := dLim_congr _ _ fun n => eqv_refl _
  -- closeness of the squares
  have hD1 := R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl (y * y))
    (R.neg_respects hsq1))) (th_hD1 L k ay ar hρ)
  have hD2 := R.le_of_eqv_of_le (R.abs_respects (R.add_respects hsq2 (R.eqv_refl (-(z * z)))))
    (th_hD2 L k hzy hrr az ar' hρ)
  have d1 := psi_close hY hR1 sy1 (R.le_of_eqv_of_le (R.abs_respects hsq1) sr1) hD1
  have d2 := psi_close hR2 hZ (R.le_of_eqv_of_le (R.abs_respects hsq2) sr'1) sz1 hD2
  -- assemble
  refine R.le_of_eqv_of_le (norm_respects (add_respects (mul_respects (eqv_refl _) (add_respects
    (eqv_refl _) (add_respects c1 c1))) (neg_respects (add_respects (eqv_refl _)
      (add_respects c2 c2))))) (R.le_trans (theta_err y _ _ _ _ _ hrat) ?_)
  exact th_sum21 (th_n1 L k hρ (norm_nonneg _) (th_T (dLim_bd hY)))
    (th_n2 L k ar (norm_nonneg _) d1) (th_n3 L k d2)

end Cx

end TDLean.Constructive
