/-
  TDLean.Constructive.CxArgSeg -- **the argument along a path**, toward Backlund's bound.

  * **The half-plane lemma**: if `Re(u γ(t)) ≥ 1/(e+1)` along `[a, b]` for a fixed `u`, then
    `∫ₐᵇ γ'/γ = log(u γ(b)) − log(u γ(a))` (`Cx.arg_half`), so the change of argument
    `Im ∫ γ'/γ` is at most `π` in absolute value (`Cx.arg_half_im`). No chain rule: for every
    partition point `s`, `exp ∫ₐˢ γ'/γ = γ(s)/γ(a)` makes `∫ₐˢ γ'/γ − (log uγ(s) − log uγ(a))` an integer
    multiple of `2πi`, and it moves by less than `1` between neighbouring points (`Cx.int_close`).
  * **The partition lemma**: `K` such pieces give `|Im ∫ₐᵇ γ'/γ| ≤ K π` (`Cx.arg_partition`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJensen
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem zl1 (I L0 L1 : Cx) : Eqv ((I + -(L1 + -L0)) + L1) (I + L0) :=
  ⟨RE.eqv [I.re, I.im, L1.re, L1.im, L0.re, L0.im]
    (e1 := (.add (.add (.var 0) (.neg (.add (.var 2) (.neg (.var 4))))) (.var 2)))
    (e2 := (.add (.var 0) (.var 4))) fun v => by qringc,
  RE.eqv [I.re, I.im, L1.re, L1.im, L0.re, L0.im]
    (e1 := (.add (.add (.var 1) (.neg (.add (.var 3) (.neg (.var 5))))) (.var 3)))
    (e2 := (.add (.var 1) (.var 5))) fun v => by qringc⟩

theorem zl2 (E u g : Cx) : Eqv (E * (u * g)) (u * (E * g)) :=
  ⟨RE.eqv [E.re, E.im, u.re, u.im, g.re, g.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
    (e2 := (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))) (.neg (.mul (.var 3) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))) fun v => by qringc,
  RE.eqv [E.re, E.im, u.re, u.im, g.re, g.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
    (e2 := (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.mul (.var 3) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))) fun v => by qringc⟩

theorem zl3 (I1 I0 L1 L1' L0 : Cx) : Eqv ((I1 + -(L1' + -L0)) + -(I0 + -(L1 + -L0))) ((I1 + -I0) + -(L1' + -L1)) :=
  ⟨RE.eqv [I1.re, I1.im, L1'.re, L1'.im, L0.re, L0.im, I0.re, I0.im, L1.re, L1.im]
    (e1 := (.add (.add (.var 0) (.neg (.add (.var 2) (.neg (.var 4))))) (.neg (.add (.var 6) (.neg (.add (.var 8) (.neg (.var 4))))))))
    (e2 := (.add (.add (.var 0) (.neg (.var 6))) (.neg (.add (.var 2) (.neg (.var 8)))))) fun v => by qringc,
  RE.eqv [I1.re, I1.im, L1'.re, L1'.im, L0.re, L0.im, I0.re, I0.im, L1.re, L1.im]
    (e1 := (.add (.add (.var 1) (.neg (.add (.var 3) (.neg (.var 5))))) (.neg (.add (.var 7) (.neg (.add (.var 9) (.neg (.var 5))))))))
    (e2 := (.add (.add (.var 1) (.neg (.var 7))) (.neg (.add (.var 3) (.neg (.var 9)))))) fun v => by qringc⟩

theorem zl4 (u x y : Cx) : Eqv (u * x + -(u * y)) (u * (x + -y)) :=
  ⟨RE.eqv [u.re, u.im, x.re, x.im, y.re, y.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))
    (e2 := (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5))))))) fun v => by qringc,
  RE.eqv [u.re, u.im, x.re, x.im, y.re, y.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))
    (e2 := (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4)))))) fun v => by qringc⟩

theorem HasDerivI.sub {γ γ' : R → Cx} {a b : Q} {ω : Nat → Nat} (h : HasDerivI γ γ' a b ω) {a' b' : Q}
    (h1 : Q.Le a a') (h2 : Q.Le b' b) : HasDerivI γ γ' a' b' ω :=
  fun k t t' hat htt htb hΔ => h k t t' (Q.le_trans h1 hat) htt (Q.le_trans htb h2) hΔ

def apart_ld {e S : Nat} {z : Cx} (hz : LD e S z) {w : Cx} (h : Eqv z w) : Apart0 w :=
  ⟨(apart_of_re hz.1).k, R.le_trans (apart_of_re hz.1).bound (R.le_of_eqv (norm_respects h))⟩

/-- `exp Z = 1` for `Z = I − (L₁ − L₀)` from `e^I γ(a) = γ(s)`, `e^{L₁} = uγ(s)`, `e^{L₀} = uγ(a)`. -/
theorem exp_Z_one {I L0 L1 u ga gs : Cx} {e S : Nat} (hz : LD e S (u * gs)) (hI : Eqv (exp I * ga) gs)
    (e1 : Eqv (exp L1) (u * gs)) (e0 : Eqv (exp L0) (u * ga)) : Eqv (exp (I + -(L1 + -L0))) (ofR (R.ofQ 1)) := by
  refine cancel_apart (P := exp L1) (apart_ld hz (eqv_symm e1)) ?_
  refine eqv_trans (eqv_symm (exp_add _ _)) (eqv_trans (exp_respects (zl1 _ _ _)) (eqv_trans (exp_add _ _) ?_))
  exact eqv_trans (mul_respects (eqv_refl _) e0) (eqv_trans (zl2 _ _ _) (eqv_trans (mul_respects (eqv_refl _) hI)
    (eqv_symm e1)))

/-- **An integer chain**: `Z₀ = 0`, each `Z_{k+1}` in `2πiℤ`, neighbours within `1` ⇒ `Z_{N+1} = 0`. -/
theorem int_chain {Z : Nat → Cx} (h0 : Eqv (Z 0) (ofR (R.ofQ 0)))
    {N : Nat} (hint : ∀ k, k ≤ N → ∃ n : Int, Eqv (Z (k + 1)) (c2pi * ofR (R.ofQ (ofInt n))))
    (hstep : ∀ k, k ≤ N → R.Le (norm (Z (k + 1) + -Z k)) (R.ofQ 1)) :
    ∀ k, k ≤ N + 1 → Eqv (Z k) (ofR (R.ofQ 0))
  | 0, _ => h0
  | k + 1, hk => by
    have ih := int_chain h0 hint hstep k (by omega)
    obtain ⟨n, hn⟩ := hint k (by omega)
    have hz : Eqv (ofR (R.ofQ 0)) (c2pi * ofR (R.ofQ (ofInt ((0 : Nat) : Int)))) := c2pi_zero
    have e := int_close (R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm hn)
      (neg_respects (eqv_symm (eqv_trans ih hz))))) (hstep k (by omega)))
    subst e
    exact eqv_trans hn (eqv_symm hz)

/-- `2C·X ≤ 1/4` for `X ≤ 1/(W+1)`, `W ≥ 8C + 3`. -/
theorem q_step {C W : Nat} {X : Q} (hX0 : Q.Le 0 X) (hX : Q.Le X (invSucc W)) (hW : 8 * C + 3 ≤ W) :
    Q.Le (mq C * X + mq C * X) (invSucc 3) :=
  R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq C * X + mq C * X))
    (e2 := .mul (.const (mq (2 * C))) (.const X)) fun v => by qringc)) (R.le_trans (R.mul_le_mul_left'
      (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (R.ofQ_le hX) (R.ofQ_le (invSucc_anti (show 8 * C + 3 ≤ W from hW)))))
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (2 * C))) (.const (invSucc (8 * C + 3))))
      (e2 := .const (ofInt ((2 * C : Nat) : Int) * invSucc (8 * C + 3))) fun _ => Q.eqv_refl _))
      (R.ofQ_le (ofInt_mul_invSucc_le (by omega))))))

theorem pΔ_le_W {a b : Q} {M : Nat} (hab : Q.Le a b) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (W : Nat) :
    Q.Le (pΔ a b (2 * M * (W + 1))) (invSucc W) := by
  have h1 : R.Le (R.ofQ (b + -a)) (R.ofQ (mq (2 * M))) :=
    R.le_trans (R.le_of_eqv (ofQ_sub _ _)) (R.le_trans (R.add_le_add (R.le_trans (R.le_abs_self' _) (R.abs_ofQ_le hb))
      (R.le_trans (R.neg_le_abs _) (R.abs_ofQ_le ha))) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq M)) (.const (mq M)))
        (e2 := .const (mq (2 * M))) fun v => by qringc)))
  refine R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (pΔ a b (2 * M * (W + 1))))
    (e2 := .mul (.const (b + -a)) (.const (invSucc (2 * M * (W + 1))))) fun _ => Q.eqv_refl _))
    (R.le_trans (R.mul_le_mul_nonneg h1 (R.ofQ_le (invSucc_nonneg _))) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (2 * M))) (.const (invSucc (2 * M * (W + 1)))))
      (e2 := .const (ofInt ((2 * M : Nat) : Int) * invSucc (2 * M * (W + 1)))) fun _ => Q.eqv_refl _))
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))))))

theorem abs_pt_step {a b : Q} (hab : Q.Le a b) {N k : Nat} (hk : k ≤ N) :
    Q.Eqv (Q.abs (ptk a b N (k + 1) - ptk a b N k)) (pΔ a b N) :=
  Q.eqv_trans (Q.abs_respects (pt_step hk)) (Q.abs_of_nonneg (pΔ_nonneg hab N))

theorem abs_pt_one {a b : Q} (hab : Q.Le a b) (N : Nat) : Q.Eqv (Q.abs (ptk a b N 1 - a)) (pΔ a b N) :=
  Q.eqv_trans (Q.abs_respects (Q.eqv_trans (Q.add_respects (Q.eqv_refl _) (Q.neg_respects (Q.eqv_symm (pt_zero a b N))))
    (pt_step (Nat.zero_le N)))) (Q.abs_of_nonneg (pΔ_nonneg hab N))

theorem abs_pt_zero (a b : Q) (N : Nat) : Q.Eqv (Q.abs (ptk a b N 0 - a)) 0 :=
  Q.eqv_trans (Q.abs_respects (Q.eqv_trans (Q.add_respects (pt_zero a b N) (Q.eqv_refl _))
    (show Q.Eqv (a + -a) 0 by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.natCast_mul]; iring))) (Q.eqv_refl _)

theorem q_quarter : Q.Le ((invSucc 3 + invSucc 3) + invSucc 1) 1 := by unfold Q.Le invSucc; decide

/-- **The half-plane lemma**: if `Re(u γ) ≥ 1/(e+1)` along `[a, b]`, then
  `∫ₐᵇ γ'/γ = log(u γ(b)) − log(u γ(a))`. -/
theorem arg_half {γ γ' : R → Cx} {M : Nat} {ωd ωg ωγ : Nat → Nat} {c B B' : Nat} {a b : Q}
    (hd : HasDerivI γ γ' a b ωd) (hγe : ∀ x y, R.Eqv x y → Eqv (γ x) (γ y))
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (γ t)))
    (hB : ∀ t, R.Le (norm (γ t)) (R.ofQ (mq B))) (hB' : ∀ t, R.Le (norm (γ' t)) (R.ofQ (mq B')))
    (hgu : UCI (fun t => γ' t * inv (γ t) ⟨c, hlow t⟩) M ωg)
    (hge : ∀ x y, R.Eqv x y → Eqv (γ' x * inv (γ x) ⟨c, hlow x⟩) (γ' y * inv (γ y) ⟨c, hlow y⟩))
    (hab : Q.Lt a b) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hM : 1 ≤ M)
    {u : Cx} {e S U : Nat} (hU : R.Le (norm u) (R.ofQ (mq U)))
    (hLD : ∀ t : Q, Q.Le a t → Q.Le t b → LD e S (u * γ (R.ofQ t))) (hγu : UCI γ M ωγ) :
    Eqv (intI _ hgu ha hb)
      (lgD e S _ (hLD b (Q.le_of_lt hab) (Q.le_refl b)) + -lgD e S _ (hLD a (Q.le_refl a) (Q.le_of_lt hab))) := by
  have hab' := Q.le_of_lt hab
  obtain ⟨W, hW⟩ : ∃ W, W = ωγ (2 * (lgK e S * U)) + (8 * elC c B' + 3) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * M * (W + 1) := ⟨_, rfl⟩
  have hΔ : Q.Le (pΔ a b N) (invSucc W) := by rw [hN]; exact pΔ_le_W hab' ha hb W
  have hW8 : 8 * elC c B' + 3 ≤ W := by omega
  have hWγ : ωγ (2 * (lgK e S * U)) ≤ W := by omega
  have hC0 : Q.Le 0 (mq (elC c B')) := ofInt_nonneg _
  have hg : ∀ y, R.Le (R.abs y) (R.ofQ (mq M)) →
      R.Le (norm (γ' y * inv (γ y) ⟨c, hlow y⟩)) (R.ofQ (mq (elC c B'))) := fun y _ => lg_bd hlow hB' y
  have hL0 := hLD a (Q.le_refl a) hab'
  have h0 : Eqv (intI _ hgu ha (pt_abs hab' ha hb N 0) + -(lgD e S _ (hLD _ (pt_ge hab' N 0) (pt_le hab' N 0)) +
      -lgD e S _ hL0)) (ofR (R.ofQ 0)) := by
    have hI := intI_bound hgu ha (pt_abs hab' ha hb N 0) hC0 hg
    have hI0 : Eqv (intI _ hgu ha (pt_abs hab' ha hb N 0)) (ofR (R.ofQ 0)) :=
      eqv_zero_of_norm (R.le_trans hI (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (Q.add_respects
        (Q.mul_respects (Q.eqv_refl _) (abs_pt_zero a b N)) (Q.mul_respects (Q.eqv_refl _) (abs_pt_zero a b N))))
        (RE.eqv [] (e1 := .const (mq (elC c B') * 0 + mq (elC c B') * 0)) (e2 := .const 0) fun v => by qringc))))
    have hLe := lg_resp (hLD _ (pt_ge hab' N 0) (pt_le hab' N 0)) hL0
      (mul_respects (eqv_refl u) (hγe _ _ (R.ofQ_eqv (pt_zero a b N))))
    exact eqv_trans (add_respects hI0 (neg_respects (eqv_trans (add_respects hLe (eqv_refl _)) (sub_self_zero _))))
      (sub_self_zero _)
  have hint : ∀ k, k ≤ N → ∃ n : Int, Eqv (intI _ hgu ha (pt_abs hab' ha hb N (k + 1)) +
      -(lgD e S _ (hLD _ (pt_ge hab' N (k + 1)) (pt_le hab' N (k + 1))) + -lgD e S _ hL0))
      (c2pi * ofR (R.ofQ (ofInt n))) := fun k hk => by
    have has : Q.Lt a (ptk a b N (k + 1)) := Q.lt_of_le_of_lt (pt_ge hab' N k) (pt_lt hab hk)
    have el := exp_logderiv (hd.sub (Q.le_refl a) (pt_le hab' N (k + 1))) hγe hlow hB hB' hgu hge has ha
      (pt_abs hab' ha hb N (k + 1)) hM
    exact exp_one_int (exp_Z_one (hLD _ (pt_ge hab' N (k + 1)) (pt_le hab' N (k + 1))) el (Cx.exp_log _ _)
      (Cx.exp_log _ _))
  have hL : ∀ k, k ≤ N → R.Le (norm (lgD e S _ (hLD _ (pt_ge hab' N (k + 1)) (pt_le hab' N (k + 1))) +
      -lgD e S _ (hLD _ (pt_ge hab' N k) (pt_le hab' N k)))) (R.ofQ (invSucc 1)) := fun k hk => by
    have hl := lg_lip (hLD _ (pt_ge hab' N k) (pt_le hab' N k)) (hLD _ (pt_ge hab' N (k + 1)) (pt_le hab' N (k + 1)))
    have hsm : R.Le (R.abs (R.ofQ (ptk a b N (k + 1)) + -R.ofQ (ptk a b N k)))
        (R.ofQ (invSucc (ωγ (2 * (lgK e S * U))))) :=
      R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (R.eqv_symm (ofQ_sub _ _))) (R.abs_ofQ_eqv _)))
        (R.ofQ_le (Q.le_of_eqv_of_le (Q.eqv_symm (abs_pt_step hab' hk)) (Q.le_trans hΔ (invSucc_anti hWγ))))
    have hγd := hγu (2 * (lgK e S * U)) (R.ofQ (ptk a b N (k + 1))) (R.ofQ (ptk a b N k))
      (R.abs_ofQ_le (pt_abs hab' ha hb N (k + 1))) (R.abs_ofQ_le (pt_abs hab' ha hb N k)) hsm
    refine R.le_trans hl (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_trans (R.le_of_eqv (norm_respects (zl4 _ _ _))) (R.le_trans (norm_mul_le _ _)
        (rmul_le2 hU hγd (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))))) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (lgK e S)))
      (.mul (.const (mq U)) (.const (invSucc (2 * (lgK e S * U))))))
      (e2 := .const (ofInt ((lgK e S * U : Nat) : Int) * invSucc (2 * (lgK e S * U)))) fun v => by qringc))
      (R.ofQ_le (ofInt_mul_invSucc_le (by omega)))
  have hI : ∀ k, k ≤ N → R.Le (norm (intI _ hgu ha (pt_abs hab' ha hb N (k + 1)) +
      -intI _ hgu ha (pt_abs hab' ha hb N k))) (R.ofQ (invSucc 3 + invSucc 3)) := fun k hk => by
    match k, hk with
    | 0, _ =>
      have b1 := intI_bound hgu ha (pt_abs hab' ha hb N 1) hC0 hg
      have b0 := intI_bound hgu ha (pt_abs hab' ha hb N 0) hC0 hg
      have q1 := q_step (Q.abs_nonneg _) (Q.le_of_eqv_of_le (Q.eqv_symm (abs_pt_one hab' N)) hΔ) hW8
      have q0 := q_step (Q.abs_nonneg _) (Q.le_of_eqv_of_le (Q.eqv_symm (abs_pt_zero a b N)) (invSucc_nonneg W)) hW8
      exact R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans b1 (R.ofQ_le q1))
        (R.le_trans (R.le_of_eqv (norm_neg _)) (R.le_trans b0 (R.ofQ_le q0)))) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (invSucc 3)) (.const (invSucc 3))) (e2 := .const (invSucc 3 + invSucc 3)) fun _ => Q.eqv_refl _)))
    | k' + 1, hk =>
      have h0k : Q.Lt a (ptk a b N (k' + 1)) := Q.lt_of_le_of_lt (pt_ge hab' N k') (pt_lt hab (by omega))
      have sp := intI_split hgu hge ha (pt_abs hab' ha hb N (k' + 1)) (pt_abs hab' ha hb N (k' + 2)) h0k (pt_lt hab hk)
      have bJ := intI_bound hgu (pt_abs hab' ha hb N (k' + 1)) (pt_abs hab' ha hb N (k' + 2)) hC0 hg
      have qJ := q_step (Q.abs_nonneg _) (Q.le_of_eqv_of_le (Q.eqv_symm (abs_pt_step hab' hk)) hΔ) hW8
      exact R.le_trans (R.le_of_eqv (norm_respects (eqv_trans (add_respects sp (eqv_refl _)) (add_sub_cancel_left _ _))))
        (R.le_trans bJ (R.le_trans (R.ofQ_le qJ) (R.ofQ_le (Q.le_add_of_nonneg_right (invSucc_nonneg 3)))))
  have hstep : ∀ k, k ≤ N → R.Le (norm ((intI _ hgu ha (pt_abs hab' ha hb N (k + 1)) +
      -(lgD e S _ (hLD _ (pt_ge hab' N (k + 1)) (pt_le hab' N (k + 1))) + -lgD e S _ hL0)) +
      -(intI _ hgu ha (pt_abs hab' ha hb N k) + -(lgD e S _ (hLD _ (pt_ge hab' N k) (pt_le hab' N k)) +
        -lgD e S _ hL0)))) (R.ofQ 1) := fun k hk =>
    R.le_trans (R.le_of_eqv (norm_respects (zl3 _ _ _ _ _))) (R.le_trans (norm_add_le _ _) (R.le_trans
      (R.add_le_add (hI k hk) (R.le_trans (R.le_of_eqv (norm_neg _)) (hL k hk))) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (invSucc 3 + invSucc 3)) (.const (invSucc 1))) (e2 := .const ((invSucc 3 + invSucc 3) + invSucc 1))
          fun _ => Q.eqv_refl _)) (R.ofQ_le q_quarter))))
  have hZ := int_chain (Z := fun k => intI _ hgu ha (pt_abs hab' ha hb N k) +
    -(lgD e S _ (hLD _ (pt_ge hab' N k) (pt_le hab' N k)) + -lgD e S _ hL0)) h0 hint hstep (N + 1) (Nat.le_refl _)
  have eI := intI_endpoints hgu hgu hge (Q.eqv_refl a) (pt_last a b N) ha (pt_abs hab' ha hb N (N + 1)) ha hb
  have eL := lg_resp (hLD _ (pt_ge hab' N (N + 1)) (pt_le hab' N (N + 1))) (hLD b hab' (Q.le_refl b))
    (mul_respects (eqv_refl u) (hγe _ _ (R.ofQ_eqv (pt_last a b N))))
  exact eqv_trans (eqv_symm eI) (eqv_trans (add_sub_cancel'' _ _) (eqv_trans (add_respects hZ (eqv_refl _))
    (eqv_trans (pi1 _) (add_respects eL (eqv_refl _)))))

/-- **The change of argument on a half-plane piece is at most `π`.** -/
theorem arg_half_im {γ γ' : R → Cx} {M : Nat} {ωd ωg ωγ : Nat → Nat} {c B B' : Nat} {a b : Q}
    (hd : HasDerivI γ γ' a b ωd) (hγe : ∀ x y, R.Eqv x y → Eqv (γ x) (γ y))
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (γ t)))
    (hB : ∀ t, R.Le (norm (γ t)) (R.ofQ (mq B))) (hB' : ∀ t, R.Le (norm (γ' t)) (R.ofQ (mq B')))
    (hgu : UCI (fun t => γ' t * inv (γ t) ⟨c, hlow t⟩) M ωg)
    (hge : ∀ x y, R.Eqv x y → Eqv (γ' x * inv (γ x) ⟨c, hlow x⟩) (γ' y * inv (γ y) ⟨c, hlow y⟩))
    (hab : Q.Lt a b) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hM : 1 ≤ M)
    {u : Cx} {e S U : Nat} (hU : R.Le (norm u) (R.ofQ (mq U)))
    (hLD : ∀ t : Q, Q.Le a t → Q.Le t b → LD e S (u * γ (R.ofQ t))) (hγu : UCI γ M ωγ) :
    R.Le (R.abs (intI _ hgu ha hb).im) (R.piHalf + R.piHalf) :=
  R.le_trans (R.le_of_eqv (R.abs_respects (arg_half hd hγe hlow hB hB' hgu hge hab ha hb hM hU hLD hγu).2))
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.abs_arctan_le_piHalf _)
      (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.abs_arctan_le_piHalf _))))

theorem mono_of_succ {t : Nat → Q} (ht : ∀ i, Q.Lt (t i) (t (i + 1))) : ∀ i d, Q.Le (t i) (t (i + d))
  | _, 0 => Q.le_refl _
  | i, d + 1 => Q.le_trans (mono_of_succ ht i d) (Q.le_of_lt (ht (i + d)))

/-- **The partition lemma**: `K + 1` half-plane pieces give `|Im ∫ γ'/γ| ≤ (K+1)π`. -/
theorem arg_partition {γ γ' : R → Cx} {M : Nat} {ωd ωg ωγ : Nat → Nat} {c B B' : Nat} {t : Nat → Q}
    (ht : ∀ i, Q.Lt (t i) (t (i + 1))) (htM : ∀ i, Q.Le (Q.abs (t i)) (mq M))
    (hd : ∀ i, HasDerivI γ γ' (t i) (t (i + 1)) ωd) (hγe : ∀ x y, R.Eqv x y → Eqv (γ x) (γ y))
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (γ t)))
    (hB : ∀ t, R.Le (norm (γ t)) (R.ofQ (mq B))) (hB' : ∀ t, R.Le (norm (γ' t)) (R.ofQ (mq B')))
    (hgu : UCI (fun t => γ' t * inv (γ t) ⟨c, hlow t⟩) M ωg)
    (hge : ∀ x y, R.Eqv x y → Eqv (γ' x * inv (γ x) ⟨c, hlow x⟩) (γ' y * inv (γ y) ⟨c, hlow y⟩))
    (hM : 1 ≤ M) {u : Nat → Cx} {e S U : Nat → Nat} (hU : ∀ i, R.Le (norm (u i)) (R.ofQ (mq (U i))))
    (hLD : ∀ i (s : Q), Q.Le (t i) s → Q.Le s (t (i + 1)) → LD (e i) (S i) (u i * γ (R.ofQ s))) (hγu : UCI γ M ωγ) :
    ∀ K, R.Le (R.abs (intI _ hgu (htM 0) (htM (K + 1))).im) (R.ofQ (mq (K + 1)) * (R.piHalf + R.piHalf))
  | 0 => R.le_trans (arg_half_im (hd 0) hγe hlow hB hB' hgu hge (ht 0) (htM 0) (htM 1) hM (hU 0) (hLD 0) hγu)
      (R.le_of_eqv (RE.eqv [R.piHalf + R.piHalf] (e1 := .var 0) (e2 := .mul (.const (mq (0 + 1))) (.var 0))
        fun v => by qringc))
  | K + 1 => by
    have ih := arg_partition ht htM hd hγe hlow hB hB' hgu hge hM hU hLD hγu K
    have h0 : Q.Lt (t 0) (t (K + 1)) := Q.lt_of_le_of_lt (by have h := mono_of_succ ht 0 K; rwa [Nat.zero_add] at h) (ht K)
    have sp := intI_split hgu hge (htM 0) (htM (K + 1)) (htM (K + 2)) h0 (ht (K + 1))
    have hp := arg_half_im (hd (K + 1)) hγe hlow hB hB' hgu hge (ht (K + 1)) (htM (K + 1)) (htM (K + 2)) hM
      (hU (K + 1)) (hLD (K + 1)) hγu
    refine R.le_trans (R.le_of_eqv (R.abs_respects sp.2)) (R.le_trans (R.abs_add_le _ _)
      (R.le_trans (R.add_le_add ih hp) (R.le_of_eqv ?_)))
    exact RE.eqv [R.piHalf + R.piHalf] (e1 := .add (.mul (.const (mq (K + 1))) (.var 0)) (.var 0))
      (e2 := .mul (.const (mq (K + 1 + 1))) (.var 0)) fun v => by qringc

end Cx

end TDLean.Constructive
