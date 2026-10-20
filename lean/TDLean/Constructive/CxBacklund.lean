/-
  TDLean.Constructive.CxBacklund -- **Backlund's argument bound, constructive form**.

  * products and inverses of uniformly continuous paths (`Cx.uci_mul`, `Cx.uci_inv`);
  * **one piece** (`Cx.piece_arg`): for `F` with a derivative on a rectangle, `|F| ≥ 1/(c+1)` on its bottom
    side, and a monic `p` with `‖F − ηp‖ ≤ 1/(8(K+1)(c+1))` there (`η = 1/(K+1)`), the argument of `F` along
    the side changes by at most `(deg p + 1) π`: `(K+1) F/p` stays in `Re ≥ 1/2` (`Cx.arg_ratio_im`), the
    roots of `p` stay away from the side (`Cx.root_sep`), and `Cx.poly_arg`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxArgPoly

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem bk1 (u F I e P : Cx) : Eqv (u * (F * I) + -ofR (R.ofQ 1)) (u * ((F + -(e * P)) * I) + ((u * e) * (P * I) + -ofR (R.ofQ 1))) :=
  ⟨RE.eqv [u.re, u.im, F.re, F.im, I.re, I.im, e.re, e.im, P.re, P.im]
    (e1 := (.add (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.neg (.const 1))))
    (e2 := (.add (.add (.mul (.var 0) (.add (.mul (.add (.var 2) (.neg (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))))) (.var 4)) (.neg (.mul (.add (.var 3) (.neg (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.add (.var 2) (.neg (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))))) (.var 5)) (.mul (.add (.var 3) (.neg (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))) (.var 4)))))) (.add (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.var 9) (.var 5))))) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4)))))) (.neg (.const 1))))) fun v => by qringc,
  RE.eqv [u.re, u.im, F.re, F.im, I.re, I.im, e.re, e.im, P.re, P.im]
    (e1 := (.add (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.neg (.const 0))))
    (e2 := (.add (.add (.mul (.var 0) (.add (.mul (.add (.var 2) (.neg (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))))) (.var 5)) (.mul (.add (.var 3) (.neg (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))) (.var 4)))) (.mul (.var 1) (.add (.mul (.add (.var 2) (.neg (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))))) (.var 4)) (.neg (.mul (.add (.var 3) (.neg (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))) (.var 5)))))) (.add (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4)))) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.var 9) (.var 5)))))) (.neg (.const 0))))) fun v => by qringc⟩

theorem bk2 (X : Cx) : Eqv X (ofR (R.ofQ 1) + (X + -ofR (R.ofQ 1))) :=
  ⟨RE.eqv [X.re, X.im]
    (e1 := (.var 0))
    (e2 := (.add (.const 1) (.add (.var 0) (.neg (.const 1))))) fun v => by qringc,
  RE.eqv [X.re, X.im]
    (e1 := (.var 1))
    (e2 := (.add (.const 0) (.add (.var 1) (.neg (.const 0))))) fun v => by qringc⟩

theorem bk3 (A B : Cx) : Eqv A ((A + -B) + B) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im]
    (e1 := (.var 0))
    (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.var 2))) fun v => by qringc,
  RE.eqv [A.re, A.im, B.re, B.im]
    (e1 := (.var 1))
    (e2 := (.add (.add (.var 1) (.neg (.var 3))) (.var 3))) fun v => by qringc⟩

/-! ## Paths -/

theorem uci_mul {f g : R → Cx} {M : Nat} {ω1 ω2 : Nat → Nat} {B1 B2 : Nat}
    (h1 : UCI f M ω1) (h2 : UCI g M ω2) (hB1 : ∀ t, R.Le (norm (f t)) (R.ofQ (mq B1)))
    (hB2 : ∀ t, R.Le (norm (g t)) (R.ofQ (mq B2))) :
    UCI (fun t => f t * g t) M (fun k => ω1 (B2 * (2 * k + 1 + 1)) + ω2 (B1 * (2 * k + 1 + 1))) := by
  intro k s t hs ht hst
  have e1 := h1 _ s t hs ht (R.le_trans hst (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))))
  have e2 := h2 _ s t hs ht (R.le_trans hst (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))
  have T1 := R.le_trans (norm_mul_le_of e1) (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg _)
    (hB2 s)) (R.ofQ_le (Q.le_trans (Q.le_of_eqv (Q.mul_comm _ _))
      (ofInt_mul_invSucc_le (Nat.le_succ _)))))
  have T2 := R.le_trans (norm_mul_le_of (hB1 t)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
    e2) (R.le_of_eqv_of_le (RE.eqv [] (e1 := .mul (.const (mq B1))
      (.const (invSucc (B1 * (2 * k + 1 + 1))))) (e2 := .const (ofInt ((B1 : Nat) : Int) *
        invSucc (B1 * (2 * k + 1 + 1)))) fun _ => Q.eqv_refl _)
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))
  exact R.le_of_eqv_of_le (norm_respects (uci_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add T1 T2) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_of_eqv
      (invSucc_double k))))))

theorem uci_inv {f : R → Cx} {M : Nat} {ω : Nat → Nat} {c : Nat} (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (f t)))
    (hf : UCI f M ω) :
    UCI (fun t => inv (f t) ⟨c, hlow t⟩) M (fun k => ω ((2 * (c + 1)) * (2 * (c + 1)) * (k + 1))) := by
  intro k s t hs ht hst
  have e := hf _ s t hs ht hst
  have i1 := norm_inv_le (f s) ⟨c, hlow s⟩
  have i2 := norm_inv_le (f t) ⟨c, hlow t⟩
  refine R.le_trans (R.le_of_eqv (norm_respects (inv_sub _ _ _ _))) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (rmul_le2 (R.le_trans (norm_mul_le _ _) (rmul_le2 i1 i2 (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))
      (R.le_trans (R.le_of_eqv (norm_sub_comm _ _)) e) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _)))
      (norm_nonneg _)) ?_))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const (mq (2 * (c + 1)))) (.const (mq (2 * (c + 1)))))
    (.const (invSucc ((2 * (c + 1)) * (2 * (c + 1)) * (k + 1)))))
    (e2 := .const (ofInt (((2 * (c + 1)) * (2 * (c + 1)) : Nat) : Int) * invSucc ((2 * (c + 1)) * (2 * (c + 1)) * (k + 1))))
    fun v => by qringc)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))

/-- The `F'/F` integrand along the bottom side is uniformly continuous, the modulus as data. -/
def sideU {r : Rct} {F F' : Cx → Cx} (hF : HoloR r F F') {c : Nat}
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (F (hp r.y1 r.x1 r.x2 t)))) (M : Nat) :
    {ω : Nat → Nat // UCI (fun t => F' (hp r.y1 r.x1 r.x2 t) * inv (F (hp r.y1 r.x1 r.x2 t)) ⟨c, hlow t⟩) M ω} :=
  ⟨_, uci_mul (hp_uci hF.uF' (Q.le_refl _) (Q.le_of_lt r.hy) M) (uci_inv hlow (hp_uci hF.uF (Q.le_refl _) (Q.le_of_lt r.hy) M))
    (B2 := 2 * (c + 1)) (fun t => hF.bF' _ (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t)) (fun t => inv_bdK ⟨c, hlow t⟩ rfl)⟩

theorem neg_abs_le (w : R) : R.Le (-R.abs w) w :=
  R.le_trans (R.neg_le_neg (R.neg_le_abs w)) (R.le_of_eqv (RE.eqv [w] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
    fun v => by qringc))

/-- `Re X ≥ 1/2`, `‖X‖ ≤ 2` from `‖X − 1‖ ≤ 1/2`. -/
theorem ld_of_near_one {X : Cx} (h : R.Le (norm (X + -ofR (R.ofQ 1))) (R.ofQ (invSucc 1))) : LD 1 2 X := by
  have hr : R.Le (-norm (X + -ofR (R.ofQ 1))) (X + -ofR (R.ofQ 1)).re :=
    R.le_trans (R.neg_le_neg (abs_re_le _)) (neg_abs_le _)
  refine ⟨R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .add (.const 1) (.neg (.const (invSucc 1))))
    fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) (R.le_trans (R.add_le_add (R.le_refl _)
        (R.le_trans (R.neg_le_neg h) hr)) (R.le_of_eqv (RE.eqv [X.re] (e1 := .add (.const 1) (.add (.var 0) (.neg (.const 1))))
          (e2 := .var 0) fun v => by qringc))), ?_⟩
  exact R.le_trans (R.le_of_eqv (norm_respects (bk2 X))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add one_le_mq1 h)
    (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_le_one 1))) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq 1)) (.const 1)) (e2 := .const (mq 2)) fun v => by first | qr2 | qringc)))))

/-- **One piece of Backlund's bound.** -/
theorem piece_arg {r : Rct} {F F' : Cx → Cx} (hF : HoloR r F F') {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
    {c : Nat} (hlowF : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (F (hp r.y1 r.x1 r.x2 t))))
    {p : List Cx} {m K : Nat} (hlen : p.length = m + 2) (hlead : Eqv (pcoef p (m + 1)) (ofR (R.ofQ 1)))
    (hap : ∀ t, R.Le (norm (F (hp r.y1 r.x1 r.x2 t) + -(ofR (R.ofQ (invSucc K)) * peval p (hp r.y1 r.x1 r.x2 t))))
      (R.ofQ (invSucc (2 * ((K + 1) * (2 * (2 * c + 1 + 1))))))) :
    R.Le (R.abs (intI _ (sideU hF hlowF M).2 hM.x1 hM.x2).im) (R.ofQ (mq (m + 2)) * (R.piHalf + R.piHalf)) := by
  have h1 := Q.le_refl r.y1
  have h2 := Q.le_of_lt r.hy
  have P := polyHolo p hM
  have hηle : R.Le (norm (ofR (R.ofQ (invSucc K)))) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg K))))) (R.ofQ_le (invSucc_le_one K))
  -- a lower bound for `p` on the side
  have hlowP : ∀ t, R.Le (R.ofQ (invSucc (2 * c + 1))) (norm (peval p (hp r.y1 r.x1 r.x2 t))) := fun t => by
    have k1 : R.Le (norm (F (hp r.y1 r.x1 r.x2 t))) (norm (ofR (R.ofQ (invSucc K)) * peval p (hp r.y1 r.x1 r.x2 t)) +
        R.ofQ (invSucc (2 * ((K + 1) * (2 * (2 * c + 1 + 1)))))) :=
      R.le_trans (R.le_of_eqv (norm_respects (bk3 _ (ofR (R.ofQ (invSucc K)) * peval p (hp r.y1 r.x1 r.x2 t)))))
        (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (hap t) (R.le_refl _)) (R.le_of_eqv (RE.eqv
          [norm (ofR (R.ofQ (invSucc K)) * peval p (hp r.y1 r.x1 r.x2 t))]
          (e1 := .add (.const (invSucc (2 * ((K + 1) * (2 * (2 * c + 1 + 1)))))) (.var 0))
          (e2 := .add (.var 0) (.const (invSucc (2 * ((K + 1) * (2 * (2 * c + 1 + 1))))))) fun v => by qringc))))
    have k2 : R.Le (norm (ofR (R.ofQ (invSucc K)) * peval p (hp r.y1 r.x1 r.x2 t))) (norm (peval p (hp r.y1 r.x1 r.x2 t))) :=
      R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg hηle (norm_nonneg _)) (R.le_of_eqv (RE.eqv
        [norm (peval p (hp r.y1 r.x1 r.x2 t))] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc)))
    have hD : Q.Le (invSucc (2 * ((K + 1) * (2 * (2 * c + 1 + 1))))) (invSucc (2 * c + 1)) := invSucc_anti (by
      have : 1 ≤ (K + 1) * (2 * (2 * c + 1 + 1)) := Nat.le_trans (by omega : 1 ≤ 2 * (2 * c + 1 + 1))
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos K))
      have : 2 * c + 1 ≤ 2 * (2 * c + 1 + 1) := by omega
      exact Nat.le_trans this (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos K)) (Nat.le_mul_of_pos_left _ (by omega))))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * c + 1)))
      (e2 := .add (.const (invSucc c)) (.neg (.const (invSucc (2 * c + 1))))) fun v => by
        simp only [RE.ev]; exact Q.eqv_symm (Q.eqv_trans (Q.add_respects (Q.eqv_symm (invSucc_double c)) (Q.eqv_refl _))
          (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; ring))))
      (R.le_trans (R.add_le_add (R.le_trans (hlowF t) k1) (R.neg_le_neg (R.ofQ_le hD))) (R.le_trans (R.le_of_eqv (RE.eqv
        [norm (ofR (R.ofQ (invSucc K)) * peval p (hp r.y1 r.x1 r.x2 t))]
        (e1 := .add (.add (.var 0) (.const (invSucc (2 * ((K + 1) * (2 * (2 * c + 1 + 1))))))) (.neg (.const (invSucc (2 * ((K + 1) * (2 * (2 * c + 1 + 1))))))))
        (e2 := .var 0) fun v => by qringc)) k2))
  -- the roots of `p` stay away from the side
  have hd : ∀ z, z ∈ (pfactor (m + 1) p hlen hlead).1 → ∀ t,
      R.Le (R.ofQ (invSucc (sepK p m M (2 * c + 1)))) (norm (hp r.y1 r.x1 r.x2 t + -z)) := fun z hz t =>
    root_sep hM hlen hlead (pfactor_root hlen hlead hz) (hp_in r h1 h2 t) (hlowP t)
  have hBz : ∀ z, z ∈ (pfactor (m + 1) p hlen hlead).1 → ∀ t,
      R.Le (norm (hp r.y1 r.x1 r.x2 t + -z)) (R.ofQ (mq (2 * sepB p m M))) := fun z hz t =>
    pb_norm (root_box hM (root_bound hlen hlead (pfactor_root hlen hlead hz)) _ (hp_in r h1 h2 t))
  have hpa := poly_arg (M := M) r.hx hM.x1 hM.x2 hM1 hlen hlead hd hBz hlowP
  -- the ratio stays near `1`
  have hU : R.Le (norm (ofR (R.ofQ (mq (K + 1))))) (R.ofQ (mq (K + 1))) :=
    R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))))
  have hLD : ∀ s : Q, Q.Le r.x1 s → Q.Le s r.x2 → LD 1 2 (ofR (R.ofQ (mq (K + 1))) *
      (F (hp r.y1 r.x1 r.x2 (R.ofQ s)) * inv (peval p (hp r.y1 r.x1 r.x2 (R.ofQ s))) ⟨2 * c + 1, hlowP _⟩)) := fun s _ _ => by
    refine ld_of_near_one ?_
    have e1 := bk1 (ofR (R.ofQ (mq (K + 1)))) (F (hp r.y1 r.x1 r.x2 (R.ofQ s)))
      (inv (peval p (hp r.y1 r.x1 r.x2 (R.ofQ s))) ⟨2 * c + 1, hlowP _⟩) (ofR (R.ofQ (invSucc K))) (peval p (hp r.y1 r.x1 r.x2 (R.ofQ s)))
    have e2 : Eqv ((ofR (R.ofQ (mq (K + 1))) * ofR (R.ofQ (invSucc K))) * (peval p (hp r.y1 r.x1 r.x2 (R.ofQ s)) *
        inv (peval p (hp r.y1 r.x1 r.x2 (R.ofQ s))) ⟨2 * c + 1, hlowP _⟩) + -ofR (R.ofQ 1)) (ofR (R.ofQ 0)) :=
      eqv_trans (add_respects (mul_respects (eqv_trans (mul_comm _ _) (eta_k K)) (mul_inv _ _)) (eqv_refl _))
        (eqv_trans (add_respects (one_mul_eqv' _) (eqv_refl _)) (sub_self_zero _))
    have hI := inv_bdK (⟨2 * c + 1, hlowP (R.ofQ s)⟩ : Apart0 (peval p (hp r.y1 r.x1 r.x2 (R.ofQ s)))) rfl
    refine R.le_trans (R.le_of_eqv (norm_respects (eqv_trans e1 (eqv_trans (add_respects (eqv_refl _) e2) (pi6 _)))))
      (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hU (R.le_trans (norm_mul_le _ _) (rmul_le2 (hap _) hI
        (R.ofQ_le (invSucc_nonneg _)) (norm_nonneg _))) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) ?_))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (K + 1))) (.mul (.const (invSucc (2 * ((K + 1) *
      (2 * (2 * c + 1 + 1)))))) (.const (mq (2 * (2 * c + 1 + 1))))))
      (e2 := .const (ofInt (((K + 1) * (2 * (2 * c + 1 + 1)) : Nat) : Int) * invSucc (2 * ((K + 1) * (2 * (2 * c + 1 + 1))))))
      fun v => by qringc)) (R.ofQ_le (ofInt_mul_invSucc_le (by omega)))
  have hHu := uci_mul (B1 := hF.B) (B2 := 2 * (2 * c + 1 + 1)) (hp_uci hF.uF h1 h2 M) (uci_inv hlowP (hp_uci P.uF h1 h2 M))
    (fun t => hF.bF _ (hp_in r h1 h2 t)) (fun t => inv_bdK ⟨2 * c + 1, hlowP t⟩ rfl)
  have hra := arg_ratio_im (γ1 := fun t => F (hp r.y1 r.x1 r.x2 t)) (γ1' := fun t => F' (hp r.y1 r.x1 r.x2 t))
    (γ2 := fun t => peval p (hp r.y1 r.x1 r.x2 t)) (γ2' := fun t => peval (pder p) (hp r.y1 r.x1 r.x2 t))
    (hp_derivI hF.der hF.eF h1 h2) (fun _ _ e => hF.eF (hp_resp _ _ _ e)) hlowF (fun t => hF.bF _ (hp_in r h1 h2 t))
    (fun t => hF.bF' _ (hp_in r h1 h2 t)) (sideU hF hlowF M).2
    (fun _ _ e => mul_respects (hF.eF' (hp_resp _ _ _ e)) (inv_resp (hF.eF (hp_resp _ _ _ e)) _ _))
    (hp_derivI P.der P.eF h1 h2) (fun _ _ e => P.eF (hp_resp _ _ _ e)) hlowP (fun t => P.bF _ (hp_in r h1 h2 t))
    (fun t => P.bF' _ (hp_in r h1 h2 t)) (poly_path_uci (M := M) hlen hlead hd hlowP)
    (fun _ _ e => mul_respects (P.eF' (hp_resp _ _ _ e)) (inv_resp (P.eF (hp_resp _ _ _ e)) _ _))
    r.hx hM.x1 hM.x2 hM1 hU hLD hHu
  refine R.le_trans (R.le_of_eqv (R.abs_respects (bk3 _ (intI _ (poly_path_uci (M := M) hlen hlead hd hlowP) hM.x1 hM.x2)).2))
    (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hra hpa) (R.le_of_eqv ?_)))
  exact RE.eqv [R.piHalf + R.piHalf] (e1 := .add (.var 0) (.mul (.const (mq (m + 1))) (.var 0)))
    (e2 := .mul (.const (mq (m + 2))) (.var 0)) fun v => by qringc

end Cx

end TDLean.Constructive
