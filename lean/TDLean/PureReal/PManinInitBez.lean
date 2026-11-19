/-
  TDLean.PureReal.PManinInitBez -- **H497: `u₋₁` and `v₋₁` are coprime (Bezout data), with no axioms at all**
  (move 12).

  `v₋₁ = Z·R²` is a product of linear factors `t − c` (`c` a root of `f`, or `f(c)` a nonzero square); it suffices
  that `u₋₁(c) ≠ 0` at each of them (`DF.bez_lin`, `bez_prodLin`, `bez_mul`). There `u₋₁(c) = f₂(c)·Y₃(c)²`, and
  * `Y₃(c) ≠ 0` because `Q(c)·Y₃(c) = Y(c) + 1` is `1` (root) or `2` (square, `p` odd);
  * `f₂(c) ≠ 0`: for a square, `Z(c)·f₂(c) = f(c) ≠ 0`; for a root, `f = (t − c)(t² + ct + c² + A)` and
    `Z = (t − c)·(Z/(t − c))`, so after cancelling `t − c`, `3c² + A = (Z/(t−c))(c)·f₂(c)`, and `3c² + A ≠ 0` by the
    resultant identity `(27B − 18Ac)f(c) + (6Ac² − 9Bc + 4A²)(3c² + A) = Δ ≠ 0` (a simple root).
  * **`InitB.bez_m1`**: `Bez(u₋₁, v₋₁)`; `InitB.bez_T`: `Bez(T, 1)`.

  Guards: `TDLean/Audit/PureRealWave597.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PManinInitDeg

set_option autoImplicit false

namespace TDLean.PureReal

namespace InitB

open Init InitD

variable (j k A B : Nat) (hp : Factor.EuclidLoop.IsPrime (j + 2))

set_option quotPrecheck false in
local notation "SS" => (Fp.fpDF j hp).R
set_option quotPrecheck false in
local notation "PP" => CR.polyCR (Fp.fpDF j hp).R
set_option quotPrecheck false in
local notation "FF" => Fp.fpDF j hp

theorem pv_mul (c : Nat) (p q : List Nat) :
    (SS).eqv ((SS).peval c ((PP).mul p q)) ((SS).mul ((SS).peval c p) ((SS).peval c q)) := (SS).peval_pmul _ _ _
theorem pv_add (c : Nat) (p q : List Nat) :
    (SS).eqv ((SS).peval c ((PP).add p q)) ((SS).add ((SS).peval c p) ((SS).peval c q)) := (SS).peval_padd _ _ _
theorem pv_sub (c : Nat) (p q : List Nat) :
    (SS).eqv ((SS).peval c ((PP).sub p q)) ((SS).sub ((SS).peval c p) ((SS).peval c q)) :=
  (SS).trans ((SS).peval_padd _ _ _) ((SS).add_resp ((SS).refl _) ((SS).peval_pneg _ _))

theorem peval_u (c : Nat) : (SS).eqv ((SS).peval c (uM j k A B hp))
    ((SS).sub ((SS).mul ((SS).mul ((SS).peval c (f2P j k A B hp)) ((SS).peval c (y3P j k A B hp)))
      ((SS).peval c (y3P j k A B hp)))
      ((SS).mul ((SS).mul ((SS).mul ((SS).peval c ((PP).add (SS).pX (FrobP.tT j hp)))
        ((SS).peval c (zP j k A B hp))) ((SS).peval c (rP j k A B hp))) ((SS).peval c (rP j k A B hp)))) :=
  (SS).trans (pv_sub j hp c _ _) ((SS).add_resp
    ((SS).trans (pv_mul j hp c _ _) ((SS).mul_resp (pv_mul j hp c _ _) ((SS).refl _)))
    ((SS).neg_resp ((SS).trans (pv_mul j hp c _ _) ((SS).mul_resp ((SS).trans (pv_mul j hp c _ _)
      ((SS).mul_resp (pv_mul j hp c _ _) ((SS).refl _))) ((SS).refl _)))))

/-- `u₋₁(c) = f₂(c)·Y₃(c)²` where `Z(c) = 0` or `R(c) = 0`. -/
theorem u_at {c : Nat} (hz : (SS).eqv ((SS).mul ((SS).peval c (zP j k A B hp)) ((SS).peval c (rP j k A B hp)))
    (SS).zero) : (SS).eqv ((SS).peval c (uM j k A B hp))
      ((SS).mul ((SS).mul ((SS).peval c (f2P j k A B hp)) ((SS).peval c (y3P j k A B hp)))
        ((SS).peval c (y3P j k A B hp))) := by
  refine (SS).trans (peval_u j k A B hp c) ?_
  generalize (SS).peval c (f2P j k A B hp) = a at *
  generalize (SS).peval c (y3P j k A B hp) = y at *
  generalize (SS).peval c ((PP).add (SS).pX (FrobP.tT j hp)) = s at *
  generalize (SS).peval c (zP j k A B hp) = z at *
  generalize (SS).peval c (rP j k A B hp) = r at *
  refine (SS).eqv_lin1 (k := (SS).neg ((SS).mul s r)) ?_ hz
  cring

theorem qy3 (hj : j = k + k + 1) (c : Nat) :
    (SS).eqv ((SS).mul ((SS).peval c (qP j k A B hp)) ((SS).peval c (y3P j k A B hp)))
      ((SS).add ((SS).pw (w A B c) (k + 1)) (SS).one) :=
  (SS).trans ((SS).symm ((SS).trans ((SS).peval_resp c (Init.y_fac j k A B hp hj)) (pv_mul j hp c _ _)))
    ((SS).trans (pv_add j hp c _ _) ((SS).add_resp (peval_y j k A B hp c) ((SS).peval_pC c _)))

theorem two_ne (hj : j = k + k + 1) : ¬ (SS).eqv ((SS).add (SS).one (SS).one) (SS).zero := fun h => by
  have h2 : Fp.FE (j + 1) 2 0 := h
  have hl : 2 < j + 2 := by rw [hj]; exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))
  exact Nat.noConfusion (Fp.eq_zero_of_dvd_lt (j + 1) (Fp.dvd_of_zero (j + 1) h2) hl)

/-- `Y₃(c) ≠ 0` at a root or a nonzero square. -/
theorem y3_ne (hj : j = k + k + 1) {c : Nat} (h : cls j k A B c = 0 ∨ cls j k A B c = 1) :
    ¬ (SS).eqv ((SS).peval c (y3P j k A B hp)) (SS).zero := fun e => by
  have h0 : (SS).eqv ((SS).add ((SS).pw (w A B c) (k + 1)) (SS).one) (SS).zero :=
    (SS).trans ((SS).symm (qy3 j k A B hp hj c)) ((SS).trans ((SS).mresp_r _ e) ((SS).mul_zero _))
  match cls_cases j k A B c with
  | Or.inl ⟨_, hw⟩ =>
    exact (FF).one_ne_zero ((SS).trans ((SS).symm ((SS).trans ((SS).resp_l _ ((SS).trans ((SS).pw_resp hw _)
      ((SS).pw_zero_succ k))) ((SS).zero_add _))) h0)
  | Or.inr (Or.inl ⟨_, _, h1⟩) => exact two_ne j k hp hj ((SS).trans ((SS).symm ((SS).resp_l _ h1)) h0)
  | Or.inr (Or.inr ⟨h', _⟩) => exact match h with
    | Or.inl e => absurd (e.symm.trans h') (by decide)
    | Or.inr e => absurd (e.symm.trans h') (by decide)

theorem pf_fac (c : Nat) : (SS).eqv ((SS).mul ((SS).peval c (zP j k A B hp)) ((SS).peval c (f2P j k A B hp)))
    (w A B c) :=
  (SS).trans ((SS).symm ((SS).trans ((SS).peval_resp c (Init.f_fac j k A B hp)) (pv_mul j hp c _ _)))
    (peval_f j A B hp c)

/-- `f₂(c) ≠ 0` at a nonzero square. -/
theorem f2_ne1 {c : Nat} (hw : ¬ Fp.FE (j + 1) (w A B c) 0) :
    ¬ (SS).eqv ((SS).peval c (f2P j k A B hp)) (SS).zero :=
  (FF).ne_of_mul_ne_r (fun e => hw ((SS).trans ((SS).symm (pf_fac j k A B hp c)) e))

/-- `t² + ct + c² + A`. -/
def qc (c : Nat) : List Nat :=
  (PP).add ((PP).add ((PP).mul (SS).pX (SS).pX) ((PP).mul (CR.pC c) (SS).pX)) ((PP).add ((PP).mul (CR.pC c) (CR.pC c))
    (CR.pC A))

theorem f_qc_id (c : Nat) : (PP).eqv (fP j A B hp) ((PP).add ((PP).mul ((PP).sub (SS).pX (CR.pC c)) (qc j A hp c))
    ((PP).add ((PP).add ((PP).mul ((PP).mul (CR.pC c) (CR.pC c)) (CR.pC c)) ((PP).mul (CR.pC A) (CR.pC c)))
      (CR.pC B))) := by
  unfold fP qc Manin.fF
  cring

theorem cw (c : Nat) : (PP).eqv ((PP).add ((PP).add ((PP).mul ((PP).mul (CR.pC c) (CR.pC c)) (CR.pC c))
    ((PP).mul (CR.pC A) (CR.pC c))) (CR.pC B)) (CR.pC (w A B c)) :=
  (SS).pe_symm ((SS).pe_trans ((SS).cp_add _ _) ((SS).padd_resp ((SS).pe_trans ((SS).cp_add _ _)
    ((SS).padd_resp ((SS).pe_trans ((SS).cp_mul _ _) ((SS).pmul_resp ((SS).cp_mul _ _) ((SS).pe_refl _)))
      ((SS).cp_mul _ _))) ((SS).pe_refl _)))

theorem f_qc {c : Nat} (hw : Fp.FE (j + 1) (w A B c) 0) :
    (PP).eqv (fP j A B hp) ((PP).mul ((SS).lin ((SS).neg c)) (qc j A hp c)) := by
  have e1 := f_qc_id j A B hp c
  have e2 : (PP).eqv (CR.pC (w A B c)) (PP).zero :=
    (SS).pe_trans ((SS).cp_resp hw) ((SS).pe_nil_cons ((SS).refl _) ((SS).pe_refl _))
  have e3 : (PP).eqv ((SS).lin ((SS).neg c)) ((PP).sub (SS).pX (CR.pC c)) := (SS).lin_eq _
  refine (PP).trans e1 ((PP).trans ((PP).add_resp ((PP).mul_resp ((PP).symm e3) ((PP).refl _))
    ((PP).trans (cw j A B hp c) e2)) ((PP).add_zero _))

theorem peval_qc (c : Nat) : (SS).eqv ((SS).peval c (qc j A hp c))
    ((SS).add ((SS).add ((SS).mul c c) ((SS).mul c c)) ((SS).add ((SS).mul c c) A)) :=
  (SS).trans (pv_add j hp c _ _) ((SS).add_resp ((SS).trans (pv_add j hp c _ _) ((SS).add_resp
    ((SS).trans (pv_mul j hp c _ _) ((SS).mul_resp ((SS).peval_pX c) ((SS).peval_pX c)))
    ((SS).trans (pv_mul j hp c _ _) ((SS).mul_resp ((SS).peval_pC c c) ((SS).peval_pX c)))))
    ((SS).trans (pv_add j hp c _ _) ((SS).add_resp ((SS).trans (pv_mul j hp c _ _)
      ((SS).mul_resp ((SS).peval_pC c c) ((SS).peval_pC c c))) ((SS).peval_pC c A))))

/-- The resultant identity at a point. -/
theorem res_at (c : Nat) : (SS).eqv (Manin.Dl (SS) A B)
    ((SS).add ((SS).mul ((SS).sub ((SS).mul ((SS).nc 6) ((SS).mul A ((SS).mul c c)))
      ((SS).sub ((SS).mul ((SS).nc 9) ((SS).mul B c)) ((SS).mul ((SS).nc 4) ((SS).mul A A))))
      ((SS).add ((SS).add ((SS).mul c c) ((SS).mul c c)) ((SS).add ((SS).mul c c) A)))
      ((SS).mul ((SS).sub ((SS).mul ((SS).nc 27) B) ((SS).mul ((SS).nc 18) ((SS).mul A c)))
        ((SS).add ((SS).add ((SS).mul ((SS).mul c c) c) ((SS).mul A c)) B))) := by
  unfold Manin.Dl
  cring

/-- `f₂(c) ≠ 0` at a root of `f` (`Δ ≠ 0`: the root is simple). -/
theorem f2_ne0 (hD : ¬ (SS).eqv (Manin.Dl (SS) A B) (SS).zero) {c : Nat} (hw : Fp.FE (j + 1) (w A B c) 0)
    (hz : (SS).eqv ((SS).peval c (zP j k A B hp)) (SS).zero) :
    ¬ (SS).eqv ((SS).peval c (f2P j k A B hp)) (SS).zero := by
  have hZ := (SS).factor0 hz
  have e : (PP).eqv ((PP).mul ((SS).lin ((SS).neg c)) (qc j A hp c))
      ((PP).mul ((SS).lin ((SS).neg c)) ((PP).mul ((SS).quo c (zP j k A B hp)) (f2P j k A B hp))) :=
    (PP).trans ((PP).symm (f_qc j A B hp hw)) ((PP).trans (Init.f_fac j k A B hp)
      ((PP).trans ((PP).mul_resp hZ ((PP).refl _))
        ((PP).mul_assoc ((SS).lin ((SS).neg c)) ((SS).quo c (zP j k A B hp)) (f2P j k A B hp))))
  have hl := (SS).lin_TE ((SS).neg c)
  have e2 := (FF).cancel hl.1 (fun x => (FF).one_ne_zero ((SS).trans ((SS).symm hl.2) x)) e
  have e3 : (SS).eqv ((SS).add ((SS).add ((SS).mul c c) ((SS).mul c c)) ((SS).add ((SS).mul c c) A))
      ((SS).mul ((SS).peval c ((SS).quo c (zP j k A B hp))) ((SS).peval c (f2P j k A B hp))) :=
    (SS).trans ((SS).symm (peval_qc j A hp c)) ((SS).trans ((SS).peval_resp c e2) (pv_mul j hp c _ _))
  have hw' : (SS).eqv ((SS).add ((SS).add ((SS).mul ((SS).mul c c) c) ((SS).mul A c)) B) (SS).zero := hw
  have hq : ¬ (SS).eqv ((SS).add ((SS).add ((SS).mul c c) ((SS).mul c c)) ((SS).add ((SS).mul c c) A)) (SS).zero :=
    fun x => hD ((SS).trans (res_at j A B hp c) ((SS).trans ((SS).add_resp
      ((SS).trans ((SS).mresp_r _ x) ((SS).mul_zero _)) ((SS).trans ((SS).mresp_r _ hw') ((SS).mul_zero _)))
      ((SS).zero_add _)))
  exact (FF).ne_of_mul_ne_r (fun x => hq ((SS).trans e3 x))

theorem nz0 (hj : j = k + k + 1) (hD : ¬ (SS).eqv (Manin.Dl (SS) A B) (SS).zero) :
    ∀ L : List Nat, AllCls j k A B 0 L → (SS).AllV (zP j k A B hp) L → (SS).AllNz (uM j k A B hp) L
  | [], _, _ => trivial
  | c :: L, ⟨hc, h⟩, ⟨hzc, hv⟩ => by
    refine ⟨fun e => ?_, nz0 hj hD L h hv⟩
    have hw : Fp.FE (j + 1) (w A B c) 0 := match cls_cases j k A B c with
      | Or.inl ⟨_, hw⟩ => hw
      | Or.inr (Or.inl ⟨h', _⟩) => absurd (hc.symm.trans h') (by decide)
      | Or.inr (Or.inr ⟨h', _⟩) => absurd (hc.symm.trans h') (by decide)
    have hu := u_at j k A B hp (c := c) ((SS).trans ((SS).mresp_l _ hzc) ((SS).zero_mul _))
    have hy := y3_ne j k A B hp hj (Or.inl hc)
    exact (FF).mul_ne ((FF).mul_ne (f2_ne0 j k A B hp hD hw hzc) hy) hy ((SS).trans ((SS).symm hu) e)

theorem nz1 (hj : j = k + k + 1) :
    ∀ L : List Nat, AllCls j k A B 1 L → (SS).AllV (rP j k A B hp) L → (SS).AllNz (uM j k A B hp) L
  | [], _, _ => trivial
  | c :: L, ⟨hc, h⟩, ⟨hrc, hv⟩ => by
    refine ⟨fun e => ?_, nz1 hj L h hv⟩
    have hw : ¬ Fp.FE (j + 1) (w A B c) 0 := match cls_cases j k A B c with
      | Or.inl ⟨h', _⟩ => absurd (hc.symm.trans h') (by decide)
      | Or.inr (Or.inl ⟨_, hw, _⟩) => hw
      | Or.inr (Or.inr ⟨h', _⟩) => absurd (hc.symm.trans h') (by decide)
    have hu := u_at j k A B hp (c := c) ((SS).trans ((SS).mresp_r _ hrc) ((SS).mul_zero _))
    have hy := y3_ne j k A B hp hj (Or.inr hc)
    exact (FF).mul_ne ((FF).mul_ne (f2_ne1 j k A B hp hw) hy) hy ((SS).trans ((SS).symm hu) e)

/-- **`u₋₁` and `v₋₁` are coprime.** -/
theorem bez_m1 (hj : j = k + k + 1) (hD : ¬ (SS).eqv (Manin.Dl (SS) A B) (SS).zero) :
    (SS).Bez (uM j k A B hp) (vM j k A B hp) := by
  have b0 := (FF).bez_prodLin _ (nz0 j k A B hp hj hD _ (sel_cls j k A B 0 _) ((SS).prodLin_V _))
  have b1 := (FF).bez_prodLin _ (nz1 j k A B hp hj _ (sel_cls j k A B 1 _) ((SS).prodLin_V _))
  exact (SS).bez_mul ((SS).bez_mul b0 b1) b1

theorem bez_T : (SS).Bez (FrobP.tT j hp) (PP).one := (SS).bez_one _

end InitB

end TDLean.PureReal
