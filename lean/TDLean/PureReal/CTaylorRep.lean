/-
  TDLean.PureReal.CTaylorRep -- **H22: the Cauchy integral formula and the Taylor expansion of holomorphic functions,
  with explicit rates and no axioms at all** (the parts of `TDLean.Constructive.CxTaylorRep` the RH chain uses).

  * `n1 X ≤ n1 (2πi X)` (`C.norm_le_c2pi_mul`).
  * For `F ≡ 1` the Taylor coefficients are `[n = 0]`, so **`∮ dw/(w − z) = 2πi`** for `n1 (z − z₀) ≤ r/4`
    (`C.circ_inv_2pii`).
  * **`∮ F(w)/(w − z) dw = 2πi F(z)`** (`C.cauchy_formula`), from `C.cauchy_core`.
  * **`n1 (F(z) − Σ_{n<N} aₙ (z − z₀)ⁿ) ≤ 2 C 2^{−N}`** with `aₙ = (m+1)ⁿ ∫₀¹ F(γ(t)) e(−nt) dt` (`C.taylor_rep`): a
    function with a uniform complex derivative on a disk is the sum of its Taylor series on a quarter of the disk.

  Guards: `TDLean/Audit/PureRealWave60.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CTaylorS

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def splitc_algL : CE := (.mul (.mul (.add (.var 0) (.neg (.var 1))) (.var 2)) (.var 3))
def splitc_algR : CE := (.add (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.neg (.mul (.var 1) (.mul (.mul (.ofQ 1) (.var 2)) (.var 3)))))

theorem splitc_alg (Fg Fz cv dp : C) : Eqv (((Fg + -Fz) * cv) * dp) (((Fg * cv) * dp) + -((Fz * (((ofR (R.ofQ 1)) * cv) * dp)))) := by
  have e : Eqv (splitc_algL.toC [Fg, Fz, cv, dp]) (splitc_algR.toC [Fg, Fz, cv, dp]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def csub_alg'L : CE := (.mul (.var 0) (.add (.var 1) (.neg (.var 2))))
def csub_alg'R : CE := (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))

theorem csub_alg' (c A S : C) : Eqv (c * (A + -S)) ((c * A) + -((c * S))) := by
  have e : Eqv (csub_alg'L.toC [c, A, S]) (csub_alg'R.toC [c, A, S]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


/-- `n1 (2πi X) = |2π| n1 X`. -/
theorem n1_c2pi_mul_eqv (X : C) : R.Eqv (n1 (c2pi * X)) (R.abs R.twoPi * n1 X) :=
  RE.eqv [R.twoPi, X.re, X.im]
    (e1 := .add (.abs (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))))
      (.abs (.add (.mul (.const 0) (.var 2)) (.mul (.var 0) (.var 1)))))
    (e2 := .mul (.abs (.var 0)) (.add (.abs (.var 1)) (.abs (.var 2)))) fun v => by
      show Q.Eqv (Q.abs (0 * v 1 + -(v 0 * v 2)) + Q.abs (0 * v 2 + v 0 * v 1)) (Q.abs (v 0) * (Q.abs (v 1) + Q.abs (v 2)))
      have a1 : Q.Eqv (Q.abs (0 * v 1 + -(v 0 * v 2))) (Q.abs (v 0) * Q.abs (v 2)) :=
        Q.eqv_trans' (Q.abs_respects (show Q.Eqv (0 * v 1 + -(v 0 * v 2)) (-(v 0 * v 2)) by
          generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)) (Q.eqv_trans' (Q.abs_neg _) (Q.abs_mul _ _))
      have a2 : Q.Eqv (Q.abs (0 * v 2 + v 0 * v 1)) (Q.abs (v 0) * Q.abs (v 1)) :=
        Q.eqv_trans' (Q.abs_respects (show Q.Eqv (0 * v 2 + v 0 * v 1) (v 0 * v 1) by
          generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)) (Q.abs_mul _ _)
      refine Q.eqv_trans' (Q.add_respects a1 a2) ?_
      generalize Q.abs (v 0) = a; generalize Q.abs (v 1) = b; generalize Q.abs (v 2) = c; pring

/-- `n1 X ≤ n1 (2πi X)`. -/
theorem norm_le_c2pi_mul (X : C) : R.Le (n1 X) (n1 (c2pi * X)) := by
  have h1 : R.Le (R.ofQ 1) (R.abs R.twoPi) := R.le_trans one_le_twoPi (R.le_abs_self' _)
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (n1_c2pi_mul_eqv X))
  exact R.le_of_eqv_of_le (RE.eqv [n1 X] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by
    show Q.Eqv (v 0) (1 * v 0)
    generalize v 0 = a; pring) (R.mul_le_mul_right_ofQ' h1 (n1_nonneg X))
where
  R.mul_le_mul_right_ofQ' {a b n : R} (h : R.Le a b) (hn : R.Le (R.ofQ 0) n) : R.Le (a * n) (b * n) :=
    R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.mul_le_mul_left hn h) (R.mul_comm _ _))

/-! ### `∮ dw/(w − z) = 2πi` -/

theorem one_uc (z0 : C) (m : Nat) : ∀ k (z w : C), DS z0 m z → DS z0 m w →
    R.Le (n1 (z + -w)) (R.ofQ (invSucc ((fun _ => 0) k))) →
    R.Le (n1 ((fun _ => ofR (R.ofQ 1)) z + -(fun _ => ofR (R.ofQ 1)) w)) (R.ofQ (invSucc k)) :=
  fun k _ _ _ _ _ => n1_zero_le k (sub_self_zero _)

theorem one_bd (z0 : C) (m : Nat) : ∀ w, DS z0 m w → R.Le (n1 ((fun _ => ofR (R.ofQ 1)) w)) (R.ofQ (qn 1)) :=
  fun _ _ => n1_one_le

theorem tcoef_one_zero (z0 : C) (m : Nat) : Eqv (tcoef (one_uc z0 m) (one_bd z0 m) 0) (ofR (R.ofQ 1)) := by
  unfold tcoef
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (int01_congr _ (uc_const _) (fun t =>
    eqv_trans (one_mul' _) (eqv_trans (ee_respects (RE.eqv [t] (e1 := .mul (.neg (.const (qn 0))) (.var 0)) (e2 := .const 0)
      fun v => by
        show Q.Eqv (-qn 0 * v 0) 0
        generalize v 0 = a; pring)) ee_zero))) (int01_const _ _))) (one_mul' _)

theorem tcoef_one_succ (z0 : C) (m n : Nat) : Eqv (tcoef (one_uc z0 m) (one_bd z0 m) (n + 1)) (ofR (R.ofQ 0)) := by
  unfold tcoef
  have hu := uc_of_lip (lip_eeS (abs_negmq (n + 1)))
  exact eqv_trans (mul_respects (eqv_refl _) (eqv_trans (int01_congr _ hu (fun _ => one_mul' _))
    (int_eeS_zero (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) hu))) (mul_zero_c _)

theorem esum_one (z0 : C) (m : Nat) (u : C) :
    ∀ N, Eqv (esum (fun n => pow u n * tcoef (one_uc z0 m) (one_bd z0 m) n) (N + 1)) (ofR (R.ofQ 1))
  | 0 => eqv_trans (zero_add' _) (eqv_trans (one_mul' _) (tcoef_one_zero z0 m))
  | N + 1 => eqv_trans (add_respects (esum_one z0 m u N) (eqv_trans (mul_respects (eqv_refl _) (tcoef_one_succ z0 m N))
      (mul_zero_c _))) (add_zero_c _)

/-- The constant `C` of the remainder for `F ≡ 1`, doubled. -/
abbrev Cone (m : Nat) : Nat := 2 * (1 * (2 * (2 * m + 1 + 1)) * (16 * 1))

theorem cR_small (m BF N : Nat) : Q.Le (cR m BF N + cR m BF N) (qn (2 * (BF * (2 * (2 * m + 1 + 1)) * (16 * 1))) * invSucc N) := by
  have h := qpw_half_le N
  show Q.Le (qn BF * (qpw (invSucc 1) N * qn (2 * (2 * m + 1 + 1))) * qn (16 * 1) +
    qn BF * (qpw (invSucc 1) N * qn (2 * (2 * m + 1 + 1))) * qn (16 * 1)) _
  generalize qpw (invSucc 1) N = q at h
  have qm : ∀ a b : Nat, Q.Eqv (qn a * qn b) (qn (a * b)) := fun a b => by pring
  have e2 : Q.Eqv (qn 2 * (qn BF * qn (2 * (2 * m + 1 + 1)) * qn (16 * 1))) (qn (2 * (BF * (2 * (2 * m + 1 + 1)) * (16 * 1)))) :=
    Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (Q.eqv_trans' (Q.mul_respects (qm _ _) (Q.eqv_refl' _)) (qm _ _))) (qm _ _)
  have e : Q.Eqv (qn BF * (q * qn (2 * (2 * m + 1 + 1))) * qn (16 * 1) + qn BF * (q * qn (2 * (2 * m + 1 + 1))) * qn (16 * 1))
      (qn (2 * (BF * (2 * (2 * m + 1 + 1)) * (16 * 1))) * q) := by
    refine Q.eqv_trans' ?_ (Q.mul_respects e2 (Q.eqv_refl' q))
    generalize qn BF = b; generalize qn (2 * (2 * m + 1 + 1)) = a; generalize qn (16 * 1) = c; generalize q = x; pring
  exact Q.le_trans (Q.le_of_eqv e) (Q.mul_le_mul_left' (Q.ofNat_nonneg _) h)

/-- **`∮ dw/(w − z) = 2πi`** for `n1 (z − z₀) ≤ r/4`. -/
theorem circ_inv_2pii {m : Nat} {z0 z : C} (hz4 : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) {ω : Nat → Nat}
    (hg : UC01 (fun t => ((fun _ => ofR (R.ofQ 1)) (cpath z0 (R.ofQ (rho m)) t) * civ z0 m z (hz_half hz4) t) *
      dpath (R.ofQ (rho m)) t) ω) : Eqv (int01 _ hg) c2pi := by
  have bnd : ∀ k, R.Le (n1 (int01 _ hg + -c2pi)) (R.ofQ (qn 1 * invSucc k)) := fun k => by
    have hb := expand_bound (one_uc z0 m) (one_bd z0 m) hz4 (Cone m * (k + 1) + 1) hg
    have he := esum_one z0 m (z + -z0) (Cone m * (k + 1))
    refine R.le_of_eqv_of_le (n1_respects (add_respects (eqv_refl _) (neg_respects (eqv_trans
      (eqv_symm (mul_one' _)) (mul_respects (eqv_refl _) (eqv_symm he)))))) (R.le_trans hb (R.ofQ_le
        (Q.le_trans (cR_small m 1 _) (Q.le_trans (Q.ofNat_mul_invSucc_le (S := Cone m) (m := k) (p := Cone m * (k + 1) + 1)
          (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))) (Q.le_of_eqv (by generalize invSucc k = i; pring))))))
  generalize int01 _ hg = I at bnd ⊢
  exact eqv_of_n1_sub (R.le_of_le_add_small (c := 1) fun k => R.le_trans (bnd k) (R.le_of_eqv (R.eqv_symm (zero_add_r _))))

/-! ### The Cauchy integral formula and the Taylor expansion -/

theorem civ_norm {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) (t : R) :
    R.Le (n1 (civ z0 m z hz t)) (R.ofQ (qn (2 * (2 * m + 1 + 1)))) := n1_invA_le _ _

theorem civ_inv {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) (t : R) :
    Eqv ((cpath z0 (R.ofQ (rho m)) t + -z) * civ z0 m z hz t) (ofR (R.ofQ 1)) := mul_invA _ _

theorem civ_uc_bd {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) (t : R) :
    R.Le (n1 (ofR (R.ofQ 1) * civ z0 m z hz t)) (R.ofQ (qn (1 * (2 * (2 * m + 1 + 1))))) :=
  n1_mul_le_of n1_one_le (civ_norm hz t) |> fun h => R.le_trans h (R.le_of_eqv (qn_mul_eqv _ _))

theorem uc_one_civ {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) :
    ∃ ω, UC01 (fun t => (ofR (R.ofQ 1) * civ z0 m z hz t) * dpath (R.ofQ (rho m)) t) ω :=
  ⟨_, uc_mul (uc_mul (uc_const (ofR (R.ofQ 1))) (uc_inv_of (lip_W z0 z m) (civ_inv hz) (civ_norm hz))
    (fun _ _ => n1_one_le) (fun t _ => civ_norm hz t)) (uc_of_lip (lip_dpath m)) (fun t _ => civ_uc_bd hz t)
    (fun t _ => n1_dpath_le (abs_rho_le m) t)⟩

theorem one_civ_bd {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) (t : R) :
    R.Le (n1 ((ofR (R.ofQ 1) * civ z0 m z hz t) * dpath (R.ofQ (rho m)) t)) (R.ofQ (qn (1 * (2 * (2 * m + 1 + 1)) * (16 * 1)))) :=
  R.le_trans (n1_mul_le_of (civ_uc_bd hz t) (n1_dpath_le (abs_rho_le m) t)) (R.le_of_eqv (qn_mul_eqv _ _))

theorem uc_A1 {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {F : C → C} {ωu : Nat → Nat} {BF : Nat}
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωu k))) → R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BF))) :
    ∃ ω, UC01 (fun t => ((F (cpath z0 (R.ofQ (rho m)) t) + -F z) * civ z0 m z hz t) * dpath (R.ofQ (rho m)) t) ω := by
  have hFzB := hFB z (z_mem hz)
  exact ⟨_, uc_mul (uc_mul (uc_add (uc_comp hFuc (lip_cpath z0 m) (circ_mem z0 m)) (uc_const (-F z)))
    (uc_inv_of (lip_W z0 z m) (civ_inv hz) (civ_norm hz)) (fun t _ => n1_sub_le2 (hFB _ (circ_mem z0 m t)) hFzB)
    (fun t _ => civ_norm hz t)) (uc_of_lip (lip_dpath m))
    (fun t _ => R.le_trans (n1_mul_le_of (n1_sub_le2 (hFB _ (circ_mem z0 m t)) hFzB) (civ_norm hz t)) (R.le_of_eqv (qn_mul_eqv _ _)))
    (fun t _ => n1_dpath_le (abs_rho_le m) t)⟩

theorem uc_Gt {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) {F : C → C} {ωu : Nat → Nat} {BF : Nat}
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωu k))) → R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BF))) :
    ∃ ω, UC01 (fun t => (F (cpath z0 (R.ofQ (rho m)) t) * civ z0 m z hz t) * dpath (R.ofQ (rho m)) t) ω :=
  ⟨_, uc_mul (uc_mul (uc_comp hFuc (lip_cpath z0 m) (circ_mem z0 m)) (uc_inv_of (lip_W z0 z m) (civ_inv hz) (civ_norm hz))
    (fun t _ => hFB _ (circ_mem z0 m t)) (fun t _ => civ_norm hz t)) (uc_of_lip (lip_dpath m))
    (fun t _ => R.le_trans (n1_mul_le_of (hFB _ (circ_mem z0 m t)) (civ_norm hz t)) (R.le_of_eqv (qn_mul_eqv _ _)))
    (fun t _ => n1_dpath_le (abs_rho_le m) t)⟩

/-- **The Cauchy integral formula**: `∮ F(w)/(w − z) dw = 2πi F(z)` for `n1 (z − z₀) ≤ r/4`. -/
theorem cauchy_formula {m : Nat} {z0 z : C} (hz4 : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) {F F' : C → C}
    {ωF : Nat → Nat} {BF BF' : Nat} (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) (hF'e : ∀ {a b : C}, Eqv a b → Eqv (F' a) (F' b))
    (hBF : ∀ w, DB z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BF))) (hBF' : ∀ w, DB z0 m w → R.Le (n1 (F' w)) (R.ofQ (qn BF')))
    {ω : Nat → Nat} (hG : UC01 (fun t => (F (cpath z0 (R.ofQ (rho m)) t) * civ z0 m z (hz_half hz4) t) * dpath (R.ofQ (rho m)) t) ω) :
    Eqv (int01 _ hG) (c2pi * F z) := by
  have hz := hz_half hz4
  have ucF := deriv_ucF (DB_respects z0 m) hF hBF' hFe
  have hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωF 0 + (BF' + 1) * (k + 1)))) →
      R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)) := fun k z w hz hw h => ucF k z w (DS_sub z0 m hz) (DS_sub z0 m hw) h
  obtain ⟨_, h1⟩ := uc_one_civ hz
  obtain ⟨_, hA1⟩ := uc_A1 hz hFuc (fun w h => hBF w (DS_sub z0 m h))
  have hFz := uc_mul (uc_const (F z)) h1 (fun _ _ => hBF z (DS_sub z0 m (z_mem hz))) (fun t _ => one_civ_bd hz t)
  have hcore := cauchy_core hz hF hFe hF'e hBF hBF' hA1
  have hD := uc_add hG (uc_neg hFz)
  have e1 : Eqv (int01 _ hA1) (int01 _ hD) := int01_congr _ _ (fun _ => splitc_alg _ _ _ _)
  have e2 : Eqv (int01 _ hD) (int01 _ hG + -(F z * c2pi)) :=
    eqv_trans (int01_add hG (uc_neg hFz) hD) (add_respects (eqv_refl _) (eqv_trans (int01_neg hFz (uc_neg hFz))
      (neg_respects (eqv_trans (int01_cmul _ h1 hFz) (mul_respects (eqv_refl _) (circ_inv_2pii hz4 h1))))))
  have h0 := eqv_trans (eqv_symm e2) (eqv_trans (eqv_symm e1) hcore)
  generalize int01 _ hG = I at h0 ⊢
  exact eqv_trans (eqv_of_n1_sub (R.le_of_eqv (n1_zero_eqv h0))) (mul_comm _ _)

/-- **Taylor expansion with a rate**: `n1 (F(z) − Σ_{n<N} aₙ (z − z₀)ⁿ) ≤ 2 C 2^{−N}` for `n1 (z − z₀) ≤ r/4`. -/
theorem taylor_rep {m : Nat} {z0 z : C} (hz4 : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) {F F' : C → C}
    {ωF ωu : Nat → Nat} {BF BF' BS : Nat} (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) (hF'e : ∀ {a b : C}, Eqv a b → Eqv (F' a) (F' b))
    (hBF : ∀ w, DB z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BF))) (hBF' : ∀ w, DB z0 m w → R.Le (n1 (F' w)) (R.ofQ (qn BF')))
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωu k))) → R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BS))) (N : Nat) :
    R.Le (n1 (F z + -esum (fun n => pow (z + -z0) n * tcoef hFuc hFB n) N)) (R.ofQ (cR m BS N + cR m BS N)) := by
  obtain ⟨_, hG⟩ := uc_Gt (hz_half hz4) hFuc hFB
  have e := cauchy_formula hz4 hF hFe hF'e hBF hBF' hG
  have b := expand_bound hFuc hFB hz4 N hG
  exact R.le_trans (norm_le_c2pi_mul _) (R.le_of_eqv_of_le (n1_respects (eqv_trans (csub_alg' _ _ _)
    (add_respects (eqv_symm e) (eqv_refl _)))) b)

end C

end TDLean.PureReal
