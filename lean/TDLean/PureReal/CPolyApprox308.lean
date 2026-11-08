/-
  TDLean.PureReal.CPolyApprox308 -- **H193: monic polynomial approximation and dilation, with no axioms at all** (the
  parts of `TDLean.Constructive.CxPolyLow`, `CxMinModPoly`, `CxZeroFree`, `CxPolyApprox` and `CxPdil` the height-308
  chain uses).

  The inverse of a positive rational (`C.qinv_cancel`, `C.qinv_nonneg`) and `x² ≤ q² ⇒ x ≤ q`
  (`C.R.le_of_sq_le_q`); the size of a rectangle (`C.sz_le4`); the Taylor sum as a coefficient list (`C.tlist`,
  `C.peval_tlist`); **the monic polynomial** `(K+1) Σ_{n<N} aₙ uⁿ + uᴺ` approximating a holomorphic function
  (`C.mpoly`, `C.poly_approx`); the dilation `v ↦ p(cv)` (`C.pdil`, `C.peval_pdil`, `C.pcoef_pdil`). List lengths go
  through `C.len_snoc` (the core `List.length_append` carries `propext`).

  Guards: `TDLean/Audit/PureRealWave233.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CMisc308
import TDLean.PureReal.CTaylorRep

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem qinv_cancel {q : Q} (h : Z.Lt 0 q.num) (a : Q) : Q.Eqv a (Q.inv q h * (q * a)) := by
  unfold Q.inv; pring

theorem qinv_nonneg {q : Q} (h : Z.Lt 0 q.num) : Q.Le 0 (Q.inv q h) := Q.le_of_num_nonneg (Q.dnn q)

/-- **`x² ≤ q² ⇒ x ≤ q`** for rational `q > 0`. -/
theorem R.le_of_sq_le_q {x : R} {q : Q} (hq : Z.Lt 0 q.num) (hx : R.Le (R.ofQ 0) x)
    (h : R.Le (x * x) (R.ofQ q * R.ofQ q)) : R.Le x (R.ofQ q) :=
  R.le_of_le_imp fun hqx => by
    have h1 : R.Le (R.ofQ q * x) (R.ofQ q * R.ofQ q) := R.le_trans (R.mul_le_mul_right_r hqx hx) h
    have h2 := R.mul_le_mul_left (R.ofQ_le (qinv_nonneg hq)) h1
    refine R.le_of_eqv_of_le (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.const (Q.inv q hq)) (.mul (.const q) (.var 0)))
      fun v => qinv_cancel hq (v 0)) (R.le_of_le_of_eqv h2 (RE.eqv [] (e1 := .mul (.const (Q.inv q hq)) (.mul (.const q) (.const q)))
        (e2 := .const q) fun _ => Q.eqv_symm' (qinv_cancel hq q)))

/-- The width plus the height is at most `4M`. -/
theorem sz_le4 {r : Rct} {M : Nat} (hM : r.Bd M) : Q.Le (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1)) (qn (4 * M)) :=
  Q.le_trans (Q.add_le_add (Q.le_trans (abs_sub_le_add _ _) (Q.add_le_add hM.x2 hM.x1))
    (Q.le_trans (abs_sub_le_add _ _) (Q.add_le_add hM.y2 hM.y1))) (Q.le_of_eqv' (by generalize M = m; pring))

theorem mq_mul (a b : Nat) : R.Eqv (R.ofQ (qn a) * R.ofQ (qn b)) (R.ofQ (qn (a * b))) := qn_mul_eqv a b

/-! ### Monic polynomial approximation -/

theorem len_snoc {α : Type} (c : α) : ∀ L : List α, (L ++ [c]).length = L.length + 1
  | [] => rfl
  | _ :: L => congrArg (· + 1) (len_snoc c L)

def pa1L : CE := .add (.var 0) (.mul (.var 1) (.ofQ 0))
def pa1R : CE := .mul (.var 0) (.ofQ 1)

theorem pa1 (c x : C) : Eqv (c + x * ofR (R.ofQ 0)) (c * ofR (R.ofQ 1)) := by
  have e : Eqv (pa1L.toC [c, x]) (pa1R.toC [c, x]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def pa2L : CE := .add (.var 0) (.mul (.var 1) (.add (.var 2) (.mul (.var 3) (.var 4))))
def pa2R : CE := .add (.add (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 3) (.mul (.var 4) (.var 1)))

theorem pa2 (b x P c X : C) : Eqv (b + x * (P + c * X)) ((b + x * P) + c * (X * x)) := by
  have e : Eqv (pa2L.toC [b, x, P, c, X]) (pa2R.toC [b, x, P, c, X]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def pa3L : CE := .add (.var 0) (.neg (.add (.var 1) (.var 2)))
def pa3R : CE := .add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))

theorem pa3 (A E Y : C) : Eqv (A + -(E + Y)) ((A + -E) + -Y) := by
  have e : Eqv (pa3L.toC [A, E, Y]) (pa3R.toC [A, E, Y]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def pa4L : CE := .mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.mul (.ofQ 1) (.var 3)))
def pa4R : CE := .add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 0) (.var 3))

theorem pa4 (e k P X : C) : Eqv (e * (k * P + ofR (R.ofQ 1) * X)) ((e * k) * P + e * X) := by
  have h : Eqv (pa4L.toC [e, k, P, X]) (pa4R.toC [e, k, P, X]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

theorem peval_snoc : ∀ (L : List C) (c x : C), Eqv (peval (L ++ [c]) x) (peval L x + c * pow x L.length)
  | [], c, x => eqv_trans (pa1 c x) (eqv_symm (pi1 _))
  | b :: L, c, x => by
    show Eqv (b + x * peval (L ++ [c]) x) ((b + x * peval L x) + c * (pow x L.length * x))
    exact eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (peval_snoc L c x))) (pa2 _ _ _ _ _)

theorem pcoef_snoc : ∀ (L : List C) (c : C), pcoef (L ++ [c]) L.length = c
  | [], _ => rfl
  | _ :: L, c => pcoef_snoc L c

/-- The Taylor sum `Σ_{n<N} aₙ uⁿ` as a coefficient list. -/
def tlist (a : Nat → C) : Nat → List C
  | 0 => []
  | N + 1 => tlist a N ++ [a N]

theorem tlist_length (a : Nat → C) : ∀ N, (tlist a N).length = N
  | 0 => rfl
  | N + 1 => by show (tlist a N ++ [a N]).length = N + 1; rw [len_snoc, tlist_length a N]

theorem peval_tlist (a : Nat → C) (x : C) : ∀ N, Eqv (peval (tlist a N) x) (esum (fun n => pow x n * a n) N)
  | 0 => eqv_symm (eqv_refl _)
  | N + 1 => by
    have e := peval_snoc (tlist a N) (a N) x
    rw [tlist_length] at e
    exact eqv_trans e (add_respects (peval_tlist a x N) (mul_comm _ _))

/-- **The monic polynomial** `(K+1) Σ_{n<N} aₙ uⁿ + uᴺ`. -/
def mpoly (a : Nat → C) (K N : Nat) : List C := pscale (ofR (R.ofQ (qn (K + 1)))) (tlist a N) ++ [ofR (R.ofQ 1)]

theorem mpoly_length (a : Nat → C) (K N : Nat) : (mpoly a K N).length = N + 1 := by
  unfold mpoly; rw [len_snoc, pscale_length, tlist_length]

theorem mpoly_lead (a : Nat → C) (K N : Nat) : Eqv (pcoef (mpoly a K N) N) (ofR (R.ofQ 1)) := by
  unfold mpoly
  have h := pcoef_snoc (pscale (ofR (R.ofQ (qn (K + 1)))) (tlist a N)) (ofR (R.ofQ 1))
  rw [pscale_length, tlist_length] at h
  rw [h]; exact eqv_refl _

theorem eta_kq (K : Nat) : Q.Eqv (invSucc K * qn (K + 1)) 1 := by pring

theorem eta_k (K : Nat) : Eqv (ofR (R.ofQ (invSucc K)) * ofR (R.ofQ (qn (K + 1)))) (ofR (R.ofQ 1)) :=
  ⟨RE.eqv [] (e1 := .add (.mul (.const (invSucc K)) (.const (qn (K + 1)))) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .const 1) fun _ => by
        show Q.Eqv (invSucc K * qn (K + 1) + -(0 * 0)) 1
        exact Q.eqv_trans' (by pring : Q.Eqv (invSucc K * qn (K + 1) + -(0 * 0)) (invSucc K * qn (K + 1))) (eta_kq K),
   RE.eqv [] (e1 := .add (.mul (.const (invSucc K)) (.const 0)) (.mul (.const 0) (.const (qn (K + 1)))))
      (e2 := .const 0) fun _ => by
        show Q.Eqv (invSucc K * 0 + 0 * qn (K + 1)) 0
        generalize invSucc K = a; generalize qn (K + 1) = b; pring⟩

/-- `η q(u) = Σ_{n<N} aₙ uⁿ + η uᴺ`. -/
theorem peval_mpoly (a : Nat → C) (K N : Nat) (x : C) :
    Eqv (ofR (R.ofQ (invSucc K)) * peval (mpoly a K N) x)
      (esum (fun n => pow x n * a n) N + ofR (R.ofQ (invSucc K)) * pow x N) := by
  have e := peval_snoc (pscale (ofR (R.ofQ (qn (K + 1)))) (tlist a N)) (ofR (R.ofQ 1)) x
  rw [pscale_length, tlist_length] at e
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans e (add_respects (peval_pscale _ _ x) (eqv_refl _))))
    (eqv_trans (pa4 _ _ _ _) (add_respects ?_ (eqv_refl _)))
  exact eqv_trans (mul_respects (eta_k K) (eqv_refl _)) (eqv_trans (one_mul_eqv' _) (peval_tlist a x N))

/-- **Monic polynomial approximation**: on `n1 (z − z₀) ≤ 1/(4m+4)`,
  `n1 (F(z) − η q(z − z₀)) ≤ 2 c_R(m, B, N) + η` with `q` monic of degree `N`. -/
theorem poly_approx {m : Nat} {z0 z : C}
    (hz4 : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) {F F' : C → C}
    {ωF ωu : Nat → Nat} {BF BF' BS : Nat}
    (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b))
    (hF'e : ∀ {a b : C}, Eqv a b → Eqv (F' a) (F' b))
    (hBF : ∀ w, DB z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BF)))
    (hBF' : ∀ w, DB z0 m w → R.Le (n1 (F' w)) (R.ofQ (qn BF')))
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωu k))) →
      R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BS))) (K N : Nat) :
    R.Le (n1 (F z + -(ofR (R.ofQ (invSucc K)) * peval (mpoly (tcoef hFuc hFB) K N) (z + -z0))))
      (R.ofQ (cR m BS N + cR m BS N) + R.ofQ (invSucc K)) := by
  have tr := taylor_rep hz4 hF hFe hF'e hBF hBF' hFuc hFB N
  have hu1 : R.Le (n1 (z + -z0)) (R.ofQ 1) := R.le_trans hz4 (R.ofQ_le (Q.invSucc_le_one _))
  have hpw : R.Le (n1 (pow (z + -z0) N)) (R.ofQ 1) :=
    R.le_trans (n1_pow_le_pw _ N) (R.pw_le_one (n1_nonneg _) hu1 N)
  have hη : R.Le (n1 (ofR (R.ofQ (invSucc K)) * pow (z + -z0) N)) (R.ofQ (invSucc K)) :=
    R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 (R.le_of_eqv (R.eqv_trans (n1_ofR _)
      (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg K))))) hpw (R.ofQ_le (Q.invSucc_nonneg K)) (n1_nonneg _))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc K)) (.const 1)) (e2 := .const (invSucc K)) fun _ => by
        show Q.Eqv (invSucc K * 1) (invSucc K); generalize invSucc K = a; pring)))
  exact R.le_trans (R.le_of_eqv (n1_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects (peval_mpoly _ K N _)))
    (pa3 _ _ _)))) (R.le_trans (n1_add_le _ _) (R.add_le_add tr (R.le_trans (R.le_of_eqv (n1_neg _)) hη)))

/-! ### Dilation -/

/-- `v ↦ p(cv)`. -/
def pdil (c : C) : List C → List C
  | [] => []
  | a :: p => a :: pscale c (pdil c p)

theorem pdil_length (c : C) : ∀ p : List C, (pdil c p).length = p.length
  | [] => rfl
  | _ :: p => congrArg (· + 1) ((pscale_length c (pdil c p)).trans (pdil_length c p))

def dil_algL : CE := .add (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3)))
def dil_algR : CE := .add (.var 0) (.mul (.mul (.var 2) (.var 1)) (.var 3))

theorem dil_alg (a x c P : C) : Eqv (a + x * (c * P)) (a + (c * x) * P) := by
  have e : Eqv (dil_algL.toC [a, x, c, P]) (dil_algR.toC [a, x, c, P]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def pw_algL : CE := .mul (.var 0) (.mul (.var 1) (.var 2))
def pw_algR : CE := .mul (.mul (.var 1) (.var 0)) (.var 2)

theorem pw_alg (c P A : C) : Eqv (c * (P * A)) ((P * c) * A) := by
  have e : Eqv (pw_algL.toC [c, P, A]) (pw_algR.toC [c, P, A]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem peval_pdil (c : C) : ∀ (p : List C) (x : C), Eqv (peval (pdil c p) x) (peval p (c * x))
  | [], _ => eqv_refl _
  | a :: p, x => eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (eqv_trans (peval_pscale c _ x) (mul_respects (eqv_refl _) (peval_pdil c p x))))) (dil_alg a x c _)

theorem pcoef_pdil (c : C) : ∀ (p : List C) (j : Nat), Eqv (pcoef (pdil c p) j) (pow c j * pcoef p j)
  | [], _ => eqv_symm (mul_zero_eqv _)
  | _ :: _, 0 => eqv_symm (one_mul_eqv _)
  | _ :: p, j + 1 => eqv_trans (pcoef_pscale c _ j) (eqv_trans (mul_respects (eqv_refl _) (pcoef_pdil c p j))
      (pw_alg _ _ _))

end C

end TDLean.PureReal
