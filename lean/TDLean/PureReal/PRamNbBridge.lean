/-
  TDLean.PureReal.PRamNbBridge -- **H445: the vector form of `tr A_{m+2}` is the walk-count form, with no axioms at
  all** (move 9 of `docs/rh_status.md`, "Next": the growth rung).

  * `Ram.pv A c D v = Σ_{k<D} c_k·Aᵏ v` (vector polynomials); `Ram.uP_poly`: the Chebyshev vectors are
    `x_k = u_k(A) v` with the other agent's coefficients `NB.uc q k` (so `Ram.nbV` is `A_{m+2} = u_{m+2}(A) − u_m(A)`);
  * `Ram.trNbV_poly`: `tr A_{m+2} = Σ_{k ≤ m+2} (u_{m+2}[k] − u_m[k])·tr(Aᵏ)` in the vector form;
  * **`Ram.trNbV_bridge`**: with `NB.trA_bridge` and `NB.nbA_tr_cheb`, `Ram.trNbV (adjRows N) q m (unitsQ n)` equals
    `NB.trNb N q n (m+2)`, the number of closed non-backtracking walks of length `m + 2` (`NB.nbA_walk`), for every
    graph whose neighbours are vertices.

  Guards: `TDLean/Audit/PureRealWave545.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PRamNbTrace
import TDLean.PureReal.PNbBridge308

set_option autoImplicit false

namespace TDLean.PureReal

namespace Ram

/-! ## Vector polynomials -/

/-- `Σ_{k<D} c_k·Aᵏ v` (starting from the zero vector of the length of `v`). -/
def pv (A : List (List Z)) (c : Nat → Z) : Nat → List Q → List Q
  | 0, v => zerosQ v.length
  | D + 1, v => vadd (pv A c D v) (vscale (zq (c D)) (powA A D v))

theorem zerosQ_len : ∀ n, (zerosQ n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zerosQ_len n)

theorem pv_len {A : List (List Z)} {v : List Q} (hv : v.length = A.length) (c : Nat → Z) :
    ∀ D, (pv A c D v).length = A.length
  | 0 => by show (zerosQ v.length).length = _; rw [zerosQ_len, hv]
  | D + 1 => by
    show (vadd _ _).length = _
    rw [vadd_len _ _ (by rw [vscale_len, powA_len A v hv D, pv_len hv c D]), pv_len hv c D]

theorem vadd_zero_r : ∀ (x y : List Q), x.length = y.length → veqv (vadd x (vscale 0 y)) x
  | [], [], _ => trivial
  | x :: u, y :: v, h => ⟨show Q.Eqv (x + 0 * y) x by generalize x = X; generalize y = Y; pring,
      vadd_zero_r u v (Nat.succ.inj h)⟩

theorem vscale_eqc {a b : Q} (h : Q.Eqv a b) : ∀ v : List Q, veqv (vscale a v) (vscale b v)
  | [] => trivial
  | x :: v => ⟨Q.mul_respects h (Q.eqv_refl' x), vscale_eqc h v⟩

theorem pv_congr (A : List (List Z)) (v : List Q) {c d : Nat → Z} (h : ∀ k, Z.Eqv (c k) (d k)) :
    ∀ D, veqv (pv A c D v) (pv A d D v)
  | 0 => veqv_refl _
  | D + 1 => vadd_veqv _ _ _ _ (pv_congr A v h D) (vscale_eqc (zq_eqv (h D)) _)

/-- Coefficients past the degree do not matter. -/
theorem pv_ext {A : List (List Z)} {v : List Q} (hv : v.length = A.length) {c : Nat → Z} (D : Nat) :
    ∀ E, (∀ j, D ≤ j → Z.Eqv (c j) 0) → veqv (pv A c (D + E) v) (pv A c D v)
  | 0, _ => veqv_refl _
  | E + 1, h => by
    show veqv (vadd (pv A c (D + E) v) (vscale (zq (c (D + E))) (powA A (D + E) v))) _
    refine veqv_trans _ _ _ (vadd_veqv _ _ _ _ (veqv_refl _) (vscale_eqc (zq_eqv (h _ (Nat.le_add_right D E))) _)) ?_
    refine veqv_trans _ _ _ (vadd_zero_r _ _ ?_) (pv_ext hv D E h)
    rw [pv_len hv, powA_len A v hv]

theorem vadd_scal2 (a b : Q) : ∀ v : List Q, veqv (vadd (vscale a v) (vscale b v)) (vscale (a + b) v)
  | [] => trivial
  | x :: v => ⟨show Q.Eqv (a * x + b * x) ((a + b) * x) by
      generalize a = A0; generalize b = B0; generalize x = X; pring, vadd_scal2 a b v⟩

/-- `x + a·y` in the coefficients. -/
theorem pv_comb {A : List (List Z)} {v : List Q} (hv : v.length = A.length) (c d : Nat → Z) (a : Z) :
    ∀ D, veqv (vadd (pv A c D v) (vscale (zq a) (pv A d D v))) (pv A (fun j => c j + a * d j) D v)
  | 0 => by
    show veqv (vadd (zerosQ v.length) (vscale (zq a) (zerosQ v.length))) (zerosQ v.length)
    generalize v.length = n
    induction n with
    | zero => trivial
    | succ n ih => exact ⟨show Q.Eqv (0 + zq a * 0) 0 by generalize zq a = A0; pring, ih⟩
  | D + 1 => by
    show veqv (vadd (vadd (pv A c D v) (vscale (zq (c D)) (powA A D v)))
      (vscale (zq a) (vadd (pv A d D v) (vscale (zq (d D)) (powA A D v)))))
      (vadd (pv A (fun j => c j + a * d j) D v) (vscale (zq (c D + a * d D)) (powA A D v)))
    have l1 := pv_len hv c D
    have l2 := pv_len hv d D
    have l3 := powA_len A v hv D
    refine veqv_trans _ _ _ (vadd_veqv _ _ _ _ (veqv_refl _) (vscale_vadd _ _ _)) ?_
    refine veqv_trans _ _ _ (vadd4 _ _ _ _ (by rw [vscale_len, l3, l1]) (by rw [vscale_len, l2, l1])
      (by rw [vscale_len, vscale_len, l3, l1])) ?_
    refine vadd_veqv _ _ _ _ (pv_comb hv c d a D) ?_
    refine veqv_trans _ _ _ (vadd_veqv _ _ _ _ (veqv_refl _) (vscale_vscale _ _ _)) ?_
    refine veqv_trans _ _ _ (vadd_scal2 _ _ _) (vscale_eqc ?_ _)
    generalize c D = C0; generalize d D = D0; generalize a = A0; unfold zq; pring

theorem dot_zerosQ : ∀ (r : List Z) (n : Nat), Q.Eqv (dot r (zerosQ n)) 0
  | [], _ => Q.eqv_refl' _
  | _ :: _, 0 => Q.eqv_refl' _
  | a :: r, n + 1 => Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (dot_zerosQ r n))
      (show Q.Eqv (zq a * 0 + 0) 0 by generalize zq a = A0; pring)

theorem applyA_zeros (A : List (List Z)) (n : Nat) : veqv (applyA A (zerosQ n)) (zerosQ A.length) := by
  induction A with
  | nil => trivial
  | cons r rs ih => exact ⟨dot_zerosQ r n, ih⟩

theorem vadd_zeros_l : ∀ (x : List Q), veqv (vadd (zerosQ x.length) x) x
  | [] => trivial
  | y :: x => ⟨show Q.Eqv (0 + y) y by generalize y = Y; pring, vadd_zeros_l x⟩

/-- `A·Σ c_k Aᵏ v = Σ (sh c)_k Aᵏ v`. -/
theorem applyA_pv {A : List (List Z)} {v : List Q} (hv : v.length = A.length) (c : Nat → Z) :
    ∀ D, veqv (applyA A (pv A c D v)) (pv A (NB.sh c) (D + 1) v)
  | 0 => by
    show veqv (applyA A (zerosQ v.length)) (vadd (zerosQ v.length) (vscale (zq 0) v))
    refine veqv_trans _ _ _ (applyA_zeros A _) ?_
    rw [← hv]
    exact veqv_symm _ _ (vadd_zero_r _ _ (by rw [zerosQ_len]))
  | D + 1 => by
    show veqv (applyA A (vadd (pv A c D v) (vscale (zq (c D)) (powA A D v))))
      (vadd (pv A (NB.sh c) (D + 1) v) (vscale (zq (c D)) (applyA A (powA A D v))))
    exact veqv_trans _ _ _ (applyA_vadd A _ _) (vadd_veqv _ _ _ _ (applyA_pv hv c D) (applyA_vscale A _ _))

theorem uc_zero (q : Nat) : ∀ k, (∀ j, k < j → Z.Eqv (NB.uc q k j) 0) ∧ (∀ j, k + 1 < j → Z.Eqv (NB.uc q (k + 1) j) 0)
  | 0 => by
    have h0 : ∀ j, 0 < j → Z.Eqv (NB.uc q 0 j) 0 := fun j hj => by
      cases j with
      | zero => exact absurd hj (Nat.lt_irrefl 0)
      | succ j => exact Z.eqv_refl _
    refine ⟨h0, fun j hj => ?_⟩
    cases j with
    | zero => exact absurd hj (Nat.not_lt_zero _)
    | succ j => exact h0 j (Nat.lt_of_succ_lt_succ hj)
  | k + 1 => by
    have ih := uc_zero q k
    refine ⟨ih.2, fun j hj => ?_⟩
    cases j with
    | zero => exact absurd hj (Nat.not_lt_zero _)
    | succ j =>
      have a := ih.2 j (Nat.lt_of_succ_lt_succ hj)
      have b := ih.1 (j + 1) (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_trans (Nat.lt_succ_self (k + 1)) hj))
      show Z.Eqv (NB.uc q (k + 1) j - Z.ofNat q * NB.uc q k (j + 1)) 0
      refine Z.eqv_trans (Z.sub_respects' a (Z.mul_respects (Z.eqv_refl _) b)) ?_
      pring
where
  Z.sub_respects' {a a' b b' : Z} (h1 : Z.Eqv a a') (h2 : Z.Eqv b b') : Z.Eqv (a - b) (a' - b') :=
    Z.add_respects h1 (Z.neg_respects h2)

/-- **The Chebyshev vectors are `u_k(A) v`.** -/
theorem uP_poly {A : List (List Z)} {v : List Q} (hv : v.length = A.length) (q : Nat) :
    ∀ k, veqv (uP A (zq (Z.ofNat q)) k v).1 (pv A (NB.uc q k) (k + 1) v) ∧
      veqv (uP A (zq (Z.ofNat q)) k v).2 (pv A (NB.uc q (k + 1)) (k + 2) v)
  | 0 => by
    have h1 : veqv v (pv A (NB.uc q 0) 1 v) := by
      show veqv v (vadd (zerosQ v.length) (vscale (zq (Z.ofNat 1)) v))
      exact veqv_symm _ _ (veqv_trans _ _ _ (vadd_veqv _ _ _ _ (veqv_refl _) (vscale_one v)) (vadd_zeros_l v))
    exact ⟨h1, veqv_trans _ _ _ (applyA_veqv A h1) (applyA_pv hv _ 1)⟩
  | k + 1 => by
    have ih := uP_poly hv q k
    refine ⟨ih.2, ?_⟩
    show veqv (vadd (applyA A (uP A (zq (Z.ofNat q)) k v).2) (vscale (-zq (Z.ofNat q)) (uP A (zq (Z.ofNat q)) k v).1)) _
    have hz := (uc_zero q k).1
    refine veqv_trans _ _ _ (vadd_veqv _ _ _ _ (veqv_trans _ _ _ (applyA_veqv A ih.2) (applyA_pv hv _ (k + 2)))
      (veqv_trans _ _ _ (vscale_veqv _ _ _ ih.1) (vscale_veqv _ _ _
        (veqv_symm _ _ (pv_ext hv (k + 1) 2 (fun j hj => hz j hj))))) ) ?_
    refine veqv_trans _ _ _ (vadd_veqv _ _ _ _ (veqv_refl _) (vscale_eqc (show Q.Eqv (-zq (Z.ofNat q)) (zq (-Z.ofNat q))
      by unfold zq; generalize Z.ofNat q = Q0; pring) _)) ?_
    refine veqv_trans _ _ _ (pv_comb hv _ _ _ (k + 3)) (pv_congr A v (fun j => ?_) (k + 3))
    show Z.Eqv (NB.sh (NB.uc q (k + 1)) j + -Z.ofNat q * NB.uc q k j)
      (NB.sh (NB.uc q (k + 1)) j - Z.ofNat q * NB.uc q k j)
    generalize NB.sh (NB.uc q (k + 1)) j = A0; generalize NB.uc q k j = B0; generalize Z.ofNat q = C0; pring

/-! ## Traces -/

/-- `Σ_{k<D} f k`. -/
def qsR (f : Nat → Q) : Nat → Q
  | 0 => 0
  | D + 1 => qsR f D + f D

theorem qsR_congr {f g : Nat → Q} (h : ∀ k, Q.Eqv (f k) (g k)) : ∀ D, Q.Eqv (qsR f D) (qsR g D)
  | 0 => Q.eqv_refl' _
  | D + 1 => Q.add_respects (qsR_congr h D) (h D)

theorem qsR_add (f g : Nat → Q) : ∀ D, Q.Eqv (qsR (fun k => f k + g k) D) (qsR f D + qsR g D)
  | 0 => by show Q.Eqv 0 (0 + 0); pring
  | D + 1 => by
    show Q.Eqv (qsR (fun k => f k + g k) D + (f D + g D)) ((qsR f D + f D) + (qsR g D + g D))
    refine Q.eqv_trans' (Q.add_respects (qsR_add f g D) (Q.eqv_refl' _)) ?_
    generalize qsR f D = A0; generalize qsR g D = B0; generalize f D = C0; generalize g D = D0; pring

theorem qsR_zq (f : Nat → Z) : ∀ D, Q.Eqv (qsR (fun k => zq (f k)) D) (zq (NB.zsumR f D))
  | 0 => Q.eqv_refl' _
  | D + 1 => Q.eqv_trans' (Q.add_respects (qsR_zq f D) (Q.eqv_refl' _)) (Q.ofZ_add _ _)

theorem inner_pv {A : List (List Z)} (c : Nat → Z) (e : List Q) :
    ∀ D, Q.Eqv (inner e (pv A c D e)) (qsR (fun k => zq (c k) * inner e (powA A k e)) D)
  | 0 => Q.eqv_trans' (inner_comm _ _) (NB.inner_zeros _ _)
  | D + 1 => Q.eqv_trans' (inner_vadd_r _ _ _) (Q.add_respects (inner_pv c e D) (inner_vscale_r _ _ _))

/-- `A_{m+2} = Σ_k (u_{m+2}[k] − u_m[k]) Aᵏ` on vectors. -/
theorem nbV_poly {A : List (List Z)} {v : List Q} (hv : v.length = A.length) (q m : Nat) :
    veqv (nbV A (zq (Z.ofNat q)) m v) (pv A (fun j => NB.uc q (m + 2) j + -1 * NB.uc q m j) (m + 3) v) := by
  have hz := (uc_zero q m).1
  refine veqv_trans _ _ _ (vadd_veqv _ _ _ _ (uP_poly hv q (m + 2)).1 (veqv_trans _ _ _ (vscale_veqv _ _ _
    (uP_poly hv q m).1) (vscale_veqv _ _ _ (veqv_symm _ _ (pv_ext hv (m + 1) 2 (fun j hj => hz j hj)))))) ?_
  refine veqv_trans _ _ _ (vadd_veqv _ _ _ _ (veqv_refl _) (vscale_eqc (show Q.Eqv (-1) (zq (-1)) by
    unfold zq; pring) _)) ?_
  exact pv_comb hv _ _ _ (m + 3)

/-- **`tr A_{m+2} = Σ_{k ≤ m+2} (u_{m+2}[k] − u_m[k]) tr(Aᵏ)`** in the vector form. -/
theorem trNbV_poly (A : List (List Z)) (q m : Nat) : ∀ L : List (List Q), (∀ e, List.Mem e L → e.length = A.length) →
    Q.Eqv (trNbV A (zq (Z.ofNat q)) m L)
      (qsR (fun k => zq (NB.uc q (m + 2) k + -1 * NB.uc q m k) * trA A k L) (m + 3))
  | [], _ => Q.eqv_symm' (Q.eqv_trans' (qsR_congr (g := fun _ => 0) (fun k => show Q.Eqv (_ * 0) 0 by
      generalize zq (NB.uc q (m + 2) k + -1 * NB.uc q m k) = X; pring) _) (qsR0 _))
  | e :: L, h => by
    have he := h e (List.Mem.head L)
    have ih := trNbV_poly A q m L (fun x hx => h x (List.Mem.tail e hx))
    show Q.Eqv (inner e (nbV A (zq (Z.ofNat q)) m e) + trNbV A (zq (Z.ofNat q)) m L) _
    refine Q.eqv_trans' (Q.add_respects (Q.eqv_trans' (inner_veqv_r _ _ _ (nbV_poly he q m)) (inner_pv _ e _)) ih) ?_
    refine Q.eqv_trans' (Q.eqv_symm' (qsR_add _ _ _)) (qsR_congr (fun k => ?_) _)
    show Q.Eqv (_ * inner e (powA A k e) + _ * trA A k L) (_ * (inner e (powA A k e) + trA A k L))
    generalize zq (NB.uc q (m + 2) k + -1 * NB.uc q m k) = X; generalize inner e (powA A k e) = I
    generalize trA A k L = T; pring
where
  qsR0 : ∀ D, Q.Eqv (qsR (fun _ => (0 : Q)) D) 0
    | 0 => Q.eqv_refl' _
    | D + 1 => Q.eqv_trans' (Q.add_respects (qsR0 D) (Q.eqv_refl' _)) (by pring)

theorem unitsQ_len_all (n : Nat) : ∀ e, List.Mem e (unitsQ n) → e.length = n := by
  have hu := (unitsQ_ok n).1
  generalize unitsQ n = L at hu
  intro e he
  induction he with
  | head _ => exact hu.1
  | tail _ _ ih => exact ih hu.2.2.2

/-- **The bridge**: the vector trace of `A_{m+2}` is the number of closed non-backtracking walks of length `m + 2`
  (`NB.trNb`), for every graph whose neighbours are vertices. -/
theorem trNbV_bridge {N : List (List Nat)} (hN : NB.InRange N) (q m : Nat) :
    Q.Eqv (trNbV (adjRows N) (zq (Z.ofNat q)) m (unitsQ N.length)) (zq (NB.trNb N q N.length (m + 2))) := by
  have hl : ∀ e, List.Mem e (unitsQ N.length) → e.length = (adjRows N).length := fun e he => by
    rw [adjRows_len]; exact unitsQ_len_all _ e he
  refine Q.eqv_trans' (trNbV_poly _ q m _ hl) ?_
  refine Q.eqv_trans' (qsR_congr (g := fun k => zq ((NB.uc q (m + 2) k - NB.uc q m k) * NB.trPw N N.length k))
    (fun k => ?_) _) ?_
  · refine Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (NB.trA_bridge hN k)) ?_
    refine Q.eqv_trans' (Q.eqv_symm' (zq_mul _ _)) (zq_eqv ?_)
    generalize NB.uc q (m + 2) k = A0; generalize NB.uc q m k = B0; generalize NB.trPw N N.length k = C0; pring
  · exact Q.eqv_trans' (qsR_zq _ _) (zq_eqv (Z.eqv_symm (NB.nbA_tr_cheb N q N.length m)))

end Ram

end TDLean.PureReal
