/-
  TDLean.PureReal.PNbPoly308 -- **the non-backtracking matrices as polynomials in `A` (Chebyshev form), and their
  traces as fixed combinations of `tr(Aᵏ)`**, with no axioms at all (H462).

  Polynomials are coefficient functions `Nat → Z`; `NB.sh f` is multiplication by `x`. For `q : Nat`:
  * `NB.pc q m` (the polynomial `p_m`): `p₀ = 1`, `p₁ = x`, `p₂ = x² − (q+1)`, `p_{m+3} = x·p_{m+2} − q·p_{m+1}`;
  * `NB.uc q m` (`u_m(x) = q^{m/2} U_m(x/2√q)`, Chebyshev of the second kind, scaled): `u₀ = 1`, `u₁ = x`,
    `u_{m+2} = x·u_{m+1} − q·u_m`;
  * `NB.apw N k x y` = `(Aᵏ)_{xy}` (`A·M` the sum over neighbour lists, as for `NB.nbA`).

  Theorems (for ANY neighbour lists `N`, no regularity needed):
  * **`NB.nbA_poly`**: `(A_m)_{xy} = Σ_{k ≤ D} p_m[k] · (Aᵏ)_{xy}` for every `D ≥ m`;
  * **`NB.pc_cheb`**: `p_{m+2}[k] = u_{m+2}[k] − u_m[k]` (so `A_{m+2} = u_{m+2}(A) − u_m(A)`);
  * **`NB.nbA_tr`**: `Σ_{x<n} (A_m)_{xx} = Σ_{k ≤ m} p_m[k] · tr(Aᵏ)` (`tr(Aᵏ) = NB.trPw N n k`);
  * **`NB.nbA_tr_cheb`**: `tr A_{m+2} = Σ_{k ≤ m+2} (u_{m+2}[k] − u_m[k]) · tr(Aᵏ)`.
  With `NB.nbA_walk` (`PNbWalk308`) the left sides count non-backtracking walks (closed ones for the trace).

  Guards: every declaration "does not depend on any axioms".
-/
import TDLean.PureReal.PNbList308

set_option autoImplicit false

namespace TDLean.PureReal

namespace NB

open Ram (countN getRow)

/-! ## Finite sums in `Z` -/

/-- `Σ_{k<n} f k`. -/
def zsumR (f : Nat → Z) : Nat → Z
  | 0 => 0
  | n + 1 => zsumR f n + f n

theorem zsumR_congr {f g : Nat → Z} (h : ∀ k, Z.Eqv (f k) (g k)) : ∀ n, Z.Eqv (zsumR f n) (zsumR g n)
  | 0 => Z.eqv_refl _
  | n + 1 => Z.add_respects (zsumR_congr h n) (h n)

theorem zsumL_congr {f g : Nat → Z} (h : ∀ z, Z.Eqv (f z) (g z)) : ∀ l, Z.Eqv (zsumL f l) (zsumL g l)
  | [] => Z.eqv_refl _
  | z :: l => Z.add_respects (h z) (zsumL_congr h l)

theorem zsumR_sub (f g : Nat → Z) : ∀ n, Z.Eqv (zsumR (fun k => f k - g k) n) (zsumR f n - zsumR g n)
  | 0 => by show Z.Eqv 0 (0 - 0); zring
  | n + 1 => by
    refine Z.eqv_trans (Z.add_respects (zsumR_sub f g n) (Z.eqv_refl _)) ?_
    show Z.Eqv (zsumR f n - zsumR g n + (f n - g n)) ((zsumR f n + f n) - (zsumR g n + g n))
    generalize zsumR f n = A; generalize zsumR g n = B; generalize f n = C; generalize g n = E; zring

theorem zsumR_mul (c : Z) (f : Nat → Z) : ∀ n, Z.Eqv (zsumR (fun k => c * f k) n) (c * zsumR f n)
  | 0 => by show Z.Eqv 0 (c * 0); zring
  | n + 1 => by
    refine Z.eqv_trans (Z.add_respects (zsumR_mul c f n) (Z.eqv_refl _)) ?_
    show Z.Eqv (c * zsumR f n + c * f n) (c * (zsumR f n + f n))
    generalize zsumR f n = A; generalize f n = B; zring

theorem zsumL_mul (c : Z) (f : Nat → Z) : ∀ l, Z.Eqv (zsumL (fun z => c * f z) l) (c * zsumL f l)
  | [] => by show Z.Eqv 0 (c * 0); zring
  | z :: l => by
    refine Z.eqv_trans (Z.add_respects (Z.eqv_refl _) (zsumL_mul c f l)) ?_
    show Z.Eqv (c * f z + c * zsumL f l) (c * (f z + zsumL f l))
    generalize zsumL f l = A; generalize f z = B; zring

theorem zsumL_zsumR (F : Nat → Nat → Z) (n : Nat) : ∀ l : List Nat,
    Z.Eqv (zsumL (fun z => zsumR (fun k => F z k) n) l) (zsumR (fun k => zsumL (fun z => F z k) l) n)
  | [] => by
    show Z.Eqv 0 (zsumR (fun _ => 0) n)
    induction n with
    | zero => exact Z.eqv_refl _
    | succ n ih => exact Z.eqv_trans ih (show Z.Eqv (zsumR (fun _ => 0) n) (zsumR (fun _ => 0) n + 0) by
        generalize zsumR (fun _ => (0 : Z)) n = A; zring)
  | z :: l => by
    refine Z.eqv_trans (Z.add_respects (Z.eqv_refl _) (zsumL_zsumR F n l)) ?_
    show Z.Eqv (zsumR (fun k => F z k) n + zsumR (fun k => zsumL (fun z => F z k) l) n)
      (zsumR (fun k => F z k + zsumL (fun z => F z k) l) n)
    clear zsumL_zsumR
    induction n with
    | zero => show Z.Eqv (0 + 0) 0; zring
    | succ n ih =>
      refine Z.eqv_trans ?_ (Z.add_respects ih (Z.eqv_refl _))
      show Z.Eqv ((zsumR (fun k => F z k) n + F z n) + (zsumR (fun k => zsumL (fun z => F z k) l) n + zsumL (fun z => F z n) l))
        ((zsumR (fun k => F z k) n + zsumR (fun k => zsumL (fun z => F z k) l) n) + (F z n + zsumL (fun z => F z n) l))
      generalize zsumR (fun k => F z k) n = A; generalize F z n = B
      generalize zsumR (fun k => zsumL (fun z => F z k) l) n = C; generalize zsumL (fun z => F z n) l = E; zring

theorem zsumR_zsumR (F : Nat → Nat → Z) (m : Nat) : ∀ n,
    Z.Eqv (zsumR (fun x => zsumR (fun k => F x k) n) m) (zsumR (fun k => zsumR (fun x => F x k) m) n)
  | 0 => by
    show Z.Eqv (zsumR (fun _ => 0) m) 0
    induction m with
    | zero => exact Z.eqv_refl _
    | succ m ih => exact Z.eqv_trans (Z.add_respects ih (Z.eqv_refl _)) (show Z.Eqv ((0 : Z) + 0) 0 by zring)
  | n + 1 => by
    refine Z.eqv_trans ?_ (Z.add_respects (zsumR_zsumR F m n) (Z.eqv_refl _))
    show Z.Eqv (zsumR (fun x => zsumR (fun k => F x k) n + F x n) m)
      (zsumR (fun x => zsumR (fun k => F x k) n) m + zsumR (fun x => F x n) m)
    clear zsumR_zsumR
    induction m with
    | zero => show Z.Eqv 0 (0 + 0); zring
    | succ m ih =>
      refine Z.eqv_trans (Z.add_respects ih (Z.eqv_refl _)) ?_
      show Z.Eqv ((zsumR (fun x => zsumR (fun k => F x k) n) m + zsumR (fun x => F x n) m) + (zsumR (fun k => F m k) n + F m n))
        ((zsumR (fun x => zsumR (fun k => F x k) n) m + zsumR (fun k => F m k) n) + (zsumR (fun x => F x n) m + F m n))
      generalize zsumR (fun x => zsumR (fun k => F x k) n) m = A; generalize zsumR (fun x => F x n) m = B
      generalize zsumR (fun k => F m k) n = C; generalize F m n = E; zring

/-! ## Polynomials -/

/-- Multiplication by `x`. -/
def sh (f : Nat → Z) : Nat → Z
  | 0 => 0
  | k + 1 => f k

/-- **`p_m`**: `p₀ = 1`, `p₁ = x`, `p₂ = x² − (q+1)`, `p_{m+3} = x·p_{m+2} − q·p_{m+1}`. -/
def pc (q : Nat) : Nat → Nat → Z
  | 0, k => Z.ofNat (dl k 0)
  | 1, k => sh (pc q 0) k
  | 2, k => sh (pc q 1) k - Z.ofNat (q + 1) * pc q 0 k
  | m + 3, k => sh (pc q (m + 2)) k - Z.ofNat q * pc q (m + 1) k

/-- **`u_m`** (scaled Chebyshev, second kind): `u₀ = 1`, `u₁ = x`, `u_{m+2} = x·u_{m+1} − q·u_m`. -/
def uc (q : Nat) : Nat → Nat → Z
  | 0, k => Z.ofNat (dl k 0)
  | 1, k => sh (uc q 0) k
  | m + 2, k => sh (uc q (m + 1)) k - Z.ofNat q * uc q m k

theorem sh_sub (f g : Nat → Z) : ∀ k, Z.Eqv (sh (fun j => f j - g j) k) (sh f k - sh g k)
  | 0 => by show Z.Eqv 0 (0 - 0); zring
  | _ + 1 => Z.eqv_refl _

theorem sh_congr {f g : Nat → Z} (h : ∀ k, Z.Eqv (f k) (g k)) : ∀ k, Z.Eqv (sh f k) (sh g k)
  | 0 => Z.eqv_refl _
  | k + 1 => h k

theorem cheb_aux (q : Nat) : ∀ m, (∀ k, Z.Eqv (pc q (m + 2) k) (uc q (m + 2) k - uc q m k)) ∧
    (∀ k, Z.Eqv (pc q (m + 3) k) (uc q (m + 3) k - uc q (m + 1) k))
  | 0 => by
    have h2 : ∀ k, Z.Eqv (pc q 2 k) (uc q 2 k - uc q 0 k) := fun k => by
      show Z.Eqv (sh (pc q 1) k - Z.ofNat (q + 1) * pc q 0 k) (sh (uc q 1) k - Z.ofNat q * uc q 0 k - uc q 0 k)
      have e : Z.Eqv (sh (pc q 1) k) (sh (uc q 1) k) := Z.eqv_refl _
      generalize sh (pc q 1) k = A at e ⊢; generalize sh (uc q 1) k = B at e ⊢
      have e0 : Z.Eqv (pc q 0 k) (uc q 0 k) := Z.eqv_refl _
      generalize pc q 0 k = C at e0 ⊢; generalize uc q 0 k = E at e0 ⊢
      refine Z.eqv_trans (Z.sub_respects e (Z.mul_respects (Z.eqv_refl _) e0)) ?_
      show Z.Eqv (B - Z.ofNat (q + 1) * E) (B - Z.ofNat q * E - E)
      refine Z.eqv_trans (Z.sub_respects (Z.eqv_refl _) (Z.mul_respects_left (Z.ofNat_add q 1) E)) ?_
      generalize Z.ofNat q = Q'; zring
    refine ⟨h2, fun k => ?_⟩
    show Z.Eqv (sh (pc q 2) k - Z.ofNat q * pc q 1 k) (sh (uc q 2) k - Z.ofNat q * uc q 1 k - uc q 1 k)
    have e1 : Z.Eqv (sh (pc q 2) k) (sh (uc q 2) k - uc q 1 k) :=
      Z.eqv_trans (sh_congr h2 k) (sh_sub (uc q 2) (uc q 0) k)
    have e2 : Z.Eqv (pc q 1 k) (uc q 1 k) := Z.eqv_refl _
    refine Z.eqv_trans (Z.sub_respects e1 (Z.mul_respects (Z.eqv_refl _) e2)) ?_
    generalize sh (uc q 2) k = A; generalize uc q 1 k = B; generalize Z.ofNat q = Q'; zring
  | m + 1 => by
    have ih := cheb_aux q m
    refine ⟨ih.2, fun k => ?_⟩
    show Z.Eqv (sh (pc q (m + 3)) k - Z.ofNat q * pc q (m + 2) k)
      ((sh (uc q (m + 3)) k - Z.ofNat q * uc q (m + 2) k) - (sh (uc q (m + 1)) k - Z.ofNat q * uc q m k))
    have e1 : Z.Eqv (sh (pc q (m + 3)) k) (sh (uc q (m + 3)) k - sh (uc q (m + 1)) k) :=
      Z.eqv_trans (sh_congr ih.2 k) (sh_sub _ _ k)
    refine Z.eqv_trans (Z.sub_respects e1 (Z.mul_respects (Z.eqv_refl _) (ih.1 k))) ?_
    generalize sh (uc q (m + 3)) k = A; generalize sh (uc q (m + 1)) k = B
    generalize uc q (m + 2) k = C; generalize uc q m k = E; generalize Z.ofNat q = Q'; zring

/-- **Chebyshev form**: `p_{m+2} = u_{m+2} − u_m`, i.e. `A_{m+2} = u_{m+2}(A) − u_m(A)`. -/
theorem pc_cheb (q m k : Nat) : Z.Eqv (pc q (m + 2) k) (uc q (m + 2) k - uc q m k) := (cheb_aux q m).1 k

/-! ## Powers of `A` and the polynomial form of `A_m` -/

/-- `(Aᵏ)_{xy}`. -/
def apw (N : List (List Nat)) : Nat → Nat → Nat → Z
  | 0, x, y => Z.ofNat (dl y x)
  | k + 1, x, y => zsumL (fun z => apw N k z y) (getRow N x)

/-- `A · (Σ_{k<n} c_k Aᵏ) = Σ_{k<n+1} (x·c)_k Aᵏ`. -/
theorem aop (N : List (List Nat)) (c : Nat → Z) (n x y : Nat) :
    Z.Eqv (zsumL (fun z => zsumR (fun k => c k * apw N k z y) n) (getRow N x))
      (zsumR (fun k => sh c k * apw N k x y) (n + 1)) := by
  refine Z.eqv_trans (zsumL_zsumR _ n _) ?_
  have e : ∀ k, Z.Eqv (zsumL (fun z => c k * apw N k z y) (getRow N x)) (c k * apw N (k + 1) x y) :=
    fun k => zsumL_mul (c k) (fun z => apw N k z y) (getRow N x)
  refine Z.eqv_trans (zsumR_congr e n) ?_
  clear e
  induction n with
  | zero => show Z.Eqv 0 (0 + 0 * apw N 0 x y); generalize apw N 0 x y = A; zring
  | succ n ih =>
    refine Z.eqv_trans (Z.add_respects ih (Z.eqv_refl _)) (Z.eqv_refl _)

theorem countN_sum (y : Nat) : ∀ l : List Nat, Z.Eqv (Z.ofNat (countN y l)) (zsumL (fun z => Z.ofNat (dl y z)) l)
  | [] => Z.eqv_refl _
  | k :: l => Z.eqv_trans (Z.ofNat_add _ _) (Z.add_respects (Z.eqv_refl _) (countN_sum y l))

theorem poly_aux (N : List (List Nat)) (q : Nat) (x0 y : Nat) : ∀ m, (∀ x D, m ≤ D →
      Z.Eqv (nbA N q m x y) (zsumR (fun k => pc q m k * apw N k x y) (D + 1))) ∧
    (∀ x D, m + 1 ≤ D → Z.Eqv (nbA N q (m + 1) x y) (zsumR (fun k => pc q (m + 1) k * apw N k x y) (D + 1)))
  | 0 => by
    have h0 : ∀ x D, 0 ≤ D → Z.Eqv (nbA N q 0 x y) (zsumR (fun k => pc q 0 k * apw N k x y) (D + 1)) := by
      intro x D _
      induction D with
      | zero =>
        show Z.Eqv (Z.ofNat (dl y x)) (0 + Z.ofNat 1 * Z.ofNat (dl y x))
        generalize Z.ofNat (dl y x) = A; zring
      | succ D ih =>
        refine Z.eqv_trans (ih (Nat.zero_le _)) ?_
        show Z.Eqv (zsumR (fun k => pc q 0 k * apw N k x y) (D + 1))
          (zsumR (fun k => pc q 0 k * apw N k x y) (D + 1) + Z.ofNat 0 * apw N (D + 1) x y)
        generalize zsumR (fun k => pc q 0 k * apw N k x y) (D + 1) = A; generalize apw N (D + 1) x y = B; zring
    refine ⟨h0, fun x D hD => ?_⟩
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, (Nat.succ_pred_eq_of_pos hD).symm⟩
    show Z.Eqv (Z.ofNat (countN y (getRow N x))) _
    refine Z.eqv_trans (countN_sum y _) (Z.eqv_trans (zsumL_congr (fun z => h0 z D' (Nat.zero_le _)) _) ?_)
    exact aop N (pc q 0) (D' + 1) x y
  | 0 + 1 => by
    refine ⟨(poly_aux N q x0 y 0).2, fun x D hD => ?_⟩
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, (Nat.succ_pred_eq_of_pos (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hD)).symm⟩
    have ih := poly_aux N q x0 y 0
    show Z.Eqv (zsumL (fun z => nbA N q 1 z y) (getRow N x) - Z.ofNat (q + 1) * Z.ofNat (dl y x)) _
    have a1 := Z.eqv_trans (zsumL_congr (fun z => ih.2 z D' (Nat.le_of_succ_le_succ hD)) _) (aop N (pc q 1) (D' + 1) x y)
    have a0 := ih.1 x (D' + 1) (Nat.zero_le _)
    refine Z.eqv_trans (Z.sub_respects a1 (Z.mul_respects (Z.eqv_refl _) a0)) ?_
    refine Z.eqv_trans (Z.sub_respects (Z.eqv_refl _) (Z.eqv_symm (zsumR_mul _ _ _))) ?_
    refine Z.eqv_trans (Z.eqv_symm (zsumR_sub _ _ _)) (zsumR_congr (fun k => ?_) _)
    show Z.Eqv (sh (pc q 1) k * apw N k x y - Z.ofNat (q + 1) * (pc q 0 k * apw N k x y))
      ((sh (pc q 1) k - Z.ofNat (q + 1) * pc q 0 k) * apw N k x y)
    generalize sh (pc q 1) k = A; generalize apw N k x y = B; generalize pc q 0 k = C
    generalize Z.ofNat (q + 1) = E; zring
  | m + 2 => by
    have ih := poly_aux N q x0 y (m + 1)
    refine ⟨ih.2, fun x D hD => ?_⟩
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, (Nat.succ_pred_eq_of_pos (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hD)).symm⟩
    show Z.Eqv (zsumL (fun z => nbA N q (m + 2) z y) (getRow N x) - Z.ofNat q * nbA N q (m + 1) x y) _
    have a1 := Z.eqv_trans (zsumL_congr (fun z => ih.2 z D' (Nat.le_of_succ_le_succ hD)) _)
      (aop N (pc q (m + 2)) (D' + 1) x y)
    have a0 := ih.1 x (D' + 1) (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_succ _) hD))
    refine Z.eqv_trans (Z.sub_respects a1 (Z.mul_respects (Z.eqv_refl _) a0)) ?_
    refine Z.eqv_trans (Z.sub_respects (Z.eqv_refl _) (Z.eqv_symm (zsumR_mul _ _ _))) ?_
    refine Z.eqv_trans (Z.eqv_symm (zsumR_sub _ _ _)) (zsumR_congr (fun k => ?_) _)
    show Z.Eqv (sh (pc q (m + 2)) k * apw N k x y - Z.ofNat q * (pc q (m + 1) k * apw N k x y))
      ((sh (pc q (m + 2)) k - Z.ofNat q * pc q (m + 1) k) * apw N k x y)
    generalize sh (pc q (m + 2)) k = A; generalize apw N k x y = B; generalize pc q (m + 1) k = C
    generalize Z.ofNat q = E; zring

/-- **`A_m = p_m(A)`**: `(A_m)_{xy} = Σ_{k ≤ D} p_m[k] (Aᵏ)_{xy}` for every `D ≥ m`. -/
theorem nbA_poly (N : List (List Nat)) (q m x y D : Nat) (hD : m ≤ D) :
    Z.Eqv (nbA N q m x y) (zsumR (fun k => pc q m k * apw N k x y) (D + 1)) :=
  (poly_aux N q 0 y m).1 x D hD

/-- `tr(Aᵏ)` over the first `n` vertices. -/
def trPw (N : List (List Nat)) (n k : Nat) : Z := zsumR (fun x => apw N k x x) n

/-- `tr(A_m)` over the first `n` vertices. -/
def trNb (N : List (List Nat)) (q n m : Nat) : Z := zsumR (fun x => nbA N q m x x) n

/-- **`tr A_m = Σ_{k ≤ m} p_m[k] · tr(Aᵏ)`.** -/
theorem nbA_tr (N : List (List Nat)) (q n m : Nat) :
    Z.Eqv (trNb N q n m) (zsumR (fun k => pc q m k * trPw N n k) (m + 1)) := by
  unfold trNb trPw
  refine Z.eqv_trans (zsumR_congr (fun x => nbA_poly N q m x x m (Nat.le_refl m)) n) ?_
  refine Z.eqv_trans (zsumR_zsumR _ n (m + 1)) (zsumR_congr (fun k => ?_) (m + 1))
  exact zsumR_mul (pc q m k) (fun x => apw N k x x) n

/-- **`tr A_{m+2} = Σ_{k ≤ m+2} (u_{m+2}[k] − u_m[k]) · tr(Aᵏ)`.** -/
theorem nbA_tr_cheb (N : List (List Nat)) (q n m : Nat) :
    Z.Eqv (trNb N q n (m + 2)) (zsumR (fun k => (uc q (m + 2) k - uc q m k) * trPw N n k) (m + 3)) :=
  Z.eqv_trans (nbA_tr N q n (m + 2))
    (zsumR_congr (fun k => Z.mul_respects_left (pc_cheb q m k) (trPw N n k)) (m + 3))

end NB

end TDLean.PureReal
