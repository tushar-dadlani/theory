/-
  TDLean.Constructive.Series -- functions on the reals from rational series with the bounds of
  `exp`.

  `R.exp` used only two facts about its Taylor sums `T_K`: on `|q| ≤ M`,

  * a **tail bound** `|T_L(q) − T_K(q)| ≤ M^K/K!` for `2M ≤ K ≤ L`;
  * a **Lipschitz bound** `|T_K(a) − T_K(b)| ≤ C |a − b|`, uniformly in `K`.

  `Series` packages any family of rational approximations with these bounds, and `R.ofSeries`
  builds the function on the reals the same way (degree `deg M n`, index `expIdx M n`), with
  regularity and `R.ofSeries_respects`. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.Fast
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-- **A series**: rational approximations `P q K` with the tail and Lipschitz bounds of `exp`. -/
structure Series where
  P : Q → Nat → Q
  tail : ∀ {q : Q} {M : Nat}, Le (abs q) (mq M) → ∀ {K L : Nat}, 2 * M ≤ K → K ≤ L →
    Le (abs (P q L - P q K)) (tm (mq M) K)
  lip : ∀ {a b : Q} {M : Nat}, Le (abs a) (mq M) → Le (abs b) (mq M) → ∀ K,
    Le (abs (P a K - P b K)) (ofInt (Cbd M : Int) * abs (a - b))

/-- `exp` is a series. -/
def expSeries : Series :=
  ⟨tay, fun hq _ _ hK hKL => tay_close hq hK hKL, fun ha hb K => tay_lip ha hb K⟩

/-- **The function on the reals** given by a series. -/
def R.ofSeries (S : Series) (x : R) : R where
  seq n := S.P (x.seq (expIdx (R.bound x) n)) (deg (R.bound x) n)
  reg m n := by
    -- split at the common degree `L = K m + K n`: tail, Lipschitz, tail
    have hu := R.bound_spec x (expIdx (R.bound x) m)
    have hv := R.bound_spec x (expIdx (R.bound x) n)
    have t1 := Q.le_trans (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (S.tail hu (le_deg _ m) (Nat.le_add_right (deg (R.bound x) m) (deg (R.bound x) n))))
      (tm_deg_le _ m)
    have t2 := Q.le_trans (S.lip hu hv (deg (R.bound x) m + deg (R.bound x) n))
      (Q.le_of_le_of_eqv (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _) (abs_nonneg _) (x.reg _ _))
        (Q.mul_add _ _ _))
    have t2' := Q.le_trans t2 (Q.add_le_add (lip_idx _ m) (lip_idx _ n))
    have t3 := Q.le_trans
      (S.tail hv (le_deg _ n) (Nat.le_add_left (deg (R.bound x) n) (deg (R.bound x) m)))
      (tm_deg_le _ n)
    have tri := Q.le_of_eqv_of_le
      (Q.eqv_symm (Q.abs_respects (sub_split3
        (S.P (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m))
        (S.P (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m + deg (R.bound x) n))
        (S.P (x.seq (expIdx (R.bound x) n)) (deg (R.bound x) m + deg (R.bound x) n))
        (S.P (x.seq (expIdx (R.bound x) n)) (deg (R.bound x) n)))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add_le _ _)))
    exact Q.le_of_le_of_eqv (Q.le_trans tri (Q.add_le_add t1 (Q.add_le_add t2' t3)))
      (Q.eqv_trans (rearr_reg _ _ _ _) (Q.add_respects (invSucc_double m) (invSucc_double n)))

/-- **A series function respects equality of reals**, by Bishop's criterion with `N j = 8C(j+1)`. -/
theorem R.ofSeries_respects (S : Series) {x x' : R} (hx : R.Eqv x x') :
    R.Eqv (R.ofSeries S x) (R.ofSeries S x') :=
  R.eqv_of_eventually _ _ (fun j => 8 * Cbd (R.bound x + R.bound x') * (j + 1)) fun j m hm => by
    change Q.Le (Q.abs (S.P (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m) -
      S.P (x'.seq (expIdx (R.bound x') m)) (deg (R.bound x') m))) (invSucc j)
    dsimp only at hm
    have hC : 1 ≤ Cbd (R.bound x + R.bound x') := ceilQ_pos _
    generalize hCdef : Cbd (R.bound x + R.bound x') = C at hC hm
    have hu := R.bound_spec x (expIdx (R.bound x) m)
    have hu' := R.bound_spec x' (expIdx (R.bound x') m)
    have hu2 : Q.Le (Q.abs (x.seq (expIdx (R.bound x) m))) (mq (R.bound x + R.bound x')) :=
      Q.le_trans hu (ofInt_le (Int.ofNat_le.2 (Nat.le_add_right _ _)))
    have hu2' : Q.Le (Q.abs (x'.seq (expIdx (R.bound x') m))) (mq (R.bound x + R.bound x')) :=
      Q.le_trans hu' (ofInt_le (Int.ofNat_le.2 (Nat.le_add_left _ _)))
    have t1 := Q.le_trans (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (S.tail hu (le_deg _ m) (Nat.le_add_right (deg (R.bound x) m) (deg (R.bound x') m))))
      (tm_deg_le _ m)
    have t3 := Q.le_trans
      (S.tail hu' (le_deg _ m) (Nat.le_add_left (deg (R.bound x') m) (deg (R.bound x) m)))
      (tm_deg_le _ m)
    have h8 : 4 * C * (2 * j + 1 + 1) ≤ m + 1 := by
      have e : 4 * C * (2 * j + 1 + 1) = 8 * C * (j + 1) := by iring
      omega
    have hm2 : 2 * j + 1 ≤ m := by
      have := Nat.le_mul_of_pos_left (j + 1) hC
      have e : 8 * C * (j + 1) = 8 * (C * (j + 1)) := by iring
      omega
    have t2 := S.lip hu2 hu2' (deg (R.bound x) m + deg (R.bound x') m)
    rw [hCdef] at t2
    have t2b := Q.le_trans (Q.le_trans t2 (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _)
      (abs_nonneg _) (R.cross_close hx (le_expIdx _ m) (le_expIdx _ m))))
      (Q.le_of_le_of_eqv (Q.le_refl _) (err4_eqv C m))
    have t2c := Q.le_trans t2b (ofInt_mul_invSucc_le h8)
    have tri := Q.le_of_eqv_of_le
      (Q.eqv_symm (Q.abs_respects (sub_split3
        (S.P (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m))
        (S.P (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m + deg (R.bound x') m))
        (S.P (x'.seq (expIdx (R.bound x') m)) (deg (R.bound x) m + deg (R.bound x') m))
        (S.P (x'.seq (expIdx (R.bound x') m)) (deg (R.bound x') m)))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add_le _ _)))
    have tot := Q.le_of_le_of_eqv (Q.le_trans tri (Q.add_le_add t1 (Q.add_le_add t2c t3)))
      (Q.eqv_trans (rearr_resp _ _ _) (Q.add_respects (invSucc_double m) (Q.eqv_refl _)))
    exact Q.le_of_le_of_eqv (Q.le_trans tot (Q.add_le_add (invSucc_anti hm2) (Q.le_refl _)))
      (invSucc_double j)

end TDLean.Constructive
