/-
  TDLean.PureReal.PRamMoment -- **H440: even moments of a Ramanujan graph from the quadratic form, with no axioms at
  all** (move 9 of `docs/rh_status.md`, "Next": the moment link).

  For the adjacency matrix `A` of a graph `N` on `n` vertices with `Ram.Ramanujan N q`, `A` symmetric (a decidable
  check against its transpose `Ram.transp`) and every row summing to `q + 1` (`Ram.rowsOk`), no eigenvectors:
  * `A` is self-adjoint for `⟨·,·⟩` (`Ram.inner_sym`), so `⟨u, A^{j+m} v⟩ = ⟨A^m u, A^j v⟩` (`Ram.inner_shift`);
  * `A` preserves `Σ v = 0` (`Ram.sum_applyA`) and the constants (`Ram.powA_ones`); iterating the quadratic form,
    `‖A^m w‖² ≤ (4q)^m ‖w‖²` on `1⊥` (`Ram.ram_iter`);
  * splitting `n·v = (Σv)·1 + w` with `Σ w = 0` (`Ram.split_bound`),
    **`Ram.moment_even`**: `(q+1)^{2m} ≤ tr(A^{2m}) ≤ (q+1)^{2m} + (n − 1)(4q)^m`, where
    `tr(A^k) = Σᵢ ⟨eᵢ, A^k eᵢ⟩` (`Ram.trA`, over the rational unit vectors `Ram.unitsQ n`).

  Guards: `TDLean/Audit/PureRealWave540.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PRamanujan

set_option autoImplicit false

namespace TDLean.PureReal

namespace Ram

/-! ## Vectors -/

def vadd : List Q → List Q → List Q
  | [], v => v
  | x :: u, [] => x :: u
  | x :: u, y :: v => (x + y) :: vadd u v

def vscale (c : Q) : List Q → List Q
  | [] => []
  | x :: v => c * x :: vscale c v

def inner : List Q → List Q → Q
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: u, y :: v => x * y + inner u v

/-- Entrywise equality, same length. -/
def veqv : List Q → List Q → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | x :: u, y :: v => Q.Eqv x y ∧ veqv u v

def onesQ : Nat → List Q
  | 0 => []
  | n + 1 => 1 :: onesQ n

def zerosQ : Nat → List Q
  | 0 => []
  | n + 1 => 0 :: zerosQ n

def qp (c : Q) : Nat → Q
  | 0 => 1
  | k + 1 => qp c k * c

theorem veqv_refl : ∀ u : List Q, veqv u u
  | [] => trivial
  | _ :: u => ⟨Q.eqv_refl' _, veqv_refl u⟩

theorem veqv_symm : ∀ u v : List Q, veqv u v → veqv v u
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: u, _ :: v, h => ⟨Q.eqv_symm' h.1, veqv_symm u v h.2⟩

theorem veqv_trans : ∀ u v w : List Q, veqv u v → veqv v w → veqv u w
  | [], [], [], _, _ => trivial
  | [], [], _ :: _, _, h => h.elim
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | _ :: u, _ :: v, _ :: w, h1, h2 => ⟨Q.eqv_trans' h1.1 h2.1, veqv_trans u v w h1.2 h2.2⟩

theorem veqv_len : ∀ u v : List Q, veqv u v → u.length = v.length
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: u, _ :: v, h => congrArg Nat.succ (veqv_len u v h.2)

theorem vadd_veqv : ∀ u u' v v' : List Q, veqv u u' → veqv v v' → veqv (vadd u v) (vadd u' v')
  | [], [], _, _, _, h => h
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim
  | _ :: _, _ :: _, [], [], h, _ => h
  | _ :: _, _ :: _, [], _ :: _, _, h => h.elim
  | _ :: _, _ :: _, _ :: _, [], _, h => h.elim
  | _ :: u, _ :: u', _ :: v, _ :: v', h1, h2 =>
    ⟨Q.add_respects h1.1 h2.1, vadd_veqv u u' v v' h1.2 h2.2⟩

theorem vscale_veqv (c : Q) : ∀ u v : List Q, veqv u v → veqv (vscale c u) (vscale c v)
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: u, _ :: v, h => ⟨Q.mul_respects (Q.eqv_refl' c) h.1, vscale_veqv c u v h.2⟩

theorem vscale_vscale (a b : Q) : ∀ v : List Q, veqv (vscale a (vscale b v)) (vscale (a * b) v)
  | [] => trivial
  | x :: v => ⟨by show Q.Eqv (a * (b * x)) (a * b * x); generalize a = A; generalize b = B; generalize x = X; pring,
      vscale_vscale a b v⟩

theorem vscale_len (c : Q) : ∀ v : List Q, (vscale c v).length = v.length
  | [] => rfl
  | _ :: v => congrArg Nat.succ (vscale_len c v)

theorem vadd_len : ∀ u v : List Q, u.length = v.length → (vadd u v).length = u.length
  | [], _, h => h.symm
  | _ :: _, [], _ => rfl
  | _ :: u, _ :: v, h => congrArg Nat.succ (vadd_len u v (Nat.succ.inj h))

theorem onesQ_len : ∀ n, (onesQ n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (onesQ_len n)

/-! ## `dot` and `A·v` -/

theorem dot_veqv : ∀ (r : List Z) (u v : List Q), veqv u v → Q.Eqv (dot r u) (dot r v)
  | [], _, _, _ => Q.eqv_refl' _
  | _ :: _, [], [], _ => Q.eqv_refl' _
  | _ :: _, [], _ :: _, h => h.elim
  | _ :: _, _ :: _, [], h => h.elim
  | _ :: r, _ :: u, _ :: v, h => Q.add_respects (Q.mul_respects (Q.eqv_refl' _) h.1) (dot_veqv r u v h.2)

theorem dot_vadd : ∀ (r : List Z) (u v : List Q), Q.Eqv (dot r (vadd u v)) (dot r u + dot r v)
  | [], u, v => by
    show Q.Eqv (dot [] (vadd u v)) (0 + 0); exact (show Q.Eqv (0 : Q) (0 + 0) by pring)
  | a :: r, [], v => by
    show Q.Eqv (dot (a :: r) v) (0 + dot (a :: r) v); generalize dot (a :: r) v = D; pring
  | a :: r, x :: u, [] => by
    show Q.Eqv (dot (a :: r) (x :: u)) (dot (a :: r) (x :: u) + 0); generalize dot (a :: r) (x :: u) = D; pring
  | a :: r, x :: u, y :: v => by
    show Q.Eqv (zq a * (x + y) + dot r (vadd u v)) ((zq a * x + dot r u) + (zq a * y + dot r v))
    refine Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (dot_vadd r u v)) ?_
    generalize zq a = A; generalize dot r u = D; generalize dot r v = E; generalize x = X; generalize y = Y; pring

theorem dot_vscale (c : Q) : ∀ (r : List Z) (v : List Q), Q.Eqv (dot r (vscale c v)) (c * dot r v)
  | [], _ => by show Q.Eqv 0 (c * 0); generalize c = C; pring
  | _ :: _, [] => by show Q.Eqv 0 (c * 0); generalize c = C; pring
  | a :: r, x :: v => by
    show Q.Eqv (zq a * (c * x) + dot r (vscale c v)) (c * (zq a * x + dot r v))
    refine Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (dot_vscale c r v)) ?_
    generalize zq a = A; generalize dot r v = D; generalize x = X; generalize c = C; pring

theorem applyA_len (A : List (List Z)) (v : List Q) : (applyA A v).length = A.length := by
  induction A with
  | nil => rfl
  | cons r rs ih => exact congrArg Nat.succ ih

theorem applyA_veqv (A : List (List Z)) {u v : List Q} (h : veqv u v) : veqv (applyA A u) (applyA A v) := by
  induction A with
  | nil => trivial
  | cons r rs ih => exact ⟨dot_veqv r u v h, ih⟩

theorem applyA_vadd (A : List (List Z)) (u v : List Q) :
    veqv (applyA A (vadd u v)) (vadd (applyA A u) (applyA A v)) := by
  induction A with
  | nil => trivial
  | cons r rs ih => exact ⟨dot_vadd r u v, ih⟩

theorem applyA_vscale (A : List (List Z)) (c : Q) (v : List Q) :
    veqv (applyA A (vscale c v)) (vscale c (applyA A v)) := by
  induction A with
  | nil => trivial
  | cons r rs ih => exact ⟨dot_vscale c r v, ih⟩

/-- `A^k v`. -/
def powA (A : List (List Z)) : Nat → List Q → List Q
  | 0, v => v
  | k + 1, v => applyA A (powA A k v)

theorem powA_veqv (A : List (List Z)) : ∀ (k : Nat) {u v : List Q}, veqv u v → veqv (powA A k u) (powA A k v)
  | 0, _, _, h => h
  | k + 1, _, _, h => applyA_veqv A (powA_veqv A k h)

theorem powA_vadd (A : List (List Z)) : ∀ (k : Nat) (u v : List Q),
    veqv (powA A k (vadd u v)) (vadd (powA A k u) (powA A k v))
  | 0, u, v => veqv_refl _
  | k + 1, u, v => veqv_trans _ _ _ (applyA_veqv A (powA_vadd A k u v)) (applyA_vadd A _ _)

theorem powA_vscale (A : List (List Z)) (c : Q) : ∀ (k : Nat) (v : List Q),
    veqv (powA A k (vscale c v)) (vscale c (powA A k v))
  | 0, v => veqv_refl _
  | k + 1, v => veqv_trans _ _ _ (applyA_veqv A (powA_vscale A c k v)) (applyA_vscale A c _)

theorem powA_shift (A : List (List Z)) : ∀ (m : Nat) (u : List Q), powA A m (applyA A u) = powA A (m + 1) u
  | 0, _ => rfl
  | m + 1, u => by
    show applyA A (powA A m (applyA A u)) = applyA A (powA A (m + 1) u)
    rw [powA_shift A m u]

theorem powA_len (A : List (List Z)) (v : List Q) (h : v.length = A.length) : ∀ k, (powA A k v).length = A.length
  | 0 => h
  | _ + 1 => applyA_len A _

/-! ## Inner products -/

theorem inner_comm : ∀ u v : List Q, Q.Eqv (inner u v) (inner v u)
  | [], [] => Q.eqv_refl' _
  | [], _ :: _ => Q.eqv_refl' _
  | _ :: _, [] => Q.eqv_refl' _
  | x :: u, y :: v => Q.add_respects (Q.mul_comm x y) (inner_comm u v)

theorem inner_veqv_r : ∀ (u v v' : List Q), veqv v v' → Q.Eqv (inner u v) (inner u v')
  | [], _, _, _ => Q.eqv_refl' _
  | _ :: _, [], [], _ => Q.eqv_refl' _
  | _ :: _, [], _ :: _, h => h.elim
  | _ :: _, _ :: _, [], h => h.elim
  | _ :: u, _ :: v, _ :: v', h => Q.add_respects (Q.mul_respects (Q.eqv_refl' _) h.1) (inner_veqv_r u v v' h.2)

theorem inner_veqv_l (u u' v : List Q) (h : veqv u u') : Q.Eqv (inner u v) (inner u' v) :=
  Q.eqv_trans' (inner_comm u v) (Q.eqv_trans' (inner_veqv_r v u u' h) (inner_comm v u'))

theorem inner_vscale_l (c : Q) : ∀ u v : List Q, Q.Eqv (inner (vscale c u) v) (c * inner u v)
  | [], _ => by show Q.Eqv 0 (c * 0); generalize c = C; pring
  | _ :: _, [] => by show Q.Eqv 0 (c * 0); generalize c = C; pring
  | x :: u, y :: v => by
    show Q.Eqv (c * x * y + inner (vscale c u) v) (c * (x * y + inner u v))
    refine Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (inner_vscale_l c u v)) ?_
    generalize inner u v = D; generalize x = X; generalize y = Y; generalize c = C; pring

theorem inner_applyA : ∀ (A : List (List Z)) (u v : List Q), Q.Eqv (inner u (applyA A v)) (qfA A v u)
  | [], [], _ => Q.eqv_refl' _
  | [], _ :: _, _ => Q.eqv_refl' _
  | _ :: _, [], _ => Q.eqv_refl' _
  | r :: rs, x :: u, v => Q.add_respects (Q.eqv_refl' _) (inner_applyA rs u v)

theorem inner_self : ∀ v : List Q, Q.Eqv (inner v v) (sqSum v)
  | [] => Q.eqv_refl' _
  | _ :: v => Q.add_respects (Q.eqv_refl' _) (inner_self v)

theorem sqSum_veqv : ∀ u v : List Q, veqv u v → Q.Eqv (sqSum u) (sqSum v)
  | [], [], _ => Q.eqv_refl' _
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: u, _ :: v, h => Q.add_respects (Q.mul_respects h.1 h.1) (sqSum_veqv u v h.2)

theorem sumQ_veqv : ∀ u v : List Q, veqv u v → Q.Eqv (sumQ u) (sumQ v)
  | [], [], _ => Q.eqv_refl' _
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: u, _ :: v, h => Q.add_respects h.1 (sumQ_veqv u v h.2)

theorem sqSum_vscale (c : Q) : ∀ v : List Q, Q.Eqv (sqSum (vscale c v)) (c * c * sqSum v)
  | [] => by show Q.Eqv 0 (c * c * 0); generalize c = C; pring
  | x :: v => by
    show Q.Eqv (c * x * (c * x) + sqSum (vscale c v)) (c * c * (x * x + sqSum v))
    refine Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (sqSum_vscale c v)) ?_
    generalize sqSum v = D; generalize x = X; generalize c = C; pring

theorem sqSum_vadd : ∀ u v : List Q, Q.Eqv (sqSum (vadd u v)) (sqSum u + (inner u v + inner u v) + sqSum v)
  | [], v => by show Q.Eqv (sqSum v) (0 + (0 + 0) + sqSum v); generalize sqSum v = D; pring
  | x :: u, [] => by
    show Q.Eqv (sqSum (x :: u)) (sqSum (x :: u) + (0 + 0) + 0); generalize sqSum (x :: u) = D; pring
  | x :: u, y :: v => by
    show Q.Eqv ((x + y) * (x + y) + sqSum (vadd u v))
      ((x * x + sqSum u) + ((x * y + inner u v) + (x * y + inner u v)) + (y * y + sqSum v))
    refine Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (sqSum_vadd u v)) ?_
    generalize sqSum u = A; generalize sqSum v = B; generalize inner u v = I; generalize x = X; generalize y = Y
    pring

theorem sqSum_nonneg : ∀ v : List Q, Q.Le 0 (sqSum v)
  | [] => Q.le_refl _
  | x :: v => Q.add_nonneg (q_sq_nonneg x) (sqSum_nonneg v)

theorem inner_ones : ∀ v : List Q, Q.Eqv (inner (onesQ v.length) v) (sumQ v)
  | [] => Q.eqv_refl' _
  | x :: v => Q.add_respects (show Q.Eqv (1 * x) x by generalize x = X; pring) (inner_ones v)

theorem sumQ_ones : ∀ n, Q.Eqv (sumQ (onesQ n)) (zq (Z.ofNat n))
  | 0 => Q.eqv_refl' _
  | n + 1 => Q.eqv_trans' (Q.add_respects (Q.eqv_refl' 1) (sumQ_ones n))
      (show Q.Eqv (1 + zq (Z.ofNat n)) (zq (Z.ofNat (n + 1))) from
        Q.eqv_trans' (Q.ofZ_add 1 (Z.ofNat n)) (zq_eqv (by
          show Z.Eqv (1 + Z.ofNat n) (Z.ofNat (n + 1))
          show 1 + n + 0 = n + 1 + 0
          rw [Nat.add_comm 1 n])))

theorem sqSum_ones : ∀ n, Q.Eqv (sqSum (onesQ n)) (zq (Z.ofNat n))
  | 0 => Q.eqv_refl' _
  | n + 1 => Q.eqv_trans' (Q.add_respects (show Q.Eqv ((1 : Q) * 1) 1 by pring) (Q.eqv_refl' _))
      (Q.eqv_trans' (Q.add_respects (Q.eqv_refl' 1) (sqSum_ones n)) (Q.eqv_trans' (Q.eqv_symm' (Q.add_respects (Q.eqv_refl' 1) (sumQ_ones n))) (sumQ_ones (n + 1))))

/-! ## The transpose and self-adjointness -/

/-- Prepend `r` as a new first entry of the rows of `T` (missing entries of `r` are `0`). -/
def zipCons : List Z → List (List Z) → List (List Z)
  | r, [] => r.map (fun a => [a])
  | r, c :: cs => (hd r :: c) :: zipCons (tl r) cs

/-- **The transpose.** -/
def transp : List (List Z) → List (List Z)
  | [] => []
  | r :: rs => zipCons r (transp rs)

theorem qfA_nil_v : ∀ (T : List (List Z)) (w : List Q), Q.Eqv (qfA T [] w) 0
  | [], _ => Q.eqv_refl' _
  | _ :: _, [] => Q.eqv_refl' _
  | c :: cs, y :: w => by
    refine Q.eqv_trans' (Q.add_respects (Q.mul_respects (Q.eqv_refl' y) (dot_nil c)) (qfA_nil_v cs w)) ?_
    generalize y = Y; pring

theorem qfA_col (x : Q) (u : List Q) : ∀ (r : List Z) (w : List Q),
    Q.Eqv (qfA (r.map (fun a => [a])) (x :: u) w) (x * dot r w)
  | [], _ => by show Q.Eqv 0 (x * 0); generalize x = X; pring
  | _ :: _, [] => by show Q.Eqv 0 (x * 0); generalize x = X; pring
  | a :: r, y :: w => by
    show Q.Eqv (y * (zq a * x + dot [] u) + qfA (r.map (fun a => [a])) (x :: u) w) (x * (zq a * y + dot r w))
    refine Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (qfA_col x u r w)) ?_
    have e2 : Q.Eqv (dot [] u) 0 := Q.eqv_refl' _
    refine Q.eqv_trans' (Q.add_respects (Q.mul_respects (Q.eqv_refl' y) (Q.add_respects (Q.eqv_refl' _) e2))
      (Q.eqv_refl' _)) ?_
    generalize zq a = A; generalize dot r w = D; generalize x = X; generalize y = Y; pring

theorem qfA_zipCons (x : Q) (u : List Q) : ∀ (T : List (List Z)) (r : List Z) (w : List Q),
    Q.Eqv (qfA (zipCons r T) (x :: u) w) (x * dot r w + qfA T u w)
  | [], r, w => by
    refine Q.eqv_trans' (qfA_col x u r w) ?_
    have e : Q.Eqv (qfA [] u w) 0 := Q.eqv_refl' _
    refine Q.eqv_symm' (Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) e) ?_)
    generalize x * dot r w = D; pring
  | _ :: _, r, [] => by
    refine Q.eqv_trans' (qfA_nil_u _ _) ?_
    refine Q.eqv_symm' (Q.eqv_trans' (Q.add_respects (Q.mul_respects (Q.eqv_refl' x) (dot_nil r)) (qfA_nil_u _ u)) ?_)
    generalize x = X; pring
  | c :: cs, r, y :: w => by
    show Q.Eqv (y * (zq (hd r) * x + dot c u) + qfA (zipCons (tl r) cs) (x :: u) w)
      (x * dot r (y :: w) + (y * dot c u + qfA cs u w))
    refine Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (qfA_zipCons x u cs (tl r) w)) ?_
    refine Q.eqv_trans' ?_ (Q.add_respects (Q.mul_respects (Q.eqv_refl' x) (Q.eqv_symm' (dot_cons_r r y w)))
      (Q.eqv_refl' _))
    generalize zq (hd r) = A; generalize dot (tl r) w = D; generalize dot c u = E; generalize qfA cs u w = F
    generalize x = X; generalize y = Y; pring

theorem qfA_transp : ∀ (M : List (List Z)) (u v : List Q), Q.Eqv (qfA (transp M) u v) (qfA M v u)
  | [], _, [] => Q.eqv_refl' _
  | [], _, _ :: _ => Q.eqv_refl' _
  | r :: rs, [], v => Q.eqv_trans' (qfA_nil_v _ v) (Q.eqv_symm' (qfA_nil_u _ v))
  | r :: rs, x :: u, v => Q.eqv_trans' (qfA_zipCons x u (transp rs) r v)
      (Q.add_respects (Q.eqv_refl' _) (qfA_transp rs u v))

/-- **`A` is self-adjoint** when it equals its transpose. -/
theorem inner_sym {A : List (List Z)} (hs : matEqb A (transp A) = true) (u v : List Q) :
    Q.Eqv (inner u (applyA A v)) (inner (applyA A u) v) :=
  Q.eqv_trans' (inner_applyA A u v) (Q.eqv_trans' (matEqb_sound A (transp A) hs v u)
    (Q.eqv_trans' (qfA_transp A v u) (Q.eqv_trans' (Q.eqv_symm' (inner_applyA A v u)) (inner_comm _ _))))

/-- `⟨u, A^{j+m} v⟩ = ⟨A^m u, A^j v⟩`. -/
theorem inner_shift {A : List (List Z)} (hs : matEqb A (transp A) = true) (j : Nat) :
    ∀ (m : Nat) (u v : List Q), Q.Eqv (inner u (powA A (j + m) v)) (inner (powA A m u) (powA A j v))
  | 0, _, _ => Q.eqv_refl' _
  | m + 1, u, v => by
    show Q.Eqv (inner u (applyA A (powA A (j + m) v))) _
    refine Q.eqv_trans' (inner_sym hs u _) (Q.eqv_trans' (inner_shift hs j m (applyA A u) v) ?_)
    rw [powA_shift A m u]; exact Q.eqv_refl' _

/-! ## Regularity: the constants and `1⊥` -/

def zsum : List Z → Z
  | [] => 0
  | a :: r => a + zsum r

/-- Every row has length `n` and sums to `s`. -/
def rowsOk (n : Nat) (s : Z) : List (List Z) → Bool
  | [] => true
  | r :: rs => Nat.beq r.length n && zeqb (zsum r) s && rowsOk n s rs

theorem dotZ_onesQ : ∀ r : List Z, Q.Eqv (dot r (onesQ r.length)) (zq (zsum r))
  | [] => Q.eqv_refl' _
  | a :: r => by
    show Q.Eqv (zq a * 1 + dot r (onesQ r.length)) (zq (a + zsum r))
    refine Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (dotZ_onesQ r)) ?_
    unfold zq; generalize a = A; generalize zsum r = B; pring

theorem applyA_ones {n : Nat} {s : Z} : ∀ (A : List (List Z)), rowsOk n s A = true →
    veqv (applyA A (onesQ n)) (vscale (zq s) (onesQ A.length))
  | [], _ => trivial
  | r :: rs, h => by
    have h1 := band h
    have h2 := band h1.1
    have hl : r.length = n := Nat.eq_of_beq_eq_true h2.1
    refine ⟨?_, applyA_ones rs h1.2⟩
    show Q.Eqv (dot r (onesQ n)) (zq s * 1)
    rw [← hl]
    refine Q.eqv_trans' (dotZ_onesQ r) (Q.eqv_trans' (zq_eqv (zeqb_sound h2.2)) ?_)
    generalize zq s = S; pring

/-- **`A^m 1 = s^m·1`.** -/
theorem powA_ones {A : List (List Z)} {n : Nat} {s : Z} (hr : rowsOk n s A = true) (hn : A.length = n) :
    ∀ m, veqv (powA A m (onesQ n)) (vscale (qp (zq s) m) (onesQ n))
  | 0 => by
    show veqv (onesQ n) (vscale 1 (onesQ n))
    exact veqv_symm _ _ (vone (onesQ n))
  | m + 1 => by
    refine veqv_trans _ _ _ (applyA_veqv A (powA_ones hr hn m)) ?_
    refine veqv_trans _ _ _ (applyA_vscale A _ _) ?_
    refine veqv_trans _ _ _ (vscale_veqv _ _ _ (applyA_ones A hr)) ?_
    rw [hn]; exact vscale_vscale _ _ _
where
  vone : ∀ v : List Q, veqv (vscale 1 v) v
    | [] => trivial
    | x :: v => ⟨show Q.Eqv (1 * x) x by generalize x = X; pring, vone v⟩

/-- **`Σ(Aw) = s·Σw`** for `w` of length `n`. -/
theorem sum_applyA {A : List (List Z)} {n : Nat} {s : Z} (hs : matEqb A (transp A) = true)
    (hr : rowsOk n s A = true) (hn : A.length = n) {w : List Q} (hw : w.length = n) :
    Q.Eqv (sumQ (applyA A w)) (zq s * sumQ w) := by
  have h1 : Q.Eqv (inner (onesQ n) (applyA A w)) (sumQ (applyA A w)) := by
    have := inner_ones (applyA A w); rw [applyA_len, hn] at this; exact this
  refine Q.eqv_trans' (Q.eqv_symm' h1) (Q.eqv_trans' (inner_sym hs _ _) ?_)
  refine Q.eqv_trans' (inner_veqv_l _ _ w (applyA_ones A hr)) (Q.eqv_trans' (inner_vscale_l _ _ _) ?_)
  refine Q.mul_respects (Q.eqv_refl' _) ?_
  have := inner_ones w; rw [hw] at this; rw [hn]; exact this

/-! ## Iterating the quadratic form on `1⊥` -/

theorem map_len {α β : Type} (f : α → β) : ∀ L : List α, (L.map f).length = L.length
  | [] => rfl
  | _ :: L => congrArg Nat.succ (map_len f L)

theorem adjRows_len (N : List (List Nat)) : (adjRows N).length = N.length := map_len _ N

theorem zero_sum {N : List (List Nat)} {q : Nat} (hs : matEqb (adjRows N) (transp (adjRows N)) = true)
    (hr : rowsOk N.length (Z.ofNat (q + 1)) (adjRows N) = true) {w : List Q} (hw : w.length = N.length)
    (h0 : Q.Eqv (sumQ w) 0) : ∀ k, Q.Eqv (sumQ (powA (adjRows N) k w)) 0
  | 0 => h0
  | k + 1 => by
    have hn := adjRows_len N
    have hl : (powA (adjRows N) k w).length = N.length := by
      rw [← hn]; exact powA_len _ w (by rw [hn]; exact hw) k
    refine Q.eqv_trans' (sum_applyA hs hr hn hl) ?_
    refine Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (zero_sum hs hr hw h0 k)) ?_
    generalize zq (Z.ofNat (q + 1)) = S; pring

/-- **`‖A^m w‖² ≤ (4q)^m ‖w‖²` for `Σ w = 0`.** -/
theorem ram_iter {N : List (List Nat)} {q : Nat} (hR : Ramanujan N q)
    (hs : matEqb (adjRows N) (transp (adjRows N)) = true)
    (hr : rowsOk N.length (Z.ofNat (q + 1)) (adjRows N) = true) :
    ∀ (m : Nat) (w : List Q), w.length = N.length → Q.Eqv (sumQ w) 0 →
      Q.Le (sqSum (powA (adjRows N) m w)) (qp (zq (Z.ofNat (4 * q))) m * sqSum w)
  | 0, w, _, _ => Q.le_of_le_of_eqv (Q.le_refl _) (show Q.Eqv (sqSum w) (1 * sqSum w) by generalize sqSum w = D; pring)
  | m + 1, w, hw, h0 => by
    have hn := adjRows_len N
    have hl : (powA (adjRows N) m w).length = N.length := by rw [← hn]; exact powA_len _ w (by rw [hn]; exact hw) m
    have hz : Q.Eqv (sumQ (powA (adjRows N) m w)) 0 := zero_sum hs hr hw h0 m
    have h1 := hR _ hl hz
    have h2 := ram_iter hR hs hr m w hw h0
    have hF : Q.Le 0 (zq (Z.ofNat (4 * q))) := Q.ofNat_nonneg _
    refine Q.le_trans h1 (Q.le_trans (Q.mul_le_mul hF (Q.le_refl _) (sqSum_nonneg _) h2) (Q.le_of_eqv' ?_))
    show Q.Eqv (zq (Z.ofNat (4 * q)) * (qp (zq (Z.ofNat (4 * q))) m * sqSum w))
      (qp (zq (Z.ofNat (4 * q))) m * zq (Z.ofNat (4 * q)) * sqSum w)
    generalize zq (Z.ofNat (4 * q)) = F; generalize qp F m = P; generalize sqSum w = D; pring

/-! ## Splitting off the constants -/

theorem sumQ_vadd : ∀ u v : List Q, Q.Eqv (sumQ (vadd u v)) (sumQ u + sumQ v)
  | [], v => by show Q.Eqv (sumQ v) (0 + sumQ v); generalize sumQ v = D; pring
  | x :: u, [] => by show Q.Eqv (sumQ (x :: u)) (sumQ (x :: u) + 0); generalize sumQ (x :: u) = D; pring
  | x :: u, y :: v => by
    show Q.Eqv ((x + y) + sumQ (vadd u v)) ((x + sumQ u) + (y + sumQ v))
    refine Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (sumQ_vadd u v)) ?_
    generalize sumQ u = A; generalize sumQ v = B; generalize x = X; generalize y = Y; pring

theorem sumQ_vscale (c : Q) : ∀ v : List Q, Q.Eqv (sumQ (vscale c v)) (c * sumQ v)
  | [] => by show Q.Eqv 0 (c * 0); generalize c = C; pring
  | x :: v => by
    show Q.Eqv (c * x + sumQ (vscale c v)) (c * (x + sumQ v))
    refine Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (sumQ_vscale c v)) ?_
    generalize sumQ v = D; generalize x = X; generalize c = C; pring

theorem split3 (a b : Q) : ∀ v o : List Q, v.length = o.length →
    veqv (vscale a v) (vadd (vadd (vscale a v) (vscale (-b) o)) (vscale b o))
  | [], [], _ => trivial
  | x :: v, y :: o, h => ⟨by
      show Q.Eqv (a * x) ((a * x + -b * y) + b * y)
      generalize a = A; generalize b = B; generalize x = X; generalize y = Y; pring,
    split3 a b v o (Nat.succ.inj h)⟩

theorem inner_vscale_r (c : Q) (u v : List Q) : Q.Eqv (inner u (vscale c v)) (c * inner u v) :=
  Q.eqv_trans' (inner_comm _ _) (Q.eqv_trans' (inner_vscale_l c v u) (Q.mul_respects (Q.eqv_refl' c) (inner_comm v u)))

theorem inner_onesR (u : List Q) : Q.Eqv (inner u (onesQ u.length)) (sumQ u) :=
  Q.eqv_trans' (inner_comm _ _) (inner_ones u)

/-- **The split**: with `w = n·v − (Σv)·1` (so `Σ w = 0`),
  `n²‖A^m v‖² = ‖A^m w‖² + n·(Σv)²·s^{2m}` and `‖w‖² = n²‖v‖² − n(Σv)²`. -/
theorem split_bound {N : List (List Nat)} {q : Nat} (hR : Ramanujan N q)
    (hs : matEqb (adjRows N) (transp (adjRows N)) = true)
    (hr : rowsOk N.length (Z.ofNat (q + 1)) (adjRows N) = true) (m : Nat) (v : List Q) (hv : v.length = N.length) :
    ∃ Y : Q, Q.Le 0 Y ∧
      Q.Le Y (qp (zq (Z.ofNat (4 * q))) m * (zq (Z.ofNat N.length) * zq (Z.ofNat N.length) * sqSum v -
        zq (Z.ofNat N.length) * sumQ v * sumQ v)) ∧
      Q.Eqv (zq (Z.ofNat N.length) * zq (Z.ofNat N.length) * sqSum (powA (adjRows N) m v))
        (Y + zq (Z.ofNat N.length) * (sumQ v * qp (zq (Z.ofNat (q + 1))) m) * (sumQ v * qp (zq (Z.ofNat (q + 1))) m)) := by
  have hn := adjRows_len N
  generalize hA : adjRows N = A at hs hr hn
  generalize hk : N.length = n at hv hr hn
  generalize hnn : zq (Z.ofNat n) = nn
  generalize hS : sumQ v = S
  have ho : (onesQ n).length = n := onesQ_len n
  let w := vadd (vscale nn v) (vscale (-S) (onesQ n))
  have hwl : w.length = n := by
    show (vadd (vscale nn v) (vscale (-S) (onesQ n))).length = n
    rw [vadd_len _ _ (by rw [vscale_len, vscale_len, ho, hv]), vscale_len, hv]
  have hw0 : Q.Eqv (sumQ w) 0 := by
    refine Q.eqv_trans' (sumQ_vadd _ _) (Q.eqv_trans' (Q.add_respects (sumQ_vscale _ _) (sumQ_vscale _ _)) ?_)
    refine Q.eqv_trans' (Q.add_respects (Q.mul_respects (Q.eqv_refl' _) (show Q.Eqv (sumQ v) S by rw [hS]; exact Q.eqv_refl' _))
      (Q.mul_respects (Q.eqv_refl' _) (show Q.Eqv (sumQ (onesQ n)) nn by rw [← hnn]; exact sumQ_ones n))) ?_
    generalize nn = X; generalize S = Y; pring
  have hww : Q.Eqv (sqSum w) (nn * nn * sqSum v - nn * S * S) := by
    refine Q.eqv_trans' (sqSum_vadd _ _) ?_
    have i1 : Q.Eqv (inner (vscale nn v) (vscale (-S) (onesQ n))) (nn * (-S * S)) := by
      refine Q.eqv_trans' (inner_vscale_l _ _ _) (Q.mul_respects (Q.eqv_refl' _)
        (Q.eqv_trans' (inner_vscale_r _ _ _) (Q.mul_respects (Q.eqv_refl' _) ?_)))
      have := inner_onesR v; rw [hv, hS] at this; exact this
    have i2 : Q.Eqv (sqSum (vscale (-S) (onesQ n))) (-S * -S * nn) := by
      refine Q.eqv_trans' (sqSum_vscale _ _) (Q.mul_respects (Q.eqv_refl' _) ?_)
      rw [← hnn]; exact sqSum_ones n
    refine Q.eqv_trans' (Q.add_respects (Q.add_respects (sqSum_vscale _ _) (Q.add_respects i1 i1)) i2) ?_
    generalize sqSum v = D; generalize nn = X; generalize S = Y; pring
  -- `A^m (n v) = A^m w + S s^m · 1`
  generalize hP : qp (zq (Z.ofNat (q + 1))) m = P
  have hones : veqv (powA A m (vscale S (onesQ n))) (vscale (S * P) (onesQ n)) := by
    refine veqv_trans _ _ _ (powA_vscale A S m _) (veqv_trans _ _ _ (vscale_veqv _ _ _ (powA_ones hr hn m)) ?_)
    rw [hP]; exact vscale_vscale _ _ _
  have hsplit : veqv (powA A m (vscale nn v)) (vadd (powA A m w) (vscale (S * P) (onesQ n))) := by
    refine veqv_trans _ _ _ (powA_veqv A m (split3 nn S v (onesQ n) (by rw [hv, ho]))) ?_
    refine veqv_trans _ _ _ (powA_vadd A m _ _) ?_
    exact vadd_veqv _ _ _ _ (veqv_refl _) hones
  have hlw : (powA A m w).length = n := by rw [← hn]; exact powA_len A w (by rw [hn]; exact hwl) m
  have hz : Q.Eqv (sumQ (powA A m w)) 0 := by
    have := zero_sum (N := N) (q := q) (by rw [hA]; exact hs) (by rw [hA, hk]; exact hr) (w := w) (by rw [hk]; exact hwl)
      hw0 m
    rw [hA] at this; exact this
  have hin : Q.Eqv (inner (powA A m w) (vscale (S * P) (onesQ n))) 0 := by
    refine Q.eqv_trans' (inner_vscale_r _ _ _) ?_
    have := inner_onesR (powA A m w); rw [hlw] at this
    refine Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (Q.eqv_trans' this hz)) ?_
    generalize S * P = X; pring
  refine ⟨sqSum (powA A m w), sqSum_nonneg _, ?_, ?_⟩
  · have h := ram_iter hR (by rw [hA]; exact hs) (by rw [hA, hk]; exact hr) m w (by rw [hk]; exact hwl)
      hw0
    rw [hA] at h
    exact Q.le_of_le_of_eqv h (Q.mul_respects (Q.eqv_refl' _) hww)
  · have e1 : Q.Eqv (nn * nn * sqSum (powA A m v)) (sqSum (powA A m (vscale nn v))) :=
      Q.eqv_symm' (Q.eqv_trans' (sqSum_veqv _ _ (powA_vscale A nn m v)) (sqSum_vscale _ _))
    refine Q.eqv_trans' e1 (Q.eqv_trans' (sqSum_veqv _ _ hsplit) (Q.eqv_trans' (sqSum_vadd _ _) ?_))
    have e3 : Q.Eqv (sqSum (vscale (S * P) (onesQ n))) (S * P * (S * P) * nn) := by
      refine Q.eqv_trans' (sqSum_vscale _ _) (Q.mul_respects (Q.eqv_refl' _) ?_)
      rw [← hnn]; exact sqSum_ones n
    refine Q.eqv_trans' (Q.add_respects (Q.add_respects (Q.eqv_refl' _) (Q.add_respects hin hin)) e3) ?_
    generalize sqSum (powA A m w) = Y; generalize S * P = X; generalize nn = Z0; pring
/-! ## The trace -/

/-- The rational unit vectors of length `n`. -/
def unitsQ : Nat → List (List Q)
  | 0 => []
  | n + 1 => (1 :: zerosQ n) :: (unitsQ n).map (fun e => 0 :: e)

/-- **`tr(A^k) = Σᵢ ⟨eᵢ, A^k eᵢ⟩`** over a list of vectors (the unit vectors `Ram.unitsQ n`). -/
def trA (A : List (List Z)) (k : Nat) : List (List Q) → Q
  | [] => 0
  | e :: L => inner e (powA A k e) + trA A k L

/-- Every vector has length `n`, sum `1` and square norm `1`. -/
def allUnit (n : Nat) : List (List Q) → Prop
  | [] => True
  | e :: L => e.length = n ∧ Q.Eqv (sumQ e) 1 ∧ Q.Eqv (sqSum e) 1 ∧ allUnit n L

theorem zerosQ_props : ∀ n, (zerosQ n).length = n ∧ Q.Eqv (sumQ (zerosQ n)) 0 ∧ Q.Eqv (sqSum (zerosQ n)) 0
  | 0 => ⟨rfl, Q.eqv_refl' _, Q.eqv_refl' _⟩
  | n + 1 => by
    have ih := zerosQ_props n
    refine ⟨congrArg Nat.succ ih.1, Q.eqv_trans' (Q.add_respects (Q.eqv_refl' 0) ih.2.1) (by pring),
      Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) ih.2.2) (by pring)⟩

theorem allUnit_shift {n : Nat} : ∀ L : List (List Q), allUnit n L → allUnit (n + 1) (L.map (fun e => 0 :: e))
  | [], _ => trivial
  | e :: L, h => ⟨congrArg Nat.succ h.1,
      Q.eqv_trans' (Q.add_respects (Q.eqv_refl' 0) h.2.1) (by pring),
      Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) h.2.2.1) (by pring), allUnit_shift L h.2.2.2⟩

theorem unitsQ_ok : ∀ n, allUnit n (unitsQ n) ∧ (unitsQ n).length = n
  | 0 => ⟨trivial, rfl⟩
  | n + 1 => by
    have ih := unitsQ_ok n
    have hz := zerosQ_props n
    refine ⟨⟨congrArg Nat.succ hz.1, Q.eqv_trans' (Q.add_respects (Q.eqv_refl' 1) hz.2.1) (by pring),
      Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) hz.2.2) (by pring), allUnit_shift _ ih.1⟩, ?_⟩
    show ((unitsQ n).map (fun e => 0 :: e)).length + 1 = n + 1
    rw [map_len, ih.2]

theorem q_le_cancel {c X Y : Q} (hc : Q.Lt 0 c) (h : Q.Le (c * X) (c * Y)) : Q.Le X Y := by
  refine q_le_of_sub_nonneg (q_nonneg_of_mul hc ?_)
  have h1 := Q.add_le_add h (Q.le_refl (-(c * X)))
  refine Q.le_of_eqv_of_le (show Q.Eqv (c * X + -(c * X)) 0 by generalize c * X = D; pring)
    (Q.le_of_le_of_eqv h1 ?_)
  generalize c = C; generalize X = A; generalize Y = B; pring

theorem zq_succ (k : Nat) : Q.Eqv (zq (Z.ofNat (k + 1))) (zq (Z.ofNat k) + 1) :=
  Q.eqv_trans' (zq_eqv (show Z.Eqv (Z.ofNat (k + 1)) (Z.ofNat k + 1) from rfl)) (Q.eqv_symm' (Q.ofZ_add _ _))

theorem q_mul_pos {a b : Q} (ha : Q.Lt 0 a) (hb : Q.Lt 0 b) : Q.Lt 0 (a * b) := by
  have h1 : Z.Lt 0 a.num := Z.lt_respects (by pring) (by pring) ha
  have h2 : Z.Lt 0 b.num := Z.lt_respects (by pring) (by pring) hb
  have h3 : Z.Lt 0 (a.num * b.num) := Z.mul_pos h1 h2
  exact Z.lt_respects (by pring) (by pring) h3

theorem qp_nonneg {c : Q} (h : Q.Le 0 c) : ∀ m, Q.Le 0 (qp c m)
  | 0 => (by decide : Q.Le 0 1)
  | m + 1 => q_mul_nonneg (qp_nonneg h m) h

theorem zq_pos_nat {n : Nat} (h : 0 < n) : Q.Lt 0 (zq (Z.ofNat n)) := by
  have h2 : Z.Lt 0 (Z.ofNat n) := by
    show 0 + 0 < n + 0
    rw [Nat.add_zero, Nat.add_zero]; exact h
  exact Z.mul_lt_mul_pos_right h2 Z.one_pos

/-- The bookkeeping of one unit vector in the trace sum. -/
theorem sum_step {n P F X T Y K K' : Q} (hYe : Q.Eqv (n * n * X) (Y + n * P * P)) (hY0 : Q.Le 0 Y)
    (hY1 : Q.Le Y (F * (n * n - n))) (ih1 : Q.Le (K * (n * P * P)) (n * n * T))
    (ih2 : Q.Le (n * n * T) (K * (n * P * P + F * (n * n - n)))) (hK : Q.Eqv K' (K + 1)) :
    Q.Le (K' * (n * P * P)) (n * n * (X + T)) ∧ Q.Le (n * n * (X + T)) (K' * (n * P * P + F * (n * n - n))) := by
  constructor
  · refine Q.le_of_eqv_of_le (Q.mul_respects (Q.eqv_symm' hK) (Q.eqv_refl' _)) ?_
    have h := Q.add_le_add (Q.le_of_le_of_eqv (Q.add_le_add hY0 (Q.le_refl (n * P * P))) (Q.eqv_symm' hYe)) ih1
    refine Q.le_of_eqv_of_le ?_ (Q.le_of_le_of_eqv h ?_)
    · generalize n * P * P = D; generalize K = A; pring
    · generalize n * n = A; pring
  · refine Q.le_of_le_of_eqv ?_ (Q.mul_respects (Q.eqv_symm' hK) (Q.eqv_refl' _))
    have h := Q.add_le_add (Q.le_of_eqv_of_le (Q.eqv_symm' hYe) (Q.add_le_add hY1 (Q.le_refl (n * P * P)))) ih2
    refine Q.le_of_eqv_of_le ?_ (Q.le_of_le_of_eqv h ?_)
    · generalize n * n = A; pring
    · generalize n * P * P = D; generalize F * (n * n - n) = E; generalize K = A; pring

/-- **The even moments**: `(q+1)^{2m} ≤ tr(A^{2m}) ≤ (q+1)^{2m} + (n − 1)(4q)^m`. -/
theorem moment_even {N : List (List Nat)} {q : Nat} (hR : Ramanujan N q)
    (hs : matEqb (adjRows N) (transp (adjRows N)) = true)
    (hr : rowsOk N.length (Z.ofNat (q + 1)) (adjRows N) = true) (hn0 : 0 < N.length) (m : Nat) :
    Q.Le (qp (zq (Z.ofNat (q + 1))) m * qp (zq (Z.ofNat (q + 1))) m) (trA (adjRows N) (m + m) (unitsQ N.length)) ∧
    Q.Le (trA (adjRows N) (m + m) (unitsQ N.length))
      (qp (zq (Z.ofNat (q + 1))) m * qp (zq (Z.ofNat (q + 1))) m +
        (zq (Z.ofNat N.length) - 1) * qp (zq (Z.ofNat (4 * q))) m) := by
  generalize hP : qp (zq (Z.ofNat (q + 1))) m = P
  generalize hF : qp (zq (Z.ofNat (4 * q))) m = F
  -- the sum over a list of unit vectors of length `k`
  have key : ∀ L : List (List Q), allUnit N.length L →
      Q.Le (zq (Z.ofNat L.length) * (zq (Z.ofNat N.length) * P * P))
        (zq (Z.ofNat N.length) * zq (Z.ofNat N.length) * trA (adjRows N) (m + m) L) ∧
      Q.Le (zq (Z.ofNat N.length) * zq (Z.ofNat N.length) * trA (adjRows N) (m + m) L)
        (zq (Z.ofNat L.length) * (zq (Z.ofNat N.length) * P * P +
          F * (zq (Z.ofNat N.length) * zq (Z.ofNat N.length) - zq (Z.ofNat N.length)))) := by
    intro L
    induction L with
    | nil =>
      intro _
      have z : Q.Eqv (zq (Z.ofNat ([] : List (List Q)).length)) 0 := Q.eqv_refl' _
      constructor
      · refine Q.le_of_eqv' (Q.eqv_trans' (Q.mul_respects z (Q.eqv_refl' _)) ?_)
        show Q.Eqv _ (_ * 0); generalize zq (Z.ofNat N.length) = X; generalize P = W; pring
      · refine Q.le_of_eqv' (Q.eqv_trans' ?_ (Q.mul_respects (Q.eqv_symm' z) (Q.eqv_refl' _)))
        show Q.Eqv (_ * 0) _; generalize zq (Z.ofNat N.length) = X; generalize P = W; generalize F = V; pring
    | cons e L ih =>
      intro h
      have ih' := ih h.2.2.2
      obtain ⟨Y, hY0, hY1, hYe⟩ := split_bound hR hs hr m e h.1
      have he : Q.Eqv (inner e (powA (adjRows N) (m + m) e)) (sqSum (powA (adjRows N) m e)) :=
        Q.eqv_trans' (inner_shift hs m m e e) (inner_self _)
      have hS : Q.Eqv (sumQ e) 1 := h.2.1
      have hQ : Q.Eqv (sqSum e) 1 := h.2.2.1
      rw [hP] at hYe
      rw [hF] at hY1
      generalize zq (Z.ofNat N.length) = n at hYe hY1 ih' ⊢
      have hYe' : Q.Eqv (n * n * inner e (powA (adjRows N) (m + m) e)) (Y + n * P * P) := by
        refine Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) he) (Q.eqv_trans' hYe ?_)
        refine Q.add_respects (Q.eqv_refl' Y) ?_
        refine Q.eqv_trans' (Q.mul_respects (Q.mul_respects (Q.eqv_refl' _) (Q.mul_respects hS (Q.eqv_refl' _)))
          (Q.mul_respects hS (Q.eqv_refl' _))) ?_
        generalize P = W; pring
      have hY1' : Q.Le Y (F * (n * n - n)) := by
        refine Q.le_of_le_of_eqv hY1 (Q.mul_respects (Q.eqv_refl' _) ?_)
        refine Q.eqv_trans' (Q.sub_respects (Q.mul_respects (Q.eqv_refl' _) hQ)
          (Q.mul_respects (Q.mul_respects (Q.eqv_refl' _) hS) hS)) ?_
        pring
      exact sum_step hYe' hY0 hY1' ih'.1 ih'.2 (zq_succ L.length)
  have hu := unitsQ_ok N.length
  have k := key _ hu.1
  rw [hu.2] at k
  have hpos : Q.Lt 0 (zq (Z.ofNat N.length) * zq (Z.ofNat N.length)) := by
    have h1 : Q.Lt 0 (zq (Z.ofNat N.length)) := zq_pos_nat hn0
    exact Q.lt_of_le_of_lt (Q.le_of_eqv' (show Q.Eqv (0 : Q) (0 * 0) by pring)) (q_mul_pos h1 h1)
  constructor
  · refine q_le_cancel hpos (Q.le_of_eqv_of_le ?_ k.1)
    generalize zq (Z.ofNat N.length) = X; generalize P = W; pring
  · refine q_le_cancel hpos (Q.le_of_le_of_eqv k.2 ?_)
    generalize zq (Z.ofNat N.length) = X; generalize P = W; generalize F = V; pring

end Ram

end TDLean.PureReal
