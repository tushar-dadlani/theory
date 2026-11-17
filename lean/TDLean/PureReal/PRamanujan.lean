/-
  TDLean.PureReal.PRamanujan -- **H400: Ramanujan graphs as a quadratic form, and an exact checker for it, with no
  axioms at all** (move 9 of `docs/rh_status.md`, stage 1).

  A graph on `n` vertices is a list `N` of neighbour lists (vertex `i` has neighbours `N[i]`, entries `< n`, with
  multiplicity); its adjacency matrix has `A i j` = the number of times `j` occurs in `N[i]` (`Ram.adjRows`). No
  eigenvalues are used:
  * **`Ram.Ramanujan N q`**: for every rational vector `v` of length `n` with `Σ vᵢ = 0`, `‖Av‖² ≤ 4q‖v‖²`. For a
    `(q+1)`-regular symmetric non-bipartite graph this says that every nontrivial adjacency eigenvalue has
    `|λ| ≤ 2√q`. (For a bipartite graph the sign vector has `‖Av‖² = (q+1)²‖v‖²`, so the predicate fails: bipartite
    graphs are excluded by the statement itself, and no certificate can pass for them.)
  * `Ram.qf M v = vᵀMv` for an integer matrix (rows as lists) and a rational vector. `Ram.qf_build`: for
    `M = c·11ᵀ + 4q·I − AᵀA` (`Ram.ramM`, built by rank-one updates) `vᵀMv = c(Σv)² + 4q‖v‖² − ‖Av‖²`.
  * **`Ram.psdChk`**: fraction-free Gaussian elimination (Bareiss) of a symmetric integer matrix, every division
    verified by a multiplication (`Ram.schurRows`), pivots `> 0` (or a zero pivot with a zero row). **`Ram.psd_sound`**:
    if it passes, `vᵀMv ≥ 0` for every rational `v`. The step: `a·vᵀMv = (a v₀ + b·w)² + p·wᵀM′w`.
  * **`Ram.ramChk N q c`** and **`Ram.ramChk_sound : ramChk N q c = true → Ramanujan N q`**, for any integer `c` (the
    `c·J` term vanishes on `Σ v = 0`; it only makes `M` definite on the constants, `c ≥ (q−1)²/n`).
  * Larger graphs: `Ram.ram_of_two` (the matrix `M` against a literal copy, then Bareiss on the literal: two kernel
    calls), and `Ram.psdRun` / **`Ram.runChk_sound`** (a run of `k` elimination steps between two literal matrices,
    one kernel call per chunk, chained by the caller).
  * `Ram.regChk`, `Ram.symChk`: decidable checks that `N` is `d`-regular and symmetric with entries `< n`.

  Guards: `TDLean/Audit/PureRealWave500.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.Rat

set_option autoImplicit false

namespace TDLean.PureReal

namespace Ram

/-! ## Small facts -/

/-- An integer as a rational. -/
def zq (a : Z) : Q := Q.ofZ a

theorem band {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  match a, b, h with
  | true, true, _ => ⟨rfl, rfl⟩

def zeqb (a b : Z) : Bool := Nat.beq (a.p + b.n) (b.p + a.n)
def zposb (a : Z) : Bool := Nat.blt a.n a.p

theorem zeqb_sound {a b : Z} (h : zeqb a b = true) : Z.Eqv a b := Nat.eq_of_beq_eq_true h

theorem zq_eqv {a b : Z} (h : Z.Eqv a b) : Q.Eqv (zq a) (zq b) := Z.mul_respects_left h 1

theorem zq_mul (a b : Z) : Q.Eqv (zq (a * b)) (zq a * zq b) := Q.eqv_symm' (Q.ofZ_mul a b)
theorem zq_sub (a b : Z) : Q.Eqv (zq (a - b)) (zq a - zq b) := by unfold zq; pring
theorem zq_zero : Q.Eqv (zq 0) 0 := Q.eqv_refl' _

theorem zposb_sound {a : Z} (h : zposb a = true) : Q.Lt 0 (zq a) := by
  have h1 : a.n + 1 ≤ a.p := Nat.le_of_ble_eq_true h
  have h2 : Z.Lt 0 a := by
    show 0 + a.n < a.p + 0
    rw [Nat.zero_add, Nat.add_zero]; exact h1
  exact Z.mul_lt_mul_pos_right h2 Z.one_pos

theorem q_mul_nonneg {a b : Q} (ha : Q.Le 0 a) (hb : Q.Le 0 b) : Q.Le 0 (a * b) :=
  Q.le_of_num_nonneg (Z.mul_nonneg (Q.num_nonneg_of_le ha) (Q.num_nonneg_of_le hb))

theorem q_neg_nonneg_of_not {x : Q} (h : ¬ Q.Le 0 x) : Q.Le 0 (-x) :=
  Z.le_respects (by pring) (by pring) (Z.le_of_lt' (Q.lt_of_not_le h)) |> fun h' =>
    Z.le_of_sum (X := 0 * x.den) (Y := -x.num * 1) (A := x.num * 1) (B := 0 * x.den) h' (by pring)

theorem q_sq_nonneg (x : Q) : Q.Le 0 (x * x) :=
  match Q.decLe 0 x with
  | isTrue h => q_mul_nonneg h h
  | isFalse h => Q.le_of_le_of_eqv (q_mul_nonneg (q_neg_nonneg_of_not h) (q_neg_nonneg_of_not h))
      (show Q.Eqv (-x * -x) (x * x) by generalize x = X; pring)

/-- **Cancelling a positive factor.** -/
theorem q_nonneg_of_mul {c X : Q} (hc : Q.Lt 0 c) (h : Q.Le 0 (c * X)) : Q.Le 0 X := by
  have hcn : Z.Lt 0 c.num := Z.lt_respects (by pring) (by pring) hc
  have h1 : Z.Le 0 (c.num * X.num) := Q.num_nonneg_of_le h
  exact Q.le_of_num_nonneg (Z.le_of_mul_le_mul_right (Z.le_respects (by pring) (by pring) h1) hcn)

theorem q_le_of_sub_nonneg {a b : Q} (h : Q.Le 0 (b - a)) : Q.Le a b :=
  Q.le_of_eqv_of_le (show Q.Eqv (0 + a) a by pring) (Q.le_of_le_of_eqv (Q.add_le_add h (Q.le_refl a))
    (show Q.Eqv ((b - a) + a) b by pring))

/-! ## Vectors and quadratic forms -/

/-- `r · v` (truncated to the shorter list). -/
def dot : List Z → List Q → Q
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: r, x :: v => zq a * x + dot r v

/-- `Σᵢ uᵢ (Mᵢ · v)`. -/
def qfA : List (List Z) → List Q → List Q → Q
  | [], _, _ => 0
  | _ :: _, _, [] => 0
  | r :: rs, v, y :: u => y * dot r v + qfA rs v u

/-- **The quadratic form** `vᵀMv`. -/
def qf (M : List (List Z)) (v : List Q) : Q := qfA M v v

def hd : List Z → Z
  | [] => 0
  | a :: _ => a

def tl : List Z → List Z
  | [] => []
  | _ :: r => r

theorem dot_nil (r : List Z) : Q.Eqv (dot r []) 0 := by
  cases r <;> exact Q.eqv_refl' _

theorem dot_cons_r (r : List Z) (x : Q) (w : List Q) : Q.Eqv (dot r (x :: w)) (zq (hd r) * x + dot (tl r) w) := by
  cases r with
  | nil => show Q.Eqv 0 (zq 0 * x + dot [] w); cases w <;> (show Q.Eqv 0 (Q.ofZ 0 * x + 0); generalize x = X; pring)
  | cons a r => exact Q.eqv_refl' _

theorem qfA_nil_u (M : List (List Z)) (w : List Q) : Q.Eqv (qfA M w []) 0 := by
  cases M <;> exact Q.eqv_refl' _

/-- Splitting off the first column. -/
theorem qfA_split (x : Q) (w : List Q) : ∀ (rest : List (List Z)) (u : List Q),
    Q.Eqv (qfA rest (x :: w) u) (x * dot (rest.map hd) u + qfA (rest.map tl) w u)
  | [], u => by
    show Q.Eqv 0 (x * dot [] u + qfA [] w u)
    cases u <;> (show Q.Eqv 0 (x * 0 + 0); generalize x = X; pring)
  | _ :: _, [] => by show Q.Eqv 0 (x * 0 + 0); generalize x = X; pring
  | r :: rs, y :: u => by
    show Q.Eqv (y * dot r (x :: w) + qfA rs (x :: w) u)
      (x * (zq (hd r) * y + dot (rs.map hd) u) + (y * dot (tl r) w + qfA (rs.map tl) w u))
    refine Q.eqv_trans' (Q.add_respects (Q.mul_respects (Q.eqv_refl' y) (dot_cons_r r x w)) (qfA_split x w rs u)) ?_
    generalize zq (hd r) = A; generalize dot (tl r) w = B; generalize dot (rs.map hd) u = C
    generalize qfA (rs.map tl) w u = D; generalize x = X; generalize y = Y
    pring

/-- **The step**: `vᵀMv = a x² + x(b·w) + x(b′·w) + wᵀRw` for `M = [[a, b], [b′, R]]`, `v = (x, w)`. -/
theorem qf_step (row : List Z) (rest : List (List Z)) (x : Q) (w : List Q) :
    Q.Eqv (qf (row :: rest) (x :: w))
      (zq (hd row) * x * x + x * dot (tl row) w + x * dot (rest.map hd) w + qf (rest.map tl) w) := by
  show Q.Eqv (x * dot row (x :: w) + qfA rest (x :: w) w) _
  refine Q.eqv_trans' (Q.add_respects (Q.mul_respects (Q.eqv_refl' x) (dot_cons_r row x w)) (qfA_split x w rest w)) ?_
  show Q.Eqv _ (zq (hd row) * x * x + x * dot (tl row) w + x * dot (rest.map hd) w + qfA (rest.map tl) w w)
  generalize zq (hd row) = A; generalize dot (tl row) w = B; generalize dot (rest.map hd) w = C
  generalize qfA (rest.map tl) w w = D; generalize x = X
  pring

/-! ## The Schur complement, verified by multiplication -/

/-- Row `i` of `p·M′ = a·R − b bᵀ`. -/
def schurRow (p a bi : Z) : List Z → List Z → List Z → Bool
  | [], [], [] => true
  | [], [], _ :: _ => false
  | [], _ :: _, _ => false
  | _ :: _, [], _ => false
  | _ :: _, _ :: _, [] => false
  | bj :: b, rj :: r, mj :: m => zeqb (p * mj) (a * rj - bi * bj) && schurRow p a bi b r m

theorem schurRow_sound (p a bi : Z) : ∀ (b r m : List Z), schurRow p a bi b r m = true → ∀ w : List Q,
    Q.Eqv (zq p * dot m w) (zq a * dot r w - zq bi * dot b w)
  | [], [], [], _, w => by
    show Q.Eqv (zq p * 0) (zq a * 0 - zq bi * 0)
    generalize zq p = P; generalize zq a = A; generalize zq bi = B; pring
  | [], [], _ :: _, h, _ => nomatch h
  | [], _ :: _, _, h, _ => nomatch h
  | _ :: _, [], _, h, _ => nomatch h
  | _ :: _, _ :: _, [], h, _ => nomatch h
  | bj :: b, rj :: r, mj :: m, h, w => by
    have hh := band h
    have e : Q.Eqv (zq p * zq mj) (zq a * zq rj - zq bi * zq bj) :=
      Q.eqv_trans' (Q.eqv_symm' (zq_mul p mj)) (Q.eqv_trans' (zq_eqv (zeqb_sound hh.1))
        (Q.eqv_trans' (zq_sub _ _) (Q.sub_respects (zq_mul a rj) (zq_mul bi bj))))
    cases w with
    | nil =>
      show Q.Eqv (zq p * 0) (zq a * 0 - zq bi * 0)
      generalize zq p = P; generalize zq a = A; generalize zq bi = B; pring
    | cons x w =>
      have ih := schurRow_sound p a bi b r m hh.2 w
      show Q.Eqv (zq p * (zq mj * x + dot m w)) (zq a * (zq rj * x + dot r w) - zq bi * (zq bj * x + dot b w))
      refine Q.eqv_trans' (show Q.Eqv (zq p * (zq mj * x + dot m w)) ((zq p * zq mj) * x + zq p * dot m w) by
        generalize zq p = P; generalize zq mj = M; generalize dot m w = D; generalize x = X; pring) ?_
      refine Q.eqv_trans' (Q.add_respects (Q.mul_respects e (Q.eqv_refl' x)) ih) ?_
      generalize zq p = P; generalize zq mj = M; generalize dot m w = D; generalize x = X
      generalize zq a = A; generalize zq rj = Rj; generalize dot r w = Dr; generalize zq bi = Bi
      generalize zq bj = Bj; generalize dot b w = Db
      pring

/-- All rows of `p·M′ = a·R − b bᵀ` (`bs` runs over the multipliers `bᵢ`). -/
def schurRows (p a : Z) (b : List Z) : List Z → List (List Z) → List (List Z) → Bool
  | [], [], [] => true
  | [], [], _ :: _ => false
  | [], _ :: _, _ => false
  | _ :: _, [], _ => false
  | _ :: _, _ :: _, [] => false
  | bi :: bs, r :: rs, m :: ms => schurRow p a bi b r m && schurRows p a b bs rs ms

theorem schurRows_sound (p a : Z) (b : List Z) : ∀ (bs : List Z) (R M : List (List Z)),
    schurRows p a b bs R M = true → ∀ w u : List Q,
      Q.Eqv (zq p * qfA M w u) (zq a * qfA R w u - dot bs u * dot b w)
  | [], [], [], _, w, u => by
    show Q.Eqv (zq p * 0) (zq a * 0 - dot [] u * dot b w)
    generalize zq p = P; generalize zq a = A; generalize dot b w = D; show Q.Eqv _ (A * 0 - 0 * D); pring
  | [], [], _ :: _, h, _, _ => nomatch h
  | [], _ :: _, _, h, _, _ => nomatch h
  | _ :: _, [], _, h, _, _ => nomatch h
  | _ :: _, _ :: _, [], h, _, _ => nomatch h
  | bi :: bs, r :: rs, m :: ms, h, w, u => by
    have hh := band h
    cases u with
    | nil =>
      show Q.Eqv (zq p * 0) (zq a * 0 - 0 * dot b w)
      generalize zq p = P; generalize zq a = A; generalize dot b w = D; pring
    | cons y u =>
      have hr := schurRow_sound p a bi b r m hh.1 w
      have ih := schurRows_sound p a b bs rs ms hh.2 w u
      show Q.Eqv (zq p * (y * dot m w + qfA ms w u))
        (zq a * (y * dot r w + qfA rs w u) - (zq bi * y + dot bs u) * dot b w)
      refine Q.eqv_trans' (show Q.Eqv (zq p * (y * dot m w + qfA ms w u)) (y * (zq p * dot m w) + zq p * qfA ms w u) by
        generalize zq p = P; generalize dot m w = D; generalize qfA ms w u = E; generalize y = Y; pring) ?_
      refine Q.eqv_trans' (Q.add_respects (Q.mul_respects (Q.eqv_refl' y) hr) ih) ?_
      generalize zq p = P; generalize dot m w = D; generalize qfA ms w u = E; generalize y = Y
      generalize zq a = A; generalize dot r w = Dr; generalize zq bi = Bi; generalize dot b w = Db
      generalize qfA rs w u = Er; generalize dot bs u = Du
      pring

/-! ## The checker -/

/-- Exact division (correct whenever the division is exact; the checker verifies it by multiplication). -/
def zdivE (x : Z) (d : Nat) : Z :=
  match Nat.ble x.n x.p with
  | true => ⟨(x.p - x.n) / d, 0⟩
  | false => ⟨0, (x.n - x.p) / d⟩

def schurRowC (p a bi : Z) : List Z → List Z → List Z
  | [], _ => []
  | _ :: _, [] => []
  | bj :: b, rj :: r => zdivE (a * rj - bi * bj) (p.p - p.n) :: schurRowC p a bi b r

def schurC (p a : Z) (b : List Z) : List Z → List (List Z) → List (List Z)
  | [], _ => []
  | _ :: _, [] => []
  | bi :: bs, r :: rs => schurRowC p a bi b r :: schurC p a b bs rs

def listEqb : List Z → List Z → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: r, b :: s => zeqb a b && listEqb r s

theorem listEqb_sound : ∀ (r s : List Z), listEqb r s = true → ∀ w : List Q, Q.Eqv (dot r w) (dot s w)
  | [], [], _, _ => Q.eqv_refl' _
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | a :: r, b :: s, h, w => by
    have hh := band h
    cases w with
    | nil => exact Q.eqv_refl' _
    | cons x w =>
      exact Q.add_respects (Q.mul_respects (zq_eqv (zeqb_sound hh.1)) (Q.eqv_refl' x)) (listEqb_sound r s hh.2 w)

def allZero : List Z → Bool
  | [] => true
  | a :: r => zeqb a 0 && allZero r

theorem allZero_sound : ∀ (r : List Z), allZero r = true → ∀ w : List Q, Q.Eqv (dot r w) 0
  | [], _, _ => Q.eqv_refl' _
  | a :: r, h, w => by
    have hh := band h
    cases w with
    | nil => exact Q.eqv_refl' _
    | cons x w =>
      refine Q.eqv_trans' (Q.add_respects (Q.mul_respects (zq_eqv (zeqb_sound hh.1)) (Q.eqv_refl' x))
        (allZero_sound r hh.2 w)) ?_
      show Q.Eqv (Q.ofZ 0 * x + 0) 0; generalize x = X; pring

/-- One elimination step, given the candidate Schur complement `M′`. -/
def psdStep (chk : Z → List (List Z) → Bool) (p a : Z) (b : List Z) (R M' : List (List Z)) : Bool :=
  schurRows p a b b R M' && chk a M'

/-- **The PSD checker**: Bareiss elimination with verified divisions (`p` = the previous pivot). -/
def psdChk : Nat → Z → List (List Z) → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | f + 1, p, row :: rest =>
    listEqb (tl row) (rest.map hd) &&
      (match zposb (hd row) with
       | true => psdStep (psdChk f) p (hd row) (tl row) (rest.map tl)
           (schurC p (hd row) (tl row) (tl row) (rest.map tl))
       | false => zeqb (hd row) 0 && allZero (tl row) && psdChk f p (rest.map tl))

/-- **A positive pivot**: `a·vᵀMv = (a v₀ + b·w)² + p·wᵀM′w`. -/
theorem step_pos {p : Z} {row : List Z} {rest M' : List (List Z)} (hp : Q.Lt 0 (zq p))
    (hb : listEqb (tl row) (rest.map hd) = true) (ha : Q.Lt 0 (zq (hd row)))
    (hS : schurRows p (hd row) (tl row) (tl row) (rest.map tl) M' = true) (hM : ∀ w : List Q, Q.Le 0 (qf M' w)) :
    ∀ v : List Q, Q.Le 0 (qf (row :: rest) v)
  | [] => Q.le_refl _
  | x :: w => by
    have hs' : Q.Eqv (qf (row :: rest) (x :: w))
        (zq (hd row) * x * x + x * dot (tl row) w + x * dot (tl row) w + qf (rest.map tl) w) :=
      Q.eqv_trans' (qf_step row rest x w) (Q.add_respects (Q.add_respects (Q.eqv_refl' _)
        (Q.mul_respects (Q.eqv_refl' x) (Q.eqv_symm' (listEqb_sound _ _ hb w)))) (Q.eqv_refl' _))
    have hS' := schurRows_sound p (hd row) (tl row) (tl row) _ _ hS w w
    refine q_nonneg_of_mul ha (Q.le_of_le_of_eqv ?_ (Q.mul_respects (Q.eqv_refl' _) (Q.eqv_symm' hs')))
    have hpos : Q.Le 0 ((zq (hd row) * x + dot (tl row) w) * (zq (hd row) * x + dot (tl row) w) +
        zq p * qf M' w) :=
      Q.add_nonneg (q_sq_nonneg _) (q_mul_nonneg (Q.le_of_lt hp) (hM w))
    refine Q.le_of_le_of_eqv hpos ?_
    unfold qf at hS' ⊢
    refine Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) hS') ?_
    generalize zq (hd row) = A; generalize dot (tl row) w = B; generalize qfA (rest.map tl) w w = D
    generalize x = X
    pring

/-- **A zero pivot with a zero row.** -/
theorem step_zero {row : List Z} {rest : List (List Z)} (hb : listEqb (tl row) (rest.map hd) = true)
    (hz : zeqb (hd row) 0 = true) (h0 : allZero (tl row) = true) (hM : ∀ w : List Q, Q.Le 0 (qf (rest.map tl) w)) :
    ∀ v : List Q, Q.Le 0 (qf (row :: rest) v)
  | [] => Q.le_refl _
  | x :: w => by
    have hs' : Q.Eqv (qf (row :: rest) (x :: w))
        (zq (hd row) * x * x + x * dot (tl row) w + x * dot (tl row) w + qf (rest.map tl) w) :=
      Q.eqv_trans' (qf_step row rest x w) (Q.add_respects (Q.add_respects (Q.eqv_refl' _)
        (Q.mul_respects (Q.eqv_refl' x) (Q.eqv_symm' (listEqb_sound _ _ hb w)))) (Q.eqv_refl' _))
    have ha : Q.Eqv (zq (hd row)) 0 := zq_eqv (zeqb_sound hz)
    have hb0 : Q.Eqv (dot (tl row) w) 0 := allZero_sound _ h0 w
    refine Q.le_of_le_of_eqv (hM w) (Q.eqv_symm' (Q.eqv_trans' hs' ?_))
    refine Q.eqv_trans' (Q.add_respects (Q.add_respects (Q.add_respects
      (Q.mul_respects (Q.mul_respects ha (Q.eqv_refl' x)) (Q.eqv_refl' x))
      (Q.mul_respects (Q.eqv_refl' x) hb0)) (Q.mul_respects (Q.eqv_refl' x) hb0)) (Q.eqv_refl' _)) ?_
    generalize qf (rest.map tl) w = D; generalize x = X; pring

/-- **Soundness of the PSD checker**: `vᵀMv ≥ 0` for every rational vector `v`. -/
theorem psd_sound : ∀ (f : Nat) (p : Z) (M : List (List Z)), Q.Lt 0 (zq p) → psdChk f p M = true →
    ∀ v : List Q, Q.Le 0 (qf M v)
  | _, _, [], _, _, _ => Q.le_refl _
  | 0, _, _ :: _, _, h, _ => nomatch h
  | f + 1, p, row :: rest, hp, h, v => by
    have hh := band h
    revert hh
    cases hz : zposb (hd row) with
    | true =>
      intro hh
      have h2 := band hh.2
      have ha := zposb_sound hz
      exact step_pos hp hh.1 ha h2.1 (psd_sound f (hd row) _ ha h2.2) v
    | false =>
      intro hh
      have h2 := band hh.2
      have h3 := band h2.1
      exact step_zero hh.1 h3.1 h3.2 (psd_sound f p _ hp h2.2) v

/-! ## Building `M = c·11ᵀ + 4q·I − AᵀA` -/

/-- `m + s·rᵢ·r` (entries with `r_j = 0` are kept as they are). -/
def axpyRow (s ri : Z) : List Z → List Z → List Z
  | rj :: r, mj :: m => (match zeqb rj 0 with | true => mj | false => mj + s * ri * rj) :: axpyRow s ri r m
  | rj :: r, [] => (s * ri * rj) :: axpyRow s ri r []
  | [], m => m

theorem axpyRow_dot (s ri : Z) : ∀ (r m : List Z) (w : List Q),
    Q.Eqv (dot (axpyRow s ri r m) w) (dot m w + zq s * zq ri * dot r w)
  | [], m, w => by
    show Q.Eqv (dot m w) (dot m w + zq s * zq ri * 0)
    generalize dot m w = D; generalize zq s = S; generalize zq ri = I; pring
  | _ :: _, _ :: _, [] => by
    show Q.Eqv 0 (0 + zq s * zq ri * 0); generalize zq s = S; generalize zq ri = I; pring
  | rj :: r, [], [] => by
    show Q.Eqv 0 (0 + zq s * zq ri * 0); generalize zq s = S; generalize zq ri = I; pring
  | rj :: r, mj :: m, x :: w => by
    have e : Q.Eqv (zq (match zeqb rj 0 with | true => mj | false => mj + s * ri * rj)) (zq mj + zq s * zq ri * zq rj) := by
      cases h : zeqb rj 0 with
      | true =>
        refine Q.eqv_trans' (show Q.Eqv (zq mj) (zq mj + zq s * zq ri * zq 0) by
          generalize zq mj = M; generalize zq s = S; generalize zq ri = I; unfold zq; pring) ?_
        exact Q.add_respects (Q.eqv_refl' _) (Q.mul_respects (Q.eqv_refl' _) (zq_eqv (Z.eqv_symm (zeqb_sound h))))
      | false => show Q.Eqv (zq (mj + s * ri * rj)) _; unfold zq; pring
    show Q.Eqv (zq (match zeqb rj 0 with | true => mj | false => mj + s * ri * rj) * x + dot (axpyRow s ri r m) w)
      (zq mj * x + dot m w + zq s * zq ri * (zq rj * x + dot r w))
    refine Q.eqv_trans' (Q.add_respects (Q.mul_respects e (Q.eqv_refl' x)) (axpyRow_dot s ri r m w)) ?_
    generalize zq mj = M; generalize zq s = S; generalize zq ri = I; generalize zq rj = J
    generalize dot m w = D; generalize dot r w = E; generalize x = X; pring
  | rj :: r, [], x :: w => by
    show Q.Eqv (zq (s * ri * rj) * x + dot (axpyRow s ri r []) w) (0 + zq s * zq ri * (zq rj * x + dot r w))
    refine Q.eqv_trans' (Q.add_respects (Q.mul_respects (show Q.Eqv (zq (s * ri * rj)) (zq s * zq ri * zq rj)
      by unfold zq; pring) (Q.eqv_refl' x)) (axpyRow_dot s ri r [] w)) ?_
    have e0 : Q.Eqv (dot [] w) 0 := Q.eqv_refl' _
    refine Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (Q.add_respects e0 (Q.eqv_refl' _))) ?_
    generalize zq s = S; generalize zq ri = I; generalize zq rj = J
    generalize dot r w = E; generalize x = X; pring

/-- `M + s·r′ rᵀ` (`r′` runs over the rows). -/
def axpyRows (s : Z) (r : List Z) : List Z → List (List Z) → List (List Z)
  | ri :: rs, row :: M => (match zeqb ri 0 with | true => row | false => axpyRow s ri r row) :: axpyRows s r rs M
  | ri :: rs, [] => axpyRow s ri r [] :: axpyRows s r rs []
  | [], M => M

theorem axpyRows_qf (s : Z) (r : List Z) : ∀ (r' : List Z) (M : List (List Z)) (w u : List Q),
    Q.Eqv (qfA (axpyRows s r r' M) w u) (qfA M w u + zq s * dot r' u * dot r w)
  | [], M, w, u => by
    show Q.Eqv (qfA M w u) (qfA M w u + zq s * 0 * dot r w)
    generalize qfA M w u = D; generalize zq s = S; generalize dot r w = E; pring
  | ri :: rs, row :: M, w, [] => by
    show Q.Eqv 0 (0 + zq s * 0 * dot r w); generalize zq s = S; generalize dot r w = E; pring
  | ri :: rs, [], w, [] => by
    show Q.Eqv 0 (0 + zq s * 0 * dot r w); generalize zq s = S; generalize dot r w = E; pring
  | ri :: rs, row :: M, w, y :: u => by
    have e : Q.Eqv (dot (match zeqb ri 0 with | true => row | false => axpyRow s ri r row) w)
        (dot row w + zq s * zq ri * dot r w) := by
      cases h : zeqb ri 0 with
      | true =>
        refine Q.eqv_trans' (show Q.Eqv (dot row w) (dot row w + zq s * zq 0 * dot r w) by
          generalize dot row w = M; generalize zq s = S; generalize dot r w = E; unfold zq; pring) ?_
        exact Q.add_respects (Q.eqv_refl' _) (Q.mul_respects (Q.mul_respects (Q.eqv_refl' _)
          (zq_eqv (Z.eqv_symm (zeqb_sound h)))) (Q.eqv_refl' _))
      | false => exact axpyRow_dot s ri r row w
    show Q.Eqv (y * dot (match zeqb ri 0 with | true => row | false => axpyRow s ri r row) w + qfA (axpyRows s r rs M) w u)
      (y * dot row w + qfA M w u + zq s * (zq ri * y + dot rs u) * dot r w)
    refine Q.eqv_trans' (Q.add_respects (Q.mul_respects (Q.eqv_refl' y) e)
      (axpyRows_qf s r rs M w u)) ?_
    generalize dot row w = D; generalize zq s = S; generalize zq ri = I; generalize dot r w = E
    generalize qfA M w u = F; generalize dot rs u = G; generalize y = Y; pring
  | ri :: rs, [], w, y :: u => by
    show Q.Eqv (y * dot (axpyRow s ri r []) w + qfA (axpyRows s r rs []) w u)
      (0 + zq s * (zq ri * y + dot rs u) * dot r w)
    refine Q.eqv_trans' (Q.add_respects (Q.mul_respects (Q.eqv_refl' y) (axpyRow_dot s ri r [] w))
      (axpyRows_qf s r rs [] w u)) ?_
    have e0 : Q.Eqv (dot [] w) 0 := Q.eqv_refl' _
    have e1 : Q.Eqv (qfA [] w u) 0 := Q.eqv_refl' _
    refine Q.eqv_trans' (Q.add_respects (Q.mul_respects (Q.eqv_refl' y) (Q.add_respects e0 (Q.eqv_refl' _)))
      (Q.add_respects e1 (Q.eqv_refl' _))) ?_
    generalize zq s = S; generalize zq ri = I; generalize dot r w = E
    generalize dot rs u = G; generalize y = Y; pring

/-- `Σ_r (r · v)²`. -/
def sqTerms : List (List Z) → List Q → Q
  | [], _ => 0
  | r :: rs, v => dot r v * dot r v + sqTerms rs v

/-- `M + s·Σ_r r rᵀ`. -/
def addAll (s : Z) : List (List Z) → List (List Z) → List (List Z)
  | [], M => M
  | r :: rs, M => addAll s rs (axpyRows s r r M)

theorem addAll_qf (s : Z) : ∀ (rs M : List (List Z)) (v : List Q),
    Q.Eqv (qf (addAll s rs M) v) (qf M v + zq s * sqTerms rs v)
  | [], M, v => by
    show Q.Eqv (qf M v) (qf M v + zq s * 0); generalize qf M v = D; generalize zq s = S; pring
  | r :: rs, M, v => by
    refine Q.eqv_trans' (addAll_qf s rs (axpyRows s r r M) v) ?_
    have h := axpyRows_qf s r r M v v
    unfold qf at h ⊢
    refine Q.eqv_trans' (Q.add_respects h (Q.eqv_refl' _)) ?_
    show Q.Eqv _ (qfA M v v + zq s * (dot r v * dot r v + sqTerms rs v))
    generalize qfA M v v = D; generalize zq s = S; generalize dot r v = E; generalize sqTerms rs v = F; pring

def zerosZ : Nat → List Z
  | 0 => []
  | n + 1 => 0 :: zerosZ n

def onesZ : Nat → List Z
  | 0 => []
  | n + 1 => 1 :: onesZ n

/-- The unit vectors of length `n`. -/
def unitsZ : Nat → List (List Z)
  | 0 => []
  | n + 1 => (1 :: zerosZ n) :: (unitsZ n).map (fun e => 0 :: e)

def sumQ : List Q → Q
  | [] => 0
  | x :: v => x + sumQ v

def sqSum : List Q → Q
  | [] => 0
  | x :: v => x * x + sqSum v

theorem dot_zeros : ∀ (n : Nat) (w : List Q), Q.Eqv (dot (zerosZ n) w) 0
  | 0, _ => Q.eqv_refl' _
  | _ + 1, [] => Q.eqv_refl' _
  | n + 1, x :: w => Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (dot_zeros n w))
      (show Q.Eqv (Q.ofZ 0 * x + 0) 0 by generalize x = X; pring)

theorem dot_ones : ∀ (v : List Q), Q.Eqv (dot (onesZ v.length) v) (sumQ v)
  | [] => Q.eqv_refl' _
  | x :: v => Q.add_respects (show Q.Eqv (Q.ofZ 1 * x) x by generalize x = X; pring) (dot_ones v)

theorem sqTerms_shift (x : Q) (w : List Q) : ∀ (rs : List (List Z)),
    Q.Eqv (sqTerms (rs.map (fun e => 0 :: e)) (x :: w)) (sqTerms rs w)
  | [] => Q.eqv_refl' _
  | r :: rs => by
    show Q.Eqv ((zq 0 * x + dot r w) * (zq 0 * x + dot r w) + sqTerms (rs.map (fun e => 0 :: e)) (x :: w))
      (dot r w * dot r w + sqTerms rs w)
    refine Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (sqTerms_shift x w rs)) ?_
    generalize dot r w = D; generalize sqTerms rs w = E; generalize x = X; unfold zq; pring

theorem sqTerms_units : ∀ (v : List Q), Q.Eqv (sqTerms (unitsZ v.length) v) (sqSum v)
  | [] => Q.eqv_refl' _
  | x :: v => by
    show Q.Eqv ((zq 1 * x + dot (zerosZ v.length) v) * (zq 1 * x + dot (zerosZ v.length) v) +
      sqTerms ((unitsZ v.length).map (fun e => 0 :: e)) (x :: v)) (x * x + sqSum v)
    refine Q.eqv_trans' (Q.add_respects (Q.mul_respects (Q.add_respects (Q.eqv_refl' _) (dot_zeros _ v))
      (Q.add_respects (Q.eqv_refl' _) (dot_zeros _ v))) (Q.eqv_trans' (sqTerms_shift x v _) (sqTerms_units v))) ?_
    generalize sqSum v = E; generalize x = X; unfold zq; pring

/-! ## Graphs -/

/-- Multiplicity of `j` in a neighbour list. -/
def countN (j : Nat) : List Nat → Nat
  | [] => 0
  | k :: l => (match Nat.beq j k with | true => 1 | false => 0) + countN j l

/-- The adjacency row `(count j nb)_{j₀ ≤ j < j₀ + k}`. -/
def rowFrom (nb : List Nat) : Nat → Nat → List Z
  | _, 0 => []
  | j, k + 1 => Z.ofNat (countN j nb) :: rowFrom nb (j + 1) k

/-- **The adjacency matrix** of a list of neighbour lists. -/
def adjRows (N : List (List Nat)) : List (List Z) := N.map (fun nb => rowFrom nb 0 N.length)

/-- `Av`. -/
def applyA (A : List (List Z)) (v : List Q) : List Q := A.map (fun r => dot r v)

/-- **The Ramanujan property in quadratic-form form**: `‖Av‖² ≤ 4q‖v‖²` for every rational `v ⟂ 1`. -/
def Ramanujan (N : List (List Nat)) (q : Nat) : Prop :=
  ∀ v : List Q, v.length = N.length → Q.Eqv (sumQ v) 0 →
    Q.Le (sqSum (applyA (adjRows N) v)) (zq (Z.ofNat (4 * q)) * sqSum v)

theorem sqSum_applyA : ∀ (A : List (List Z)) (v : List Q), Q.Eqv (sqSum (applyA A v)) (sqTerms A v)
  | [], _ => Q.eqv_refl' _
  | r :: rs, v => Q.add_respects (Q.eqv_refl' _) (sqSum_applyA rs v)

/-- **The matrix** `M = c·11ᵀ + 4q·I − AᵀA`. -/
def ramM (N : List (List Nat)) (q : Nat) (c : Z) : List (List Z) :=
  addAll (-1) (adjRows N) (addAll (Z.ofNat (4 * q)) (unitsZ N.length)
    (axpyRows c (onesZ N.length) (onesZ N.length) []))

theorem qf_ramM (N : List (List Nat)) (q : Nat) (c : Z) (v : List Q) (hv : v.length = N.length) :
    Q.Eqv (qf (ramM N q c) v)
      (zq c * sumQ v * sumQ v + zq (Z.ofNat (4 * q)) * sqSum v - sqSum (applyA (adjRows N) v)) := by
  unfold ramM
  refine Q.eqv_trans' (addAll_qf _ _ _ v) ?_
  refine Q.eqv_trans' (Q.add_respects (addAll_qf _ _ _ v) (Q.eqv_refl' _)) ?_
  have h0 := axpyRows_qf c (onesZ N.length) (onesZ N.length) [] v v
  have h1 : Q.Eqv (dot (onesZ N.length) v) (sumQ v) := by rw [← hv]; exact dot_ones v
  have h2 : Q.Eqv (sqTerms (unitsZ N.length) v) (sqSum v) := by rw [← hv]; exact sqTerms_units v
  unfold qf
  refine Q.eqv_trans' (Q.add_respects (Q.add_respects h0 (Q.mul_respects (Q.eqv_refl' _) h2))
    (Q.mul_respects (Q.eqv_refl' _) (Q.eqv_symm' (sqSum_applyA _ v)))) ?_
  refine Q.eqv_trans' (Q.add_respects (Q.add_respects (Q.add_respects (Q.eqv_refl' _)
    (Q.mul_respects (Q.mul_respects (Q.eqv_refl' _) h1) h1)) (Q.eqv_refl' _)) (Q.eqv_refl' _)) ?_
  have e : Q.Eqv (qfA [] v v) 0 := Q.eqv_refl' _
  refine Q.eqv_trans' (Q.add_respects (Q.add_respects (Q.add_respects e (Q.eqv_refl' _)) (Q.eqv_refl' _))
    (Q.eqv_refl' _)) ?_
  have em : Q.Eqv (zq (-1)) (-1) := by unfold zq; pring
  refine Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (Q.mul_respects em (Q.eqv_refl' _))) ?_
  generalize zq c = C; generalize sumQ v = S; generalize zq (Z.ofNat (4 * q)) = F; generalize sqSum v = T
  generalize sqSum (applyA (adjRows N) v) = U; pring

/-- A positive semidefinite `M` gives the Ramanujan property. -/
theorem ram_of_psd {N : List (List Nat)} {q : Nat} {c : Z} (hpsd : ∀ v : List Q, Q.Le 0 (qf (ramM N q c) v)) :
    Ramanujan N q := by
  intro v hv hs
  have hp := hpsd v
  have e := qf_ramM N q c v hv
  refine q_le_of_sub_nonneg (Q.le_of_le_of_eqv hp (Q.eqv_trans' e ?_))
  refine Q.eqv_trans' (Q.add_respects (Q.add_respects (Q.mul_respects (Q.mul_respects (Q.eqv_refl' _) hs) hs)
    (Q.eqv_refl' _)) (Q.eqv_refl' _)) ?_
  generalize zq c = C; generalize zq (Z.ofNat (4 * q)) = F; generalize sqSum v = T
  generalize sqSum (applyA (adjRows N) v) = U; pring

/-- **The Ramanujan checker**: Bareiss on `M = c·11ᵀ + 4q·I − AᵀA`. -/
def ramChk (N : List (List Nat)) (q : Nat) (c : Z) : Bool := psdChk (N.length + 1) 1 (ramM N q c)

/-- **Soundness**: a passing check proves the Ramanujan property (for any `c`). -/
theorem ramChk_sound {N : List (List Nat)} {q : Nat} {c : Z} (h : ramChk N q c = true) : Ramanujan N q :=
  ram_of_psd (psd_sound _ 1 _ (zposb_sound rfl) h)

/-! ## The check in two kernel calls: build `M`, then eliminate a literal copy -/

/-- Entrywise equality of integer matrices (up to `Z.Eqv`). -/
def matEqb : List (List Z) → List (List Z) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | r :: M, s :: M' => listEqb r s && matEqb M M'

theorem matEqb_sound : ∀ (M M' : List (List Z)), matEqb M M' = true → ∀ w u : List Q,
    Q.Eqv (qfA M w u) (qfA M' w u)
  | [], [], _, _, _ => Q.eqv_refl' _
  | [], _ :: _, h, _, _ => nomatch h
  | _ :: _, [], h, _, _ => nomatch h
  | r :: M, s :: M', h, w, u => by
    have hh := band h
    cases u with
    | nil => exact Q.eqv_refl' _
    | cons y u =>
      exact Q.add_respects (Q.mul_respects (Q.eqv_refl' y) (listEqb_sound r s hh.1 w)) (matEqb_sound M M' hh.2 w u)

/-- **Two-call form**: `M = c·11ᵀ + 4q·I − AᵀA` equals a literal matrix `L` (first call), and Bareiss passes on
  `L` (second call). -/
theorem ram_of_two {N : List (List Nat)} {q : Nat} {c : Z} {L : List (List Z)}
    (h1 : matEqb (ramM N q c) L = true) (h2 : psdChk (L.length + 1) 1 L = true) : Ramanujan N q :=
  ram_of_psd fun v => Q.le_of_le_of_eqv (psd_sound _ 1 L (zposb_sound rfl) h2 v)
    (Q.eqv_symm' (matEqb_sound _ _ h1 v v))

/-! ## Elimination in chunks -/

/-- `k` elimination steps; the pivot and the remaining matrix, or `none` if a check fails. -/
def psdRun : Nat → Z → List (List Z) → Option (Z × List (List Z))
  | 0, p, M => some (p, M)
  | _ + 1, p, [] => some (p, [])
  | k + 1, p, row :: rest =>
    match listEqb (tl row) (rest.map hd) with
    | false => none
    | true =>
      match zposb (hd row) with
      | true =>
        match schurRows p (hd row) (tl row) (tl row) (rest.map tl) (schurC p (hd row) (tl row) (tl row) (rest.map tl)) with
        | true => psdRun k (hd row) (schurC p (hd row) (tl row) (tl row) (rest.map tl))
        | false => none
      | false =>
        match zeqb (hd row) 0 && allZero (tl row) with
        | true => psdRun k p (rest.map tl)
        | false => none

theorem psdRun_sound : ∀ (k : Nat) (p : Z) (M : List (List Z)) (p' : Z) (M' : List (List Z)),
    psdRun k p M = some (p', M') → Q.Lt 0 (zq p) →
      Q.Lt 0 (zq p') ∧ ((∀ v : List Q, Q.Le 0 (qf M' v)) → ∀ v : List Q, Q.Le 0 (qf M v))
  | 0, p, M, p', M', h, hp => by
    cases h; exact ⟨hp, fun hM => hM⟩
  | _ + 1, p, [], p', M', h, hp => by
    cases h; exact ⟨hp, fun _ _ => Q.le_refl _⟩
  | k + 1, p, row :: rest, p', M', h, hp => by
    unfold psdRun at h
    cases hb : listEqb (tl row) (rest.map hd) with
    | false => rw [hb] at h; exact nomatch h
    | true =>
      rw [hb] at h
      cases hz : zposb (hd row) with
      | true =>
        rw [hz] at h
        cases hS : schurRows p (hd row) (tl row) (tl row) (rest.map tl) (schurC p (hd row) (tl row) (tl row) (rest.map tl)) with
        | false => rw [hS] at h; exact nomatch h
        | true =>
          rw [hS] at h
          have ha := zposb_sound hz
          have ih := psdRun_sound k (hd row) _ p' M' h ha
          exact ⟨ih.1, fun hM => step_pos hp hb ha hS (ih.2 hM)⟩
      | false =>
        rw [hz] at h
        cases h0 : (zeqb (hd row) 0 && allZero (tl row)) with
        | false => rw [h0] at h; exact nomatch h
        | true =>
          rw [h0] at h
          have h3 := band h0
          have ih := psdRun_sound k p _ p' M' h hp
          exact ⟨ih.1, fun hM => step_zero hb h3.1 h3.2 (ih.2 hM)⟩

/-- **One chunk**: `k` steps from the literal `L` (pivot `p`) end at the literal `L'` (pivot `p'`). -/
def runChk (k : Nat) (p : Z) (L : List (List Z)) (p' : Z) (L' : List (List Z)) : Bool :=
  match psdRun k p L with
  | some (p0, M0) => zeqb p0 p' && matEqb M0 L'
  | none => false

theorem runChk_sound {k : Nat} {p p' : Z} {L L' : List (List Z)} (h : runChk k p L p' L' = true)
    (hp : Q.Lt 0 (zq p)) : Q.Lt 0 (zq p') ∧ ((∀ v : List Q, Q.Le 0 (qf L' v)) → ∀ v : List Q, Q.Le 0 (qf L v)) := by
  unfold runChk at h
  cases hr : psdRun k p L with
  | none => rw [hr] at h; exact nomatch h
  | some r =>
    rw [hr] at h
    have hh := band h
    have hs := psdRun_sound k p L r.1 r.2 hr hp
    refine ⟨Q.lt_of_lt_of_le hs.1 (Q.le_of_eqv' (zq_eqv (zeqb_sound hh.1))), fun hM v => hs.2 (fun w => ?_) v⟩
    exact Q.le_of_le_of_eqv (hM w) (Q.eqv_symm' (matEqb_sound _ _ hh.2 w w))

/-! ## Regularity and symmetry -/

def allLen (d : Nat) : List (List Nat) → Bool
  | [] => true
  | nb :: N => Nat.beq nb.length d && allLen d N

/-- `N` is `d`-regular: every vertex has `d` neighbours (with multiplicity). -/
def regChk (N : List (List Nat)) (d : Nat) : Bool := allLen d N

def allLt (n : Nat) : List Nat → Bool
  | [] => true
  | k :: l => Nat.blt k n && allLt n l

def getRow (N : List (List Nat)) : Nat → List Nat
  | i => (N.drop i).headD []

/-- Symmetric with entries `< n`: `j` occurs in `N[i]` as often as `i` occurs in `N[j]`. -/
def symRow (N : List (List Nat)) (i : Nat) (nb : List Nat) : Bool :=
  allLt N.length nb && nb.all (fun j => Nat.beq (countN j nb) (countN i (getRow N j)))

def symAux (N : List (List Nat)) : Nat → List (List Nat) → Bool
  | _, [] => true
  | i, nb :: M => symRow N i nb && symAux N (i + 1) M

def symChk (N : List (List Nat)) : Bool := symAux N 0 N

end Ram

end TDLean.PureReal
