/-
  TDLean.PureReal.PRamIntervalR -- **H473: the interval PSD checker for real matrices, with no axioms at all**
  (move 10 of `docs/rh_status.md`).

  A real matrix `X` (entries in the axiom-free reals `R`) with `lo_ij ≤ X_ij ≤ hi_ij` (`Ram.InBoxR`). If the interval
  certificate passes (`Ram.certChk`, `PRamInterval`), **`Ram.box_psd_real`**: `Σᵢⱼ vᵢ X_ij vⱼ ≥ 0` (in `R`) for every
  rational vector `v` of length `n`. Proof: pick, entry by entry, the endpoint `lo_ij` or `hi_ij` according to the sign
  of `vᵢvⱼ` (`Ram.selRow`); the real form is at least the rational form of this endpoint matrix, which lies in the box,
  so `Ram.box_psd` applies.

  Guards: `TDLean/Audit/PureRealWave573.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PRamInterval
import TDLean.PureReal.Pi

set_option autoImplicit false

namespace TDLean.PureReal

namespace Ram

/-- `Σ_j w_j x_j` for a real row and a rational vector. -/
def innerR : List R → List Q → R
  | [], _ => R.ofQ 0
  | _ :: _, [] => R.ofQ 0
  | x :: r, w :: v => R.ofQ w * x + innerR r v

/-- `Σᵢ uᵢ (Xᵢ · v)` for a real matrix. -/
def qfRA : List (List R) → List Q → List Q → R
  | [], _, _ => R.ofQ 0
  | _ :: _, _, [] => R.ofQ 0
  | r :: rs, v, y :: u => R.ofQ y * innerR r v + qfRA rs v u

def InBoxRowR : List Q → List Q → List R → Prop
  | [], [], [] => True
  | [], [], _ :: _ => False
  | [], _ :: _, _ => False
  | _ :: _, [], _ => False
  | _ :: _, _ :: _, [] => False
  | l :: lo, h :: hi, x :: xs => R.Le (R.ofQ l) x ∧ R.Le x (R.ofQ h) ∧ InBoxRowR lo hi xs

/-- **The real box** `lo ≤ X ≤ hi`. -/
def InBoxR : List (List Q) → List (List Q) → List (List R) → Prop
  | [], [], [] => True
  | [], [], _ :: _ => False
  | [], _ :: _, _ => False
  | _ :: _, [], _ => False
  | _ :: _, _ :: _, [] => False
  | l :: lo, h :: hi, x :: xs => InBoxRowR l h x ∧ InBoxR lo hi xs

/-- The endpoint chosen by the sign of `y·w`. -/
def pick (y w l h : Q) : Q := match Q.decLe 0 (y * w) with
  | isTrue _ => l
  | isFalse _ => h

def selRow (y : Q) : List Q → List Q → List Q → List Q
  | [], _, _ => []
  | _ :: _, [], _ => []
  | l :: lo, _ :: hi, [] => l :: selRow y lo hi []
  | l :: lo, h :: hi, w :: v => pick y w l h :: selRow y lo hi v

def selM : List (List Q) → List (List Q) → List Q → List Q → List (List Q)
  | [], _, _, _ => []
  | _ :: _, [], _, _ => []
  | l :: lo, _ :: hi, v, [] => l :: selM lo hi v []
  | l :: lo, h :: hi, v, y :: u => selRow y l h v :: selM lo hi v u

theorem pick_box {y w l h : Q} (hl : Q.Le l h) : Q.Le l (pick y w l h) ∧ Q.Le (pick y w l h) h := by
  unfold pick
  cases Q.decLe 0 (y * w) with
  | isTrue _ => exact ⟨Q.le_refl _, hl⟩
  | isFalse _ => exact ⟨hl, Q.le_refl _⟩

theorem selRow_box (y : Q) : ∀ (lo hi : List Q) (x : List R) (v : List Q), InBoxRowR lo hi x →
    InBoxRow lo hi (selRow y lo hi v)
  | [], [], [], _, _ => trivial
  | [], [], _ :: _, _, h => h.elim
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | l :: lo, h :: hi, x :: xs, [], hb =>
    ⟨Q.le_refl l, R.le_of_ofQ_le (R.le_trans hb.1 hb.2.1), selRow_box y lo hi xs [] hb.2.2⟩
  | l :: lo, h :: hi, x :: xs, w :: v, hb =>
    have hl := R.le_of_ofQ_le (R.le_trans hb.1 hb.2.1)
    ⟨(pick_box (y := y) (w := w) hl).1, (pick_box (y := y) (w := w) hl).2, selRow_box y lo hi xs v hb.2.2⟩

theorem selM_box (v : List Q) : ∀ (lo hi : List (List Q)) (X : List (List R)) (u : List Q), InBoxR lo hi X →
    InBox lo hi (selM lo hi v u)
  | [], [], [], _, _ => trivial
  | [], [], _ :: _, _, h => h.elim
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | l :: lo, h :: hi, x :: X, [], hb => by
    refine ⟨?_, selM_box v lo hi X [] hb.2⟩
    exact selRow_box_self l h x hb.1
  | l :: lo, h :: hi, x :: X, y :: u, hb => ⟨selRow_box y l h x v hb.1, selM_box v lo hi X u hb.2⟩
where
  selRow_box_self : ∀ (l h : List Q) (x : List R), InBoxRowR l h x → InBoxRow l h l
    | [], [], [], _ => trivial
    | [], [], _ :: _, hb => hb.elim
    | [], _ :: _, _, hb => hb.elim
    | _ :: _, [], _, hb => hb.elim
    | _ :: _, _ :: _, [], hb => hb.elim
    | a :: l, b :: h, x :: xs, hb => ⟨Q.le_refl a, R.le_of_ofQ_le (R.le_trans hb.1 hb.2.1), selRow_box_self l h xs hb.2.2⟩

/-! ## The real form dominates the rational endpoint form -/

/-- **One entry**: `ofQ(y·(x′·w)) ≤ ofQ y · (ofQ w · x)` for the chosen endpoint `x′`. -/
theorem term_real {y w l h : Q} {x : R} (hl : R.Le (R.ofQ l) x) (hh : R.Le x (R.ofQ h)) :
    R.Le (R.ofQ (y * (pick y w l h * w))) (R.ofQ y * (R.ofQ w * x)) := by
  have e : R.Eqv (R.ofQ y * (R.ofQ w * x)) (R.ofQ (y * w) * x) :=
    RE.eqv [x] (e1 := .mul (.const y) (.mul (.const w) (.var 0))) (e2 := .mul (.const (y * w)) (.var 0))
      fun v => by show Q.Eqv (y * (w * v 0)) (y * w * v 0); generalize v 0 = X; generalize y = Y; generalize w = W; pring
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm e)
  unfold pick
  cases Q.decLe 0 (y * w) with
  | isTrue hp =>
    refine R.le_of_eqv_of_le (R.eqv_trans (R.ofQ_eqv (show Q.Eqv (y * (l * w)) (y * w * l) by
      generalize y = Y; generalize w = W; generalize l = L; pring)) (R.eqv_symm (R.ofQ_mulE _ _))) ?_
    exact R.mul_le_mul_ofQ hp hl
  | isFalse hp =>
    have hn : Q.Le 0 (-(y * w)) := q_neg_nonneg_of_not hp
    have h1 := R.neg_le_neg (R.mul_le_mul_ofQ hn hh)
    refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv h1 ?_)
    · exact RE.eqv [] (e1 := .const (y * (h * w))) (e2 := .neg (.mul (.const (-(y * w))) (.const h)))
        fun v => by show Q.Eqv (y * (h * w)) (-(-(y * w) * h)); generalize y = Y; generalize w = W; generalize h = H; pring
    · exact RE.eqv [x] (e1 := .neg (.mul (.const (-(y * w))) (.var 0))) (e2 := .mul (.const (y * w)) (.var 0))
        fun v => by show Q.Eqv (-(-(y * w) * v 0)) (y * w * v 0); generalize v 0 = X; generalize y = Y; generalize w = W; pring

theorem ofQ_add2 {a b : Q} {X Y : R} (h1 : R.Le (R.ofQ a) X) (h2 : R.Le (R.ofQ b) Y) : R.Le (R.ofQ (a + b)) (X + Y) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (a + b)) (e2 := .add (.const a) (.const b)) fun _ => Q.eqv_refl' _)
    (R.add_le_add h1 h2)

theorem row_real (y : Q) : ∀ (lo hi : List Q) (x : List R) (v : List Q), InBoxRowR lo hi x →
    R.Le (R.ofQ (y * inner (selRow y lo hi v) v)) (R.ofQ y * innerR x v)
  | [], [], [], v, _ => by
    show R.Le (R.ofQ (y * inner [] v)) (R.ofQ y * R.ofQ 0)
    exact R.le_of_eqv_of_le (R.ofQ_eqv (show Q.Eqv (y * inner [] v) (y * 0) from Q.eqv_refl' _))
      (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _)))
  | [], [], _ :: _, _, h => h.elim
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | l :: lo, h :: hi, x :: xs, [], _ => by
    show R.Le (R.ofQ (y * inner (l :: selRow y lo hi []) [])) (R.ofQ y * R.ofQ 0)
    exact R.le_of_eqv_of_le (R.ofQ_eqv (show Q.Eqv (y * 0) (y * 0) from Q.eqv_refl' _))
      (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _)))
  | l :: lo, h :: hi, x :: xs, w :: v, hb => by
    show R.Le (R.ofQ (y * (pick y w l h * w + inner (selRow y lo hi v) v))) (R.ofQ y * (R.ofQ w * x + innerR xs v))
    have t := term_real (y := y) (w := w) hb.1 hb.2.1
    have ih := row_real y lo hi xs v hb.2.2
    refine R.le_of_eqv_of_le (R.ofQ_eqv (show Q.Eqv (y * (pick y w l h * w + inner (selRow y lo hi v) v))
      (y * (pick y w l h * w) + y * inner (selRow y lo hi v) v) by
        generalize pick y w l h = P; generalize inner (selRow y lo hi v) v = I; generalize y = Y; generalize w = W; pring))
      (R.le_of_le_of_eqv (ofQ_add2 t ih) ?_)
    exact R.eqv_symm (RE.eqv [R.ofQ w * x, innerR xs v] (e1 := .mul (.const y) (.add (.var 0) (.var 1)))
      (e2 := .add (.mul (.const y) (.var 0)) (.mul (.const y) (.var 1)))
      fun v => by show Q.Eqv (y * (v 0 + v 1)) (y * v 0 + y * v 1); generalize v 0 = A; generalize v 1 = B
                  generalize y = Y; pring)

theorem mat_real (v : List Q) : ∀ (lo hi : List (List Q)) (X : List (List R)) (u : List Q), InBoxR lo hi X →
    R.Le (R.ofQ (qfQA (selM lo hi v u) v u)) (qfRA X v u)
  | [], [], [], u, _ => by cases u <;> exact R.le_refl _
  | [], [], _ :: _, _, h => h.elim
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | l :: lo, h :: hi, x :: X, [], _ => R.le_refl _
  | l :: lo, h :: hi, x :: X, y :: u, hb => by
    show R.Le (R.ofQ (y * inner (selRow y l h v) v + qfQA (selM lo hi v u) v u)) (R.ofQ y * innerR x v + qfRA X v u)
    exact ofQ_add2 (row_real y l h x v hb.1) (mat_real v lo hi X u hb.2)

/-- **Soundness for real matrices**: every real matrix in the box is positive semidefinite on rational vectors. -/
theorem box_psd_real {n : Nat} {D R0 : Q} {d : Nat} {K : List (List Z)} {lo hi : List (List Q)}
    (hc : certChk n D R0 d K lo hi = true) (X : List (List R)) (hX : InBoxR lo hi X) (v : List Q) (hv : v.length = n) :
    R.Le (R.ofQ 0) (qfRA X v v) :=
  R.le_trans (R.ofQ_le (box_psd hc _ (selM_box v lo hi X v hX) v hv)) (mat_real v lo hi X v hX)

/-! ## An example -/

/-- The box `[[4,1,0],[1,4,1],[0,1,4]] ± 1/100`. -/
def exLo : List (List Q) := [[Q.frac (399) 99,Q.frac (99) 99,Q.frac (-1) 99],[Q.frac (99) 99,Q.frac (399) 99,Q.frac (99) 99],[Q.frac (-1) 99,Q.frac (99) 99,Q.frac (399) 99]]
def exHi : List (List Q) := [[Q.frac (401) 99,Q.frac (101) 99,Q.frac (1) 99],[Q.frac (101) 99,Q.frac (401) 99,Q.frac (101) 99],[Q.frac (1) 99,Q.frac (101) 99,Q.frac (401) 99]]
def exK : List (List Z) := [[⟨400,0⟩,⟨100,0⟩,⟨0,0⟩],[⟨100,0⟩,⟨400,0⟩,⟨100,0⟩],[⟨0,0⟩,⟨100,0⟩,⟨400,0⟩]]

theorem ex_cert : certChk 3 100 1 100 exK exLo exHi = true := by decide +kernel

/-- **Every real symmetric matrix within `1/100` of `[[4,1,0],[1,4,1],[0,1,4]]` is positive semidefinite.** -/
theorem ex_box_psd (X : List (List R)) (hX : InBoxR exLo exHi X) (v : List Q) (hv : v.length = 3) :
    R.Le (R.ofQ 0) (qfRA X v v) := box_psd_real ex_cert X hX v hv

end Ram

end TDLean.PureReal
