/-
  TDLean.Constructive.CxBudTpl -- **W1240: the archimedean Toeplitz form at mesh 1/4 and a certified
  negative-definiteness criterion on explicit subspaces** (move 20, axis B: the negative budget of the archimedean place).

  Mesh `d = 1/4`: the hats `hat(4(x − j/4))` (half-width `1/4`, height 1), `ĝ_{1/4} = |f̂_{1/4}|²`,
  `z⁴ĝ_{1/4}(z) = 16(6 − 8cos(z/4) + 2cos(z/2))`.
  * **`Cx.budL l`**, **`Cx.budS l : Spec`**: the frequency list of the weight `cos(l z/4)·ĝ_{1/4}(z)` (frequencies
    `(l + j)/4`, `j = −2 … 2`, coefficients `8·(1, −4, 6, −4, 1)`, negative frequencies folded, frequency `0` dropped:
    it only feeds the constant `c₀ = −2Σc`); `Cx.budPos`, `Cx.budAbs` (all frequencies `≥ 0`, `Σ|c| ≤ 128`);
  * **`Cx.budq l = Re gwInf (budS l).adm`**: the archimedean Toeplitz entry `π·q_∞(l/4)` (Lean units), real
    (`Cx.budq_real`);
  * generic bilinear weights over an entry family (`Cx.gRow`, `Cx.gQF`) and their archimedean value
    (**`Cx.gQF_val`**: `gwInf (gQF E js v is u) = qfC (gMat x is js) v u` when every `gwInf (E i j)` is the real
    `x i j`);
  * **`Cx.budG k V y`**: for integer columns `V = (v_a)` of length `k`, the weight
    `Σ_a y_a Σ_b y_b Σ_i v_{a,i} Σ_j v_{b,j} cos((i − j) z/4)·ĝ_{1/4}(z)` — the weight `|f̂|²` of
    `f = Σ_j c_j·hat(4(x − j/4))`, `c = Σ_a y_a v_a`, a function in `PWL((k+1)/8)` after centring, written out
    bilinearly; **`Cx.budG_val`**: its archimedean part is `qfC M y y`, `M_ab = qfC T_k v_b v_a`;
  * an integer interval evaluator for `qfC T_k v u` (`Cx.bqLo`, `Cx.bqHi`, **`Cx.bq_in`**), boxes of the shifted
    compressed matrix `−M − δ·I` from Boolean row checks (`Cx.bRowOK`, **`Cx.bRow_box`**), the identity form
    (**`Cx.qfC_id`**) and the criterion **`Cx.budNeg_of`**: entry boxes + row checks + a Gram certificate ⇒
    `Re gwInf (budG k V y) ≤ −δ·Σ y_a²` for every real `y` of length `m`.

  Not progress on RH; RH stays open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMeshPSD
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option Elab.async false

namespace Cx

open PureBridge

/-! ## The entry weights at mesh 1/4 -/

/-- `n/4`. -/
abbrev bq (n : Nat) : Q := ⟨(n : Int), 4, by decide⟩
/-- The integer `n` as a rational. -/
abbrev qi (n : Int) : Q := ⟨n, 1, by decide⟩

/-- **The frequencies of `cos(l z/4)·ĝ_{1/4}(z)`.** -/
def budL : Nat → List (Q × Q)
  | 0 => [(bq 1, qi (-64)), (bq 2, qi 16)]
  | 1 => [(bq 1, qi 56), (bq 2, qi (-32)), (bq 3, qi 8)]
  | 2 => [(bq 1, qi (-32)), (bq 2, qi 48), (bq 3, qi (-32)), (bq 4, qi 8)]
  | l + 3 => [(bq (l + 1), qi 8), (bq (l + 2), qi (-32)), (bq (l + 3), qi 48), (bq (l + 4), qi (-32)),
      (bq (l + 5), qi 8)]

theorem budM2q (l : Nat) : Q.Eqv (spM2q (budL (l + 3))) 0 := by
  show (qi 8 * bq (l + 1) * bq (l + 1) + (qi (-32) * bq (l + 2) * bq (l + 2) + (qi 48 * bq (l + 3) * bq (l + 3) +
    (qi (-32) * bq (l + 4) * bq (l + 4) + (qi 8 * bq (l + 5) * bq (l + 5) + 0))))).num * (0 : Q).den =
    (0 : Q).num * (qi 8 * bq (l + 1) * bq (l + 1) + (qi (-32) * bq (l + 2) * bq (l + 2) +
      (qi 48 * bq (l + 3) * bq (l + 3) + (qi (-32) * bq (l + 4) * bq (l + 4) + (qi 8 * bq (l + 5) * bq (l + 5) + 0))))).den
  simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  push_cast; iring

theorem budM2 : ∀ l : Nat, Eqv (spM2 (budL l)) (ofR (R.ofQ 0))
  | 0 => eqv_trans (spM2_q _) (ofR_respR (R.ofQ_eqv (by unfold Q.Eqv; decide)))
  | 1 => eqv_trans (spM2_q _) (ofR_respR (R.ofQ_eqv (by unfold Q.Eqv; decide)))
  | 2 => eqv_trans (spM2_q _) (ofR_respR (R.ofQ_eqv (by unfold Q.Eqv; decide)))
  | l + 3 => eqv_trans (spM2_q _) (ofR_respR (R.ofQ_eqv (budM2q l)))

/-- **The spectral weight `cos(l z/4)·ĝ_{1/4}(z)`.** -/
def budS (l : Nat) : Spec where
  L := budL l
  m2 := budM2 l

theorem bq_nn (n : Nat) : Q.Le 0 (bq n) := by
  show (0 : Int) * 4 ≤ (n : Int) * 1
  rw [Int.zero_mul, Int.mul_one]; exact Int.natCast_nonneg n

theorem budPos : ∀ l : Nat, SpecPos (budL l)
  | 0 => ⟨by decide, by decide, trivial⟩
  | 1 => ⟨by decide, by decide, by decide, trivial⟩
  | 2 => ⟨by decide, by decide, by decide, by decide, trivial⟩
  | l + 3 => ⟨bq_nn _, bq_nn _, bq_nn _, bq_nn _, bq_nn _, trivial⟩

theorem budAbs : ∀ l : Nat, Q.Le (spAbsq (budL l)) (mq 128)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | l + 3 => by
    show Q.Le (Q.abs (qi 8) + (Q.abs (qi (-32)) + (Q.abs (qi 48) + (Q.abs (qi (-32)) + (Q.abs (qi 8) + 0))))) (mq 128)
    decide

/-- **The archimedean Toeplitz entry** `budq l = Re gwInf(cos(l z/4)·ĝ_{1/4})` (`π·q_∞(l/4)`). -/
abbrev budq (l : Nat) : R := (gwInf (budS l).adm).re

theorem budq_im (l : Nat) : R.Eqv (gwInf (budS l).adm).im (R.ofQ 0) :=
  (gwInf_gen (budS l) (budPos l) (budAbs l)).2

theorem budq_real (l : Nat) : Eqv (gwInf (budS l).adm) (ofR (budq l)) := ⟨R.eqv_refl _, budq_im l⟩

/-! ## Bilinear weights over an entry family -/

/-- `Σ_j v_j E i j`. -/
def gRow (E : Nat → Nat → AdmW) (i : Nat) : List Nat → List R → AdmW
  | [], _ => wZm
  | _ :: _, [] => wZm
  | j :: js, b :: v => AdmW.lin2 (ofR b) (ofR (R.ofQ 1)) (E i j) (gRow E i js v)

/-- `Σ_i u_i Σ_j v_j E i j`. -/
def gQF (E : Nat → Nat → AdmW) (js : List Nat) (v : List R) : List Nat → List R → AdmW
  | [], _ => wZm
  | _ :: _, [] => wZm
  | i :: is, a :: u => AdmW.lin2 (ofR a) (ofR (R.ofQ 1)) (gRow E i js v) (gQF E js v is u)

/-- The matrix `[x i j]_{i ∈ is, j ∈ js}`. -/
def gMat (x : Nat → Nat → R) (is js : List Nat) : List (List R) := is.map (fun i => js.map (fun j => x i j))

theorem gwInf_wZm : Eqv (gwInf wZm) (ofR (R.ofQ 0)) :=
  eqv_trans (gwInf_lin_re _ _ _ _ S0.adm S0.adm gwInf_S0 gwInf_S0)
    (ofR_respR (RE.eqv [iZ0] (e1 := .add (.mul (.const 0) (.var 0)) (.mul (.const 0) (.var 0))) (e2 := .const 0)
      fun v => by qrc))

theorem gRow_val (E : Nat → Nat → AdmW) (x : Nat → Nat → R) (hE : ∀ i j, Eqv (gwInf (E i j)) (ofR (x i j)))
    (i : Nat) : ∀ (js : List Nat) (v : List R), Eqv (gwInf (gRow E i js v)) (ofR (innerC (js.map (fun j => x i j)) v))
  | [], _ => gwInf_wZm
  | _ :: _, [] => gwInf_wZm
  | j :: js, b :: v => eqv_trans (gwInf_lin_re b (R.ofQ 1) _ _ _ _ (hE i j) (gRow_val E x hE i js v))
      (ofR_respR (mesh_lin_alg _ _ _))

/-- **Linearity**: the archimedean part of `gQF` is the quadratic form of `[x i j]`. -/
theorem gQF_val (E : Nat → Nat → AdmW) (x : Nat → Nat → R) (hE : ∀ i j, Eqv (gwInf (E i j)) (ofR (x i j)))
    (js : List Nat) (v : List R) : ∀ (is : List Nat) (u : List R),
    Eqv (gwInf (gQF E js v is u)) (ofR (qfC (gMat x is js) v u))
  | [], _ => gwInf_wZm
  | _ :: _, [] => gwInf_wZm
  | i :: is, a :: u => eqv_trans (gwInf_lin_re a (R.ofQ 1) _ _ _ _ (gRow_val E x hE i js v) (gQF_val E x hE js v is u))
      (ofR_respR (mesh_lin_alg _ _ _))

/-! ## The Toeplitz form at mesh 1/4 and the compressed form -/

/-- Entry weight `cos((i − j) z/4)·ĝ_{1/4}`. -/
abbrev budE (i j : Nat) : AdmW := (budS (mdist i j)).adm
abbrev budx (i j : Nat) : R := budq (mdist i j)

/-- **The section `T_k = [budq |i − j|]_{i,j<k}`.** -/
abbrev budT (k : Nat) : List (List R) := gMat budx (List.range k) (List.range k)

/-- An integer column as reals. -/
abbrev colR (c : List Int) : List R := c.map (fun n => R.ofQ (qi n))

/-- The weight of the pair `(v_a, v_b)`: `Σ_i v_{a,i} Σ_j v_{b,j} cos((i − j) z/4)·ĝ_{1/4}`. -/
abbrev budP (k : Nat) (V : List (List Int)) (a b : Nat) : AdmW :=
  gQF budE (List.range k) (colR (V.getD b [])) (List.range k) (colR (V.getD a []))

/-- Its archimedean value `qfC T_k v_b v_a`. -/
abbrev budMx (k : Nat) (V : List (List Int)) (a b : Nat) : R :=
  qfC (budT k) (colR (V.getD b [])) (colR (V.getD a []))

/-- **The weight of `f ∗ f̃`, `f = Σ_a y_a Σ_j v_{a,j}·hat(4(x − j/4))`**, written bilinearly. -/
abbrev budG (k : Nat) (V : List (List Int)) (y : List R) : AdmW :=
  gQF (budP k V) (List.range V.length) y (List.range V.length) y

theorem budP_val (k : Nat) (V : List (List Int)) (a b : Nat) : Eqv (gwInf (budP k V a b)) (ofR (budMx k V a b)) :=
  gQF_val budE budx (fun i j => budq_real (mdist i j)) _ _ _ _

/-- **The archimedean part of `budG` is the compressed quadratic form.** -/
theorem budG_val (k : Nat) (V : List (List Int)) (y : List R) :
    Eqv (gwInf (budG k V y)) (ofR (qfC (gMat (budMx k V) (List.range V.length) (List.range V.length)) y y)) :=
  gQF_val (budP k V) (budMx k V) (budP_val k V) _ _ _ _

/-! ## Linearity of `qfC` in the matrix, and the identity -/

theorem lin_inner (X I : Nat → Nat → R) (c : R) (i : Nat) : ∀ (js : List Nat) (v : List R),
    R.Eqv (innerC (js.map (fun j => -(X i j) + -(c * I i j))) v)
      (-(innerC (js.map (fun j => X i j)) v) + -(c * innerC (js.map (fun j => I i j)) v))
  | [], _ => RE.eqv [c] (e1 := .const 0) (e2 := .add (.neg (.const 0)) (.neg (.mul (.var 0) (.const 0))))
      fun v => by qrc
  | _ :: _, [] => RE.eqv [c] (e1 := .const 0) (e2 := .add (.neg (.const 0)) (.neg (.mul (.var 0) (.const 0))))
      fun v => by qrc
  | j :: js, b :: v => by
    show R.Eqv (b * (-(X i j) + -(c * I i j)) + innerC (js.map (fun j => -(X i j) + -(c * I i j))) v)
      (-(b * X i j + innerC (js.map (fun j => X i j)) v) + -(c * (b * I i j + innerC (js.map (fun j => I i j)) v)))
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (lin_inner X I c i js v)) ?_
    exact RE.eqv [b, X i j, c, I i j, innerC (js.map (fun j => X i j)) v, innerC (js.map (fun j => I i j)) v]
      (e1 := .add (.mul (.var 0) (.add (.neg (.var 1)) (.neg (.mul (.var 2) (.var 3)))))
        (.add (.neg (.var 4)) (.neg (.mul (.var 2) (.var 5)))))
      (e2 := .add (.neg (.add (.mul (.var 0) (.var 1)) (.var 4)))
        (.neg (.mul (.var 2) (.add (.mul (.var 0) (.var 3)) (.var 5))))) fun v => by qrc

/-- `qfC(−X − c·I) = −qfC X − c·qfC I`. -/
theorem lin_qf (X I : Nat → Nat → R) (c : R) (js : List Nat) (v : List R) : ∀ (is : List Nat) (u : List R),
    R.Eqv (qfC (gMat (fun a b => -(X a b) + -(c * I a b)) is js) v u)
      (-(qfC (gMat X is js) v u) + -(c * qfC (gMat I is js) v u))
  | [], _ => RE.eqv [c] (e1 := .const 0) (e2 := .add (.neg (.const 0)) (.neg (.mul (.var 0) (.const 0))))
      fun v => by qrc
  | _ :: _, [] => RE.eqv [c] (e1 := .const 0) (e2 := .add (.neg (.const 0)) (.neg (.mul (.var 0) (.const 0))))
      fun v => by qrc
  | i :: is, a :: u => by
    show R.Eqv (a * innerC (js.map (fun j => -(X i j) + -(c * I i j))) v +
        qfC (gMat (fun a b => -(X a b) + -(c * I a b)) is js) v u)
      (-(a * innerC (js.map (fun j => X i j)) v + qfC (gMat X is js) v u) +
        -(c * (a * innerC (js.map (fun j => I i j)) v + qfC (gMat I is js) v u)))
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (lin_inner X I c i js v)) (lin_qf X I c js v is u)) ?_
    exact RE.eqv [a, innerC (js.map (fun j => X i j)) v, c, innerC (js.map (fun j => I i j)) v,
        qfC (gMat X is js) v u, qfC (gMat I is js) v u]
      (e1 := .add (.mul (.var 0) (.add (.neg (.var 1)) (.neg (.mul (.var 2) (.var 3)))))
        (.add (.neg (.var 4)) (.neg (.mul (.var 2) (.var 5)))))
      (e2 := .add (.neg (.add (.mul (.var 0) (.var 1)) (.var 4)))
        (.neg (.mul (.var 2) (.add (.mul (.var 0) (.var 3)) (.var 5))))) fun v => by qrc

/-- The identity entries. -/
abbrev idQ (a b : Nat) : Q := if a = b then 1 else 0
abbrev idR (a b : Nat) : R := R.ofQ (idQ a b)

theorem id_off {a b : Nat} (h : a < b) : R.Eqv (idR a b) (R.ofQ 0) := by
  have : a ≠ b := Nat.ne_of_lt h
  show R.Eqv (R.ofQ (if a = b then 1 else 0)) (R.ofQ 0)
  rw [if_neg this]; exact R.eqv_refl _

theorem id_off' {a b : Nat} (h : b < a) : R.Eqv (idR a b) (R.ofQ 0) := by
  have : a ≠ b := fun e => Nat.ne_of_lt h e.symm
  show R.Eqv (R.ofQ (if a = b then 1 else 0)) (R.ofQ 0)
  rw [if_neg this]; exact R.eqv_refl _

theorem id_on (a : Nat) : R.Eqv (idR a a) (R.ofQ 1) := by
  show R.Eqv (R.ofQ (if a = a then 1 else 0)) (R.ofQ 1)
  rw [if_pos rfl]; exact R.eqv_refl _

/-- A row of zeros. -/
theorem inner_zero (a s : Nat) (hs : a < s) : ∀ (n : Nat) (v : List R),
    R.Eqv (innerC ((List.range' s n).map (fun j => idR a j)) v) (R.ofQ 0)
  | 0, _ => R.eqv_refl _
  | _ + 1, [] => R.eqv_refl _
  | n + 1, b :: v => by
    show R.Eqv (b * idR a s + innerC ((List.range' (s + 1) n).map (fun j => idR a j)) v) (R.ofQ 0)
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (id_off hs))
      (inner_zero a (s + 1) (Nat.lt_succ_of_lt hs) n v)) ?_
    exact RE.eqv [b] (e1 := .add (.mul (.var 0) (.const 0)) (.const 0)) (e2 := .const 0) fun v => by qrc

/-- Rows below the first: the leading zero column drops out. -/
theorem qf_shift0 (s : Nat) (b : R) : ∀ (rows : List Nat) (_ : ∀ r ∈ rows, s < r) (n : Nat) (v u : List R),
    R.Eqv (qfC (gMat idR rows (s :: List.range' (s + 1) n)) (b :: v) u) (qfC (gMat idR rows (List.range' (s + 1) n)) v u)
  | [], _, _, _, _ => R.eqv_refl _
  | _ :: _, _, _, _, [] => R.eqv_refl _
  | r :: rows, hr, n, v, a :: u => by
    show R.Eqv (a * (b * idR r s + innerC ((List.range' (s + 1) n).map (fun j => idR r j)) v) +
        qfC (gMat idR rows (s :: List.range' (s + 1) n)) (b :: v) u)
      (a * innerC ((List.range' (s + 1) n).map (fun j => idR r j)) v + qfC (gMat idR rows (List.range' (s + 1) n)) v u)
    have h0 := id_off' (hr r (List.mem_cons_self ..))
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (R.eqv_refl _) h0)
      (R.eqv_refl _))) (qf_shift0 s b rows (fun r' h => hr r' (List.mem_cons_of_mem _ h)) n v u)) ?_
    exact RE.eqv [a, b, innerC ((List.range' (s + 1) n).map (fun j => idR r j)) v,
        qfC (gMat idR rows (List.range' (s + 1) n)) v u]
      (e1 := .add (.mul (.var 0) (.add (.mul (.var 1) (.const 0)) (.var 2))) (.var 3))
      (e2 := .add (.mul (.var 0) (.var 2)) (.var 3)) fun v => by qrc

theorem range'_gt (s : Nat) : ∀ (n : Nat), ∀ r ∈ List.range' (s + 1) n, s < r
  | 0, r, h => by simp only [List.range'_zero, List.not_mem_nil] at h
  | n + 1, r, h => by
    rcases List.mem_cons.1 h with rfl | h'
    · exact Nat.lt_succ_self s
    · exact Nat.lt_trans (Nat.lt_succ_self s) (range'_gt (s + 1) n r h')

/-- **The identity form**: `Σ_{a,b} y_a y_b δ_ab = Σ y_a²`. -/
theorem qfC_id' : ∀ (n s : Nat) (y : List R), y.length = n →
    R.Eqv (qfC (gMat idR (List.range' s n) (List.range' s n)) y y) (innerC y y)
  | 0, _, [], _ => R.eqv_refl _
  | n + 1, s, b :: y, hy => by
    have hy' : y.length = n := Nat.succ.inj hy
    show R.Eqv (b * (b * idR s s + innerC ((List.range' (s + 1) n).map (fun j => idR s j)) y) +
        qfC (gMat idR (List.range' (s + 1) n) (s :: List.range' (s + 1) n)) (b :: y) y) (b * b + innerC y y)
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects
      (R.mul_respects (R.eqv_refl _) (id_on s)) (inner_zero s (s + 1) (Nat.lt_succ_self s) n y)))
      (R.eqv_trans (qf_shift0 s b _ (range'_gt s n) n y y) (qfC_id' n (s + 1) y hy'))) ?_
    exact RE.eqv [b, innerC y y] (e1 := .add (.mul (.var 0) (.add (.mul (.var 0) (.const 1)) (.const 0))) (.var 1))
      (e2 := .add (.mul (.var 0) (.var 0)) (.var 1)) fun v => by qrc

theorem qfC_id (y : List R) : R.Eqv (qfC (gMat idR (List.range y.length) (List.range y.length)) y y) (innerC y y) := by
  rw [List.range_eq_range']; exact qfC_id' y.length 0 y rfl

/-! ## The integer interval evaluator -/

section Eval
variable (D : Nat) (hD : 0 < D)

/-- `n/D`. -/
abbrev bdq (n : Int) : Q := ⟨n, D, hD⟩

theorem bdq_add (a b : Int) : R.Eqv (R.ofQ (bdq D hD (a + b))) (R.ofQ (bdq D hD a) + R.ofQ (bdq D hD b)) := by
  refine R.eqv_trans (R.ofQ_eqv ?_) (ofQ_add' _ _)
  show (a + b) * ((D * D : Nat) : Int) = (a * D + b * D) * (D : Int)
  push_cast; iring

theorem dq_mul (p a : Int) : R.Eqv (R.ofQ (bdq D hD (p * a))) (R.ofQ (qi p) * R.ofQ (bdq D hD a)) := by
  refine R.eqv_trans (R.ofQ_eqv ?_) (ofQ_mul2 _ _)
  show (p * a) * ((1 * D : Nat) : Int) = (p * a) * (D : Int)
  rw [Nat.one_mul]

theorem dq_le {a b : Int} (h : a ≤ b) : R.Le (R.ofQ (bdq D hD a)) (R.ofQ (bdq D hD b)) :=
  R.ofQ_le (Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg D))

/-- **One term**: `p·x` with `x ∈ [L/D, U/D]` lies in `[min(pL, pU)/D, max(pL, pU)/D]`. -/
theorem term_in (p L U : Int) (x : R) (h1 : R.Le (R.ofQ (bdq D hD L)) x) (h2 : R.Le x (R.ofQ (bdq D hD U))) :
    R.Le (R.ofQ (bdq D hD (min (p * L) (p * U)))) (R.ofQ (qi p) * x) ∧
    R.Le (R.ofQ (qi p) * x) (R.ofQ (bdq D hD (max (p * L) (p * U)))) := by
  rcases Int.le_total 0 p with hp | hp
  · have hq : R.Le (R.ofQ 0) (R.ofQ (qi p)) := R.ofQ_le (by show (0 : Int) * 1 ≤ p * 1; rw [Int.zero_mul, Int.mul_one]; exact hp)
    refine ⟨R.le_trans (dq_le D hD (Int.min_le_left _ _)) (R.le_trans (R.le_of_eqv (dq_mul D hD p L))
      (R.mul_le_mul_left' hq h1)), R.le_trans (R.mul_le_mul_left' hq h2) (R.le_trans
      (R.le_of_eqv (R.eqv_symm (dq_mul D hD p U))) (dq_le D hD (Int.le_max_right _ _)))⟩
  · have hq : R.Le (R.ofQ 0) (-R.ofQ (qi p)) := R.le_trans (R.ofQ_le (show Q.Le 0 (qi (-p)) by
        show (0 : Int) * 1 ≤ -p * 1; rw [Int.zero_mul, Int.mul_one]; exact Int.neg_nonneg_of_nonpos hp))
      (R.le_of_eqv (RE.eqv [] (e1 := .const (qi (-p))) (e2 := .neg (.const (qi p))) fun v => Q.eqv_refl _))
    have flip : ∀ {a b : R}, R.Le a b → R.Le (R.ofQ (qi p) * b) (R.ofQ (qi p) * a) := fun {a b} h => by
      have s := R.neg_le_neg (R.mul_le_mul_left' hq h)
      refine R.le_trans (R.le_of_eqv ?_) (R.le_trans s (R.le_of_eqv ?_))
      · exact RE.eqv [R.ofQ (qi p), b] (e1 := .mul (.var 0) (.var 1)) (e2 := .neg (.mul (.neg (.var 0)) (.var 1)))
          fun v => by qrc
      · exact RE.eqv [R.ofQ (qi p), a] (e1 := .neg (.mul (.neg (.var 0)) (.var 1))) (e2 := .mul (.var 0) (.var 1))
          fun v => by qrc
    refine ⟨R.le_trans (dq_le D hD (Int.min_le_right _ _)) (R.le_trans (R.le_of_eqv (dq_mul D hD p U)) (flip h2)),
      R.le_trans (flip h1) (R.le_trans (R.le_of_eqv (R.eqv_symm (dq_mul D hD p L))) (dq_le D hD (Int.le_max_left _ _)))⟩

end Eval

/-- Row bounds `Σ_j min/max(v_j L_ij, v_j U_ij)` (units `1/D`). -/
def bRowLo (L U : Nat → Nat → Int) (i : Nat) : List Nat → List Int → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | j :: js, b :: v => min (b * L i j) (b * U i j) + bRowLo L U i js v

def bRowHi (L U : Nat → Nat → Int) (i : Nat) : List Nat → List Int → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | j :: js, b :: v => max (b * L i j) (b * U i j) + bRowHi L U i js v

/-- Bounds of `qfC [x i j] v u` (units `1/D`). -/
def bqLo (L U : Nat → Nat → Int) (js : List Nat) (v : List Int) : List Nat → List Int → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | i :: is, a :: u => min (a * bRowLo L U i js v) (a * bRowHi L U i js v) + bqLo L U js v is u

def bqHi (L U : Nat → Nat → Int) (js : List Nat) (v : List Int) : List Nat → List Int → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | i :: is, a :: u => max (a * bRowLo L U i js v) (a * bRowHi L U i js v) + bqHi L U js v is u

/-- Entrywise box `x i j ∈ [L i j/D, U i j/D]`. -/
abbrev BoxE (D : Nat) (hD : 0 < D) (L U : Nat → Nat → Int) (x : Nat → Nat → R) (i j : Nat) : Prop :=
  R.Le (R.ofQ (bdq D hD (L i j))) (x i j) ∧ R.Le (x i j) (R.ofQ (bdq D hD (U i j)))

theorem dq_zero (D : Nat) (hD : 0 < D) : R.Eqv (R.ofQ (bdq D hD 0)) (R.ofQ 0) :=
  R.ofQ_eqv (show (0 : Int) * 1 = 0 * (D : Int) by rw [Int.zero_mul, Int.zero_mul])

theorem add_in {D : Nat} {hD : 0 < D} {a b c d : Int} {x y : R}
    (h1 : R.Le (R.ofQ (bdq D hD a)) x ∧ R.Le x (R.ofQ (bdq D hD b)))
    (h2 : R.Le (R.ofQ (bdq D hD c)) y ∧ R.Le y (R.ofQ (bdq D hD d))) :
    R.Le (R.ofQ (bdq D hD (a + c))) (x + y) ∧ R.Le (x + y) (R.ofQ (bdq D hD (b + d))) :=
  ⟨R.le_trans (R.le_of_eqv (bdq_add D hD a c)) (R.add_le_add h1.1 h2.1),
   R.le_trans (R.add_le_add h1.2 h2.2) (R.le_of_eqv (R.eqv_symm (bdq_add D hD b d)))⟩

theorem zero_in (D : Nat) (hD : 0 < D) : R.Le (R.ofQ (bdq D hD 0)) (R.ofQ 0) ∧ R.Le (R.ofQ 0) (R.ofQ (bdq D hD 0)) :=
  ⟨R.le_of_eqv (dq_zero D hD), R.le_of_eqv (R.eqv_symm (dq_zero D hD))⟩

theorem bRow_in (D : Nat) (hD : 0 < D) (L U : Nat → Nat → Int) (x : Nat → Nat → R) (i : Nat) :
    ∀ (js : List Nat) (v : List Int), (∀ j ∈ js, BoxE D hD L U x i j) →
    R.Le (R.ofQ (bdq D hD (bRowLo L U i js v))) (innerC (js.map (fun j => x i j)) (colR v)) ∧
    R.Le (innerC (js.map (fun j => x i j)) (colR v)) (R.ofQ (bdq D hD (bRowHi L U i js v)))
  | [], _, _ => zero_in D hD
  | _ :: _, [], _ => zero_in D hD
  | j :: js, b :: v, hb =>
    add_in (term_in D hD b (L i j) (U i j) (x i j) (hb j (List.mem_cons_self ..)).1 (hb j (List.mem_cons_self ..)).2)
      (bRow_in D hD L U x i js v (fun j' h => hb j' (List.mem_cons_of_mem _ h)))

/-- **The evaluator is sound**: `qfC [x i j] v u ∈ [bqLo/D, bqHi/D]` for integer vectors. -/
theorem bq_in (D : Nat) (hD : 0 < D) (L U : Nat → Nat → Int) (x : Nat → Nat → R) (js : List Nat) (v : List Int) :
    ∀ (is : List Nat) (u : List Int), (∀ i ∈ is, ∀ j ∈ js, BoxE D hD L U x i j) →
    R.Le (R.ofQ (bdq D hD (bqLo L U js v is u))) (qfC (gMat x is js) (colR v) (colR u)) ∧
    R.Le (qfC (gMat x is js) (colR v) (colR u)) (R.ofQ (bdq D hD (bqHi L U js v is u)))
  | [], _, _ => zero_in D hD
  | _ :: _, [], _ => zero_in D hD
  | i :: is, a :: u, hb =>
    have hr := bRow_in D hD L U x i js v (hb i (List.mem_cons_self ..))
    add_in (term_in D hD a _ _ _ hr.1 hr.2) (bq_in D hD L U x js v is u (fun i' h => hb i' (List.mem_cons_of_mem _ h)))

/-! ## Boxes of the shifted compressed matrix -/

theorem mdist_lt {k i j : Nat} (hi : i < k) (hj : j < k) : mdist i j < k := by
  show i - j + (j - i) < k
  rcases Nat.le_total j i with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero]; exact Nat.lt_of_le_of_lt (Nat.sub_le i j) hi
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add]; exact Nat.lt_of_le_of_lt (Nat.sub_le j i) hj

/-- Entry bounds of `budq` from lists (units `1/D`). -/
abbrev bL (lo : List Int) (i j : Nat) : Int := lo.getD (mdist i j) 0

/-- **All entries of `T_k` in their boxes**, from boxes of `budq l`, `l < k`. -/
theorem budT_box (D : Nat) (hD : 0 < D) (k : Nat) (lo hi : List Int)
    (hq : ∀ l, l < k → R.Le (R.ofQ (bdq D hD (lo.getD l 0))) (budq l) ∧ R.Le (budq l) (R.ofQ (bdq D hD (hi.getD l 0)))) :
    ∀ i ∈ List.range k, ∀ j ∈ List.range k, BoxE D hD (bL lo) (bL hi) budx i j :=
  fun i hi' j hj => hq (mdist i j) (mdist_lt (List.mem_range.1 hi') (List.mem_range.1 hj))

/-- The lower bound of entry `(a, b)` of `−M − δ·I`. -/
abbrev nLo (D : Nat) (hD : 0 < D) (k : Nat) (lo hi : List Int) (V : List (List Int)) (δ : Q) (a b : Nat) : Q :=
  bdq D hD (-(bqHi (bL lo) (bL hi) (List.range k) (V.getD b []) (List.range k) (V.getD a []))) + -(δ * idQ a b)

abbrev nHi (D : Nat) (hD : 0 < D) (k : Nat) (lo hi : List Int) (V : List (List Int)) (δ : Q) (a b : Nat) : Q :=
  bdq D hD (-(bqLo (bL lo) (bL hi) (List.range k) (V.getD b []) (List.range k) (V.getD a []))) + -(δ * idQ a b)

/-- **The shifted compressed matrix** `−M − δ·I`. -/
abbrev budN (k : Nat) (V : List (List Int)) (δ : Q) : List (List R) :=
  gMat (fun a b => -(budMx k V a b) + -(R.ofQ δ * idR a b)) (List.range V.length) (List.range V.length)

/-- One row check: `toQ lo_ab ≤ nLo a b` and `nHi a b ≤ toQ hi_ab` for all `b`. -/
def bRowOK (D : Nat) (hD : 0 < D) (k : Nat) (lo hi : List Int) (V : List (List Int)) (δ : Q) (a : Nat) :
    List Nat → List PureReal.Q → List PureReal.Q → Bool
  | [], [], [] => true
  | b :: bs, l :: ls, h :: hs => decide (Q.Le (toQ l) (nLo D hD k lo hi V δ a b)) &&
      decide (Q.Le (nHi D hD k lo hi V δ a b) (toQ h)) && bRowOK D hD k lo hi V δ a bs ls hs
  | _, _, _ => false

theorem neg_eq {D : Nat} {hD : 0 < D} (r : Int) (δ c : Q) :
    R.Eqv (R.ofQ (bdq D hD (-r) + -(δ * c))) (-(R.ofQ (bdq D hD r)) + -(R.ofQ δ * R.ofQ c)) :=
  RE.eqv [] (e1 := .const (bdq D hD (-r) + -(δ * c))) (e2 := .add (.neg (.const (bdq D hD r))) (.neg (.mul (.const δ) (.const c))))
    fun v => Q.eqv_refl _

theorem neg_in {D : Nat} {hD : 0 < D} {p q : Int} {x : R} (δ c : Q)
    (h : R.Le (R.ofQ (bdq D hD p)) x ∧ R.Le x (R.ofQ (bdq D hD q))) :
    R.Le (R.ofQ (bdq D hD (-q) + -(δ * c))) (-x + -(R.ofQ δ * R.ofQ c)) ∧
    R.Le (-x + -(R.ofQ δ * R.ofQ c)) (R.ofQ (bdq D hD (-p) + -(δ * c))) :=
  ⟨R.le_trans (R.le_of_eqv (neg_eq q δ c)) (R.add_le_add (R.neg_le_neg h.2) (R.le_refl _)),
   R.le_trans (R.add_le_add (R.neg_le_neg h.1) (R.le_refl _)) (R.le_of_eqv (R.eqv_symm (neg_eq p δ c)))⟩

/-- The box of entry `(a, b)` of `M` from the evaluator. -/
theorem budMx_in (D : Nat) (hD : 0 < D) (k : Nat) (lo hi : List Int)
    (hq : ∀ l, l < k → R.Le (R.ofQ (bdq D hD (lo.getD l 0))) (budq l) ∧ R.Le (budq l) (R.ofQ (bdq D hD (hi.getD l 0))))
    (V : List (List Int)) (a b : Nat) :
    R.Le (R.ofQ (bdq D hD (bqLo (bL lo) (bL hi) (List.range k) (V.getD b []) (List.range k) (V.getD a [])))) (budMx k V a b) ∧
    R.Le (budMx k V a b) (R.ofQ (bdq D hD (bqHi (bL lo) (bL hi) (List.range k) (V.getD b []) (List.range k) (V.getD a [])))) :=
  bq_in D hD (bL lo) (bL hi) budx (List.range k) (V.getD b []) (List.range k) (V.getD a []) (budT_box D hD k lo hi hq)

theorem bRow_box (D : Nat) (hD : 0 < D) (k : Nat) (lo hi : List Int)
    (hq : ∀ l, l < k → R.Le (R.ofQ (bdq D hD (lo.getD l 0))) (budq l) ∧ R.Le (budq l) (R.ofQ (bdq D hD (hi.getD l 0))))
    (V : List (List Int)) (δ : Q) (a : Nat) : ∀ (bs : List Nat) (ls hs : List PureReal.Q),
    bRowOK D hD k lo hi V δ a bs ls hs = true →
    InBoxRowC ls hs (bs.map (fun b => -(budMx k V a b) + -(R.ofQ δ * idR a b)))
  | [], [], [], _ => trivial
  | b :: bs, l :: ls, h :: hs, hc => by
    have c1 := Bool.and_eq_true_iff.1 hc
    have c2 := Bool.and_eq_true_iff.1 c1.1
    have e := neg_in δ (idQ a b) (budMx_in D hD k lo hi hq V a b)
    exact ⟨R.le_trans (R.ofQ_le (of_decide_eq_true c2.1)) e.1, R.le_trans e.2 (R.ofQ_le (of_decide_eq_true c2.2)),
      bRow_box D hD k lo hi hq V δ a bs ls hs c1.2⟩
  | [], [], _ :: _, hc => nomatch hc
  | [], _ :: _, _, hc => nomatch hc
  | _ :: _, [], _, hc => nomatch hc
  | _ :: _, _ :: _, [], hc => nomatch hc

/-- All row checks. -/
def bMatP (D : Nat) (hD : 0 < D) (k : Nat) (lo hi : List Int) (V : List (List Int)) (δ : Q) (js : List Nat) :
    List Nat → List (List PureReal.Q) → List (List PureReal.Q) → Prop
  | [], [], [] => True
  | a :: as, l :: ls, h :: hs => bRowOK D hD k lo hi V δ a js l h = true ∧ bMatP D hD k lo hi V δ js as ls hs
  | _, _, _ => False

theorem bMat_box (D : Nat) (hD : 0 < D) (k : Nat) (lo hi : List Int)
    (hq : ∀ l, l < k → R.Le (R.ofQ (bdq D hD (lo.getD l 0))) (budq l) ∧ R.Le (budq l) (R.ofQ (bdq D hD (hi.getD l 0))))
    (V : List (List Int)) (δ : Q) (js : List Nat) : ∀ (as : List Nat) (ls hs : List (List PureReal.Q)),
    bMatP D hD k lo hi V δ js as ls hs →
    InBoxC ls hs (gMat (fun a b => -(budMx k V a b) + -(R.ofQ δ * idR a b)) as js)
  | [], [], [], _ => trivial
  | a :: as, l :: ls, h :: hs, hc => ⟨bRow_box D hD k lo hi hq V δ a js l h hc.1, bMat_box D hD k lo hi hq V δ js as ls hs hc.2⟩
  | [], [], _ :: _, hc => hc.elim
  | [], _ :: _, _, hc => hc.elim
  | _ :: _, [], _, hc => hc.elim
  | _ :: _, _ :: _, [], hc => hc.elim

theorem neg_final (X I : R) (δ : Q) (h : R.Le (R.ofQ 0) (-X + -(R.ofQ δ * I))) : R.Le X (-(R.ofQ δ * I)) := by
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl X) h) (R.le_of_eqv ?_))
  · exact RE.eqv [X] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc
  · exact RE.eqv [X, R.ofQ δ, I] (e1 := .add (.var 0) (.add (.neg (.var 0)) (.neg (.mul (.var 1) (.var 2)))))
      (e2 := .neg (.mul (.var 1) (.var 2))) fun v => by qrc

/-- **The criterion**: entry boxes of `T_k`, the row checks of `−M − δ·I` and a Gram certificate give
    `Re gwInf (budG k V y) ≤ −δ·Σ y_a²` for every real `y` of length `m = V.length`: the archimedean part of
    Weil's form is negative definite on the `m`-dimensional span of the columns. -/
theorem budNeg_of (D : Nat) (hD : 0 < D) (k : Nat) (lo hi : List Int)
    (hq : ∀ l, l < k → R.Le (R.ofQ (bdq D hD (lo.getD l 0))) (budq l) ∧ R.Le (budq l) (R.ofQ (bdq D hD (hi.getD l 0))))
    (V : List (List Int)) (δ : Q) {LO HI : List (List PureReal.Q)}
    (hrows : bMatP D hD k lo hi V δ (List.range V.length) (List.range V.length) LO HI)
    {Dg : PureReal.Q} {d B : Nat} {K Rs : List (List PureReal.Z)}
    (hc : PureReal.Ram.gramCert V.length Dg d B K Rs LO HI = true) (y : List R) (hy : y.length = V.length) :
    R.Le (gwInf (budG k V y)).re (-(R.ofQ δ * innerC y y)) := by
  have hN := gram_psd_cx hc (budN k V δ) (bMat_box D hD k lo hi hq V δ _ _ _ _ hrows) y hy
  have e1 := lin_qf (budMx k V) idR (R.ofQ δ) (List.range V.length) y (List.range V.length) y
  have e2 : R.Eqv (qfC (gMat idR (List.range V.length) (List.range V.length)) y y) (innerC y y) := by
    rw [List.range_eq_range']; exact qfC_id' V.length 0 y hy
  have h3 : R.Le (R.ofQ 0) (-(qfC (gMat (budMx k V) (List.range V.length) (List.range V.length)) y y) +
      -(R.ofQ δ * innerC y y)) :=
    R.le_trans hN (R.le_of_eqv (R.eqv_trans e1 (R.add_respects (R.eqv_refl _) (R.neg_respects
      (R.mul_respects (R.eqv_refl _) e2)))))
  exact R.le_trans (R.le_of_eqv (budG_val k V y).1) (neg_final _ _ δ h3)

end Cx

end TDLean.Constructive
