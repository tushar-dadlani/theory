/-
  TDLean.PureReal.Real -- **R4: the real numbers with no axioms at all** (the port of
  `TDLean.Constructive.Real` onto the axiom-free rationals of R3).

  A real is a regular sequence of rationals, `|xₘ − xₙ| ≤ 1/(m+1) + 1/(n+1)`; equality is
  `|xₙ − yₙ| ≤ 2/(n+1)`, a relation (no quotient).
  * `Eqv`: an equivalence; transitivity by Bishop's argument through the Archimedean lemma;
  * `ofQ`, `+` (inputs read at `2n+1`), `−`, `×` (inputs read at `2B(n+1)`, `B` the two bounds);
    `bound x = |num x₀| + 2` bounds every `xₙ` (`bound_spec`);
  * `+`, `−`, `×` respect equality (`add_respects`, `neg_respects`, `mul_respects`);
  * **Bishop's criterion** (`eqv_of_eventually`): eventual closeness with its index as data;
  * `PosBound` (a lower bound `1/(c+1)` from an index on) and **the reciprocal** `inv`;
    positivity witnesses `Pos` give lower bounds (`Pos.toPosBound`); **`x · (1/x) = 1`**.

  Changed from the original, each to avoid a `Nat` subtraction or division (whose lemmas use
  `propext`): the product reads at `2B(n+1)` (not `2B(n+1) − 1`), the bound is `|num x₀| + 2`
  (not `⌈|x₀|⌉ + 2`), and a positivity witness gives the threshold `2q(n+1)` (not `2q(n+1) − 1`).

  Guards: `TDLean/Audit/PureRealWave4.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.Rat

namespace TDLean.PureReal

open Q (invSucc)

/-- **A real number**: a regular sequence of rationals. -/
structure R where
  seq : Nat → Q
  reg : ∀ m n, Q.Le (Q.abs (seq m - seq n)) (invSucc m + invSucc n)

namespace R

/-- **Equality of reals**: `|xₙ − yₙ| ≤ 2/(n+1)`. -/
def Eqv (x y : R) : Prop := ∀ n, Q.Le (Q.abs (x.seq n - y.seq n)) (invSucc n + invSucc n)

theorem eqv_refl (x : R) : Eqv x x := fun n =>
  Q.abs_sub_self_le (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n))

theorem eqv_symm {x y : R} (h : Eqv x y) : Eqv y x := fun n =>
  Q.le_of_eqv_of_le (Q.eqv_symm' (Q.eqv_trans' (Q.abs_respects (Q.sub_comm (y.seq n) (x.seq n)))
    (Q.abs_neg _))) (h n)

/-- **Transitivity** (Bishop): through any `j`, `|xₙ − zₙ| ≤ 2/(n+1) + 6/(j+1)`. -/
theorem eqv_trans {x y z : R} (h1 : Eqv x y) (h2 : Eqv y z) : Eqv x z := fun n => by
  apply Q.le_of_forall_le_add_frac
  intro j
  have t := Q.telescope (x.seq n) (x.seq j) (y.seq j) (z.seq j) (z.seq n)
  have s1 : Q.Le (Q.abs (((x.seq n - x.seq j) + (x.seq j - y.seq j)) +
      ((y.seq j - z.seq j) + (z.seq j - z.seq n))))
      ((Q.abs (x.seq n - x.seq j) + Q.abs (x.seq j - y.seq j)) +
        (Q.abs (y.seq j - z.seq j) + Q.abs (z.seq j - z.seq n))) :=
    Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.abs_add_le _ _) (Q.abs_add_le _ _))
  have s2 := Q.add_le_add (Q.add_le_add (x.reg n j) (h1 j)) (Q.add_le_add (h2 j) (z.reg j n))
  have s0 := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects t)) s1
  exact Q.le_of_le_of_eqv (Q.le_trans s0 s2) (Q.six_bound n j)

/-- A rational as a constant sequence. -/
def ofQ (q : Q) : R :=
  ⟨fun _ => q, fun m n => Q.abs_sub_self_le (Q.add_nonneg (Q.invSucc_nonneg m) (Q.invSucc_nonneg n))⟩

/-- **Addition**: read both inputs at `2n+1`, so two errors add up to `1/(n+1)`. -/
def add (x y : R) : R where
  seq n := x.seq (2 * n + 1) + y.seq (2 * n + 1)
  reg m n :=
    Q.le_of_le_of_eqv
      (Q.le_of_le_of_eqv
        (Q.le_trans
          (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (Q.sub_add_sub _ _ _ _))) (Q.abs_add_le _ _))
          (Q.add_le_add (x.reg (2 * m + 1) (2 * n + 1)) (y.reg (2 * m + 1) (2 * n + 1))))
        (Q.add_add_add_comm _ _ _ _))
      (Q.add_respects (Q.invSucc_double m) (Q.invSucc_double n))

/-- **Negation**, pointwise. -/
def neg (x : R) : R where
  seq n := -x.seq n
  reg m n :=
    Q.le_of_eqv_of_le
      (Q.eqv_symm' (Q.eqv_trans' (Q.abs_respects (Q.neg_sub_neg (x.seq m) (x.seq n))) (Q.abs_neg _)))
      (x.reg m n)

/-- `B` as a rational. -/
abbrev qn (B : Nat) : Q := Q.ofZ (Z.ofNat B)

/-- **A bound carried as data**: `|xₙ| ≤ |num x₀| + 2` for every `n`. -/
def bound (x : R) : Nat := Z.natAbs (x.seq 0).num + 2

theorem one_le_bound (x : R) : 1 ≤ bound x := Nat.le_add_left 1 _ |> fun h => Nat.le_trans h (Nat.le_succ _)

theorem bound_spec (x : R) (n : Nat) : Q.Le (Q.abs (x.seq n)) (qn (bound x)) := by
  -- `|xₙ| ≤ |x₀| + |xₙ − x₀| ≤ |num x₀| + (1 + 1)`
  have h1 : Q.Le (Q.abs (x.seq n)) (Q.abs (x.seq 0) + Q.abs (x.seq n - x.seq 0)) :=
    Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (Q.eq_add_sub (x.seq n) (x.seq 0)))) (Q.abs_add_le _ _)
  have h2 : Q.Le (Q.abs (x.seq n - x.seq 0)) (1 + 1) :=
    Q.le_trans (x.reg n 0) (Q.add_le_add (Q.invSucc_le_one n) (Q.invSucc_le_one 0))
  refine Q.le_of_le_of_eqv (Q.le_trans h1 (Q.add_le_add (Q.abs_le_absnum _) h2)) ?_
  show Q.Eqv (Q.ofZ (Z.ofNat (Z.natAbs (x.seq 0).num)) + (1 + 1)) (Q.ofZ (Z.ofNat (Z.natAbs (x.seq 0).num + 2)))
  pring

/-- The bookkeeping for `×`: at index `2B(m+1)` the error `1/(2B(m+1)+1)` times `B`, twice, is at
most `1/(m+1)`. -/
theorem mul_bound (B m n : Nat) :
    Q.Le (qn B * (invSucc (2 * B * (m + 1)) + invSucc (2 * B * (n + 1))) +
        qn B * (invSucc (2 * B * (m + 1)) + invSucc (2 * B * (n + 1))))
      (invSucc m + invSucc n) := by
  have l : ∀ k, Q.Le (qn (2 * B) * invSucc (2 * B * (k + 1))) (invSucc k) := fun k =>
    Q.ofNat_mul_invSucc_le (Nat.le_succ _)
  exact Q.le_of_eqv_of_le (show Q.Eqv (qn (2 * B) * invSucc (2 * B * (m + 1)) + qn (2 * B) * invSucc (2 * B * (n + 1)))
      (qn B * (invSucc (2 * B * (m + 1)) + invSucc (2 * B * (n + 1))) +
        qn B * (invSucc (2 * B * (m + 1)) + invSucc (2 * B * (n + 1)))) by pring)
    (Q.add_le_add (l m) (l n))

/-- The product's read index. -/
def midx (B n : Nat) : Nat := 2 * B * (n + 1)

/-- **Multiplication**: with `B = bound x + bound y`, read both inputs at `2B(n+1)`. -/
def mul (x y : R) : R where
  seq n := x.seq (midx (bound x + bound y) n) * y.seq (midx (bound x + bound y) n)
  reg m n := by
    have hxB : ∀ k, Q.Le (Q.abs (x.seq k)) (qn (bound x + bound y)) := fun k =>
      Q.le_trans (bound_spec x k) (Q.ofZ_le (Z.ofNat_le (Nat.le_add_right _ _)))
    have hyB : ∀ k, Q.Le (Q.abs (y.seq k)) (qn (bound x + bound y)) := fun k =>
      Q.le_trans (bound_spec y k) (Q.ofZ_le (Z.ofNat_le (Nat.le_add_left _ _)))
    generalize bound x + bound y = B at hxB hyB
    -- `|x_a y_a − x_b y_b| = |x_a (y_a − y_b) + y_b (x_a − x_b)| ≤ B(1/(a+1) + 1/(b+1)) · 2`
    have e1 := Q.abs_respects (Q.mul_sub_mul (x.seq (midx B m)) (y.seq (midx B m)) (x.seq (midx B n))
      (y.seq (midx B n)))
    have t1 := Q.abs_add_le (x.seq (midx B m) * (y.seq (midx B m) - y.seq (midx B n)))
      (y.seq (midx B n) * (x.seq (midx B m) - x.seq (midx B n)))
    have p1 := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _))
      (Q.mul_le_mul (Q.abs_nonneg _) (hxB (midx B m)) (Q.abs_nonneg _) (y.reg (midx B m) (midx B n)))
    have p2 := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _))
      (Q.mul_le_mul (Q.abs_nonneg _) (hyB (midx B n)) (Q.abs_nonneg _) (x.reg (midx B m) (midx B n)))
    exact Q.le_trans (Q.le_trans (Q.le_of_eqv_of_le (Q.eqv_symm' e1) t1) (Q.add_le_add p1 p2))
      (mul_bound B m n)

instance : Add R := ⟨add⟩
instance : Neg R := ⟨neg⟩
instance : Mul R := ⟨mul⟩

/-- **Addition respects equality**: at `2n+1` the four errors add up to `2/(n+1)`. -/
theorem add_respects {x x' y y' : R} (hx : Eqv x x') (hy : Eqv y y') : Eqv (x + y) (x' + y') :=
  fun n => Q.le_of_le_of_eqv
    (Q.le_trans (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (Q.sub_add_sub _ _ _ _))) (Q.abs_add_le _ _))
      (Q.add_le_add (hx (2 * n + 1)) (hy (2 * n + 1))))
    (Q.add_respects (Q.invSucc_double n) (Q.invSucc_double n))

theorem neg_respects {x x' : R} (hx : Eqv x x') : Eqv (-x) (-x') := fun n =>
  Q.le_of_eqv_of_le
    (Q.eqv_symm' (Q.eqv_trans' (Q.abs_respects (Q.neg_sub_neg (x.seq n) (x'.seq n))) (Q.abs_neg _)))
    (hx n)

/-! ### Bishop's criterion -/

/-- **Equality from eventual closeness**, with the index function `N` as data. -/
theorem eqv_of_eventually (x y : R) (N : Nat → Nat)
    (h : ∀ j m, N j ≤ m → Q.Le (Q.abs (x.seq m - y.seq m)) (invSucc j)) : Eqv x y := fun n =>
  Q.le_of_forall_le_add_frac fun j => by
    have hm1 : n ≤ N j + n + j := Nat.le_trans (Nat.le_add_left n (N j)) (Nat.le_add_right _ j)
    have hm2 : j ≤ N j + n + j := Nat.le_add_left j _
    have hm3 : N j ≤ N j + n + j := Nat.le_trans (Nat.le_add_right _ n) (Nat.le_add_right _ j)
    have a1 := Q.le_trans (x.reg n (N j + n + j)) (Q.add_le_add (Q.le_refl _) (Q.invSucc_anti hm2))
    have a2 := h j (N j + n + j) hm3
    have a3 := Q.le_trans (y.reg (N j + n + j) n) (Q.add_le_add (Q.invSucc_anti hm2) (Q.le_refl _))
    have tri := Q.le_of_eqv_of_le
      (Q.eqv_symm' (Q.abs_respects (Q.sub_split3 (x.seq n) (x.seq (N j + n + j)) (y.seq (N j + n + j))
        (y.seq n))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add_le _ _)))
    have tot := Q.le_trans tri (Q.add_le_add a1 (Q.add_le_add a2 a3))
    exact Q.le_trans (Q.le_of_le_of_eqv tot (Q.crit_bound_eqv n j))
      (Q.add_le_add (Q.le_refl _) (Q.frac_le_frac (Z.ofNat_le (by decide : 3 ≤ 6)) j))

/-! ### Multiplication respects equality -/

/-- Four errors `1/(m+1)`. -/
def err4 (m : Nat) : Q := (invSucc m + invSucc m) + (invSucc m + invSucc m)

/-- **Cross-index closeness**: `|x_a − x'_b| ≤ 4/(m+1)` for `a, b ≥ m`. -/
theorem cross_close {x x' : R} (hx : Eqv x x') {a b m : Nat} (ha : m ≤ a) (hb : m ≤ b) :
    Q.Le (Q.abs (x.seq a - x'.seq b)) (err4 m) :=
  Q.le_trans
    (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (Q.sub_split (x.seq a) (x.seq b) (x'.seq b))))
      (Q.abs_add_le _ _))
    (Q.add_le_add
      (Q.le_trans (x.reg a b) (Q.add_le_add (Q.invSucc_anti ha) (Q.invSucc_anti hb)))
      (Q.le_trans (hx b) (Q.add_le_add (Q.invSucc_anti hb) (Q.invSucc_anti hb))))

theorem err8_eqv (C m : Nat) :
    Q.Eqv (qn C * err4 m + qn C * err4 m) (qn (8 * C) * invSucc m) := by pring

theorem le_midx {B : Nat} (m : Nat) (hB : 1 ≤ B) : m ≤ midx B m :=
  Nat.le_trans (Nat.le_succ m) (by
    show m + 1 ≤ 2 * B * (m + 1)
    have := Nat.mul_le_mul_right (m + 1) (Nat.le_trans hB (Nat.le_mul_of_pos_left B (by decide : 0 < 2)))
    rw [Nat.one_mul] at this
    exact this)

/-- **Multiplication respects equality**, by Bishop's criterion with `N j = 8C(j+1)`. -/
theorem mul_respects {x x' y y' : R} (hx : Eqv x x') (hy : Eqv y y') : Eqv (x * y) (x' * y') :=
  eqv_of_eventually _ _ (fun j => 8 * (bound x + bound y') * (j + 1)) fun j m hm => by
    show Q.Le (Q.abs (x.seq (midx (bound x + bound y) m) * y.seq (midx (bound x + bound y) m) -
        x'.seq (midx (bound x' + bound y') m) * y'.seq (midx (bound x' + bound y') m))) (invSucc j)
    have ha := le_midx m (Nat.le_trans (one_le_bound x) (Nat.le_add_right _ (bound y)))
    have ha' := le_midx m (Nat.le_trans (one_le_bound x') (Nat.le_add_right _ (bound y')))
    generalize midx (bound x + bound y) m = a at ha
    generalize midx (bound x' + bound y') m = a' at ha'
    have bx : Q.Le (Q.abs (x.seq a)) (qn (bound x + bound y')) :=
      Q.le_trans (bound_spec x a) (Q.ofZ_le (Z.ofNat_le (Nat.le_add_right _ _)))
    have by' : Q.Le (Q.abs (y'.seq a')) (qn (bound x + bound y')) :=
      Q.le_trans (bound_spec y' a') (Q.ofZ_le (Z.ofNat_le (Nat.le_add_left _ _)))
    have e1 := Q.abs_respects (Q.mul_sub_mul (x.seq a) (y.seq a) (x'.seq a') (y'.seq a'))
    have t1 := Q.abs_add_le (x.seq a * (y.seq a - y'.seq a')) (y'.seq a' * (x.seq a - x'.seq a'))
    have p1 := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _))
      (Q.mul_le_mul (Q.abs_nonneg _) bx (Q.abs_nonneg _) (cross_close hy ha ha'))
    have p2 := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _))
      (Q.mul_le_mul (Q.abs_nonneg _) by' (Q.abs_nonneg _) (cross_close hx ha ha'))
    have tot := Q.le_of_le_of_eqv (Q.le_trans (Q.le_of_eqv_of_le (Q.eqv_symm' e1) t1)
      (Q.add_le_add p1 p2)) (err8_eqv _ m)
    exact Q.le_trans tot (Q.ofNat_mul_invSucc_le (Nat.le_trans hm (Nat.le_succ m)))

/-! ### The reciprocal, from a lower bound carried as data -/

/-- `x ≥ 1/(c+1)` from index `K` on. -/
structure PosBound (x : R) where
  K : Nat
  c : Nat
  bound : ∀ m, K ≤ m → Q.Le (invSucc c) (x.seq m)

/-- The reciprocal reads `x` at `K + (c+1)²(n+1)`. -/
def PosBound.idx {x : R} (hx : PosBound x) (n : Nat) : Nat := hx.K + (hx.c + 1) * (hx.c + 1) * (n + 1)

theorem PosBound.le_idx {x : R} (hx : PosBound x) (n : Nat) : hx.K ≤ hx.idx n := Nat.le_add_right _ _

theorem PosBound.idx_ge {x : R} (hx : PosBound x) (n : Nat) :
    (hx.c + 1) * (hx.c + 1) * (n + 1) ≤ hx.idx n + 1 :=
  Nat.le_trans (Nat.le_add_left _ hx.K) (Nat.le_succ _)

/-- **The reciprocal** `1/x`. -/
def inv (x : R) (hx : PosBound x) : R where
  seq n := Q.inv (x.seq (hx.idx n)) (Q.num_pos_of_ge (hx.bound _ (hx.le_idx n)))
  reg m n := by
    have ha := hx.bound (hx.idx m) (hx.le_idx m)
    have hb := hx.bound (hx.idx n) (hx.le_idx n)
    have h1 := Q.inv_sub_le ha hb
    have h2 := Q.mul_le_mul (Q.ofNat_nonneg ((hx.c + 1) * (hx.c + 1))) (Q.le_refl _) (Q.abs_nonneg _)
      (x.reg (hx.idx m) (hx.idx n))
    have h3 := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.mul_add _ _ _))
      (Q.add_le_add (Q.ofNat_mul_invSucc_le (hx.idx_ge m)) (Q.ofNat_mul_invSucc_le (hx.idx_ge n)))
    exact Q.le_trans h1 (Q.le_trans h2 h3)

/-- **`x > 0`**: an index `n` with `xₙ > 1/(n+1)`, stored as data. -/
structure Pos (x : R) where
  n : Nat
  witness : Q.Lt (invSucc n) (x.seq n)

/-- The witness's margin: with `xₙ = a/b > 1/(n+1)` and `c = 2|b|(n+1)`,
`1/(c+1) + 1/(n+1) + 1/(c+1) ≤ xₙ`. -/
def Pos.thr {x : R} (hp : Pos x) : Nat := 2 * (Z.natAbs (x.seq hp.n).den * (hp.n + 1))

theorem Pos.margin {x : R} (hp : Pos x) :
    Q.Le (invSucc hp.thr + (invSucc hp.n + invSucc hp.thr)) (x.seq hp.n) := by
  have hw : Z.Lt (1 * (x.seq hp.n).den) ((x.seq hp.n).num * Z.ofNat (hp.n + 1)) := hp.witness
  have hb := (x.seq hp.n).pos
  have hq : Z.Eqv (Z.ofNat (Z.natAbs (x.seq hp.n).den)) (x.seq hp.n).den :=
    Z.absZ_of_nonneg (Z.le_of_lt' hb)
  show Z.Le ((1 * (Z.ofNat (hp.n + 1) * Z.ofNat (hp.thr + 1)) +
      (1 * Z.ofNat (hp.thr + 1) + 1 * Z.ofNat (hp.n + 1)) * Z.ofNat (hp.thr + 1)) * (x.seq hp.n).den)
    ((x.seq hp.n).num * (Z.ofNat (hp.thr + 1) * (Z.ofNat (hp.n + 1) * Z.ofNat (hp.thr + 1))))
  unfold Pos.thr
  generalize (x.seq hp.n).num = a at hw
  generalize Z.natAbs (x.seq hp.n).den = q at hq
  generalize (x.seq hp.n).den = b at hw hb hq
  -- `C = 2qN + 1 ≈ 2bN + 1`, `N = n + 1`: `b + 1 ≤ aN` and `2bN ≤ C`
  have hC : Z.Eqv (Z.ofNat (2 * (q * (hp.n + 1)) + 1)) (2 * b * Z.ofNat (hp.n + 1) + 1) :=
    Z.eqv_trans (show Z.Eqv _ (2 * Z.ofNat q * Z.ofNat (hp.n + 1) + 1) by pring)
      (Z.add_respects (Z.mul_respects_left (Z.mul_respects (Z.eqv_refl 2) hq) _) (Z.eqv_refl 1))
  have H1 : Z.Le (b + 1) (a * Z.ofNat (hp.n + 1)) :=
    Z.le_of_sum (X := b + 1) (Y := a * Z.ofNat (hp.n + 1)) (A := 1) (B := a * Z.ofNat (hp.n + 1) - 1 * b)
      (Q.one_le_of_pos (Z.pos_sub hw)) (by pring)
  have H2 : Z.Le (2 * b * Z.ofNat (hp.n + 1)) (Z.ofNat (2 * (q * (hp.n + 1)) + 1)) :=
    Z.le_respects (Z.eqv_refl _) (Z.eqv_symm hC)
      (Z.le_of_sum (A := 0) (B := 1) (Z.ofNat_nonneg 1) (by pring))
  have C0 := Z.ofNat_nonneg (2 * (q * (hp.n + 1)) + 1)
  -- `(b + 1)C² ≤ aN·C²` and `2bN·C ≤ C·C`, added
  exact Z.le_of_sum (Z.add_le_add (Z.mul_le_mul_nonneg_right H1 (Z.mul_nonneg C0 C0))
    (Z.mul_le_mul_nonneg_right H2 C0)) (by pring)

/-- **From a positivity witness to a lower bound** from index `c = thr` on. -/
def Pos.toPosBound {x : R} (hp : Pos x) : PosBound x where
  K := hp.thr
  c := hp.thr
  bound m hm := by
    have h1 := Q.le_add_of_abs_sub_le (x.reg hp.n m)
    have h2 := Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.add_le_add (Q.le_refl _) (Q.invSucc_anti hm)))
      hp.margin
    exact Q.le_of_add_le_add_right (Q.le_trans h2 h1)

/-- The error bookkeeping of `x · (1/x)`: `(1/(a+1) + 1/(q+1))(c+1) ≤ 1/(j+1)` when `a ≤ q` and
`2(c+1)(j+1) ≤ a + 1`. -/
theorem two_err_le {a q c j : Nat} (haq : a ≤ q) (h : 2 * (c + 1) * (j + 1) ≤ a + 1) :
    Q.Le ((invSucc a + invSucc q) * qn (c + 1)) (invSucc j) := by
  have s1 := Q.mul_le_mul (Q.add_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))
    (Q.add_le_add (Q.le_refl (invSucc a)) (Q.invSucc_anti haq)) (Q.ofNat_nonneg (c + 1)) (Q.le_refl _)
  refine Q.le_trans s1 (Q.le_of_eqv_of_le ?_ (Q.ofNat_mul_invSucc_le h))
  show Q.Eqv (qn (2 * (c + 1)) * invSucc a) ((invSucc a + invSucc a) * qn (c + 1))
  pring

/-- **`x · (1/x) = 1`**, by Bishop's criterion with `N j = 2(c+1)(j+1)`. -/
theorem mul_inv (x : R) (hx : PosBound x) : Eqv (x * inv x hx) (ofQ 1) :=
  eqv_of_eventually _ _ (fun j => 2 * (hx.c + 1) * (j + 1)) fun j m hm => by
    show Q.Le (Q.abs (x.seq (midx (bound x + bound (inv x hx)) m) *
      (inv x hx).seq (midx (bound x + bound (inv x hx)) m) - 1)) (invSucc j)
    have ha := le_midx m (Nat.le_trans (one_le_bound x) (Nat.le_add_right _ (bound (inv x hx))))
    generalize midx (bound x + bound (inv x hx)) m = a at ha
    have ha' : 2 * (hx.c + 1) * (j + 1) ≤ a + 1 := Nat.le_trans hm (Nat.le_trans ha (Nat.le_succ a))
    have hpa : a ≤ hx.idx a := by
      have c1 : 1 ≤ hx.c + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have h1 := Nat.mul_le_mul_right (a + 1) (Nat.mul_le_mul c1 c1)
      rw [Nat.one_mul] at h1
      exact Nat.le_trans (Nat.le_succ a) (Nat.le_trans h1 (Nat.le_add_left _ hx.K))
    have hb := hx.bound (hx.idx a) (hx.le_idx a)
    have e1 := Q.abs_respects (Q.mul_inv_sub_one (x.seq a) (x.seq (hx.idx a)) (Q.num_pos_of_ge hb))
    have e2 := Q.abs_mul (x.seq a - x.seq (hx.idx a)) (Q.inv (x.seq (hx.idx a)) (Q.num_pos_of_ge hb))
    have b1 := Q.mul_le_mul (Q.abs_nonneg _) (x.reg a (hx.idx a)) (Q.abs_nonneg _) (Q.abs_inv_le hb)
    exact Q.le_of_eqv_of_le (Q.eqv_symm' (Q.eqv_trans' e1 e2)) (Q.le_trans b1 (two_err_le hpa ha'))

end R

end TDLean.PureReal
