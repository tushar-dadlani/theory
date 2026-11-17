/-
  TDLean.PureReal.PRamGrowth -- **H443: the Chebyshev vectors of a Ramanujan graph and the energy identity, with no
  axioms at all** (move 9 of `docs/rh_status.md`, "Next": the growth rung).

  For `w` of length `n` let `x₀ = w`, `x₁ = Aw`, `x_{m+2} = A x_{m+1} − q x_m` (`Ram.uP`, so `x_m = u_m(A) w` with
  `u_m` the scaled Chebyshev polynomials of the second kind). For a symmetric `A` with rows summing to `q + 1`:
  * the recursion is linear (`Ram.uP_vadd`, `Ram.uP_vscale`) and keeps `Σ = 0` (`Ram.uP_inv`);
  * **the energy** `F_m = ‖x_{m+1}‖² − ⟨x_{m+1}, A x_m⟩ + q‖x_m‖²` satisfies `F_{m+1} = q·F_m`, `F₀ = q‖w‖²`
    (`Ram.energy`, by self-adjointness only);
  * `F_m = ‖x_{m+1} − ½A x_m‖² + q‖x_m‖² − ¼‖A x_m‖²`, so on `1⊥` the Ramanujan form gives
    `‖x_{m+1} − ½A x_m‖² ≤ q^{m+1}‖w‖²`, and with `‖y + z‖² ≤ (1 + t)‖y‖² + (1 + 1/t)‖z‖²` at `t = m + 1`:
    **`Ram.u_bound`**: `‖u_m(A) w‖² ≤ (m+1)² q^m ‖w‖²` for `Σ w = 0` — no spectral theorem.

  Guards: `TDLean/Audit/PureRealWave543.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PRamSpec

set_option autoImplicit false

namespace TDLean.PureReal

namespace Ram

/-! ## More vector algebra -/

theorem inner_vadd_l : ∀ u v z : List Q, Q.Eqv (inner (vadd u v) z) (inner u z + inner v z)
  | [], v, z => by show Q.Eqv (inner v z) (0 + inner v z); generalize inner v z = D; pring
  | x :: u, [], z => by
    show Q.Eqv (inner (x :: u) z) (inner (x :: u) z + inner [] z); show Q.Eqv _ (_ + 0)
    generalize inner (x :: u) z = D; pring
  | x :: u, y :: v, [] => by show Q.Eqv 0 (0 + 0); pring
  | x :: u, y :: v, t :: z => by
    show Q.Eqv ((x + y) * t + inner (vadd u v) z) ((x * t + inner u z) + (y * t + inner v z))
    refine Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (inner_vadd_l u v z)) ?_
    generalize inner u z = A; generalize inner v z = B; generalize x = X; generalize y = Y; generalize t = T; pring

theorem inner_vadd_r (z u v : List Q) : Q.Eqv (inner z (vadd u v)) (inner z u + inner z v) :=
  Q.eqv_trans' (inner_comm _ _) (Q.eqv_trans' (inner_vadd_l u v z) (Q.add_respects (inner_comm _ _) (inner_comm _ _)))

theorem vscale_vadd (c : Q) : ∀ u v : List Q, veqv (vscale c (vadd u v)) (vadd (vscale c u) (vscale c v))
  | [], v => veqv_refl _
  | x :: u, [] => veqv_refl _
  | x :: u, y :: v => ⟨show Q.Eqv (c * (x + y)) (c * x + c * y) by
      generalize c = C; generalize x = X; generalize y = Y; pring, vscale_vadd c u v⟩

theorem vscale_comm (a b : Q) (v : List Q) : veqv (vscale a (vscale b v)) (vscale b (vscale a v)) :=
  veqv_trans _ _ _ (vscale_vscale a b v) (veqv_trans _ _ _ (vscale_eqvc (Q.mul_comm a b) v)
    (veqv_symm _ _ (vscale_vscale b a v)))
where
  vscale_eqvc {a b : Q} (h : Q.Eqv a b) : ∀ v : List Q, veqv (vscale a v) (vscale b v)
    | [] => trivial
    | x :: v => ⟨Q.mul_respects h (Q.eqv_refl' x), vscale_eqvc h v⟩

theorem vadd4 : ∀ a b c d : List Q, b.length = a.length → c.length = a.length → d.length = a.length →
    veqv (vadd (vadd a b) (vadd c d)) (vadd (vadd a c) (vadd b d))
  | [], [], [], [], _, _, _ => trivial
  | [], _ :: _, _, _, h, _, _ => nomatch h
  | [], [], _ :: _, _, _, h, _ => nomatch h
  | [], [], [], _ :: _, _, _, h => nomatch h
  | _ :: _, [], _, _, h, _, _ => nomatch h
  | _ :: _, _ :: _, [], _, _, h, _ => nomatch h
  | _ :: _, _ :: _, _ :: _, [], _, _, h => nomatch h
  | x :: a, y :: b, z :: c, t :: d, h1, h2, h3 =>
    ⟨show Q.Eqv ((x + y) + (z + t)) ((x + z) + (y + t)) by
        generalize x = X; generalize y = Y; generalize z = Z0; generalize t = T; pring,
     vadd4 a b c d (Nat.succ.inj h1) (Nat.succ.inj h2) (Nat.succ.inj h3)⟩

/-! ## The Chebyshev vectors -/

/-- `(x_m, x_{m+1})` with `x₀ = w`, `x₁ = Aw`, `x_{m+2} = A x_{m+1} − q x_m`. -/
def uP (A : List (List Z)) (q : Q) : Nat → List Q → List Q × List Q
  | 0, w => (w, applyA A w)
  | m + 1, w => ((uP A q m w).2, vadd (applyA A (uP A q m w).2) (vscale (-q) (uP A q m w).1))

theorem uP_len {A : List (List Z)} {q : Q} {n : Nat} (hn : A.length = n) {w : List Q} (hw : w.length = n) :
    ∀ m, (uP A q m w).1.length = n ∧ (uP A q m w).2.length = n
  | 0 => ⟨hw, by rw [← hn]; exact applyA_len A w⟩
  | m + 1 => by
    have ih := uP_len (q := q) hn hw m
    refine ⟨ih.2, ?_⟩
    show (vadd (applyA A (uP A q m w).2) (vscale (-q) (uP A q m w).1)).length = n
    rw [vadd_len _ _ (by rw [vscale_len, applyA_len, ih.1, hn]), applyA_len, hn]

theorem uP_veqv (A : List (List Z)) (q : Q) {w w' : List Q} (h : veqv w w') :
    ∀ m, veqv (uP A q m w).1 (uP A q m w').1 ∧ veqv (uP A q m w).2 (uP A q m w').2
  | 0 => ⟨h, applyA_veqv A h⟩
  | m + 1 => by
    have ih := uP_veqv A q h m
    exact ⟨ih.2, vadd_veqv _ _ _ _ (applyA_veqv A ih.2) (vscale_veqv _ _ _ ih.1)⟩

theorem uP_vadd {A : List (List Z)} {q : Q} {n : Nat} (hn : A.length = n) {a b : List Q} (ha : a.length = n)
    (hb : b.length = n) : ∀ m, veqv (uP A q m (vadd a b)).1 (vadd (uP A q m a).1 (uP A q m b).1) ∧
      veqv (uP A q m (vadd a b)).2 (vadd (uP A q m a).2 (uP A q m b).2)
  | 0 => ⟨veqv_refl _, applyA_vadd A a b⟩
  | m + 1 => by
    have ih := uP_vadd (q := q) hn ha hb m
    refine ⟨ih.2, ?_⟩
    show veqv (vadd (applyA A (uP A q m (vadd a b)).2) (vscale (-q) (uP A q m (vadd a b)).1))
      (vadd (vadd (applyA A (uP A q m a).2) (vscale (-q) (uP A q m a).1))
        (vadd (applyA A (uP A q m b).2) (vscale (-q) (uP A q m b).1)))
    have la := uP_len (q := q) hn ha m
    have lb := uP_len (q := q) hn hb m
    refine veqv_trans _ _ _ (vadd_veqv _ _ _ _ (veqv_trans _ _ _ (applyA_veqv A ih.2) (applyA_vadd A _ _))
      (veqv_trans _ _ _ (vscale_veqv _ _ _ ih.1) (vscale_vadd _ _ _))) ?_
    exact vadd4 _ _ _ _ (by rw [applyA_len, applyA_len]) (by rw [vscale_len, applyA_len, la.1, hn])
      (by rw [vscale_len, applyA_len, lb.1, hn])

theorem uP_vscale (A : List (List Z)) (q c : Q) {a : List Q} :
    ∀ m, veqv (uP A q m (vscale c a)).1 (vscale c (uP A q m a).1) ∧
      veqv (uP A q m (vscale c a)).2 (vscale c (uP A q m a).2)
  | 0 => ⟨veqv_refl _, applyA_vscale A c a⟩
  | m + 1 => by
    have ih := uP_vscale A q c (a := a) m
    refine ⟨ih.2, ?_⟩
    show veqv (vadd (applyA A (uP A q m (vscale c a)).2) (vscale (-q) (uP A q m (vscale c a)).1))
      (vscale c (vadd (applyA A (uP A q m a).2) (vscale (-q) (uP A q m a).1)))
    refine veqv_trans _ _ _ ?_ (veqv_symm _ _ (vscale_vadd _ _ _))
    exact vadd_veqv _ _ _ _ (veqv_trans _ _ _ (applyA_veqv A ih.2) (applyA_vscale A _ _))
      (veqv_trans _ _ _ (vscale_veqv _ _ _ ih.1) (vscale_comm _ _ _))

theorem vscale_one : ∀ v : List Q, veqv (vscale 1 v) v
  | [] => trivial
  | x :: v => ⟨show Q.Eqv (1 * x) x by generalize x = X; pring, vscale_one v⟩

/-! ## `Σ = 0` is kept -/

theorem uP_sum {A : List (List Z)} {q : Q} {n : Nat} {s : Z} (hs : matEqb A (transp A) = true)
    (hr : rowsOk n s A = true) (hn : A.length = n) {w : List Q} (hw : w.length = n) (h0 : Q.Eqv (sumQ w) 0) :
    ∀ m, Q.Eqv (sumQ (uP A q m w).1) 0 ∧ Q.Eqv (sumQ (uP A q m w).2) 0
  | 0 => ⟨h0, Q.eqv_trans' (sum_applyA hs hr hn hw)
      (Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) h0) (by generalize zq s = S; pring))⟩
  | m + 1 => by
    have ih := uP_sum (q := q) hs hr hn hw h0 m
    have hl := uP_len (q := q) hn hw m
    refine ⟨ih.2, ?_⟩
    show Q.Eqv (sumQ (vadd (applyA A (uP A q m w).2) (vscale (-q) (uP A q m w).1))) 0
    refine Q.eqv_trans' (sumQ_vadd _ _) (Q.eqv_trans' (Q.add_respects (sum_applyA hs hr hn hl.2) (sumQ_vscale _ _)) ?_)
    refine Q.eqv_trans' (Q.add_respects (Q.mul_respects (Q.eqv_refl' _) ih.2) (Q.mul_respects (Q.eqv_refl' _) ih.1)) ?_
    generalize zq s = S; generalize q = Q0; pring

/-! ## The energy -/

/-- `F = ‖x′‖² − ⟨x′, A x⟩ + q‖x‖²`. -/
def En (A : List (List Z)) (q : Q) (p : List Q × List Q) : Q :=
  sqSum p.2 - inner p.2 (applyA A p.1) + q * sqSum p.1

/-- **The energy identity** `F_m = q^{m+1}‖w‖²` (self-adjointness only). -/
theorem energy {A : List (List Z)} (hs : matEqb A (transp A) = true) (q : Q) (w : List Q) :
    ∀ m, Q.Eqv (En A q (uP A q m w)) (qp q (m + 1) * sqSum w)
  | 0 => by
    show Q.Eqv (sqSum (applyA A w) - inner (applyA A w) (applyA A w) + q * sqSum w) (1 * q * sqSum w)
    refine Q.eqv_trans' (Q.add_respects (Q.sub_respects (Q.eqv_refl' _) (inner_self _)) (Q.eqv_refl' _)) ?_
    generalize sqSum (applyA A w) = D; generalize sqSum w = W; generalize q = Q0; pring
  | m + 1 => by
    have ih := energy hs q w m
    unfold En at ih
    generalize hx : (uP A q m w).1 = x at ih
    generalize hx' : (uP A q m w).2 = x' at ih
    show Q.Eqv (sqSum (vadd (applyA A (uP A q m w).2) (vscale (-q) (uP A q m w).1)) -
      inner (vadd (applyA A (uP A q m w).2) (vscale (-q) (uP A q m w).1)) (applyA A (uP A q m w).2) +
        q * sqSum (uP A q m w).2) (qp q (m + 1) * q * sqSum w)
    rw [hx, hx']
    have e1 : Q.Eqv (sqSum (vadd (applyA A x') (vscale (-q) x)))
        (inner (vadd (applyA A x') (vscale (-q) x)) (applyA A x') + -q * inner (vadd (applyA A x') (vscale (-q) x)) x) :=
      Q.eqv_trans' (Q.eqv_symm' (inner_self _))
        (Q.eqv_trans' (inner_vadd_r _ _ _) (Q.add_respects (Q.eqv_refl' _) (inner_vscale_r _ _ _)))
    have e2 : Q.Eqv (inner (vadd (applyA A x') (vscale (-q) x)) x) (inner x' (applyA A x) + -q * sqSum x) :=
      Q.eqv_trans' (inner_vadd_l _ _ _) (Q.add_respects (Q.eqv_symm' (inner_sym hs x' x))
        (Q.eqv_trans' (inner_vscale_l _ _ _) (Q.mul_respects (Q.eqv_refl' _) (inner_self x))))
    refine Q.eqv_trans' (Q.add_respects (Q.sub_respects e1 (Q.eqv_refl' _)) (Q.eqv_refl' _)) ?_
    refine Q.eqv_trans' (Q.add_respects (Q.sub_respects (Q.add_respects (Q.eqv_refl' _)
      (Q.mul_respects (Q.eqv_refl' _) e2)) (Q.eqv_refl' _)) (Q.eqv_refl' _)) ?_
    refine Q.eqv_trans' ?_ (Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' q) ih) ?_)
    · generalize inner (vadd (applyA A x') (vscale (-q) x)) (applyA A x') = I1
      generalize inner x' (applyA A x) = I2; generalize sqSum x = S1; generalize sqSum x' = S2; generalize q = Q0
      pring
    · generalize qp q (m + 1) = P; generalize sqSum w = W; generalize q = Q0; pring

/-! ## The norm bound -/

theorem growth_alg {T X Y Z I Yb Zb : Q} (hT : Q.Le 0 T) (hY0 : Q.Le 0 Y) (hZ0 : Q.Le 0 Z)
    (hX : Q.Eqv X (Y + (I + I) + Z))
    (hI : Q.Le (T * (I + I)) (T * T * Y + Z)) (hY : Q.Le Y Yb) (hZ : Q.Le Z Zb) :
    Q.Le (T * X) ((T + T * T) * Yb + (1 + T) * Zb) := by
  have h1 : Q.Le (T * X) (T * Y + (T * T * Y + Z) + T * Z) :=
    Q.le_of_eqv_of_le (Q.eqv_symm' (Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' T) hX)
      (show Q.Eqv (T * (Y + (I + I) + Z)) (T * Y + T * (I + I) + T * Z) by
        generalize T = A; generalize Y = B; generalize I = C; generalize Z = D; pring)))
      (Q.add_le_add (Q.add_le_add (Q.le_refl _) hI) (Q.le_refl _))
  have hT1 : Q.Le 0 (T + T * T) := Q.add_nonneg hT (q_mul_nonneg hT hT)
  have hT2 : Q.Le 0 (1 + T) := Q.add_nonneg (by decide) hT
  refine Q.le_trans h1 (Q.le_of_eqv_of_le ?_ (Q.add_le_add (Q.mul_le_mul hT1 (Q.le_refl _) hY0 hY)
    (Q.mul_le_mul hT2 (Q.le_refl _) hZ0 hZ)))
  generalize T = A; generalize Y = B; generalize Z = D; pring

theorem zq_four (q : Nat) : Q.Eqv (zq (Z.ofNat (4 * q))) (4 * zq (Z.ofNat q)) := zq_mul_nat 4 q

/-- **`‖u_m(A) w‖² ≤ (m+1)² q^m ‖w‖²`** for `Σ w = 0`. -/
theorem u_bound {N : List (List Nat)} {q : Nat} (hR : Ramanujan N q)
    (hs : matEqb (adjRows N) (transp (adjRows N)) = true)
    (hr : rowsOk N.length (Z.ofNat (q + 1)) (adjRows N) = true) {w : List Q} (hw : w.length = N.length)
    (h0 : Q.Eqv (sumQ w) 0) : ∀ m, Q.Le (sqSum (uP (adjRows N) (zq (Z.ofNat q)) m w).1)
      (zq (Z.ofNat (m + 1)) * zq (Z.ofNat (m + 1)) * qp (zq (Z.ofNat q)) m * sqSum w)
  | 0 => Q.le_of_le_of_eqv (Q.le_refl _) (show Q.Eqv (sqSum w) (Q.ofZ (Z.ofNat 1) * Q.ofZ (Z.ofNat 1) * 1 * sqSum w) by
      generalize sqSum w = D; pring)
  | m + 1 => by
    have ih := u_bound hR hs hr hw h0 m
    have hn := adjRows_len N
    have hl := uP_len (q := zq (Z.ofNat q)) hn hw m
    have hz := uP_sum (q := zq (Z.ofNat q)) hs hr hn hw h0 m
    have hE := energy hs (zq (Z.ofNat q)) w m
    unfold En at hE
    show Q.Le (sqSum (uP (adjRows N) (zq (Z.ofNat q)) m w).2) _
    generalize hx : (uP (adjRows N) (zq (Z.ofNat q)) m w).1 = x at ih hl hz hE
    generalize hx' : (uP (adjRows N) (zq (Z.ofNat q)) m w).2 = x' at hl hz hE
    have hRx : Q.Le (sqSum (applyA (adjRows N) x)) (4 * zq (Z.ofNat q) * sqSum x) :=
      Q.le_of_le_of_eqv (hR x hl.1 hz.1) (Q.mul_respects (zq_four q) (Q.eqv_refl' _))
    have hq0 : Q.Le 0 (zq (Z.ofNat q)) := Q.ofNat_nonneg q
    have hP0 : Q.Le 0 (qp (zq (Z.ofNat q)) m) := qp_nonneg hq0 m
    have hW0 : Q.Le 0 (sqSum w) := sqSum_nonneg w
    have hTp : Q.Lt 0 (zq (Z.ofNat (m + 1))) := zq_pos_nat (Nat.succ_pos m)
    rw [show qp (zq (Z.ofNat q)) (m + 1) = qp (zq (Z.ofNat q)) m * zq (Z.ofNat q) from rfl] at hE ⊢
    have hsucc := zq_succ (m + 1)
    refine Q.le_of_le_of_eqv ?_ (Q.mul_respects (Q.mul_respects (Q.mul_respects (Q.eqv_symm' hsucc)
      (Q.eqv_symm' hsucc)) (Q.eqv_refl' _)) (Q.eqv_refl' _))
    generalize hA : adjRows N = A at hRx hE hn
    generalize zq (Z.ofNat q) = qq at ih hE hRx hq0 hP0 ⊢
    generalize zq (Z.ofNat (m + 1)) = T at ih hTp ⊢
    generalize qp qq m = P at ih hE hP0 ⊢
    generalize sqSum w = W at ih hE hW0 ⊢
    have hAx : (applyA A x).length = N.length := by rw [applyA_len, hn]
    -- `y = 2x′ − Ax`, `z = Ax`, `2x′ = y + z`
    have hsplit : veqv (vscale 2 x') (vadd (vadd (vscale 2 x') (vscale (-1) (applyA A x))) (applyA A x)) :=
      veqv_trans _ _ _ (split3 2 1 x' (applyA A x) (by rw [hl.2, hAx]))
        (vadd_veqv _ _ _ _ (veqv_refl _) (vscale_one _))
    generalize hy : vadd (vscale 2 x') (vscale (-1) (applyA A x)) = y at hsplit
    have hX : Q.Eqv (2 * 2 * sqSum x') (sqSum y + (inner y (applyA A x) + inner y (applyA A x)) + sqSum (applyA A x)) :=
      Q.eqv_trans' (Q.eqv_symm' (sqSum_vscale 2 x')) (Q.eqv_trans' (sqSum_veqv _ _ hsplit) (sqSum_vadd _ _))
    -- `‖y‖² = 4F − 4q‖x‖² + ‖Ax‖² ≤ 4F`
    have hY : Q.Le (sqSum y) (4 * (P * qq * W)) := by
      have e : Q.Eqv (sqSum y) (2 * 2 * sqSum x' + ((2 * (-1 * inner x' (applyA A x))) + (2 * (-1 * inner x' (applyA A x))))
          + -1 * -1 * sqSum (applyA A x)) := by
        rw [← hy]
        refine Q.eqv_trans' (sqSum_vadd _ _) (Q.add_respects (Q.add_respects (sqSum_vscale _ _) ?_) (sqSum_vscale _ _))
        have i : Q.Eqv (inner (vscale 2 x') (vscale (-1) (applyA A x))) (2 * (-1 * inner x' (applyA A x))) :=
          Q.eqv_trans' (inner_vscale_l _ _ _) (Q.mul_respects (Q.eqv_refl' _) (inner_vscale_r _ _ _))
        exact Q.add_respects i i
      have h1 : Q.Le (sqSum (applyA A x) + -(4 * qq * sqSum x)) 0 :=
        Q.le_of_le_of_eqv (Q.add_le_add hRx (Q.le_refl _)) (by generalize 4 * qq * sqSum x = D; pring)
      have E2 : Q.Eqv (2 * 2 * sqSum x' + ((2 * (-1 * inner x' (applyA A x))) + (2 * (-1 * inner x' (applyA A x))))
          + -1 * -1 * sqSum (applyA A x)) (4 * (P * qq * W) + (sqSum (applyA A x) + -(4 * qq * sqSum x))) := by
        refine Q.eqv_trans' ?_ (Q.add_respects (Q.mul_respects (Q.eqv_refl' 4) hE) (Q.eqv_refl' _))
        generalize sqSum x' = S1; generalize inner x' (applyA A x) = I1; generalize sqSum x = S0
        generalize sqSum (applyA A x) = S2; generalize qq = Q0; pring
      refine Q.le_of_eqv_of_le (Q.eqv_symm' (Q.eqv_trans' e E2))
        (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl (4 * (P * qq * W))) h1) ?_)
      generalize 4 * (P * qq * W) = D; pring
    have hZ : Q.Le (sqSum (applyA A x)) (4 * qq * (T * T * P * W)) :=
      Q.le_trans hRx (Q.mul_le_mul (q_mul_nonneg (by decide) hq0) (Q.le_refl _) (sqSum_nonneg x) ih)
    -- `2T⟨y, z⟩ ≤ T²‖y‖² + ‖z‖²`
    have hI : Q.Le (T * (inner y (applyA A x) + inner y (applyA A x))) (T * T * sqSum y + sqSum (applyA A x)) := by
      have h0 := sqSum_nonneg (vadd (vscale T y) (vscale (-1) (applyA A x)))
      have e : Q.Eqv (sqSum (vadd (vscale T y) (vscale (-1) (applyA A x))))
          (T * T * sqSum y + ((T * (-1 * inner y (applyA A x))) + (T * (-1 * inner y (applyA A x))))
            + -1 * -1 * sqSum (applyA A x)) := by
        refine Q.eqv_trans' (sqSum_vadd _ _) (Q.add_respects (Q.add_respects (sqSum_vscale _ _) ?_) (sqSum_vscale _ _))
        have i : Q.Eqv (inner (vscale T y) (vscale (-1) (applyA A x))) (T * (-1 * inner y (applyA A x))) :=
          Q.eqv_trans' (inner_vscale_l _ _ _) (Q.mul_respects (Q.eqv_refl' _) (inner_vscale_r _ _ _))
        exact Q.add_respects i i
      refine q_le_of_sub_nonneg (Q.le_of_le_of_eqv h0 (Q.eqv_trans' e ?_))
      generalize sqSum y = A1; generalize inner y (applyA A x) = B1; generalize sqSum (applyA A x) = C1
      generalize T = T0; pring
    have hg := growth_alg (Q.le_of_lt hTp) (sqSum_nonneg y) (sqSum_nonneg _) hX hI hY hZ
    -- cancel `4T`
    have h4T : Q.Lt 0 (4 * T) := q_mul_pos (by decide) hTp
    refine q_le_cancel h4T (Q.le_of_eqv_of_le ?_ (Q.le_of_le_of_eqv hg ?_))
    · generalize sqSum x' = S1; generalize T = T0; pring
    · generalize T = T0; generalize P = P0; generalize qq = Q0; generalize W = W0; pring

end Ram

end TDLean.PureReal
