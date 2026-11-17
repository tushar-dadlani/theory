/-
  TDLean.PureReal.PRamNbTrace -- **H444: the graph prime number theorem with RH-quality error for closed
  non-backtracking walks, `|tr A_k − (q+1)q^{k−1}| ≤ 2(n−1)(k+1)q^h` (`k ≤ 2h`), for every certified Ramanujan
  graph, with no axioms at all** (move 9 of `docs/rh_status.md`, "Next": the growth rung).

  `A_k = u_k(A) − u_{k−2}(A)` (`k ≥ 2`) is the non-backtracking vertex matrix (the other agent's `NB.pc_cheb`); here
  `A_{m+2} v = x_{m+2} − x_m` with the Chebyshev vectors `Ram.uP` (`Ram.nbV`), and `Ram.trNbV A q m (unitsQ n)` is
  `tr A_{m+2} = Σᵢ ⟨eᵢ, A_{m+2} eᵢ⟩`.
  * `Ram.uP_ones`: on the constants `x_k = s_k·1` with `s_k = 1 + q + ⋯ + q^k`, so `A_k 1 = (q+1)q^{k−1}·1`;
  * `Ram.cs_bound`: `‖x‖² ≤ S²‖w‖²` gives `|⟨w, x⟩| ≤ S‖w‖²` (no square roots);
  * splitting `n·eᵢ = 1 + wᵢ` and `Ram.u_bound`: **`Ram.nb_trace`**:
    `(q+1)q^{m+1} − 2(n−1)(m+3)q^h ≤ tr A_{m+2} ≤ (q+1)q^{m+1} + 2(n−1)(m+3)q^h` whenever `m + 2 ≤ 2h`.

  Guards: `TDLean/Audit/PureRealWave544.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PRamGrowth

set_option autoImplicit false

namespace TDLean.PureReal

namespace Ram

/-! ## The constants -/

/-- `(s_k, s_{k+1})`: `s₀ = 1`, `s₁ = q + 1`, `s_{k+2} = (q+1)s_{k+1} − q s_k`. -/
def sP (q : Q) : Nat → Q × Q
  | 0 => (1, q + 1)
  | k + 1 => ((sP q k).2, (q + 1) * (sP q k).2 + -q * (sP q k).1)

/-- `g_k = 1 + q + ⋯ + q^k`. -/
def geo (q : Q) : Nat → Q
  | 0 => 1
  | k + 1 => geo q k + qp q (k + 1)

theorem sP_geo (q : Q) : ∀ k, Q.Eqv (sP q k).1 (geo q k) ∧ Q.Eqv (sP q k).2 (geo q (k + 1))
  | 0 => ⟨Q.eqv_refl' _, show Q.Eqv (q + 1) (1 + 1 * q) by generalize q = Q0; pring⟩
  | k + 1 => by
    have ih := sP_geo q k
    refine ⟨ih.2, ?_⟩
    show Q.Eqv ((q + 1) * (sP q k).2 + -q * (sP q k).1) (geo q (k + 1) + qp q (k + 1) * q)
    refine Q.eqv_trans' (Q.add_respects (Q.mul_respects (Q.eqv_refl' _) ih.2) (Q.mul_respects (Q.eqv_refl' _) ih.1)) ?_
    show Q.Eqv ((q + 1) * (geo q k + qp q (k + 1)) + -q * geo q k) (geo q k + qp q (k + 1) + qp q (k + 1) * q)
    generalize geo q k = G; generalize qp q (k + 1) = P; generalize q = Q0; pring

theorem vscale_ones_lin (a b : Q) : ∀ v : List Q,
    veqv (vadd (vscale a v) (vscale (-1) (vscale b v))) (vscale (a - b) v)
  | [] => trivial
  | x :: v => ⟨show Q.Eqv (a * x + -1 * (b * x)) ((a - b) * x) by
      generalize a = A; generalize b = B; generalize x = X; pring, vscale_ones_lin a b v⟩

/-- **The Chebyshev vectors of the constants**: `x_k = s_k·1`. -/
theorem uP_ones {A : List (List Z)} {n : Nat} {s : Z} (hr : rowsOk n s A = true) (hn : A.length = n) (q : Q)
    (hs : Q.Eqv (zq s) (q + 1)) : ∀ k, veqv (uP A q k (onesQ n)).1 (vscale (sP q k).1 (onesQ n)) ∧
      veqv (uP A q k (onesQ n)).2 (vscale (sP q k).2 (onesQ n))
  | 0 => by
    refine ⟨veqv_symm _ _ (vscale_one _), veqv_trans _ _ _ (applyA_ones A hr) ?_⟩
    rw [hn]; exact vscale_eq hs (onesQ n)
  | k + 1 => by
    have ih := uP_ones hr hn q hs k
    refine ⟨ih.2, ?_⟩
    show veqv (vadd (applyA A (uP A q k (onesQ n)).2) (vscale (-q) (uP A q k (onesQ n)).1))
      (vscale ((q + 1) * (sP q k).2 + -q * (sP q k).1) (onesQ n))
    refine veqv_trans _ _ _ (vadd_veqv _ _ _ _ (veqv_trans _ _ _ (applyA_veqv A ih.2) (applyA_vscale A _ _))
      (vscale_veqv _ _ _ ih.1)) ?_
    refine veqv_trans _ _ _ (vadd_veqv _ _ _ _ (vscale_veqv _ _ _ (applyA_ones A hr)) (veqv_refl _)) ?_
    rw [hn]
    refine veqv_trans _ _ _ (vadd_veqv _ _ _ _ (veqv_trans _ _ _ (vscale_vscale _ _ _) (vscale_eq (Q.mul_respects
      (Q.eqv_refl' _) hs) _)) (vscale_vscale _ _ _)) ?_
    refine veqv_trans _ _ _ (vadd_scal _ _ _) (vscale_eq ?_ _)
    generalize (sP q k).2 = A0; generalize (sP q k).1 = B0; generalize q = Q0; pring
where
  vscale_eq {a b : Q} (h : Q.Eqv a b) : ∀ v : List Q, veqv (vscale a v) (vscale b v)
    | [] => trivial
    | x :: v => ⟨Q.mul_respects h (Q.eqv_refl' x), vscale_eq h v⟩
  vadd_scal (a b : Q) : ∀ v : List Q, veqv (vadd (vscale a v) (vscale b v)) (vscale (a + b) v)
    | [] => trivial
    | x :: v => ⟨show Q.Eqv (a * x + b * x) ((a + b) * x) by
        generalize a = A; generalize b = B; generalize x = X; pring, vadd_scal a b v⟩

/-! ## Small inequalities -/

theorem q_sub_nonneg {a b : Q} (h : Q.Le a b) : Q.Le 0 (b - a) := by
  have := Q.add_le_add h (Q.le_refl (-a))
  exact Q.le_of_eqv_of_le (by generalize a = A; pring) (Q.le_of_le_of_eqv this (by generalize a = A; generalize b = B; pring))

/-- **`‖x‖² ≤ S²‖w‖²` gives `±⟨w, x⟩ ≤ S‖w‖²`.** -/
theorem cs_bound (w x : List Q) {S : Q} (hS : Q.Lt 0 S) (hx : Q.Le (sqSum x) (S * S * sqSum w)) :
    Q.Le (inner w x) (S * sqSum w) ∧ Q.Le (-inner w x) (S * sqSum w) := by
  have h2S : Q.Lt 0 (S + S) := Q.lt_of_le_of_lt (Q.le_of_eqv' (show Q.Eqv (0 : Q) (0 + 0) by pring))
    (Q.add_lt_add_of_lt_of_le hS (Q.le_of_lt hS))
  have expand : ∀ t : Q, Q.Eqv (sqSum (vadd (vscale S w) (vscale t x)))
      (S * S * sqSum w + (S * (t * inner w x) + S * (t * inner w x)) + t * t * sqSum x) := fun t => by
    refine Q.eqv_trans' (sqSum_vadd _ _) (Q.add_respects (Q.add_respects (sqSum_vscale _ _) ?_) (sqSum_vscale _ _))
    have i : Q.Eqv (inner (vscale S w) (vscale t x)) (S * (t * inner w x)) :=
      Q.eqv_trans' (inner_vscale_l _ _ _) (Q.mul_respects (Q.eqv_refl' _) (inner_vscale_r _ _ _))
    exact Q.add_respects i i
  have hd := q_sub_nonneg hx
  constructor
  · have h0 := Q.le_of_le_of_eqv (sqSum_nonneg _) (expand (-1))
    refine q_le_cancel h2S (q_le_of_sub_nonneg (Q.le_of_le_of_eqv (Q.add_nonneg h0 hd) ?_))
    generalize inner w x = I; generalize sqSum x = X; generalize sqSum w = W; generalize S = S0; pring
  · have h0 := Q.le_of_le_of_eqv (sqSum_nonneg _) (expand 1)
    refine q_le_cancel h2S (q_le_of_sub_nonneg (Q.le_of_le_of_eqv (Q.add_nonneg h0 hd) ?_))
    generalize inner w x = I; generalize sqSum x = X; generalize sqSum w = W; generalize S = S0; pring

theorem qp_add (c : Q) (a : Nat) : ∀ b, Q.Eqv (qp c (a + b)) (qp c a * qp c b)
  | 0 => Q.eqv_symm' (Q.mul_one _)
  | b + 1 => by
    show Q.Eqv (qp c (a + b) * c) (qp c a * (qp c b * c))
    refine Q.eqv_trans' (Q.mul_respects (qp_add c a b) (Q.eqv_refl' c)) ?_
    generalize qp c a = A; generalize qp c b = B; generalize c = C; pring

theorem qp_mono {c : Q} (hc : Q.Le 1 c) (a : Nat) : ∀ d, Q.Le (qp c a) (qp c (a + d))
  | 0 => Q.le_refl _
  | d + 1 => by
    have h0 : Q.Le 0 c := Q.le_trans (by decide) hc
    have ih := qp_mono hc a d
    refine Q.le_trans ih (Q.le_of_eqv_of_le (Q.mul_one _) (Q.mul_le_mul (qp_nonneg h0 _) (Q.le_refl _) (by decide) hc))

theorem zq_nat_le {a b : Nat} (h : a ≤ b) : Q.Le (zq (Z.ofNat a)) (zq (Z.ofNat b)) :=
  Q.ofZ_le (show a + 0 ≤ b + 0 by rw [Nat.add_zero, Nat.add_zero]; exact h)

/-! ## The non-backtracking vectors -/

/-- `A_{m+2} v = u_{m+2}(A) v − u_m(A) v`. -/
def nbV (A : List (List Z)) (q : Q) (m : Nat) (v : List Q) : List Q :=
  vadd (uP A q (m + 2) v).1 (vscale (-1) (uP A q m v).1)

/-- **`tr A_{m+2} = Σᵢ ⟨eᵢ, A_{m+2} eᵢ⟩`.** -/
def trNbV (A : List (List Z)) (q : Q) (m : Nat) : List (List Q) → Q
  | [] => 0
  | e :: L => inner e (nbV A q m e) + trNbV A q m L

theorem nbV_veqv (A : List (List Z)) (q : Q) (m : Nat) {u v : List Q} (h : veqv u v) : veqv (nbV A q m u) (nbV A q m v) :=
  vadd_veqv _ _ _ _ (uP_veqv A q h (m + 2)).1 (vscale_veqv _ _ _ (uP_veqv A q h m).1)

theorem nbV_vscale (A : List (List Z)) (q c : Q) (m : Nat) (v : List Q) :
    veqv (nbV A q m (vscale c v)) (vscale c (nbV A q m v)) := by
  refine veqv_trans _ _ _ (vadd_veqv _ _ _ _ (uP_vscale A q c (a := v) (m + 2)).1
    (veqv_trans _ _ _ (vscale_veqv _ _ _ (uP_vscale A q c (a := v) m).1) (vscale_comm _ _ _))) ?_
  exact veqv_symm _ _ (vscale_vadd _ _ _)

theorem nbV_vadd {A : List (List Z)} {q : Q} {n : Nat} (hn : A.length = n) (m : Nat) {a b : List Q}
    (ha : a.length = n) (hb : b.length = n) :
    veqv (nbV A q m (vadd a b)) (vadd (nbV A q m a) (nbV A q m b)) := by
  have l2a := (uP_len (q := q) hn ha (m + 2)).1
  have l0a := (uP_len (q := q) hn ha m).1
  have l2b := (uP_len (q := q) hn hb (m + 2)).1
  have l0b := (uP_len (q := q) hn hb m).1
  refine veqv_trans _ _ _ (vadd_veqv _ _ _ _ (uP_vadd (q := q) hn ha hb (m + 2)).1
    (veqv_trans _ _ _ (vscale_veqv _ _ _ (uP_vadd (q := q) hn ha hb m).1) (vscale_vadd _ _ _))) ?_
  exact vadd4 _ _ _ _ (by rw [l2a, l2b]) (by rw [vscale_len, l0a, l2a]) (by rw [vscale_len, l0b, l2a])

theorem bnd4 {T T' P P' W : Q} (hT0 : Q.Le 0 T) (hT : Q.Le T T') (hP0 : Q.Le 0 P) (hP : Q.Le P P')
    (hW : Q.Le 0 W) : Q.Le (T * T * P * W) (T' * T' * P' * W) := by
  have hT1 : Q.Le 0 T' := Q.le_trans hT0 hT
  exact Q.mul_le_mul (q_mul_nonneg (q_mul_nonneg hT0 hT0) hP0)
    (Q.mul_le_mul (q_mul_nonneg hT0 hT0) (Q.mul_le_mul hT0 hT hT0 hT) hP0 hP) hW (Q.le_refl W)

/-- **One unit vector**: `n²⟨e, A_{m+2} e⟩ = X + (q^{m+2} + q^{m+1})·n` with `|X| ≤ 2S(n² − n)`,
  `S = (m+3) q^h`, `m + 2 ≤ 2h`. -/
theorem nb_unit {N : List (List Nat)} {q : Nat} (hR : Ramanujan N q)
    (hs : matEqb (adjRows N) (transp (adjRows N)) = true)
    (hr : rowsOk N.length (Z.ofNat (q + 1)) (adjRows N) = true) (hq : 1 ≤ q) {m h d : Nat}
    (hd : m + 2 + d = h + h) {e : List Q} (hl : e.length = N.length) (hS : Q.Eqv (sumQ e) 1)
    (hQ : Q.Eqv (sqSum e) 1) :
    ∃ X : Q, Q.Eqv (zq (Z.ofNat N.length) * zq (Z.ofNat N.length) * inner e (nbV (adjRows N) (zq (Z.ofNat q)) m e))
        (X + (qp (zq (Z.ofNat q)) (m + 2) + qp (zq (Z.ofNat q)) (m + 1)) * zq (Z.ofNat N.length)) ∧
      Q.Le X ((zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h) *
        (zq (Z.ofNat N.length) * zq (Z.ofNat N.length) - zq (Z.ofNat N.length))) ∧
      Q.Le (-X) ((zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h) *
        (zq (Z.ofNat N.length) * zq (Z.ofNat N.length) - zq (Z.ofNat N.length))) := by
  have hn := adjRows_len N
  have ho : (onesQ N.length).length = N.length := onesQ_len _
  -- `w = n e − 1`
  have hwl : (vadd (vscale (zq (Z.ofNat N.length)) e) (vscale (-1) (onesQ N.length))).length = N.length := by
    rw [vadd_len _ _ (by rw [vscale_len, vscale_len, ho, hl]), vscale_len, hl]
  have hw0 : Q.Eqv (sumQ (vadd (vscale (zq (Z.ofNat N.length)) e) (vscale (-1) (onesQ N.length)))) 0 := by
    refine Q.eqv_trans' (sumQ_vadd _ _) (Q.eqv_trans' (Q.add_respects (sumQ_vscale _ _) (sumQ_vscale _ _)) ?_)
    refine Q.eqv_trans' (Q.add_respects (Q.mul_respects (Q.eqv_refl' _) hS) (Q.mul_respects (Q.eqv_refl' _)
      (sumQ_ones _))) ?_
    generalize zq (Z.ofNat N.length) = X; pring
  have hww : Q.Eqv (sqSum (vadd (vscale (zq (Z.ofNat N.length)) e) (vscale (-1) (onesQ N.length))))
      (zq (Z.ofNat N.length) * zq (Z.ofNat N.length) - zq (Z.ofNat N.length)) := by
    refine Q.eqv_trans' (sqSum_vadd _ _) ?_
    have i1 : Q.Eqv (inner (vscale (zq (Z.ofNat N.length)) e) (vscale (-1) (onesQ N.length)))
        (zq (Z.ofNat N.length) * (-1 * 1)) := by
      refine Q.eqv_trans' (inner_vscale_l _ _ _) (Q.mul_respects (Q.eqv_refl' _)
        (Q.eqv_trans' (inner_vscale_r _ _ _) (Q.mul_respects (Q.eqv_refl' _) ?_)))
      have := inner_onesR e; rw [hl] at this; exact Q.eqv_trans' this hS
    refine Q.eqv_trans' (Q.add_respects (Q.add_respects (Q.eqv_trans' (sqSum_vscale _ _)
      (Q.mul_respects (Q.eqv_refl' _) hQ)) (Q.add_respects i1 i1)) (Q.eqv_trans' (sqSum_vscale _ _)
      (Q.mul_respects (Q.eqv_refl' _) (sqSum_ones _)))) ?_
    generalize zq (Z.ofNat N.length) = X; pring
  generalize hw : vadd (vscale (zq (Z.ofNat N.length)) e) (vscale (-1) (onesQ N.length)) = w at hwl hw0 hww
  have hsplit : veqv (vscale (zq (Z.ofNat N.length)) e) (vadd w (onesQ N.length)) := by
    rw [← hw]
    exact veqv_trans _ _ _ (split3 _ 1 e (onesQ N.length) (by rw [hl, ho]))
      (vadd_veqv _ _ _ _ (veqv_refl _) (vscale_one _))
  -- the constants
  have hsq : Q.Eqv (zq (Z.ofNat (q + 1))) (zq (Z.ofNat q) + 1) := zq_succ q
  have hU := uP_ones hr hn (zq (Z.ofNat q)) hsq
  generalize hc : (sP (zq (Z.ofNat q)) (m + 2)).1 - (sP (zq (Z.ofNat q)) m).1 = c
  have hVo : veqv (nbV (adjRows N) (zq (Z.ofNat q)) m (onesQ N.length)) (vscale c (onesQ N.length)) := by
    rw [← hc]
    exact veqv_trans _ _ _ (vadd_veqv _ _ _ _ (hU (m + 2)).1 (vscale_veqv _ _ _ (hU m).1)) (vscale_ones_lin _ _ _)
  have hcv : Q.Eqv c (qp (zq (Z.ofNat q)) (m + 2) + qp (zq (Z.ofNat q)) (m + 1)) := by
    rw [← hc]
    refine Q.eqv_trans' (Q.sub_respects (sP_geo _ (m + 2)).1 (sP_geo _ m).1) ?_
    show Q.Eqv (geo _ m + qp _ (m + 1) + qp _ (m + 2) - geo _ m) _
    generalize geo (zq (Z.ofNat q)) m = G; generalize qp (zq (Z.ofNat q)) (m + 1) = P1
    generalize qp (zq (Z.ofNat q)) (m + 2) = P2; pring
  -- the identity
  have hVw : veqv (nbV (adjRows N) (zq (Z.ofNat q)) m (vscale (zq (Z.ofNat N.length)) e))
      (vadd (nbV (adjRows N) (zq (Z.ofNat q)) m w) (vscale c (onesQ N.length))) :=
    veqv_trans _ _ _ (nbV_veqv _ _ m hsplit) (veqv_trans _ _ _ (nbV_vadd hn m hwl ho)
      (vadd_veqv _ _ _ _ (veqv_refl _) hVo))
  have hlV : (nbV (adjRows N) (zq (Z.ofNat q)) m w).length = N.length := by
    have l2 := (uP_len (q := zq (Z.ofNat q)) hn hwl (m + 2)).1
    have l0 := (uP_len (q := zq (Z.ofNat q)) hn hwl m).1
    show (vadd _ _).length = _
    rw [vadd_len _ _ (by rw [vscale_len, l0, l2]), l2]
  have hzV : Q.Eqv (sumQ (nbV (adjRows N) (zq (Z.ofNat q)) m w)) 0 := by
    have z2 := (uP_sum (q := zq (Z.ofNat q)) hs hr hn hwl hw0 (m + 2)).1
    have z0 := (uP_sum (q := zq (Z.ofNat q)) hs hr hn hwl hw0 m).1
    refine Q.eqv_trans' (sumQ_vadd _ _) (Q.eqv_trans' (Q.add_respects z2 (Q.eqv_trans' (sumQ_vscale _ _)
      (Q.mul_respects (Q.eqv_refl' _) z0))) (by pring))
  refine ⟨inner w (nbV (adjRows N) (zq (Z.ofNat q)) m w), ?_, ?_⟩
  · have e1 : Q.Eqv (zq (Z.ofNat N.length) * zq (Z.ofNat N.length) * inner e (nbV (adjRows N) (zq (Z.ofNat q)) m e))
        (inner (vscale (zq (Z.ofNat N.length)) e) (nbV (adjRows N) (zq (Z.ofNat q)) m (vscale (zq (Z.ofNat N.length)) e))) := by
      refine Q.eqv_symm' (Q.eqv_trans' (inner_veqv_r _ _ _ (nbV_vscale _ _ _ m e)) ?_)
      refine Q.eqv_trans' (inner_vscale_l _ _ _) (Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (inner_vscale_r _ _ _)) ?_)
      generalize zq (Z.ofNat N.length) = X; generalize inner e (nbV (adjRows N) (zq (Z.ofNat q)) m e) = I; pring
    refine Q.eqv_trans' e1 (Q.eqv_trans' (inner_veqv_l _ _ _ hsplit) (Q.eqv_trans' (inner_veqv_r _ _ _ hVw) ?_))
    refine Q.eqv_trans' (inner_vadd_l _ _ _) (Q.eqv_trans' (Q.add_respects (inner_vadd_r _ _ _) (inner_vadd_r _ _ _)) ?_)
    have a1 : Q.Eqv (inner w (vscale c (onesQ N.length))) 0 := by
      refine Q.eqv_trans' (inner_vscale_r _ _ _) ?_
      have := inner_onesR w; rw [hwl] at this
      exact Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (Q.eqv_trans' this hw0)) (by generalize c = C; pring)
    have a2 : Q.Eqv (inner (onesQ N.length) (nbV (adjRows N) (zq (Z.ofNat q)) m w)) 0 := by
      have := inner_ones (nbV (adjRows N) (zq (Z.ofNat q)) m w); rw [hlV] at this; exact Q.eqv_trans' this hzV
    have a3 : Q.Eqv (inner (onesQ N.length) (vscale c (onesQ N.length))) (c * zq (Z.ofNat N.length)) :=
      Q.eqv_trans' (inner_vscale_r _ _ _) (Q.mul_respects (Q.eqv_refl' _) (Q.eqv_trans' (inner_self _) (sqSum_ones _)))
    refine Q.eqv_trans' (Q.add_respects (Q.add_respects (Q.eqv_refl' _) a1) (Q.add_respects a2 a3)) ?_
    refine Q.eqv_trans' ?_ (Q.add_respects (Q.eqv_refl' _) (Q.mul_respects hcv (Q.eqv_refl' _)))
    generalize inner w (nbV (adjRows N) (zq (Z.ofNat q)) m w) = X; generalize c * zq (Z.ofNat N.length) = Y; pring
  · -- `X = ⟨w, x_{m+2}⟩ − ⟨w, x_m⟩`
    have hq0 : Q.Lt 0 (zq (Z.ofNat q)) := zq_pos_nat hq
    have hq1 : Q.Le 1 (zq (Z.ofNat q)) := zq_nat_le hq
    have hS0 : Q.Lt 0 (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h) := q_mul_pos (zq_pos_nat (Nat.succ_pos _)) (qp_pos hq0 h)
    have hhh : Q.Eqv (qp (zq (Z.ofNat q)) (h + h)) (qp (zq (Z.ofNat q)) h * qp (zq (Z.ofNat q)) h) := qp_add _ h h
    have hW0 := sqSum_nonneg w
    have fin : ∀ {T P : Q}, Q.Le 0 T → Q.Le T (zq (Z.ofNat (m + 3))) → Q.Le 0 P →
        Q.Le P (qp (zq (Z.ofNat q)) (h + h)) →
        Q.Le (T * T * P * sqSum w) ((zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h) *
          (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h) * sqSum w) := fun hT0 hT hP0 hP => by
      refine Q.le_of_le_of_eqv (bnd4 hT0 hT hP0 (Q.le_of_le_of_eqv hP hhh) hW0) ?_
      generalize zq (Z.ofNat (m + 3)) = A0; generalize qp (zq (Z.ofNat q)) h = B0; generalize sqSum w = C0; pring
    have b2 := fin (Q.ofNat_nonneg _) (Q.le_refl _) (qp_nonneg (Q.le_of_lt hq0) _)
      (by rw [← hd]; exact qp_mono hq1 (m + 2) d)
    have b0 := fin (Q.ofNat_nonneg _) (zq_nat_le (Nat.le_add_right (m + 1) 2)) (qp_nonneg (Q.le_of_lt hq0) _)
      (by rw [← hd, Nat.add_assoc]; exact qp_mono hq1 m (2 + d))
    have c2 := cs_bound w _ hS0 (Q.le_trans (u_bound hR hs hr hwl hw0 (m + 2)) b2)
    have c0 := cs_bound w _ hS0 (Q.le_trans (u_bound hR hs hr hwl hw0 m) b0)
    have eX : Q.Eqv (inner w (nbV (adjRows N) (zq (Z.ofNat q)) m w))
        (inner w (uP (adjRows N) (zq (Z.ofNat q)) (m + 2) w).1 + -1 * inner w (uP (adjRows N) (zq (Z.ofNat q)) m w).1) :=
      Q.eqv_trans' (inner_vadd_r _ _ _) (Q.add_respects (Q.eqv_refl' _) (inner_vscale_r _ _ _))
    generalize inner w (uP (adjRows N) (zq (Z.ofNat q)) (m + 2) w).1 = I2 at c2 eX
    generalize inner w (uP (adjRows N) (zq (Z.ofNat q)) m w).1 = I0 at c0 eX
    have hB : Q.Eqv ((zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h) * sqSum w +
        (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h) * sqSum w)
        ((zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h) *
          (zq (Z.ofNat N.length) * zq (Z.ofNat N.length) - zq (Z.ofNat N.length))) := by
      refine Q.eqv_trans' ?_ (Q.mul_respects (Q.eqv_refl' _) hww)
      generalize zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h = S0; generalize sqSum w = W; pring
    constructor
    · refine Q.le_of_eqv_of_le (Q.eqv_symm' eX) (Q.le_of_le_of_eqv (Q.le_of_eqv_of_le ?_ (Q.add_le_add c2.1 c0.2)) hB)
      generalize I2 = A0; generalize I0 = B0; pring
    · refine Q.le_of_eqv_of_le (Q.neg_respects (Q.eqv_symm' eX)) (Q.le_of_le_of_eqv (Q.le_of_eqv_of_le ?_ (Q.add_le_add c2.2 c0.1)) hB)
      generalize I2 = A0; generalize I0 = B0; pring

theorem sum_step2 {n c B X T Xe K K' : Q} (hX : Q.Eqv (n * n * Xe) (X + c * n)) (h1 : Q.Le X B) (h2 : Q.Le (-X) B)
    (ih1 : Q.Le (K * (c * n) - K * B) (n * n * T)) (ih2 : Q.Le (n * n * T) (K * (c * n) + K * B))
    (hK : Q.Eqv K' (K + 1)) :
    Q.Le (K' * (c * n) - K' * B) (n * n * (Xe + T)) ∧ Q.Le (n * n * (Xe + T)) (K' * (c * n) + K' * B) := by
  have e : Q.Eqv (n * n * (Xe + T)) (n * n * Xe + n * n * T) := by
    generalize n * n = A; generalize Xe = B0; generalize T = C0; pring
  have e2 : Q.Eqv (n * n * Xe + n * n * T) ((X + c * n) + n * n * T) := Q.add_respects hX (Q.eqv_refl' _)
  have h2' : Q.Le (-B) X := by
    have := Q.add_le_add h2 (Q.le_refl (X + -B))
    exact Q.le_of_eqv_of_le (by generalize X = A; generalize B = B0; pring)
      (Q.le_of_le_of_eqv this (by generalize X = A; generalize B = B0; pring))
  constructor
  · refine Q.le_of_le_of_eqv ?_ (Q.eqv_symm' (Q.eqv_trans' e e2))
    refine Q.le_of_eqv_of_le ?_ (Q.add_le_add (Q.add_le_add h2' (Q.le_refl (c * n))) ih1)
    refine Q.eqv_trans' ?_ (Q.mul_respects (Q.eqv_symm' hK) (Q.eqv_refl' _) |> fun h =>
      Q.sub_respects h (Q.mul_respects (Q.eqv_symm' hK) (Q.eqv_refl' _)))
    generalize c * n = D; generalize K = A; generalize B = B0; pring
  · refine Q.le_of_eqv_of_le (Q.eqv_symm' (Q.eqv_trans' e e2)) ?_
    refine Q.le_of_le_of_eqv (Q.add_le_add (Q.add_le_add h1 (Q.le_refl (c * n))) ih2) ?_
    refine Q.eqv_trans' ?_ (Q.add_respects (Q.mul_respects (Q.eqv_symm' hK) (Q.eqv_refl' _))
      (Q.mul_respects (Q.eqv_symm' hK) (Q.eqv_refl' _)))
    generalize c * n = D; generalize K = A; generalize B = B0; pring

/-- **The growth rung**: for a Ramanujan graph (with the side checks), `q ≥ 1`, `n ≥ 1` and `m + 2 ≤ 2h`,
  `|tr A_{m+2} − (q^{m+2} + q^{m+1})| ≤ 2(n − 1)(m + 3) q^h`, where `q^{m+2} + q^{m+1} = (q+1)q^{m+1}` is the number
  of non-backtracking walks of length `m + 2` from a vertex. -/
theorem nb_trace {N : List (List Nat)} {q : Nat} (hR : Ramanujan N q)
    (hs : matEqb (adjRows N) (transp (adjRows N)) = true)
    (hr : rowsOk N.length (Z.ofNat (q + 1)) (adjRows N) = true) (hq : 1 ≤ q) (hn0 : 0 < N.length)
    {m h d : Nat} (hd : m + 2 + d = h + h) :
    Q.Le (qp (zq (Z.ofNat q)) (m + 2) + qp (zq (Z.ofNat q)) (m + 1) -
        (zq (Z.ofNat N.length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h))
      (trNbV (adjRows N) (zq (Z.ofNat q)) m (unitsQ N.length)) ∧
    Q.Le (trNbV (adjRows N) (zq (Z.ofNat q)) m (unitsQ N.length))
      (qp (zq (Z.ofNat q)) (m + 2) + qp (zq (Z.ofNat q)) (m + 1) +
        (zq (Z.ofNat N.length) - 1) * (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h)) := by
  have key : ∀ L : List (List Q), allUnit N.length L →
      Q.Le (zq (Z.ofNat L.length) * ((qp (zq (Z.ofNat q)) (m + 2) + qp (zq (Z.ofNat q)) (m + 1)) * zq (Z.ofNat N.length)) -
          zq (Z.ofNat L.length) * ((zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h) *
            (zq (Z.ofNat N.length) * zq (Z.ofNat N.length) - zq (Z.ofNat N.length))))
        (zq (Z.ofNat N.length) * zq (Z.ofNat N.length) * trNbV (adjRows N) (zq (Z.ofNat q)) m L) ∧
      Q.Le (zq (Z.ofNat N.length) * zq (Z.ofNat N.length) * trNbV (adjRows N) (zq (Z.ofNat q)) m L)
        (zq (Z.ofNat L.length) * ((qp (zq (Z.ofNat q)) (m + 2) + qp (zq (Z.ofNat q)) (m + 1)) * zq (Z.ofNat N.length)) +
          zq (Z.ofNat L.length) * ((zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h) *
            (zq (Z.ofNat N.length) * zq (Z.ofNat N.length) - zq (Z.ofNat N.length)))) := by
    intro L
    induction L with
    | nil =>
      intro _
      have z : Q.Eqv (zq (Z.ofNat ([] : List (List Q)).length)) 0 := Q.eqv_refl' _
      constructor
      · refine Q.le_of_eqv' (Q.eqv_trans' (Q.sub_respects (Q.mul_respects z (Q.eqv_refl' _)) (Q.mul_respects z (Q.eqv_refl' _))) ?_)
        show Q.Eqv _ (_ * 0); generalize zq (Z.ofNat N.length) = X; generalize trNbV (adjRows N) (zq (Z.ofNat q)) m [] = T
        generalize (qp (zq (Z.ofNat q)) (m + 2) + qp (zq (Z.ofNat q)) (m + 1)) = C0
        generalize (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h) = S0; pring
      · refine Q.le_of_eqv' (Q.eqv_trans' ?_ (Q.add_respects (Q.mul_respects (Q.eqv_symm' z) (Q.eqv_refl' _)) (Q.mul_respects (Q.eqv_symm' z) (Q.eqv_refl' _))))
        show Q.Eqv (_ * 0) _; generalize zq (Z.ofNat N.length) = X
        generalize (qp (zq (Z.ofNat q)) (m + 2) + qp (zq (Z.ofNat q)) (m + 1)) = C0
        generalize (zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h) = S0; pring
    | cons e L ih =>
      intro hu
      obtain ⟨X, hX, h1, h2⟩ := nb_unit hR hs hr hq hd hu.1 hu.2.1 hu.2.2.1
      have ih' := ih hu.2.2.2
      exact sum_step2 hX h1 h2 ih'.1 ih'.2 (zq_succ L.length)
  have hu := unitsQ_ok N.length
  have k := key _ hu.1
  rw [hu.2] at k
  have hpos : Q.Lt 0 (zq (Z.ofNat N.length) * zq (Z.ofNat N.length)) := q_mul_pos (zq_pos_nat hn0) (zq_pos_nat hn0)
  generalize zq (Z.ofNat N.length) = X at k hpos ⊢
  generalize qp (zq (Z.ofNat q)) (m + 2) + qp (zq (Z.ofNat q)) (m + 1) = C0 at k ⊢
  generalize zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h + zq (Z.ofNat (m + 3)) * qp (zq (Z.ofNat q)) h = S0 at k ⊢
  generalize trNbV (adjRows N) (zq (Z.ofNat q)) m (unitsQ N.length) = T at k ⊢
  constructor
  · exact q_le_cancel hpos (Q.le_of_eqv_of_le (by pring) k.1)
  · exact q_le_cancel hpos (Q.le_of_le_of_eqv k.2 (by pring))

end Ram

end TDLean.PureReal
