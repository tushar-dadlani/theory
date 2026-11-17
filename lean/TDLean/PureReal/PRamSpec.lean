/-
  TDLean.PureReal.PRamSpec -- **H441: a trace-certified spectrum of a Ramanujan graph satisfies `λ² ≤ 4q`, with no
  axioms at all** (move 9 of `docs/rh_status.md`, "Next": the moment link).

  Let `λ₁, …` be real numbers whose even power sums, together with the trivial eigenvalue `q + 1`, are the traces:
  `(q+1)^{2m} + Σᵢ (λᵢ²)^m = tr(A^{2m})` for every `m` (the form certified by Newton identities from walk counts).
  * `Ram.bernoulli`: `(a + δ)^{M+1} ≥ a^{M+1} + (M+1)·δ·a^M` for `a, δ ≥ 0`;
  * `Ram.grow_contra`: for `a = 4q ≥ 1`, `δ = 1/(K+1)` and `m = (n·4q + 1)(K+1)`, `(a + δ)^m > (n − 1)·a^m`;
  * **`Ram.spectrum_ram`**: under `Ram.Ramanujan N q` (with the symmetry and regularity checks), every `λᵢ` has
    `λᵢ² ≤ 4q`. If `λᵢ² > 4q`, a rational gap `λᵢ² ≥ 4q + 1/(K+1)` exists (`C.gd_gap`); then at the explicit
    power `m` above the single term `(λᵢ²)^m` already exceeds the moment bound `(n − 1)(4q)^m` of
    `Ram.moment_even`. No spectral theorem and no eigenvectors are used.

  Guards: `TDLean/Audit/PureRealWave541.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PRamMoment
import TDLean.PureReal.CThetaCut308

set_option autoImplicit false

namespace TDLean.PureReal

namespace Ram

/-! ## Rational growth -/

theorem bernoulli {a d : Q} (ha : Q.Le 0 a) (hd : Q.Le 0 d) : ∀ M : Nat,
    Q.Le (qp a (M + 1) + zq (Z.ofNat (M + 1)) * d * qp a M) (qp (a + d) (M + 1))
  | 0 => Q.le_of_eqv' (show Q.Eqv (1 * a + Q.ofZ (Z.ofNat 1) * d * 1) (1 * (a + d)) by
      generalize a = A; generalize d = D; pring)
  | M + 1 => by
    have ih := bernoulli ha hd M
    have hpa := qp_nonneg ha M
    have hc : Q.Le 0 (a + d) := Q.add_nonneg ha hd
    -- `(a^{M+1} + (M+1) d a^M)(a + d) ≤ (a+d)^{M+2}`
    have h1 := Q.mul_le_mul (Q.add_nonneg (qp_nonneg ha (M + 1)) (q_mul_nonneg (q_mul_nonneg (Q.ofNat_nonneg _) hd) hpa))
      ih hc (Q.le_refl (a + d))
    refine Q.le_trans ?_ h1
    have hs := zq_succ (M + 1)
    have hx : Q.Le 0 (zq (Z.ofNat (M + 1)) * d * d * qp a M) :=
      q_mul_nonneg (q_mul_nonneg (q_mul_nonneg (Q.ofNat_nonneg _) hd) hd) hpa
    refine q_le_of_sub_nonneg (Q.le_of_le_of_eqv hx ?_)
    show Q.Eqv _ ((qp a M * a + zq (Z.ofNat (M + 1)) * d * qp a M) * (a + d) -
      (qp a M * a * a + zq (Z.ofNat (M + 1 + 1)) * d * (qp a M * a)))
    refine Q.eqv_trans' ?_ (Q.sub_respects (Q.eqv_refl' _) (Q.add_respects (Q.eqv_refl' _)
      (Q.mul_respects (Q.mul_respects (Q.eqv_symm' hs) (Q.eqv_refl' d)) (Q.eqv_refl' _))))
    generalize zq (Z.ofNat (M + 1)) = Z0; generalize qp a M = P; generalize a = A; generalize d = D; pring

theorem zq_inv (K : Nat) : Q.Eqv (zq (Z.ofNat (K + 1)) * Q.invSucc K) 1 := by
  show Z.Eqv ((Z.ofNat (K + 1) * 1) * 1) (Z.ofNat 1 * (1 * Z.ofNat (K + 1)))
  generalize Z.ofNat (K + 1) = W; pring

theorem qp_pos {a : Q} (ha : Q.Lt 0 a) : ∀ M, Q.Lt 0 (qp a M)
  | 0 => (by decide : Q.Lt 0 1)
  | M + 1 => q_mul_pos (qp_pos ha M) ha

theorem zq_mul_nat (x y : Nat) : Q.Eqv (zq (Z.ofNat (x * y))) (zq (Z.ofNat x) * zq (Z.ofNat y)) :=
  Q.eqv_trans' (zq_eqv (Z.ofNat_mul x y)) (zq_mul _ _)

theorem q_neg_le {a : Q} (ha : Q.Lt 0 a) : Q.Le (-(a + a)) 0 := by
  have h := Q.add_le_add (Q.le_of_lt ha) (Q.le_of_lt ha)
  have h2 := Q.add_le_add h (Q.le_refl (-(a + a)))
  refine Q.le_of_eqv_of_le ?_ (Q.le_of_le_of_eqv h2 ?_)
  · generalize a = X; pring
  · generalize a = X; pring

/-- **The explicit power**: for `a = A ≥ 1` (a natural), `δ = 1/(K+1)`, `n ≥ 1` and
  `m = (n·A + 1)(K + 1)`, `(a + δ)^m ≤ (n − 1)·a^m` is false. -/
theorem grow_contra {A K n : Nat} (hA : 1 ≤ A) (hn : 1 ≤ n)
    (h : Q.Le (qp (zq (Z.ofNat A) + Q.invSucc K) ((n * A + 1) * (K + 1)))
      ((zq (Z.ofNat n) - 1) * qp (zq (Z.ofNat A)) ((n * A + 1) * (K + 1)))) : False := by
  have hm : (n * A + 1) * (K + 1) = (n * A * (K + 1) + K) + 1 := by
    show Nat.succ (n * A) * (K + 1) = _
    rw [Nat.succ_mul, ← Nat.add_assoc]
  rw [hm] at h
  generalize hM : n * A * (K + 1) + K = M at h
  have ha : Q.Lt 0 (zq (Z.ofNat A)) := zq_pos_nat hA
  have hb := bernoulli (Q.le_of_lt ha) (Q.invSucc_nonneg K) M
  have h2 := Q.le_trans hb h
  -- `a^M ((M+1) δ + a − (n−1) a) ≤ 0`
  generalize ha' : zq (Z.ofNat A) = a at h2 ha
  rw [show qp a (M + 1) = qp a M * a from rfl] at h2
  generalize hP : qp a M = P at h2
  have hPpos : Q.Lt 0 P := by rw [← hP]; exact qp_pos ha M
  show False
  have h3 : Q.Le (P * (zq (Z.ofNat (M + 1)) * Q.invSucc K)) (P * ((zq (Z.ofNat n) - 1 - 1) * a)) := by
    have := Q.add_le_add h2 (Q.le_refl (-(P * a)))
    refine Q.le_of_eqv_of_le ?_ (Q.le_of_le_of_eqv this ?_)
    · show Q.Eqv (P * a + zq (Z.ofNat (M + 1)) * Q.invSucc K * P + -(P * a)) _
      generalize zq (Z.ofNat (M + 1)) = Z0; generalize Q.invSucc K = D; pring
    · show Q.Eqv ((zq (Z.ofNat n) - 1) * (P * a) + -(P * a)) _
      generalize zq (Z.ofNat n) = Z0; pring
  have h4 := q_le_cancel hPpos h3
  -- `(M+1)/(K+1) = n A + 1`
  have e1 : Q.Eqv (zq (Z.ofNat (M + 1)) * Q.invSucc K) (zq (Z.ofNat (n * A + 1))) := by
    rw [← hM, ← hm]
    refine Q.eqv_trans' (Q.mul_respects (zq_mul_nat _ _) (Q.eqv_refl' _)) ?_
    refine Q.eqv_trans' (Q.mul_assoc _ _ _) ?_
    refine Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (zq_inv K)) ?_
    exact Q.mul_one _
  have e2 : Q.Eqv (zq (Z.ofNat (n * A + 1))) (zq (Z.ofNat n) * a + 1) := by
    refine Q.eqv_trans' (zq_succ _) (Q.add_respects ?_ (Q.eqv_refl' 1))
    rw [← ha']; exact zq_mul_nat n A
  have h5 := Q.le_trans (Q.le_of_eqv_of_le (Q.eqv_trans' e1 e2) h4) (Q.le_refl _)
  -- `n a + 1 ≤ (n − 2) a` contradicts `a > 0`
  have h6 : Q.Le 1 (-(a + a)) := by
    have := Q.add_le_add h5 (Q.le_refl (-(zq (Z.ofNat n) * a)))
    refine Q.le_of_eqv_of_le ?_ (Q.le_of_le_of_eqv this ?_)
    · generalize zq (Z.ofNat n) = Z0; generalize a = X; pring
    · generalize zq (Z.ofNat n) = Z0; generalize a = X; pring
  have h7 : Q.Lt (-(a + a)) 1 := Q.lt_of_le_of_lt (q_neg_le ha) (by decide : Q.Lt 0 1)
  exact Q.not_lt_of_le h6 h7

/-! ## Real power sums -/

/-- `x^k` for a real `x`. -/
def rp (x : R) : Nat → R
  | 0 => R.ofQ 1
  | k + 1 => rp x k * x

def sumR : List R → R
  | [] => R.ofQ 0
  | x :: L => x + sumR L

theorem rp_nonneg {x : R} (hx : R.Le (R.ofQ 0) x) : ∀ k, R.Le (R.ofQ 0) (rp x k)
  | 0 => R.ofQ_le (by decide)
  | k + 1 => R.mul_nonneg (rp_nonneg hx k) hx

theorem rp_ge {x : R} {c : Q} (hc : Q.Le 0 c) (h : R.Le (R.ofQ c) x) : ∀ k, R.Le (R.ofQ (qp c k)) (rp x k)
  | 0 => R.le_refl _
  | k + 1 => R.le_of_eqv_of_le (R.eqv_symm (R.ofQ_mulE _ _))
      (C.R.mul_le_mul_both (R.ofQ_le (qp_nonneg hc k)) (rp_ge hc h k) (R.ofQ_le hc) h)

theorem sumR_nonneg : ∀ L : List R, (∀ x, List.Mem x L → R.Le (R.ofQ 0) x) → R.Le (R.ofQ 0) (sumR L)
  | [], _ => R.le_refl _
  | x :: L, h => R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (R.ofQ_add (p := 0) (q := 0))
      (R.ofQ_eqv (show Q.Eqv (0 + 0) 0 by pring))))
      (R.add_le_add (h x (List.Mem.head L)) (sumR_nonneg L (fun y hy => h y (List.Mem.tail x hy))))

/-- A single nonnegative term is at most the sum. -/
theorem le_sumR : ∀ (y : R) (L : List R), List.Mem y L → (∀ x, List.Mem x L → R.Le (R.ofQ 0) x) → R.Le y (sumR L)
  | _, x :: L, List.Mem.head _, h =>
    R.le_of_eqv_of_le (RE.eqv [x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by
      show Q.Eqv (v 0) (v 0 + 0); generalize v 0 = X; pring)
      (R.add_le_add (R.le_refl x) (sumR_nonneg L (fun z hz => h z (List.Mem.tail x hz))))
  | y, x :: L, List.Mem.tail _ hy, h =>
    R.le_of_eqv_of_le (RE.eqv [y] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by
      show Q.Eqv (v 0) (0 + v 0); generalize v 0 = X; pring)
      (R.add_le_add (h x (List.Mem.head L)) (le_sumR y L hy (fun z hz => h z (List.Mem.tail x hz))))

/-- **A trace-certified spectrum of a Ramanujan graph**: if `(q+1)^{2m} + Σᵢ (λᵢ²)^m = tr(A^{2m})` for every `m`,
  then every `λᵢ² ≤ 4q`. -/
theorem spectrum_ram {N : List (List Nat)} {q : Nat} (hR : Ramanujan N q)
    (hs : matEqb (adjRows N) (transp (adjRows N)) = true)
    (hr : rowsOk N.length (Z.ofNat (q + 1)) (adjRows N) = true) (hn0 : 0 < N.length) (hq : 1 ≤ q)
    (lams : List R)
    (hpow : ∀ m : Nat, R.Eqv (R.ofQ (qp (zq (Z.ofNat (q + 1))) m * qp (zq (Z.ofNat (q + 1))) m) +
      sumR (lams.map (fun l => rp (l * l) m))) (R.ofQ (trA (adjRows N) (m + m) (unitsQ N.length)))) :
    ∀ μ : R, List.Mem μ lams → R.Le (μ * μ) (R.ofQ (zq (Z.ofNat (4 * q)))) := by
  intro μ hμ
  refine R.le_of_not_lt fun hlt => ?_
  have hgap := C.gd_gap hlt
  generalize 4 * hlt.n + 3 = K at hgap
  have hA : 1 ≤ 4 * q := by
    show 1 ≤ Nat.succ 3 * q
    rw [Nat.succ_mul 3 q]; exact Nat.le_trans hq (Nat.le_add_left q (3 * q))
  generalize hm : (N.length * (4 * q) + 1) * (K + 1) = m
  have hc0 : Q.Le 0 (zq (Z.ofNat (4 * q)) + Q.invSucc K) := Q.add_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg K)
  -- the single term
  have h1 : R.Le (R.ofQ (qp (zq (Z.ofNat (4 * q)) + Q.invSucc K) m)) (rp (μ * μ) m) := rp_ge hc0 hgap m
  have hmem : List.Mem (rp (μ * μ) m) (lams.map (fun l => rp (l * l) m)) := mem_map_of (f := fun l => rp (l * l) m) lams hμ
  have hnn : ∀ x, List.Mem x (lams.map (fun l => rp (l * l) m)) → R.Le (R.ofQ 0) x := fun x hx =>
    nonneg_map lams m x hx
  have h2 := R.le_trans h1 (le_sumR _ _ hmem hnn)
  -- the moment bound
  have hb := (moment_even hR hs hr hn0 m).2
  have h3 : R.Le (R.ofQ (qp (zq (Z.ofNat (q + 1))) m * qp (zq (Z.ofNat (q + 1))) m) +
      R.ofQ (qp (zq (Z.ofNat (4 * q)) + Q.invSucc K) m))
      (R.ofQ (qp (zq (Z.ofNat (q + 1))) m * qp (zq (Z.ofNat (q + 1))) m +
        (zq (Z.ofNat N.length) - 1) * qp (zq (Z.ofNat (4 * q))) m)) :=
    R.le_trans (R.add_le_add (R.le_refl _) h2) (R.le_of_eqv_of_le (hpow m) (R.ofQ_le hb))
  have h4 := R.le_of_ofQ_le (R.le_of_eqv_of_le (R.eqv_symm R.ofQ_add) h3)
  have h5 := Q.le_of_add_le_add_right (Q.le_of_eqv_of_le (Q.add_comm _ _) (Q.le_of_le_of_eqv h4 (Q.add_comm _ _)))
  rw [← hm] at h5
  exact grow_contra hA hn0 h5
where
  mem_map_of {f : R → R} : ∀ (L : List R) {x : R}, List.Mem x L → List.Mem (f x) (L.map f)
    | _ :: _, _, List.Mem.head _ => List.Mem.head _
    | y :: L, _, List.Mem.tail _ h => List.Mem.tail (f y) (mem_map_of L h)
  nonneg_map : ∀ (L : List R) (m : Nat) (x : R), List.Mem x (L.map (fun l => rp (l * l) m)) → R.Le (R.ofQ 0) x
    | [], _, _, h => nomatch h
    | l :: _, m, _, List.Mem.head _ => rp_nonneg (R.sq_nonneg l) m
    | _ :: L, m, x, List.Mem.tail _ h => nonneg_map L m x h

end Ram

end TDLean.PureReal
