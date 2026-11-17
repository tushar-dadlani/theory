/-
  TDLean.PureReal.PNbBridge308 -- **H464: the neighbour-list product is the adjacency-matrix product, and
  tr(Aᵏ) in both forms agree, with no axioms at all** (move 9 of `docs/rh_status.md`).

  * **`NB.nb_bridge`**: for a neighbour list `nb` with entries `< n`,
    `Σ_{z ∈ nb} f z = Σ_{j < n} countN j nb · f j` — the product `A·M` used for `NB.apw` / `NB.nbA` (sum over the
    neighbour list) is the matrix product with the adjacency matrix `Ram.adjRows N` (entries `countN j N[x]`);
    `NB.apw_rows`: `(A^{k+1})_{xy} = Σ_{j<n} A_{xj} (Aᵏ)_{jy}`.
  * **`NB.powA_col`**: `Ram.powA (adjRows N) k eᵢ` (the vector form of `PRamMoment`) has entries `(Aᵏ)_{xi}`
    (`NB.apw N k x i`), for `eᵢ` the `i`-th unit vector (`NB.uvec`).
  * **`NB.trA_bridge`**: `Ram.trA (adjRows N) k (unitsQ n) = zq (NB.trPw N n k)` (`n = N.length`), so the moment bounds
    of `Ram.moment_even` hold verbatim for `NB.trPw`, hence (by `NB.nbA_tr`) give bounds on `tr A_m`.
  Hypothesis: every neighbour is a vertex (`NB.InRange N`; it follows from `NB.Good N q`).

  Guards: every declaration "does not depend on any axioms".
-/
import TDLean.PureReal.PNbDart308
import TDLean.PureReal.PRamMoment

set_option autoImplicit false

namespace TDLean.PureReal

namespace NB

open Ram (countN getRow zq zq_zero zq_mul zq_eqv adjRows rowFrom dot inner powA applyA trA unitsQ zerosQ)

/-! ## The bridge in `Z` -/

theorem beq_false_of_lt {a b : Nat} (h : a < b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => have e1 : a = b := Nat.eq_of_beq_eq_true e; rw [e1] at h; exact absurd h (Nat.lt_irrefl b)

theorem beq_false_of_gt {a b : Nat} (h : b < a) : Nat.beq a b = false := beq_false_symm (beq_false_of_lt h)

theorem zsumR_zero_of {g : Nat → Z} : ∀ {n : Nat}, (∀ j, j < n → Z.Eqv (g j) 0) → Z.Eqv (zsumR g n) 0
  | 0, _ => Z.eqv_refl _
  | n + 1, h => Z.eqv_trans (Z.add_respects (zsumR_zero_of fun j hj => h j (Nat.lt_succ_of_lt hj))
      (h n (Nat.lt_succ_self n))) (show Z.Eqv ((0 : Z) + 0) 0 by zring)

theorem zsumR_add (f g : Nat → Z) : ∀ n, Z.Eqv (zsumR (fun k => f k + g k) n) (zsumR f n + zsumR g n)
  | 0 => by show Z.Eqv 0 (0 + 0); zring
  | n + 1 => by
    refine Z.eqv_trans (Z.add_respects (zsumR_add f g n) (Z.eqv_refl _)) ?_
    show Z.Eqv (zsumR f n + zsumR g n + (f n + g n)) ((zsumR f n + f n) + (zsumR g n + g n))
    generalize zsumR f n = A; generalize zsumR g n = B; generalize f n = C; generalize g n = E; zring

/-- `Σ_{j<n} δ_{jk} f j = f k` for `k < n`. -/
theorem zsumR_delta (f : Nat → Z) (k : Nat) : ∀ n, k < n →
    Z.Eqv (zsumR (fun j => Z.ofNat (match Nat.beq j k with | true => 1 | false => 0) * f j) n) (f k)
  | 0, h => absurd h (Nat.not_lt_zero k)
  | n + 1, h => by
    cases Nat.lt_or_ge k n with
    | inl hlt =>
      refine Z.eqv_trans (Z.add_respects (zsumR_delta f k n hlt) (Z.eqv_refl _)) ?_
      show Z.Eqv (f k + Z.ofNat (match Nat.beq n k with | true => 1 | false => 0) * f n) (f k)
      rw [beq_false_of_gt hlt]
      show Z.Eqv (f k + Z.ofNat 0 * f n) (f k)
      generalize f k = A; generalize f n = B; zring
    | inr hge =>
      have e : k = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hge
      subst e
      have z := zsumR_zero_of (n := k)
        (g := fun j => Z.ofNat (match Nat.beq j k with | true => 1 | false => 0) * f j)
        fun j hj => by
          show Z.Eqv (Z.ofNat (match Nat.beq j k with | true => 1 | false => 0) * f j) 0
          rw [beq_false_of_lt hj]; show Z.Eqv (Z.ofNat 0 * f j) 0; generalize f j = A; zring
      refine Z.eqv_trans (Z.add_respects z (Z.eqv_refl _)) ?_
      show Z.Eqv ((0 : Z) + Z.ofNat (match Nat.beq k k with | true => 1 | false => 0) * f k) (f k)
      rw [beq_self k]
      show Z.Eqv (0 + Z.ofNat 1 * f k) (f k); generalize f k = A; zring

/-- **The bridge**: `Σ_{z ∈ nb} f z = Σ_{j<n} countN j nb · f j` when every `z ∈ nb` is `< n`. -/
theorem nb_bridge (f : Nat → Z) (n : Nat) : ∀ nb : List Nat, (∀ z, z ∈ nb → z < n) →
    Z.Eqv (zsumL f nb) (zsumR (fun j => Z.ofNat (countN j nb) * f j) n)
  | [], _ => Z.eqv_symm (zsumR_zero_of fun j _ => show Z.Eqv (Z.ofNat 0 * f j) 0 by generalize f j = A; zring)
  | k :: l, h => by
    have ih := nb_bridge f n l fun z hz => h z (List.Mem.tail k hz)
    have hd := zsumR_delta f k n (h k (List.Mem.head l))
    refine Z.eqv_trans (Z.add_respects (Z.eqv_symm hd) ih) ?_
    refine Z.eqv_trans (Z.eqv_symm (zsumR_add _ _ n)) (zsumR_congr (fun j => ?_) n)
    show Z.Eqv (Z.ofNat (match Nat.beq j k with | true => 1 | false => 0) * f j + Z.ofNat (countN j l) * f j)
      (Z.ofNat ((match Nat.beq j k with | true => 1 | false => 0) + countN j l) * f j)
    refine Z.eqv_trans ?_ (Z.mul_respects_left (Z.eqv_symm (Z.ofNat_add _ _)) (f j))
    generalize Z.ofNat (match Nat.beq j k with | true => 1 | false => 0) = A
    generalize Z.ofNat (countN j l) = B; generalize f j = C; zring

/-- Every neighbour is a vertex. -/
def InRange (N : List (List Nat)) : Prop := ∀ x, x < N.length → ∀ z, z ∈ getRow N x → z < N.length

theorem good_inRange {N : List (List Nat)} {q : Nat} (h : Good N q) : InRange N :=
  fun x hx z hz => ((h x hx).2 z hz).1

/-- `(A^{k+1})_{xy} = Σ_{j<n} A_{xj} (Aᵏ)_{jy}`. -/
theorem apw_rows {N : List (List Nat)} (hN : InRange N) (k : Nat) {x : Nat} (hx : x < N.length) (y : Nat) :
    Z.Eqv (apw N (k + 1) x y) (zsumR (fun j => Z.ofNat (countN j (getRow N x)) * apw N k j y) N.length) :=
  nb_bridge (fun z => apw N k z y) N.length (getRow N x) (hN x hx)

/-! ## Front sums -/

/-- `Σ_{t<n} f t`, peeling the first term. -/
def zsumF (f : Nat → Z) : Nat → Z
  | 0 => 0
  | n + 1 => f 0 + zsumF (fun t => f (t + 1)) n

theorem zsumR_front (f : Nat → Z) : ∀ n, Z.Eqv (zsumR f (n + 1)) (f 0 + zsumR (fun t => f (t + 1)) n)
  | 0 => by show Z.Eqv (0 + f 0) (f 0 + 0); generalize f 0 = A; zring
  | n + 1 => by
    refine Z.eqv_trans (Z.add_respects (zsumR_front f n) (Z.eqv_refl _)) ?_
    show Z.Eqv (f 0 + zsumR (fun t => f (t + 1)) n + f (n + 1)) (f 0 + (zsumR (fun t => f (t + 1)) n + f (n + 1)))
    generalize f 0 = A; generalize zsumR (fun t => f (t + 1)) n = B; generalize f (n + 1) = C; zring

theorem zsumF_R : ∀ (n : Nat) (f : Nat → Z), Z.Eqv (zsumF f n) (zsumR f n)
  | 0, _ => Z.eqv_refl _
  | n + 1, f => Z.eqv_trans (Z.add_respects (Z.eqv_refl _) (zsumF_R n _)) (Z.eqv_symm (zsumR_front f n))

theorem zsumF_congr : ∀ {n : Nat} {f g : Nat → Z}, (∀ t, t < n → Z.Eqv (f t) (g t)) → Z.Eqv (zsumF f n) (zsumF g n)
  | 0, _, _, _ => Z.eqv_refl _
  | n + 1, _, _, h => Z.add_respects (h 0 (Nat.zero_lt_succ n))
      (zsumF_congr fun t ht => h (t + 1) (Nat.succ_lt_succ ht))

/-! ## Vectors -/

/-- The entry `v_t`. -/
def qat : List Q → Nat → Q
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: v, t + 1 => qat v t

/-- The unit vector `eᵢ` of length `n`. -/
def uvec : Nat → Nat → List Q
  | 0, _ => []
  | n + 1, 0 => 1 :: zerosQ n
  | n + 1, i + 1 => 0 :: uvec n i

/-- `Σ_{t<n} f t` in `Q`, peeling the first term. -/
def qsumF (f : Nat → Q) : Nat → Q
  | 0 => 0
  | n + 1 => f 0 + qsumF (fun t => f (t + 1)) n

theorem qsumF_zq : ∀ (n : Nat) (f : Nat → Z), Q.Eqv (qsumF (fun t => zq (f t)) n) (zq (zsumF f n))
  | 0, _ => Q.eqv_refl' _
  | n + 1, f => Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (qsumF_zq n _)) (Q.ofZ_add _ _)

theorem qsumF_congr : ∀ {n : Nat} {f g : Nat → Q}, (∀ t, t < n → Q.Eqv (f t) (g t)) → Q.Eqv (qsumF f n) (qsumF g n)
  | 0, _, _, _ => Q.eqv_refl' _
  | n + 1, _, _, h => Q.add_respects (h 0 (Nat.zero_lt_succ n))
      (qsumF_congr fun t ht => h (t + 1) (Nat.succ_lt_succ ht))

/-- `dot (row of countN from j) w = Σ_t countN (j+t) · w_t`. -/
theorem dot_rep (nb : List Nat) : ∀ (k j : Nat) (w : List Q) (f : Nat → Z), w.length = k →
    (∀ t, t < k → Q.Eqv (qat w t) (zq (f t))) →
    Q.Eqv (dot (rowFrom nb j k) w) (zq (zsumF (fun t => Z.ofNat (countN (j + t) nb) * f t) k))
  | 0, _, w, _, _, _ => by show Q.Eqv (dot [] w) (zq 0); exact Q.eqv_symm' zq_zero
  | k + 1, j, [], _, hl, _ => Nat.noConfusion hl
  | k + 1, j, x :: w, f, hl, hf => by
    have ih := dot_rep nb k (j + 1) w (fun t => f (t + 1)) (Nat.succ.inj hl) fun t ht => hf (t + 1) (Nat.succ_lt_succ ht)
    show Q.Eqv (zq (Z.ofNat (countN j nb)) * x + dot (rowFrom nb (j + 1) k) w) _
    refine Q.eqv_trans' (Q.add_respects (Q.mul_respects (Q.eqv_refl' _) (hf 0 (Nat.zero_lt_succ k))) ih) ?_
    refine Q.eqv_trans' (Q.add_respects (Q.eqv_symm' (zq_mul _ _)) (Q.eqv_refl' _)) ?_
    refine Q.eqv_trans' (Q.ofZ_add _ _) (zq_eqv (Z.add_respects (Z.eqv_refl _) (zsumF_congr fun t _ => ?_)))
    rw [Nat.succ_add]; exact Z.eqv_refl _

/-! ## Columns of `Aᵏ` and the trace -/

theorem qat_map2 (g : List Nat → List Z) (h : List Z → Q) :
    ∀ (L : List (List Nat)) (x : Nat), x < L.length → qat ((L.map g).map h) x = h (g (getRow L x))
  | [], x, hx => absurd hx (Nat.not_lt_zero x)
  | _ :: _, 0, _ => rfl
  | _ :: L, x + 1, hx => qat_map2 g h L x (Nat.lt_of_succ_lt_succ hx)

theorem qat_zeros : ∀ (n x : Nat), Q.Eqv (qat (zerosQ n) x) 0
  | 0, _ => Q.eqv_refl' _
  | _ + 1, 0 => Q.eqv_refl' _
  | n + 1, x + 1 => qat_zeros n x

theorem uvec_len : ∀ (n i : Nat), i < n → (uvec n i).length = n
  | 0, i, h => absurd h (Nat.not_lt_zero i)
  | n + 1, 0, _ => by show (zerosQ n).length + 1 = n + 1; rw [(Ram.zerosQ_props n).1]
  | n + 1, i + 1, h => by show (uvec n i).length + 1 = n + 1; rw [uvec_len n i (Nat.lt_of_succ_lt_succ h)]

theorem uvec_at : ∀ (n i x : Nat), i < n → Q.Eqv (qat (uvec n i) x) (zq (Z.ofNat (dl i x)))
  | 0, i, _, h => absurd h (Nat.not_lt_zero i)
  | _ + 1, 0, 0, _ => Q.eqv_refl' _
  | n + 1, 0, x + 1, _ => qat_zeros n x
  | _ + 1, _ + 1, 0, _ => Q.eqv_refl' _
  | n + 1, i + 1, x + 1, h => uvec_at n i x (Nat.lt_of_succ_lt_succ h)

theorem inner_zeros : ∀ (n : Nat) (w : List Q), Q.Eqv (inner (zerosQ n) w) 0
  | 0, _ => Q.eqv_refl' _
  | _ + 1, [] => Q.eqv_refl' _
  | n + 1, y :: w => Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (inner_zeros n w))
      (show Q.Eqv (0 * y + 0) 0 by generalize y = Y; pring)

theorem inner_uvec : ∀ (n i : Nat) (w : List Q), i < n → w.length = n → Q.Eqv (inner (uvec n i) w) (qat w i)
  | 0, i, _, h, _ => absurd h (Nat.not_lt_zero i)
  | _ + 1, _, [], _, hl => Nat.noConfusion hl
  | n + 1, 0, y :: w, _, _ => Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (inner_zeros n w))
      (show Q.Eqv (1 * y + 0) y by generalize y = Y; pring)
  | n + 1, i + 1, y :: w, h, hl => Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _)
      (inner_uvec n i w (Nat.lt_of_succ_lt_succ h) (Nat.succ.inj hl)))
      (show Q.Eqv (0 * y + qat w i) (qat w i) by generalize y = Y; generalize qat w i = W; pring)

/-- **`Aᵏ eᵢ` (`Ram.powA`) is the `i`-th column of `Aᵏ`.** -/
theorem powA_col {N : List (List Nat)} (hN : InRange N) : ∀ (k i : Nat), i < N.length →
    (powA (adjRows N) k (uvec N.length i)).length = N.length ∧
      ∀ x, x < N.length → Q.Eqv (qat (powA (adjRows N) k (uvec N.length i)) x) (zq (apw N k x i))
  | 0, i, hi => ⟨uvec_len _ i hi, fun x _ => uvec_at _ i x hi⟩
  | k + 1, i, hi => by
    have ih := powA_col hN k i hi
    refine ⟨by show (applyA (adjRows N) _).length = _; rw [Ram.applyA_len, Ram.adjRows_len], fun x hx => ?_⟩
    show Q.Eqv (qat ((N.map (fun nb => rowFrom nb 0 N.length)).map
      (fun r => dot r (powA (adjRows N) k (uvec N.length i)))) x) _
    rw [qat_map2 _ _ N x hx]
    refine Q.eqv_trans' (dot_rep (getRow N x) N.length 0 _ (fun t => apw N k t i) ih.1 ih.2) (zq_eqv ?_)
    refine Z.eqv_trans (zsumF_congr fun t _ => ?_) (Z.eqv_trans (zsumF_R _ _) (Z.eqv_symm (apw_rows hN k hx i)))
    rw [Nat.zero_add]; exact Z.eqv_refl _

/-- `Σ_{e ∈ L} G e`. -/
def qfold (G : List Q → Q) : List (List Q) → Q
  | [] => 0
  | e :: L => G e + qfold G L

theorem trA_fold (A : List (List Z)) (k : Nat) : ∀ L, trA A k L = qfold (fun e => inner e (powA A k e)) L
  | [] => rfl
  | e :: L => by show _ + trA A k L = _ + qfold _ L; rw [trA_fold A k L]

theorem qfold_map (G : List Q → Q) (f : List Q → List Q) : ∀ L, qfold G (L.map f) = qfold (fun e => G (f e)) L
  | [] => rfl
  | e :: L => by show G (f e) + qfold G (L.map f) = _; rw [qfold_map G f L]; rfl

theorem qfold_units : ∀ (n : Nat) (G : List Q → Q), Q.Eqv (qfold G (unitsQ n)) (qsumF (fun i => G (uvec n i)) n)
  | 0, _ => Q.eqv_refl' _
  | n + 1, G => by
    show Q.Eqv (G (1 :: zerosQ n) + qfold G ((unitsQ n).map (fun e => 0 :: e))) _
    rw [qfold_map]
    exact Q.add_respects (Q.eqv_refl' _) (qfold_units n (fun e => G (0 :: e)))

/-- **`tr(Aᵏ)` in both forms**: `Ram.trA (adjRows N) k (unitsQ n) = zq (Σ_{x<n} (Aᵏ)_{xx})`. -/
theorem trA_bridge {N : List (List Nat)} (hN : InRange N) (k : Nat) :
    Q.Eqv (trA (adjRows N) k (unitsQ N.length)) (zq (trPw N N.length k)) := by
  rw [trA_fold]
  refine Q.eqv_trans' (qfold_units _ _) ?_
  refine Q.eqv_trans' (qsumF_congr (g := fun i => zq (apw N k i i)) fun i hi => ?_) ?_
  · have h := powA_col hN k i hi
    exact Q.eqv_trans' (inner_uvec _ i _ hi h.1) (h.2 i hi)
  · exact Q.eqv_trans' (qsumF_zq _ _) (zq_eqv (zsumF_R _ _))

/-- The same for a good graph. -/
theorem trA_bridge_good {N : List (List Nat)} {q : Nat} (h : Good N q) (k : Nat) :
    Q.Eqv (trA (adjRows N) k (unitsQ N.length)) (zq (trPw N N.length k)) := trA_bridge (good_inRange h) k

end NB

end TDLean.PureReal
