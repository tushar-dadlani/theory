/-
  TDLean.PureReal.PRamInterval -- **H472: an interval PSD checker, with no axioms at all** (move 10 of
  `docs/rh_status.md`: the Weil Gram-matrix certificates will have interval entries).

  A symmetric matrix is given entrywise by rational intervals `[lo_ij, hi_ij]`. A certificate is an integer matrix `K`,
  a rational scale `D > 0`, a radius `R ≥ 0` and an integer margin `d` with
  * `D·lo_ij ≥ K_ij − R` and `D·hi_ij ≤ K_ij + R` (so `D·X` is within `R` of `K` for every `X` in the box),
  * `n·R ≤ d`, and
  * `K − d·I` positive semidefinite (`Ram.psdChk`, exact Bareiss).
  **`Ram.box_psd`**: then every rational matrix `X` in the box has `vᵀXv ≥ 0` for every rational `v` of length `n`.
  The perturbation bound is elementary: `2e·v_i v_j ≥ −R(v_i² + v_j²)` for `|e| ≤ R`, summed over all entries,
  gives `vᵀ(DX)v ≥ vᵀKv − nR‖v‖² ≥ (d − nR)‖v‖² ≥ 0`.

  Guards: `TDLean/Audit/PureRealWave572.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PRamMoment

set_option autoImplicit false

namespace TDLean.PureReal

namespace Ram

/-! ## Rational matrices and their quadratic forms -/

/-- `Σᵢ uᵢ (Xᵢ · v)` for a rational matrix. -/
def qfQA : List (List Q) → List Q → List Q → Q
  | [], _, _ => 0
  | _ :: _, _, [] => 0
  | r :: rs, v, y :: u => y * inner r v + qfQA rs v u

/-- **Entrywise in the box** `lo ≤ X ≤ hi` (same shape). -/
def InBoxRow : List Q → List Q → List Q → Prop
  | [], [], [] => True
  | [], [], _ :: _ => False
  | [], _ :: _, _ => False
  | _ :: _, [], _ => False
  | _ :: _, _ :: _, [] => False
  | l :: lo, h :: hi, x :: xs => Q.Le l x ∧ Q.Le x h ∧ InBoxRow lo hi xs

def InBox : List (List Q) → List (List Q) → List (List Q) → Prop
  | [], [], [] => True
  | [], [], _ :: _ => False
  | [], _ :: _, _ => False
  | _ :: _, [], _ => False
  | _ :: _, _ :: _, [] => False
  | l :: lo, h :: hi, x :: xs => InBoxRow l h x ∧ InBox lo hi xs

/-! ## One term -/

theorem qi_sub_nonneg {a b : Q} (h : Q.Le a b) : Q.Le 0 (b - a) := by
  have := Q.add_le_add h (Q.le_refl (-a))
  exact Q.le_of_eqv_of_le (by generalize a = A; pring) (Q.le_of_le_of_eqv this (by generalize a = A; generalize b = B; pring))

theorem q_sq2 (a b : Q) : Q.Le (a * b + a * b) (a * a + b * b) := by
  have h := q_sq_nonneg (a - b)
  exact q_le_of_sub_nonneg (Q.le_of_le_of_eqv h (by generalize a = A; generalize b = B; pring))

theorem q_sq2' (a b : Q) : Q.Le (-(a * b) + -(a * b)) (a * a + b * b) := by
  have h := q_sq_nonneg (a + b)
  exact q_le_of_sub_nonneg (Q.le_of_le_of_eqv h (by generalize a = A; generalize b = B; pring))

/-- **The perturbation of one entry**: `K − R ≤ e ≤ K + R` gives
  `(e·y·w) + (e·y·w) ≥ (K y w + K y w) − R(y² + w²)`. -/
theorem term_pert {e k R y w : Q} (hR : Q.Le 0 R) (h1 : Q.Le (k - R) e) (h2 : Q.Le e (k + R)) :
    Q.Le (k * y * w + k * y * w - R * (y * y + w * w)) (e * y * w + e * y * w) := by
  refine q_le_of_sub_nonneg ?_
  match Q.decLe 0 (y * w) with
  | isTrue hp =>
    -- `(e − k + R)·yw ≥ 0` and `R(y² + w² − 2yw) ≥ 0`
    have a := q_mul_nonneg (Q.le_of_le_of_eqv (qi_sub_nonneg h1) (by generalize e = E; generalize k = K0; generalize R = R0; pring) :
      Q.Le 0 (e - k + R)) hp
    have b := q_mul_nonneg hR (qi_sub_nonneg (q_sq2 y w))
    refine Q.le_of_le_of_eqv (Q.add_nonneg (Q.add_nonneg a a) b) ?_
    generalize e = E; generalize k = K0; generalize R = R0; generalize y = Y; generalize w = W; pring
  | isFalse hp =>
    have hn : Q.Le 0 (-(y * w)) := q_neg_nonneg_of_not hp
    have a := q_mul_nonneg (Q.le_of_le_of_eqv (qi_sub_nonneg h2) (by generalize e = E; generalize k = K0; generalize R = R0; pring) :
      Q.Le 0 (k + R - e)) hn
    have b := q_mul_nonneg hR (qi_sub_nonneg (q_sq2' y w))
    refine Q.le_of_le_of_eqv (Q.add_nonneg (Q.add_nonneg a a) b) ?_
    generalize e = E; generalize k = K0; generalize R = R0; generalize y = Y; generalize w = W; pring

/-! ## The certificate -/

def qleb (a b : Q) : Bool := Nat.ble ((a.num * b.den).p + (b.num * a.den).n) ((b.num * a.den).p + (a.num * b.den).n)
theorem qleb_sound {a b : Q} (h : qleb a b = true) : Q.Le a b := Nat.le_of_ble_eq_true h
def qltb' (a b : Q) : Bool := Nat.blt ((a.num * b.den).p + (b.num * a.den).n) ((b.num * a.den).p + (a.num * b.den).n)
theorem qltb'_sound {a b : Q} (h : qltb' a b = true) : Q.Lt a b := Nat.le_of_ble_eq_true h

/-- One row: `D·lo ≥ k − R`, `D·hi ≤ k + R`, same lengths. -/
def boxRow (D R : Q) : List Z → List Q → List Q → Bool
  | [], [], [] => true
  | [], [], _ :: _ => false
  | [], _ :: _, _ => false
  | _ :: _, [], _ => false
  | _ :: _, _ :: _, [] => false
  | k :: ks, l :: lo, h :: hi => qleb (zq k - R) (D * l) && qleb (D * h) (zq k + R) && boxRow D R ks lo hi

/-- `Σ_j (y² + v_j²)` over the entries of a row. -/
def pen (y : Q) : List Q → List Q → Q
  | [], _ => 0
  | _ :: _, [] => 0
  | _ :: xs, w :: v => (y * y + w * w) + pen y xs v

theorem mulL {D a b : Q} (hD : Q.Le 0 D) (h : Q.Le a b) : Q.Le (D * a) (D * b) :=
  q_le_of_sub_nonneg (Q.le_of_le_of_eqv (q_mul_nonneg hD (qi_sub_nonneg h))
    (by generalize D = D0; generalize a = A0; generalize b = B0; pring))

theorem row_pert {D R : Q} (hD : Q.Le 0 D) (hR : Q.Le 0 R) (y : Q) :
    ∀ (k : List Z) (lo hi x v : List Q), InBoxRow lo hi x → boxRow D R k lo hi = true →
      Q.Le (y * dot k v + y * dot k v - R * pen y x v) (y * (D * inner x v) + y * (D * inner x v))
  | [], [], [], [], v, _, _ => by
    show Q.Le (y * dot [] v + y * dot [] v - R * 0) (y * (D * 0) + y * (D * 0))
    exact Q.le_of_eqv' (show Q.Eqv (y * 0 + y * 0 - R * 0) (y * (D * 0) + y * (D * 0)) by
      generalize y = Y; generalize R = R0; generalize D = D0; pring)
  | [], [], [], _ :: _, _, hb, _ => hb.elim
  | [], [], _ :: _, _, _, _, h => nomatch h
  | [], _ :: _, _, _, _, _, h => nomatch h
  | _ :: _, [], _, _, _, _, h => nomatch h
  | _ :: _, _ :: _, [], _, _, _, h => nomatch h
  | _ :: _, _ :: _, _ :: _, [], _, hb, _ => hb.elim
  | k :: ks, l :: lo, h :: hi, x :: xs, [], hb, hc => by
    show Q.Le (y * dot (k :: ks) [] + y * dot (k :: ks) [] - R * 0) (y * (D * 0) + y * (D * 0))
    exact Q.le_of_eqv' (show Q.Eqv (y * 0 + y * 0 - R * 0) (y * (D * 0) + y * (D * 0)) by
      generalize y = Y; generalize R = R0; generalize D = D0; pring)
  | k :: ks, l :: lo, h :: hi, x :: xs, w :: v, hb, hc => by
    have c1 := band hc
    have c2 := band c1.1
    have hl : Q.Le (zq k - R) (D * x) := Q.le_trans (qleb_sound c2.1) (mulL hD hb.1)
    have hh : Q.Le (D * x) (zq k + R) := Q.le_trans (mulL hD hb.2.1) (qleb_sound c2.2)
    have tp := term_pert (y := y) (w := w) hR hl hh
    have ih := row_pert hD hR y ks lo hi xs v hb.2.2 c1.2
    show Q.Le (y * (zq k * w + dot ks v) + y * (zq k * w + dot ks v) - R * ((y * y + w * w) + pen y xs v))
      (y * (D * (x * w + inner xs v)) + y * (D * (x * w + inner xs v)))
    refine Q.le_of_eqv_of_le ?_ (Q.le_of_le_of_eqv (Q.add_le_add tp ih) ?_)
    · generalize zq k = K0; generalize dot ks v = A0; generalize pen y xs v = P0; generalize y = Y; generalize w = W
      generalize R = R0; pring
    · generalize inner xs v = A0; generalize y = Y; generalize w = W; generalize D = D0; generalize x = X0; pring

/-- All rows: length `n` and `boxRow`. -/
def boxChk (D R : Q) (n : Nat) : List (List Z) → List (List Q) → List (List Q) → Bool
  | [], [], [] => true
  | [], [], _ :: _ => false
  | [], _ :: _, _ => false
  | _ :: _, [], _ => false
  | _ :: _, _ :: _, [] => false
  | k :: ks, l :: lo, h :: hi => Nat.beq k.length n && boxRow D R k l h && boxChk D R n ks lo hi

/-- `Σᵢ pen(uᵢ, Xᵢ, v)`. -/
def penM : List Q → List (List Q) → List Q → Q
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | y :: u, x :: X, v => pen y x v + penM u X v

theorem mat_pert {D R : Q} (hD : Q.Le 0 D) (hR : Q.Le 0 R) (n : Nat) (v : List Q) :
    ∀ (K : List (List Z)) (lo hi X : List (List Q)) (u : List Q), InBox lo hi X → boxChk D R n K lo hi = true →
      Q.Le (qfA K v u + qfA K v u - R * penM u X v) (D * qfQA X v u + D * qfQA X v u)
  | [], [], [], [], u, _, _ => by
    show Q.Le (qfA [] v u + qfA [] v u - R * penM u [] v) (D * 0 + D * 0)
    have e1 : Q.Eqv (qfA [] v u) 0 := Q.eqv_refl' _
    have e2 : Q.Eqv (penM u [] v) 0 := by cases u <;> exact Q.eqv_refl' _
    refine Q.le_of_eqv' (Q.eqv_trans' (Q.sub_respects (Q.add_respects e1 e1) (Q.mul_respects (Q.eqv_refl' _) e2)) ?_)
    generalize R = R0; generalize D = D0; pring
  | [], [], [], _ :: _, _, hb, _ => hb.elim
  | [], [], _ :: _, _, _, _, h => nomatch h
  | [], _ :: _, _, _, _, _, h => nomatch h
  | _ :: _, [], _, _, _, _, h => nomatch h
  | _ :: _, _ :: _, [], _, _, _, h => nomatch h
  | _ :: _, _ :: _, _ :: _, [], _, hb, _ => hb.elim
  | k :: ks, l :: lo, h :: hi, x :: X, [], _, _ => by
    show Q.Le (0 + 0 - R * 0) (D * 0 + D * 0)
    exact Q.le_of_eqv' (by generalize R = R0; generalize D = D0; pring)
  | k :: ks, l :: lo, h :: hi, x :: X, y :: u, hb, hc => by
    have c1 := band hc
    have c2 := band c1.1
    have hr := row_pert hD hR y k l h x v hb.1 c2.2
    have ih := mat_pert hD hR n v ks lo hi X u hb.2 c1.2
    show Q.Le (y * dot k v + qfA ks v u + (y * dot k v + qfA ks v u) - R * (pen y x v + penM u X v))
      (D * (y * inner x v + qfQA X v u) + D * (y * inner x v + qfQA X v u))
    refine Q.le_of_eqv_of_le ?_ (Q.le_of_le_of_eqv (Q.add_le_add hr ih) ?_)
    · generalize y * dot k v = A0; generalize qfA ks v u = B0; generalize pen y x v = C0; generalize penM u X v = E0
      generalize R = R0; pring
    · generalize inner x v = A0; generalize qfQA X v u = B0; generalize y = Y; generalize D = D0; pring

theorem boxRow_len {D R : Q} : ∀ (k : List Z) (lo hi : List Q), boxRow D R k lo hi = true → lo.length = k.length
  | [], [], [], _ => rfl
  | [], [], _ :: _, h => nomatch h
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | _ :: _, _ :: _, [], h => nomatch h
  | _ :: ks, _ :: lo, _ :: hi, h => congrArg Nat.succ (boxRow_len ks lo hi (band h).2)

theorem inBoxRow_len : ∀ (lo hi x : List Q), InBoxRow lo hi x → x.length = lo.length
  | [], [], [], _ => rfl
  | [], [], _ :: _, h => h.elim
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, [], h => h.elim
  | _ :: lo, _ :: hi, _ :: x, h => congrArg Nat.succ (inBoxRow_len lo hi x h.2.2)

theorem pen_eq (y : Q) : ∀ (x v : List Q), x.length = v.length → Q.Eqv (pen y x v) (zq (Z.ofNat x.length) * (y * y) + sqSum v)
  | [], [], _ => by show Q.Eqv 0 (zq (Z.ofNat 0) * (y * y) + 0); unfold zq; generalize y = Y; pring
  | _ :: x, w :: v, h => by
    show Q.Eqv ((y * y + w * w) + pen y x v) (zq (Z.ofNat (x.length + 1)) * (y * y) + (w * w + sqSum v))
    refine Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (pen_eq y x v (Nat.succ.inj h))) ?_
    refine Q.eqv_trans' ?_ (Q.add_respects (Q.mul_respects (Q.eqv_symm' (zq_succ _)) (Q.eqv_refl' _)) (Q.eqv_refl' _))
    generalize zq (Z.ofNat x.length) = L; generalize sqSum v = S0; generalize y = Y; generalize w = W; pring

theorem penM_eq {D R : Q} {n : Nat} {v : List Q} (hv : v.length = n) :
    ∀ (K : List (List Z)) (lo hi X : List (List Q)) (u : List Q), InBox lo hi X → boxChk D R n K lo hi = true →
      u.length = X.length → Q.Eqv (penM u X v) (zq (Z.ofNat n) * sqSum u + zq (Z.ofNat X.length) * sqSum v)
  | [], [], [], [], [], _, _, _ => by show Q.Eqv 0 (_ * 0 + zq (Z.ofNat 0) * sqSum v); unfold zq; generalize Q.ofZ (Z.ofNat n) = A0; generalize sqSum v = B0; pring
  | [], [], [], [], _ :: _, _, _, h => nomatch h
  | [], [], [], _ :: _, _, hb, _, _ => hb.elim
  | [], [], _ :: _, _, _, _, h, _ => nomatch h
  | [], _ :: _, _, _, _, _, h, _ => nomatch h
  | _ :: _, [], _, _, _, _, h, _ => nomatch h
  | _ :: _, _ :: _, [], _, _, _, h, _ => nomatch h
  | _ :: _, _ :: _, _ :: _, [], _, hb, _, _ => hb.elim
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, h => nomatch h
  | k :: ks, l :: lo, h :: hi, x :: X, y :: u, hb, hc, hu => by
    have c1 := band hc
    have c2 := band c1.1
    have hk : k.length = n := Nat.eq_of_beq_eq_true c2.1
    have hx : x.length = v.length := by rw [inBoxRow_len l h x hb.1, boxRow_len k l h c2.2, hk, hv]
    have ih := penM_eq hv ks lo hi X u hb.2 c1.2 (Nat.succ.inj hu)
    show Q.Eqv (pen y x v + penM u X v) (zq (Z.ofNat n) * (y * y + sqSum u) + zq (Z.ofNat (X.length + 1)) * sqSum v)
    refine Q.eqv_trans' (Q.add_respects (pen_eq y x v hx) ih) ?_
    rw [hx, hv]
    refine Q.eqv_trans' ?_ (Q.add_respects (Q.eqv_refl' _) (Q.mul_respects (Q.eqv_symm' (zq_succ _)) (Q.eqv_refl' _)))
    generalize zq (Z.ofNat n) = N0; generalize zq (Z.ofNat X.length) = L; generalize sqSum v = S0; generalize sqSum u = S1
    generalize y = Y; pring

theorem inBox_len : ∀ (lo hi X : List (List Q)), InBox lo hi X → X.length = lo.length
  | [], [], [], _ => rfl
  | [], [], _ :: _, h => h.elim
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, [], h => h.elim
  | _ :: lo, _ :: hi, _ :: X, h => congrArg Nat.succ (inBox_len lo hi X h.2)

theorem boxChk_len {D R : Q} {n : Nat} : ∀ (K : List (List Z)) (lo hi : List (List Q)), boxChk D R n K lo hi = true →
    lo.length = K.length
  | [], [], [], _ => rfl
  | [], [], _ :: _, h => nomatch h
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | _ :: _, _ :: _, [], h => nomatch h
  | _ :: ks, _ :: lo, _ :: hi, h => congrArg Nat.succ (boxChk_len ks lo hi (band h).2)

/-- **The interval certificate.** -/
def certChk (n : Nat) (D R : Q) (d : Nat) (K : List (List Z)) (lo hi : List (List Q)) : Bool :=
  boxChk D R n K lo hi && Nat.beq K.length n && qltb' 0 D && qleb 0 R && qleb (zq (Z.ofNat n) * R) (zq (Z.ofNat d)) &&
    psdChk (n + 1) 1 (addAll (-Z.ofNat d) (unitsZ n) K)

/-- **Soundness of the interval PSD checker**: every rational matrix in the box is positive semidefinite on rational
  vectors of length `n`. -/
theorem box_psd {n : Nat} {D R : Q} {d : Nat} {K : List (List Z)} {lo hi : List (List Q)}
    (hc : certChk n D R d K lo hi = true) (X : List (List Q)) (hX : InBox lo hi X) (v : List Q) (hv : v.length = n) :
    Q.Le 0 (qfQA X v v) := by
  have c1 := band hc
  have c2 := band c1.1
  have c3 := band c2.1
  have c4 := band c3.1
  have c5 := band c4.1
  have hpsd := psd_sound _ 1 _ (zposb_sound rfl) c1.2 v
  have hD : Q.Lt 0 D := qltb'_sound c4.2
  have hR : Q.Le 0 R := qleb_sound c3.2
  have hnR : Q.Le (zq (Z.ofNat n) * R) (zq (Z.ofNat d)) := qleb_sound c2.2
  have hKn : K.length = n := Nat.eq_of_beq_eq_true c5.2
  have hXn : X.length = n := by rw [inBox_len lo hi X hX, boxChk_len K lo hi c5.1, hKn]
  -- `vᵀKv ≥ d‖v‖²`
  have e1 := addAll_qf (-Z.ofNat d) (unitsZ n) K v
  have e2 : Q.Eqv (sqTerms (unitsZ n) v) (sqSum v) := by rw [← hv]; exact sqTerms_units v
  have hK : Q.Le (zq (Z.ofNat d) * sqSum v) (qf K v) := by
    have h0 := Q.le_of_le_of_eqv hpsd (Q.eqv_trans' e1 (Q.add_respects (Q.eqv_refl' _) (Q.mul_respects (Q.eqv_refl' _) e2)))
    refine q_le_of_sub_nonneg (Q.le_of_le_of_eqv h0 ?_)
    show Q.Eqv (qf K v + Q.ofZ (-Z.ofNat d) * sqSum v) (qf K v - Q.ofZ (Z.ofNat d) * sqSum v)
    generalize qf K v = A0; generalize sqSum v = B0; generalize Z.ofNat d = D0; pring
  have mp := mat_pert (Q.le_of_lt hD) hR n v K lo hi X v hX c5.1
  have pe := penM_eq hv K lo hi X v hX c5.1 (by rw [hv, hXn])
  rw [hXn] at pe
  unfold qf at hK
  -- `2D·vᵀXv ≥ 2(d − nR)‖v‖² ≥ 0`
  have hpos : Q.Lt 0 (D + D) := Q.lt_of_le_of_lt (Q.le_of_eqv' (show Q.Eqv (0 : Q) (0 + 0) by pring))
    (Q.add_lt_add_of_lt_of_le hD (Q.le_of_lt hD))
  have hW := sqSum_nonneg v
  have hm : Q.Le 0 ((zq (Z.ofNat d) - zq (Z.ofNat n) * R) * sqSum v) := q_mul_nonneg (qi_sub_nonneg hnR) hW
  refine q_le_cancel hpos (Q.le_trans (Q.le_of_eqv' (show Q.Eqv ((D + D) * 0) 0 by generalize D = D0; pring)) ?_)
  have hb1 := Q.add_le_add (Q.add_le_add hK hK) (Q.le_refl (-(R * penM v X v)))
  have hb : Q.Le ((zq (Z.ofNat d) - zq (Z.ofNat n) * R) * sqSum v + (zq (Z.ofNat d) - zq (Z.ofNat n) * R) * sqSum v)
      (qfA K v v + qfA K v v - R * penM v X v) := by
    refine Q.le_of_eqv_of_le ?_ (Q.le_of_le_of_eqv hb1 ?_)
    · refine Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (Q.neg_respects (Q.mul_respects (Q.eqv_refl' R) pe))) ?_
      generalize zq (Z.ofNat d) = D0; generalize zq (Z.ofNat n) = N0; generalize sqSum v = S0; generalize R = R0; pring
    · generalize qfA K v v = A0; generalize R * penM v X v = B0; pring
  refine Q.le_trans (Q.add_nonneg hm hm) (Q.le_trans hb (Q.le_of_le_of_eqv mp ?_))
  generalize qfQA X v v = A0; generalize D = D0; pring

end Ram

end TDLean.PureReal
