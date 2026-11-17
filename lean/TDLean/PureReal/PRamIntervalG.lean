/-
  TDLean.PureReal.PRamIntervalG -- **H475: the interval PSD checker with per-entry radii (Gershgorin form), with no
  axioms at all** (move 10 of `docs/rh_status.md`: the Weil Gram entries have very different widths).

  Certificate (`Ram.certG`): a scale `D > 0`, an integer centre `K`, an integer radius matrix `ρ` (symmetric,
  entries `≥ 0`) and an integer margin `d` with
  * `D·lo_ij ≥ K_ij − ρ_ij` and `D·hi_ij ≤ K_ij + ρ_ij` (rows of length `n`),
  * every row sum `Σ_j ρ_ij ≤ d` (Gershgorin), and
  * `K − d·I` positive semidefinite (`Ram.psdChk`).
  **`Ram.boxG_psd`**: every rational matrix in the box is PSD on rational vectors; **`Ram.boxG_psd_real`**: every real
  matrix in the box (`Ram.InBoxR`) is PSD on rational vectors. The bound: `Σ ρ_ij(v_i² + v_j²) = 2 Σᵢ vᵢ² Σⱼ ρ_ij`
  (symmetry of `ρ`) `≤ 2d‖v‖²`.

  Guards: `TDLean/Audit/PureRealWave575.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PRamIntervalR

set_option autoImplicit false

namespace TDLean.PureReal

namespace Ram

/-- One row: `D·lo ≥ k − ρ`, `D·hi ≤ k + ρ`, `ρ ≥ 0`. -/
def boxRowG (D : Q) : List Z → List Z → List Q → List Q → Bool
  | [], [], [], [] => true
  | k :: ks, r :: rs, l :: lo, h :: hi =>
    Nat.ble r.n r.p && qleb (zq k - zq r) (D * l) && qleb (D * h) (zq k + zq r) && boxRowG D ks rs lo hi
  | [], [], [], _ :: _ => false
  | [], [], _ :: _, _ => false
  | [], _ :: _, _, _ => false
  | _ :: _, [], _, _ => false
  | _ :: _, _ :: _, [], _ => false
  | _ :: _, _ :: _, _ :: _, [] => false

/-- `Σ_j ρ_j (y² + v_j²)`. -/
def penG (y : Q) : List Z → List Q → Q
  | [], _ => 0
  | _ :: _, [] => 0
  | r :: rs, w :: v => zq r * (y * y + w * w) + penG y rs v

theorem zq_nonneg_of {r : Z} (h : Nat.ble r.n r.p = true) : Q.Le 0 (zq r) := by
  have h1 : r.n ≤ r.p := Nat.le_of_ble_eq_true h
  have h2 : Z.Le 0 r := by show 0 + r.n ≤ r.p + 0; rw [Nat.zero_add, Nat.add_zero]; exact h1
  exact Z.mul_le_mul_nonneg_right h2 (Z.le_of_lt' Z.one_pos)

theorem row_pertG {D : Q} (hD : Q.Le 0 D) (y : Q) :
    ∀ (k rs : List Z) (lo hi x v : List Q), InBoxRow lo hi x → boxRowG D k rs lo hi = true →
      Q.Le (y * dot k v + y * dot k v - penG y rs v) (y * (D * inner x v) + y * (D * inner x v))
  | [], [], [], [], [], v, _, _ => by
    show Q.Le (y * dot [] v + y * dot [] v - penG y [] v) (y * (D * 0) + y * (D * 0))
    exact Q.le_of_eqv' (show Q.Eqv (y * 0 + y * 0 - 0) (y * (D * 0) + y * (D * 0)) by
      generalize y = Y; generalize D = D0; pring)
  | [], [], [], [], _ :: _, _, hb, _ => hb.elim
  | [], [], [], _ :: _, _, _, _, h => nomatch h
  | [], [], _ :: _, _, _, _, _, h => nomatch h
  | [], _ :: _, _, _, _, _, _, h => nomatch h
  | _ :: _, [], _, _, _, _, _, h => nomatch h
  | _ :: _, _ :: _, [], _, _, _, _, h => nomatch h
  | _ :: _, _ :: _, _ :: _, [], _, _, _, h => nomatch h
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, hb, _ => hb.elim
  | k :: ks, r :: rs, l :: lo, h :: hi, x :: xs, [], _, _ => by
    show Q.Le (y * dot (k :: ks) [] + y * dot (k :: ks) [] - 0) (y * (D * 0) + y * (D * 0))
    exact Q.le_of_eqv' (show Q.Eqv (y * 0 + y * 0 - 0) (y * (D * 0) + y * (D * 0)) by
      generalize y = Y; generalize D = D0; pring)
  | k :: ks, r :: rs, l :: lo, h :: hi, x :: xs, w :: v, hb, hc => by
    have c1 := band hc
    have c2 := band c1.1
    have c3 := band c2.1
    have hl : Q.Le (zq k - zq r) (D * x) := Q.le_trans (qleb_sound c3.2) (mulL hD hb.1)
    have hh : Q.Le (D * x) (zq k + zq r) := Q.le_trans (mulL hD hb.2.1) (qleb_sound c2.2)
    have tp := term_pert (y := y) (w := w) (zq_nonneg_of c3.1) hl hh
    have ih := row_pertG hD y ks rs lo hi xs v hb.2.2 c1.2
    show Q.Le (y * (zq k * w + dot ks v) + y * (zq k * w + dot ks v) - (zq r * (y * y + w * w) + penG y rs v))
      (y * (D * (x * w + inner xs v)) + y * (D * (x * w + inner xs v)))
    refine Q.le_of_eqv_of_le ?_ (Q.le_of_le_of_eqv (Q.add_le_add tp ih) ?_)
    · generalize zq k = K0; generalize dot ks v = A0; generalize penG y rs v = P0; generalize y = Y; generalize w = W
      generalize zq r = R0; pring
    · generalize inner xs v = A0; generalize y = Y; generalize w = W; generalize D = D0; generalize x = X0; pring

def boxChkG (D : Q) (n : Nat) : List (List Z) → List (List Z) → List (List Q) → List (List Q) → Bool
  | [], [], [], [] => true
  | k :: ks, r :: rs, l :: lo, h :: hi =>
    Nat.beq k.length n && Nat.beq r.length n && boxRowG D k r l h && boxChkG D n ks rs lo hi
  | [], [], [], _ :: _ => false
  | [], [], _ :: _, _ => false
  | [], _ :: _, _, _ => false
  | _ :: _, [], _, _ => false
  | _ :: _, _ :: _, [], _ => false
  | _ :: _, _ :: _, _ :: _, [] => false

/-- `Σᵢ penG(uᵢ, ρᵢ, v)`. -/
def penMG : List Q → List (List Z) → List Q → Q
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | y :: u, r :: rs, v => penG y r v + penMG u rs v

theorem mat_pertG {D : Q} (hD : Q.Le 0 D) (n : Nat) (v : List Q) :
    ∀ (K Rs : List (List Z)) (lo hi X : List (List Q)) (u : List Q), InBox lo hi X → boxChkG D n K Rs lo hi = true →
      Q.Le (qfA K v u + qfA K v u - penMG u Rs v) (D * qfQA X v u + D * qfQA X v u)
  | [], [], [], [], X, u, hb, _ => by
    match X, hb with
    | [], _ =>
      show Q.Le (qfA [] v u + qfA [] v u - penMG u [] v) (D * qfQA [] v u + D * qfQA [] v u)
      have e1 : Q.Eqv (qfA [] v u) 0 := Q.eqv_refl' _
      have e2 : Q.Eqv (penMG u [] v) 0 := by cases u <;> exact Q.eqv_refl' _
      have e3 : Q.Eqv (qfQA [] v u) 0 := Q.eqv_refl' _
      refine Q.le_of_eqv' (Q.eqv_trans' (Q.sub_respects (Q.add_respects e1 e1) e2) ?_)
      refine Q.eqv_trans' ?_ (Q.add_respects (Q.mul_respects (Q.eqv_refl' D) (Q.eqv_symm' e3))
        (Q.mul_respects (Q.eqv_refl' D) (Q.eqv_symm' e3)))
      generalize D = D0; pring
  | k :: ks, r :: rs, l :: lo, h :: hi, X, u, hb, hc => by
    match X, u, hb with
    | x :: X, [], _ =>
      show Q.Le (0 + 0 - 0) (D * 0 + D * 0)
      exact Q.le_of_eqv' (by generalize D = D0; pring)
    | x :: X, y :: u, hb =>
      have c1 := band hc
      have c2 := band c1.1
      have hr := row_pertG hD y k r l h x v hb.1 c2.2
      have ih := mat_pertG hD n v ks rs lo hi X u hb.2 c1.2
      show Q.Le (y * dot k v + qfA ks v u + (y * dot k v + qfA ks v u) - (penG y r v + penMG u rs v))
        (D * (y * inner x v + qfQA X v u) + D * (y * inner x v + qfQA X v u))
      refine Q.le_of_eqv_of_le ?_ (Q.le_of_le_of_eqv (Q.add_le_add hr ih) ?_)
      · generalize y * dot k v = A0; generalize qfA ks v u = B0; generalize penG y r v = C0
        generalize penMG u rs v = E0; pring
      · generalize inner x v = A0; generalize qfQA X v u = B0; generalize y = Y; generalize D = D0; pring
  | [], [], [], _ :: _, _, _, _, h => nomatch h
  | [], [], _ :: _, _, _, _, _, h => nomatch h
  | [], _ :: _, _, _, _, _, _, h => nomatch h
  | _ :: _, [], _, _, _, _, _, h => nomatch h
  | _ :: _, _ :: _, [], _, _, _, _, h => nomatch h
  | _ :: _, _ :: _, _ :: _, [], _, _, _, h => nomatch h

/-- `v ↦ (v_j²)_j`. -/
def sqV : List Q → List Q
  | [] => []
  | w :: v => w * w :: sqV v

theorem penG_eq (y : Q) : ∀ (r : List Z) (v : List Q),
    Q.Eqv (penG y r v) (y * y * dot r (onesQ v.length) + dot r (sqV v))
  | [], v => by show Q.Eqv 0 (y * y * 0 + 0); generalize y = Y; pring
  | _ :: _, [] => by show Q.Eqv 0 (y * y * 0 + 0); generalize y = Y; pring
  | r :: rs, w :: v => by
    show Q.Eqv (zq r * (y * y + w * w) + penG y rs v)
      (y * y * (zq r * 1 + dot rs (onesQ v.length)) + (zq r * (w * w) + dot rs (sqV v)))
    refine Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (penG_eq y rs v)) ?_
    generalize zq r = R0; generalize dot rs (onesQ v.length) = A0; generalize dot rs (sqV v) = B0
    generalize y = Y; generalize w = W; pring

theorem penMG_eq (v : List Q) : ∀ (u : List Q) (Rs : List (List Z)),
    Q.Eqv (penMG u Rs v) (qfA Rs (onesQ v.length) (sqV u) + qfA Rs (sqV v) (onesQ u.length))
  | [], Rs => by
    show Q.Eqv 0 (qfA Rs (onesQ v.length) [] + qfA Rs (sqV v) [])
    refine Q.eqv_symm' (Q.eqv_trans' (Q.add_respects (qfA_nil_u _ _) (qfA_nil_u _ _)) (by pring))
  | _ :: _, [] => by show Q.Eqv 0 (0 + 0); pring
  | y :: u, r :: rs => by
    show Q.Eqv (penG y r v + penMG u rs v)
      ((y * y * dot r (onesQ v.length) + qfA rs (onesQ v.length) (sqV u)) + (1 * dot r (sqV v) + qfA rs (sqV v) (onesQ u.length)))
    refine Q.eqv_trans' (Q.add_respects (penG_eq y r v) (penMG_eq v u rs)) ?_
    generalize y * y * dot r (onesQ v.length) = A0; generalize dot r (sqV v) = B0
    generalize qfA rs (onesQ v.length) (sqV u) = C0; generalize qfA rs (sqV v) (onesQ u.length) = E0; pring

/-- Every row of `ρ` has length `n` and sum `≤ d`. -/
def rowSumsLe (n d : Nat) : List (List Z) → Bool
  | [] => true
  | r :: rs => Nat.beq r.length n && qleb (zq (zsum r)) (zq (Z.ofNat d)) && rowSumsLe n d rs

theorem sqV_sum : ∀ v : List Q, Q.Eqv (sumQ (sqV v)) (sqSum v)
  | [] => Q.eqv_refl' _
  | _ :: v => Q.add_respects (Q.eqv_refl' _) (sqV_sum v)

theorem gersh {n d : Nat} : ∀ (Rs : List (List Z)) (u : List Q), rowSumsLe n d Rs = true →
    Q.Le (qfA Rs (onesQ n) (sqV u)) (zq (Z.ofNat d) * sqSum u)
  | [], u, _ => by
    refine Q.le_of_eqv_of_le (Q.eqv_symm' (qfA_nil_u' u)) (q_mul_nonneg (Q.ofNat_nonneg d) (sqSum_nonneg u))
  | _ :: _, [], _ => Q.le_of_eqv' (show Q.Eqv 0 (zq (Z.ofNat d) * 0) by generalize zq (Z.ofNat d) = D0; pring)
  | r :: rs, y :: u, h => by
    have c1 := band h
    have c2 := band c1.1
    have hl : r.length = n := Nat.eq_of_beq_eq_true c2.1
    have hr : Q.Le (dot r (onesQ n)) (zq (Z.ofNat d)) := by
      rw [← hl]; exact Q.le_of_eqv_of_le (Q.eqv_symm' (dotZ_onesQ r)) (qleb_sound c2.2)
    have ih := gersh rs u c1.2
    show Q.Le (y * y * dot r (onesQ n) + qfA rs (onesQ n) (sqV u)) (zq (Z.ofNat d) * (y * y + sqSum u))
    refine Q.le_trans (Q.add_le_add (mulL (q_sq_nonneg y) hr) ih) (Q.le_of_eqv' ?_)
    generalize zq (Z.ofNat d) = D0; generalize y * y = Y2; generalize sqSum u = S0; pring
where
  qfA_nil_u' (u : List Q) : Q.Eqv (qfA [] (onesQ n) (sqV u)) 0 := Q.eqv_refl' _

theorem boxChkG_len {D : Q} {n : Nat} : ∀ (K Rs : List (List Z)) (lo hi : List (List Q)), boxChkG D n K Rs lo hi = true →
    lo.length = K.length
  | [], [], [], [], _ => rfl
  | _ :: ks, _ :: rs, _ :: lo, _ :: hi, h => congrArg Nat.succ (boxChkG_len ks rs lo hi (band h).2)
  | [], [], [], _ :: _, h => nomatch h
  | [], [], _ :: _, _, h => nomatch h
  | [], _ :: _, _, _, h => nomatch h
  | _ :: _, [], _, _, h => nomatch h
  | _ :: _, _ :: _, [], _, h => nomatch h
  | _ :: _, _ :: _, _ :: _, [], h => nomatch h

theorem sqV_len : ∀ v : List Q, (sqV v).length = v.length
  | [] => rfl
  | _ :: v => congrArg Nat.succ (sqV_len v)

/-- **The Gershgorin interval certificate.** -/
def certG (n : Nat) (D : Q) (d : Nat) (K Rs : List (List Z)) (lo hi : List (List Q)) : Bool :=
  boxChkG D n K Rs lo hi && Nat.beq K.length n && qltb' 0 D && matEqb Rs (transp Rs) && rowSumsLe n d Rs &&
    psdChk (n + 1) 1 (addAll (-Z.ofNat d) (unitsZ n) K)

/-- **Soundness**: every rational matrix in the box is PSD on rational vectors of length `n`. -/
theorem boxG_psd {n : Nat} {D : Q} {d : Nat} {K Rs : List (List Z)} {lo hi : List (List Q)}
    (hc : certG n D d K Rs lo hi = true) (X : List (List Q)) (hX : InBox lo hi X) (v : List Q) (hv : v.length = n) :
    Q.Le 0 (qfQA X v v) := by
  have c1 := band hc
  have c2 := band c1.1
  have c3 := band c2.1
  have c4 := band c3.1
  have c5 := band c4.1
  have hpsd := psd_sound _ 1 _ (zposb_sound rfl) c1.2 v
  have hD : Q.Lt 0 D := qltb'_sound c4.2
  have e1 := addAll_qf (-Z.ofNat d) (unitsZ n) K v
  have e2 : Q.Eqv (sqTerms (unitsZ n) v) (sqSum v) := by rw [← hv]; exact sqTerms_units v
  have hK : Q.Le (zq (Z.ofNat d) * sqSum v) (qf K v) := by
    have h0 := Q.le_of_le_of_eqv hpsd (Q.eqv_trans' e1 (Q.add_respects (Q.eqv_refl' _) (Q.mul_respects (Q.eqv_refl' _) e2)))
    refine q_le_of_sub_nonneg (Q.le_of_le_of_eqv h0 ?_)
    show Q.Eqv (qf K v + Q.ofZ (-Z.ofNat d) * sqSum v) (qf K v - Q.ofZ (Z.ofNat d) * sqSum v)
    generalize qf K v = A0; generalize sqSum v = B0; generalize Z.ofNat d = D0; pring
  unfold qf at hK
  have mp := mat_pertG (Q.le_of_lt hD) n v K Rs lo hi X v hX c5.1
  -- the penalty: `penMG = 2 Σᵢ vᵢ² Σⱼ ρᵢⱼ ≤ 2d‖v‖²`
  have pe := penMG_eq v v Rs
  have sym : Q.Eqv (qfA Rs (sqV v) (onesQ v.length)) (qfA Rs (onesQ v.length) (sqV v)) :=
    Q.eqv_trans' (matEqb_sound Rs (transp Rs) c3.2 _ _) (qfA_transp Rs _ _)
  have gb := gersh (n := n) Rs v c2.2
  rw [hv] at pe sym
  have hP : Q.Le (penMG v Rs v) (zq (Z.ofNat d) * sqSum v + zq (Z.ofNat d) * sqSum v) :=
    Q.le_of_eqv_of_le (Q.eqv_symm' (Q.eqv_trans' pe (Q.add_respects (Q.eqv_refl' _) sym))) (Q.add_le_add gb gb)
  have hpos : Q.Lt 0 (D + D) := Q.lt_of_le_of_lt (Q.le_of_eqv' (show Q.Eqv (0 : Q) (0 + 0) by pring))
    (Q.add_lt_add_of_lt_of_le hD (Q.le_of_lt hD))
  refine q_le_cancel hpos (Q.le_trans (Q.le_of_eqv' (show Q.Eqv ((D + D) * 0) 0 by generalize D = D0; pring)) ?_)
  have h1 := Q.add_le_add (Q.add_le_add hK hK) (nl hP)
  refine Q.le_trans (Q.le_of_eqv_of_le ?_ h1) (Q.le_of_le_of_eqv mp ?_)
  · generalize zq (Z.ofNat d) * sqSum v = A0; pring
  · generalize qfQA X v v = A0; generalize D = D0; pring
where
  nl {a b : Q} (h : Q.Le a b) : Q.Le (-b) (-a) := by
    have := Q.add_le_add h (Q.le_refl (-a + -b))
    exact Q.le_of_eqv_of_le (by generalize a = A0; generalize b = B0; pring)
      (Q.le_of_le_of_eqv this (by generalize a = A0; generalize b = B0; pring))

/-- **Soundness for real matrices** (rational vectors). -/
theorem boxG_psd_real {n : Nat} {D : Q} {d : Nat} {K Rs : List (List Z)} {lo hi : List (List Q)}
    (hc : certG n D d K Rs lo hi = true) (X : List (List R)) (hX : InBoxR lo hi X) (v : List Q) (hv : v.length = n) :
    R.Le (R.ofQ 0) (qfRA X v v) :=
  R.le_trans (R.ofQ_le (boxG_psd hc _ (selM_box v lo hi X v hX) v hv)) (mat_real v lo hi X v hX)

end Ram

end TDLean.PureReal
