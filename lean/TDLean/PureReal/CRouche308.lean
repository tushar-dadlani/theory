/-
  TDLean.PureReal.CRouche308 -- **H157: Rouché's theorem for rectangles, with no axioms at all** (the parts of
  `TDLean.Constructive.CxRouche`, with `int_close`, `wq_small` of `CxWindVal` and `R.le_of_add_le_add_r` of
  `CxRootBd`, the height-308 chain uses).

  * `C.int_close`: two winding values `2πin`, `2πik` closer than `1` have `n = k` (as integers of the tower,
    `Z.Eqv`), by the trichotomy of the tower's integers and `2π ≥ 4`.
  * **The homotopy** `Hₛ = G + s(F − G)` (`C.HoloR.hom`); its integrand moves by `|s − t| · C` (`C.hom_pt`); along
    `s_k = k/(J+1)` the winding number is constant (`C.rou_chain`).
  * **Rouché** (`C.rouche`): if `|F − G| + 1/(c+1) ≤ |G|` on `∂r` (`C.BdRou`), then `∮_{∂r} F'/F = ∮_{∂r} G'/G`.

  Guards: `TDLean/Audit/PureRealWave197.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CWindF308
import TDLean.PureReal.CFourier

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ### Integers close together are equal -/

theorem ofZ_eqv {a b : Z} (h : Z.Eqv a b) : Q.Eqv (Q.ofZ a) (Q.ofZ b) :=
  Q.le_antisymm (Q.ofZ_le (Z.le_of_eqv h)) (Q.ofZ_le (Z.le_of_eqv (Z.eqv_symm h)))

theorem wint_eqv {a b : Z} (h : Z.Eqv a b) : Eqv (c2pi * ofR (R.ofQ (Q.ofZ a))) (c2pi * ofR (R.ofQ (Q.ofZ b))) :=
  mul_respects (eqv_refl _) ⟨R.ofQ_eqv (ofZ_eqv h), R.eqv_refl _⟩

theorem one_le_sub_of_lt {n k : Z} (h : Z.Lt n k) : Q.Le 1 (Q.ofZ k + -Q.ofZ n) := by
  refine Q.le_of_le_of_eqv (Q.ofZ_le (q := k + -n) ?_) (Q.eqv_symm' (Q.ofZ_add _ _))
  show 1 + (k.n + n.p) ≤ (k.p + n.n) + 0
  rw [Nat.add_zero, Nat.add_comm 1, Nat.add_comm k.n]
  exact h

theorem twoPi_ge_four : R.Le (R.ofQ 4) R.twoPi :=
  R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const 4) (e2 := .add (.const 2) (.const 2)) (by decide +kernel)))
    (R.add_le_add R.two_le_piM R.two_le_piM)

theorem int_close_core {n k : Z} {X : C} (hX : R.Eqv X.im (R.twoPi * (R.ofQ (Q.ofZ n) + -R.ofQ (Q.ofZ k))))
    (h : R.Le (n1 X) (R.ofQ 1)) (hd : R.Le (R.ofQ 1) (R.abs (R.ofQ (Q.ofZ n) + -R.ofQ (Q.ofZ k)))) : False := by
  have h4 : R.Le (R.ofQ 4) (R.ofQ 1) := by
    refine R.le_trans ?_ (R.le_trans (abs_im_le X) h)
    refine R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const 4) (e2 := .mul (.const 4) (.const 1)) (by decide +kernel))) ?_
    refine R.le_trans (rmul_le2 twoPi_ge_four hd (R.le_trans (R.ofQ_le (by decide)) twoPi_ge_four) (R.ofQ_le (by decide))) ?_
    exact R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.mul_respects (R.abs_of_nonneg' two_pi_nonneg) (R.eqv_refl _)))
      (R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.abs_respects (R.eqv_symm hX))))
  exact absurd (R.le_of_ofQ_le h4) (by decide)

/-- **Integers close together are equal**: `‖2πin − 2πik‖ ≤ 1` gives `n = k`. -/
theorem int_close {n k : Z} (h : R.Le (n1 (c2pi * ofR (R.ofQ (Q.ofZ n)) + -(c2pi * ofR (R.ofQ (Q.ofZ k)))))
    (R.ofQ 1)) : Z.Eqv n k := by
  have hX : R.Eqv (c2pi * ofR (R.ofQ (Q.ofZ n)) + -(c2pi * ofR (R.ofQ (Q.ofZ k)))).im
      (R.twoPi * (R.ofQ (Q.ofZ n) + -R.ofQ (Q.ofZ k))) :=
    RE.eqvQ [R.twoPi, R.ofQ (Q.ofZ n), R.ofQ (Q.ofZ k)]
      (e1 := .add (.add (.mul (.const 0) (.const 0)) (.mul (.var 0) (.var 1)))
        (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.var 0) (.var 2)))))
      (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (by decide +kernel)
  cases Z.decLt n k with
  | isTrue hl =>
    refine absurd (int_close_core hX h ?_) id
    refine R.le_trans (R.ofQ_le (one_le_sub_of_lt hl)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (Q.ofZ k + -Q.ofZ n)) (e2 := .neg (.add (.const (Q.ofZ n)) (.neg (.const (Q.ofZ k)))))
      fun _ => (show Q.Eqv (Q.ofZ k + -Q.ofZ n) (-(Q.ofZ n + -Q.ofZ k)) by pring))) (R.le_trans (R.le_abs_self' _)
        (R.le_of_eqv (R.abs_neg_eqv _))))
  | isFalse hl =>
    cases Z.decLt k n with
    | isTrue hl' =>
      refine absurd (int_close_core hX h ?_) id
      refine R.le_trans (R.ofQ_le (one_le_sub_of_lt hl')) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .const (Q.ofZ n + -Q.ofZ k)) (e2 := .add (.const (Q.ofZ n)) (.neg (.const (Q.ofZ k))))
        fun _ => Q.eqv_refl' _)) (R.le_abs_self' _))
    | isFalse hl' => exact Z.le_antisymm (Z.le_of_not_lt hl') (Z.le_of_not_lt hl)

theorem wq_small {A N : Nat} (h : A ≤ N) : Q.Le (qn A * invSucc N) 1 :=
  Q.le_trans (Q.ofNat_mul_invSucc_le (m := 0) (Nat.le_succ_of_le (Nat.le_trans (Nat.le_of_eq (Nat.mul_one A)) h)))
    (by decide)

theorem R.le_of_add_le_add_r {X Y Z : R} (h : R.Le (X + Y) (Z + Y)) : R.Le X Z :=
  R.le_trans (R.le_of_eqv (RE.eqvQ [X, Y] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1)))
    (by decide +kernel))) (R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqvQ [Z, Y]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) (by decide +kernel))))

/-! ### The homotopy -/

def rh1L : CE := .add (.add (.var 0) (.mul (.var 2) (.add (.var 1) (.neg (.var 0)))))
  (.neg (.add (.var 0) (.mul (.var 3) (.add (.var 1) (.neg (.var 0))))))
def rh1R : CE := .mul (.add (.var 2) (.neg (.var 3))) (.add (.var 1) (.neg (.var 0)))

theorem rh1 (G F a b : C) : Eqv ((G + a * (F + -G)) + -(G + b * (F + -G))) ((a + -b) * (F + -G)) := by
  have e : Eqv (rh1L.toC [G, F, a, b]) (rh1R.toC [G, F, a, b]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem rh2 (P Q' K L : C) : Eqv (P * K + -(Q' * L)) ((P + -Q') * K + Q' * (K + -L)) := uci_alg P Q' K L

def rh0L : CE := .add (.var 0) (.mul (.ofQ 0) (.add (.var 1) (.neg (.var 0))))

theorem rh0 (G F : C) : Eqv (G + ofR (R.ofQ 0) * (F + -G)) G := by
  have e : Eqv (rh0L.toC [G, F]) ((CE.var 0).toC [G, F]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def rh1oL : CE := .add (.var 0) (.mul (.ofQ 1) (.add (.var 1) (.neg (.var 0))))

theorem rh1one (G F : C) : Eqv (G + ofR (R.ofQ 1) * (F + -G)) F := by
  have e : Eqv (rh1oL.toC [G, F]) ((CE.var 1).toC [G, F]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def rhrL : CE := .add (.add (.var 0) (.var 1)) (.neg (.var 1))

theorem rhrev (A B : C) : Eqv A ((A + B) + -B) := by
  have e : Eqv ((CE.var 0).toC [A, B]) (rhrL.toC [A, B]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem bd_sub {X Y : C} {BX BY : Nat} (hX : R.Le (n1 X) (R.ofQ (qn BX))) (hY : R.Le (n1 Y) (R.ofQ (qn BY))) :
    R.Le (n1 (X + -Y)) (R.ofQ (qn (BX + BY))) := bd_add hX (bd_neg hY)

theorem bh_alg (BX : Nat) : Q.Eqv (qn 1 * qn BX) (qn BX) := by pring

theorem bd_hom {A a X : C} {BA BX : Nat} (hA : R.Le (n1 A) (R.ofQ (qn BA))) (ha : R.Le (n1 a) (R.ofQ (qn 1)))
    (hX : R.Le (n1 X) (R.ofQ (qn BX))) : R.Le (n1 (A + a * X)) (R.ofQ (qn (BA + BX))) :=
  bd_add hA (R.le_trans (n1_mul_le_of ha hX) (R.ofQ_le (Q.le_of_eqv (bh_alg BX))))

/-- **The homotopy** `Hₛ = G + s(F − G)` for `|s| ≤ 1`. -/
def HoloR.hom {r : Rct} {F F' G G' : C → C} (hF : HoloR r F F') (hG : HoloR r G G') (s : Q)
    (hs : R.Le (n1 (ofR (R.ofQ s))) (R.ofQ (qn 1))) :
    HoloR r (fun z => G z + ofR (R.ofQ s) * (F z + -G z)) (fun z => G' z + ofR (R.ofQ s) * (F' z + -G' z)) :=
  ⟨_, _, _, hG.B + (hF.B + hG.B), hG.B' + (hF.B' + hG.B'),
    addD hG.der (cmulD (addD hF.der (negD hG.der)) (ofR (R.ofQ s)) hs),
    ucs_add hG.uF (ucs_mul (ucs_const r.In (ofR (R.ofQ s))) (ucs_add hF.uF (ucs_neg hG.uF)) (fun _ _ => hs)
      (fun z hz => bd_sub (hF.bF z hz) (hG.bF z hz))),
    ucs_add hG.uF' (ucs_mul (ucs_const r.In (ofR (R.ofQ s))) (ucs_add hF.uF' (ucs_neg hG.uF')) (fun _ _ => hs)
      (fun z hz => bd_sub (hF.bF' z hz) (hG.bF' z hz))),
    fun z hz => bd_hom (hG.bF z hz) hs (bd_sub (hF.bF z hz) (hG.bF z hz)),
    fun z hz => bd_hom (hG.bF' z hz) hs (bd_sub (hF.bF' z hz) (hG.bF' z hz)),
    fun e => add_respects (hG.eF e) (mul_respects (eqv_refl _) (add_respects (hF.eF e) (neg_respects (hG.eF e)))),
    fun e => add_respects (hG.eF' e) (mul_respects (eqv_refl _) (add_respects (hF.eF' e) (neg_respects (hG.eF' e))))⟩

section Hom
variable {r : Rct} {F F' G G' : C → C} (hF : HoloR r F F') (hG : HoloR r G G')

/-- The Lipschitz constant of the integrand in `s`. -/
abbrev hCst (m : Nat) : Nat :=
  (hF.B' + hG.B') * (2 * (hG.B + (hF.B + hG.B)) * (m * m)) +
    (hG.B' + (hF.B' + hG.B')) * (kL m (hG.B + (hF.B + hG.B)) * (hF.B + hG.B))

theorem hpt_alg (B1 B2 B3 B4 B5 : Nat) (x : Q) :
    Q.Eqv (x * qn B1 * qn B2 + qn B3 * (qn B4 * (x * qn B5)))
      (x * qn (B1 * B2 + B3 * (B4 * B5))) := by pring

/-- **The integrand moves by `|s − t| · C`.** -/
theorem hom_pt {s t : Q} (hs : R.Le (n1 (ofR (R.ofQ s))) (R.ofQ (qn 1))) (ht : R.Le (n1 (ofR (R.ofQ t))) (R.ofQ (qn 1)))
    (m : Nat) {z : C} (hz : r.In z) :
    R.Le (n1 (wF (fun z => G z + ofR (R.ofQ s) * (F z + -G z)) (fun z => G' z + ofR (R.ofQ s) * (F' z + -G' z)) m z +
        -wF (fun z => G z + ofR (R.ofQ t) * (F z + -G z)) (fun z => G' z + ofR (R.ofQ t) * (F' z + -G' z)) m z))
      (n1 (ofR (R.ofQ s) + -ofR (R.ofQ t)) * R.ofQ (qn (hCst hF hG m))) := by
  have hS := (hF.hom hG s hs).bF z hz
  have hT := (hF.hom hG t ht).bF z hz
  have hT' := (hF.hom hG t ht).bF' z hz
  have hδ := n1_nonneg (ofR (R.ofQ s) + -ofR (R.ofQ t))
  have hX := bd_sub (hF.bF z hz) (hG.bF z hz)
  have hX' := bd_sub (hF.bF' z hz) (hG.bF' z hz)
  have m1 : R.Le (n1 ((G' z + ofR (R.ofQ s) * (F' z + -G' z)) + -(G' z + ofR (R.ofQ t) * (F' z + -G' z))))
      (n1 (ofR (R.ofQ s) + -ofR (R.ofQ t)) * R.ofQ (qn (hF.B' + hG.B'))) :=
    R.le_trans (R.le_of_eqv (n1_respects (rh1 _ _ _ _))) (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_left' hδ hX'))
  have m2 : R.Le (n1 ((G z + ofR (R.ofQ s) * (F z + -G z)) + -(G z + ofR (R.ofQ t) * (F z + -G z))))
      (n1 (ofR (R.ofQ s) + -ofR (R.ofQ t)) * R.ofQ (qn (hF.B + hG.B))) :=
    R.le_trans (R.le_of_eqv (n1_respects (rh1 _ _ _ _))) (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_left' hδ hX))
  have k1 := kern_bd_box (m := m) (pbox_of_norm hS)
  have k2 := kern_lip 0 0 m (pbox_of_norm hS) (pbox_of_norm hT)
  refine R.le_trans (R.le_of_eqv (n1_respects (rh2 _ _ _ _))) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (n1_mul_le _ _) (rmul_le2 m1 k1 (R.mul_nonneg hδ (R.ofQ_le (Q.ofNat_nonneg _))) (n1_nonneg _)))
    (R.le_trans (n1_mul_le _ _) (rmul_le2 hT' (R.le_trans k2 (R.mul_le_mul_left' (R.ofQ_le (Q.ofNat_nonneg _)) m2))
      (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)))) (R.le_of_eqv ?_)))
  exact RE.eqv [n1 (ofR (R.ofQ s) + -ofR (R.ofQ t))]
    (e1 := .add (.mul (.mul (.var 0) (.const (qn (hF.B' + hG.B')))) (.const (qn (2 * (hG.B + (hF.B + hG.B)) * (m * m)))))
      (.mul (.const (qn (hG.B' + (hF.B' + hG.B')))) (.mul (.const (qn (kL m (hG.B + (hF.B + hG.B)))))
        (.mul (.var 0) (.const (qn (hF.B + hG.B)))))))
    (e2 := .mul (.var 0) (.const (qn (hCst hF hG m)))) fun v => hpt_alg _ _ _ _ _ (v 0)

end Hom

/-! ### The chain -/

/-- `|∮ F₁ − ∮ F₂| ≤ 4e · (perimeter)` from a pointwise bound `e`. -/
theorem rint_sub_le {r : Rct} {F1 F2 : C → C} {ω1 ω2 : Nat → Nat} (h1 : UCS r.In F1 ω1) (h2 : UCS r.In F2 ω2)
    {M : Nat} (hM : r.Bd M) {e : Q} (he : Q.Le 0 e) (hd : ∀ z, r.In z → R.Le (n1 (F1 z + -F2 z)) (R.ofQ e)) :
    R.Le (n1 (rint F1 r h1 hM + -rint F2 r h2 hM)) (R.ofQ (qn 4 * e * (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1)))) := by
  have hN := ucs_neg h2
  have hS := ucs_add h1 hN
  have e1 := rint_add h1 hN hS hM
  have e2 := rint_neg h2 hN hM
  exact R.le_of_eqv_of_le (n1_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_refl _) e2)))) (rint_bound hS hM he hd)

theorem rs_alg (C M J : Nat) :
    Q.Eqv (qn (16 * C * M) * invSucc J) (qn 4 * (invSucc J * qn C) * ((qn M + qn M) + (qn M + qn M))) := by pring

theorem rou_small {r : Rct} {M Cc J : Nat} (hM : r.Bd M) (hJ : 16 * Cc * M ≤ J) :
    Q.Le (qn 4 * (invSucc J * qn Cc) * (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1))) 1 := by
  have hx : Q.Le (Q.abs (r.x2 - r.x1)) (qn M + qn M) :=
    Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add hM.x2 (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_neg _)) hM.x1))
  have hy : Q.Le (Q.abs (r.y2 - r.y1)) (qn M + qn M) :=
    Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add hM.y2 (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_neg _)) hM.y1))
  have hC : Q.Le 0 (qn 4 * (invSucc J * qn Cc)) :=
    Q.mul_nonneg (Q.ofNat_nonneg _) (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.ofNat_nonneg _))
  have hP : Q.Le 0 (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1)) := Q.add_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _)
  exact Q.le_trans (Q.mul_le_mul hC (Q.le_refl _) hP (Q.add_le_add hx hy))
    (Q.le_of_eqv_of_le (rs_alg Cc M J) (wq_small hJ))

/-- The steps `s_k = k/(J+1)`. -/
abbrev sk (J k : Nat) : Q := qn k * invSucc J

theorem sk_le {J k : Nat} (hk : k ≤ J + 1) : R.Le (n1 (ofR (R.ofQ (sk J k)))) (R.ofQ (qn 1)) :=
  R.le_trans (R.le_of_eqv (n1_ofR _)) (R.le_trans (R.le_of_eqv (R.abs_of_nonneg' (R.ofQ_le
    (Q.mul_nonneg (Q.ofNat_nonneg k) (Q.invSucc_nonneg J))))) (R.ofQ_le (Q.le_trans
      (Q.ofNat_mul_invSucc_le (m := 0) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one k)) hk)) (by decide))))

theorem sks_alg (J k : Nat) : Q.Eqv (qn (k + 1) * invSucc J + -(qn k * invSucc J)) (invSucc J) := by pring

theorem sk_step (J k : Nat) :
    R.Le (n1 (ofR (R.ofQ (sk J (k + 1))) + -ofR (R.ofQ (sk J k)))) (R.ofQ (invSucc J)) := by
  have e : Eqv (ofR (R.ofQ (sk J (k + 1))) + -ofR (R.ofQ (sk J k))) (ofR (R.ofQ (invSucc J))) :=
    ⟨RE.eqv [] (e1 := .add (.const (sk J (k + 1))) (.neg (.const (sk J k)))) (e2 := .const (invSucc J))
      fun _ => sks_alg J k,
     RE.eqvQ [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) (by decide +kernel)⟩
  exact R.le_trans (R.le_of_eqv (n1_respects e)) (R.le_trans (R.le_of_eqv (n1_ofR _))
    (R.le_of_eqv (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg J)))))

/-- `|F − G| + δ ≤ |G|` on the four sides. -/
abbrev BdRou (r : Rct) (F G : C → C) (c : Nat) : Prop :=
  ∀ t : R, R.Le (n1 (F (hp r.y1 r.x1 r.x2 t) + -G (hp r.y1 r.x1 r.x2 t)) + R.ofQ (invSucc c)) (n1 (G (hp r.y1 r.x1 r.x2 t))) ∧
    R.Le (n1 (F (hp r.y2 r.x1 r.x2 t) + -G (hp r.y2 r.x1 r.x2 t)) + R.ofQ (invSucc c)) (n1 (G (hp r.y2 r.x1 r.x2 t))) ∧
    R.Le (n1 (F (vp r.x1 r.y1 r.y2 t) + -G (vp r.x1 r.y1 r.y2 t)) + R.ofQ (invSucc c)) (n1 (G (vp r.x1 r.y1 r.y2 t))) ∧
    R.Le (n1 (F (vp r.x2 r.y1 r.y2 t) + -G (vp r.x2 r.y1 r.y2 t)) + R.ofQ (invSucc c)) (n1 (G (vp r.x2 r.y1 r.y2 t)))

/-- Along the homotopy, `|Hₛ| ≥ |G| − |F − G| ≥ δ`. -/
theorem low_hom {Fx Gx : C} {c : Nat} {a : C} (ha : R.Le (n1 a) (R.ofQ (qn 1)))
    (h : R.Le (n1 (Fx + -Gx) + R.ofQ (invSucc c)) (n1 Gx)) :
    R.Le (R.ofQ (invSucc c)) (n1 (Gx + a * (Fx + -Gx))) := by
  have k1 : R.Le (n1 (a * (Fx + -Gx))) (n1 (Fx + -Gx)) :=
    R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 ha (R.le_refl _) (R.ofQ_le (Q.ofNat_nonneg 1)) (n1_nonneg _))
      (R.le_of_eqv (RE.eqvQ [n1 (Fx + -Gx)] (e1 := .mul (.const (qn 1)) (.var 0)) (e2 := .var 0) (by decide +kernel))))
  have k2 : R.Le (n1 Gx) (n1 (Gx + a * (Fx + -Gx)) + n1 (Fx + -Gx)) :=
    R.le_trans (R.le_of_eqv (n1_respects (rhrev Gx (a * (Fx + -Gx))))) (R.le_trans (n1_add_le _ _)
      (R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv (n1_neg _)) k1)))
  refine R.le_of_add_le_add_r (Y := n1 (Fx + -Gx)) (R.le_trans (R.le_of_eqv (RE.eqvQ [n1 (Fx + -Gx), R.ofQ (invSucc c)]
    (e1 := .add (.var 1) (.var 0)) (e2 := .add (.var 0) (.var 1)) (by decide +kernel))) (R.le_trans h k2))

theorem hom_low {r : Rct} {F G : C → C} {c : Nat} (hR : BdRou r F G c) {s : Q}
    (hs : R.Le (n1 (ofR (R.ofQ s))) (R.ofQ (qn 1))) : BdLowF r (fun z => G z + ofR (R.ofQ s) * (F z + -G z)) c :=
  fun t => ⟨low_hom hs (hR t).1, low_hom hs (hR t).2.1, low_hom hs (hR t).2.2.1, low_hom hs (hR t).2.2.2⟩

section Ch
variable {r : Rct} {F F' G G' : C → C} (hF : HoloR r F F') (hG : HoloR r G G') {c E' M J : Nat}
  (hE : 2 * (2 * c + 1) + 1 ≤ E') (hM : r.Bd M) (hM1 : 1 ≤ M) (hR : BdRou r F G c)
  (hJ : 16 * hCst hF hG (E' + 1) * M ≤ J)
include hE hM1 hR hJ

/-- **Along the homotopy the winding number is constant.** -/
theorem rou_chain : ∀ k (hk : k ≤ J + 1), ∃ n : Z,
    Eqv (windI (hF.hom hG (sk J k) (sk_le hk)) (E' + 1) hM) (c2pi * ofR (R.ofQ (Q.ofZ n))) ∧
    Eqv (windI (hF.hom hG (sk J 0) (sk_le (Nat.zero_le _))) (E' + 1) hM) (c2pi * ofR (R.ofQ (Q.ofZ n)))
  | 0, hk => by
    obtain ⟨n, hn⟩ := windI_int (hF.hom hG (sk J 0) (sk_le hk)) hE hM hM1 (hom_low hR (sk_le hk))
    exact ⟨n, hn, hn⟩
  | k + 1, hk => by
    obtain ⟨n, hn, h0⟩ := rou_chain k (Nat.le_of_succ_le hk)
    obtain ⟨n', hn'⟩ := windI_int (hF.hom hG (sk J (k + 1)) (sk_le hk)) hE hM hM1 (hom_low hR (sk_le hk))
    have hl := R.le_trans (rint_sub_le ((hF.hom hG (sk J (k + 1)) (sk_le hk)).ucs (E' + 1)).2
      ((hF.hom hG (sk J k) (sk_le (Nat.le_of_succ_le hk))).ucs (E' + 1)).2 hM
      (Q.mul_nonneg (Q.invSucc_nonneg J) (Q.ofNat_nonneg _)) fun z hz =>
        R.le_trans (hom_pt hF hG (sk_le hk) (sk_le (Nat.le_of_succ_le hk)) (E' + 1) hz)
          (R.le_trans (rmul_le2 (sk_step J k) (R.le_refl _) (R.ofQ_le (Q.invSucc_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _)))
            (R.le_of_eqv (R.ofQ_mulE _ _))))
      (R.ofQ_le (rou_small hM hJ))
    have e := int_close (R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm hn') (neg_respects (eqv_symm hn)))) hl)
    exact ⟨n', hn', eqv_trans h0 (wint_eqv (Z.eqv_symm e))⟩

end Ch

theorem me_one (E : Nat) : Q.Eqv (qn (E + 1) * invSucc E) 1 := by pring
theorem sk0_alg (J : Nat) : Q.Eqv (qn 0 * invSucc J) 0 := by pring

/-- **Rouché's theorem**: if `|F − G| + 1/(c+1) ≤ |G|` on `∂r`, then `∮_{∂r} F'/F = ∮_{∂r} G'/G`. -/
theorem rouche {r : Rct} {F F' G G' : C → C} (hF : HoloR r F F') (hG : HoloR r G G') {c E' M : Nat}
    (hE : 2 * (2 * c + 1) + 1 ≤ E') (hM : r.Bd M) (hM1 : 1 ≤ M) (hR : BdRou r F G c) :
    Eqv (windI hF (E' + 1) hM) (windI hG (E' + 1) hM) := by
  obtain ⟨n, hn, h0⟩ := rou_chain hF hG (J := 16 * hCst hF hG (E' + 1) * M) hE hM hM1 hR (Nat.le_refl _) _ (Nat.le_refl _)
  have one : Eqv (ofR (R.ofQ (sk (16 * hCst hF hG (E' + 1) * M) (16 * hCst hF hG (E' + 1) * M + 1)))) (ofR (R.ofQ 1)) :=
    ⟨R.ofQ_eqv (me_one _), R.eqv_refl _⟩
  have zero : Eqv (ofR (R.ofQ (sk (16 * hCst hF hG (E' + 1) * M) 0))) (ofR (R.ofQ 0)) :=
    ⟨R.ofQ_eqv (sk0_alg _), R.eqv_refl _⟩
  have eF := rint_congr ((hF.hom hG _ (sk_le (Nat.le_refl _))).ucs (E' + 1)).2 (hF.ucs (E' + 1)).2 hM hM fun z _ =>
    mul_respects (eqv_trans (add_respects (eqv_refl _) (mul_respects one (eqv_refl _))) (rh1one _ _))
      (kern_respects 0 0 _ (eqv_trans (add_respects (eqv_refl _) (mul_respects one (eqv_refl _))) (rh1one _ _)))
  have eG := rint_congr ((hF.hom hG _ (sk_le (Nat.zero_le _))).ucs (E' + 1)).2 (hG.ucs (E' + 1)).2 hM hM fun z _ =>
    mul_respects (eqv_trans (add_respects (eqv_refl _) (mul_respects zero (eqv_refl _))) (rh0 _ _))
      (kern_respects 0 0 _ (eqv_trans (add_respects (eqv_refl _) (mul_respects zero (eqv_refl _))) (rh0 _ _)))
  exact eqv_trans (eqv_symm eF) (eqv_trans hn (eqv_trans (eqv_symm h0) eG))

end C

end TDLean.PureReal
