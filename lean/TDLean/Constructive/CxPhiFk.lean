/-
  TDLean.Constructive.CxPhiFk -- **W980: the slope checker on the fixed-point layer, with an optional prime cosine**
  (move 11).

  Generation 4 of the dual-certificate checker: the second-order slope checker of W965 (`Cx.psChkI`), every slope form now
  carried by integer mantissas at the scale `2^P` (`Cx.FkQ`, W979), and the weight extended by one prime cosine
  `−κ·cos(ℓu)` (`κ`, `ℓ` real, given by rational enclosures; `ℓ` replaced by a rational frequency `ℓ_L` of a second trig
  channel with the Lipschitz error `κ_H·(ℓ_H − ℓ_L)·x₁`). The atom data must have denominators `2^P` (`Cx.fkDX`, `Cx.fkDY`,
  checked once per certificate):
  * list sums **`Cx.fk_xs`** (exponential atoms), **`Cx.fk_ys`** (oscillatory pairs), **`Cx.fk_ws`** (near Weierstrass terms),
    the pole factor **`Cx.fk_pole`**;
  * the trig channels **`Cx.fk_trig`** and the assembly **`Cx.fk_comb`**;
  * **`Cx.fk_int`**: `ε ≤ pzR(u) − κ·cos(ℓu)` on `[x₀, x₁]` from one evaluation of `Cx.fkChkI`; blocks, chains and the cover of
    `ℝ` (**`Cx.fk_all`**).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFixPt

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Denominators `2^P` -/

def fkDen (P : Nat) (q : Q) : Bool := Nat.beq q.den (2 ^ P)

theorem fk_den {P : Nat} {q : Q} (h : fkDen P q = true) : Q.Eqv q (fkq P q.num) := by
  have e : q.den = 2 ^ P := Nat.eq_of_beq_eq_true h
  show q.num * ((2 ^ P : Nat) : Int) = q.num * (q.den : Int)
  rw [e]

theorem fk_denR {P : Nat} {q : Q} (h : fkDen P q = true) : R.Eqv (R.ofQ q) (R.ofQ (fkq P q.num)) :=
  RE.eqv [] (e1 := .const q) (e2 := .const (fkq P q.num)) fun v => fk_den h

/-- The exponential atoms have denominators `2^P` and `m²py² ≥ 1`. -/
def fkDX (P : Nat) : List WbX → Bool
  | [] => true
  | e :: L => fkDen P e.py && (fkDen P e.c && (decide (Q.Le (invSucc 0) (mq ((e.E + 1) * (e.E + 1)) * (e.py * e.py))) && fkDX P L))

/-- The pairs have denominators `2^P`. -/
def fkDY (P : Nat) : List WbY → Bool
  | [] => true
  | e :: Y => fkDen P e.om && (fkDen P e.py && (fkDen P e.c && fkDY P Y))

theorem fk_sqpos {py : Q} {m : Nat} (hm : Q.Le (invSucc 0) (mq (m * m) * (py * py))) : 0 < py.num * py.num := by
  have h := ps_py2 hm
  unfold Q.Lt at h
  simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.zero_mul, Int.natCast_mul,
    Int.natCast_one, Int.mul_one] at h
  exact h

/-! ## The kernel factors of the weight in the form of `Cx.fk_w` -/

theorem fk_hw {w : R → R} {px py : Q} {P : Nat} {pm p2 : Int}
    (hd : ∀ u : R, R.Eqv (w u * ((u + -R.ofQ px) * (u + -R.ofQ px) + R.ofQ py * R.ofQ py)) (R.ofQ 1))
    (hp : Q.Eqv px (fkq P pm)) (hq : Q.Eqv (py * py) (fkq (P + P) p2)) (u : R) :
    R.Eqv (w u * ((u + -R.ofQ (fkq P pm)) * (u + -R.ofQ (fkq P pm)) + R.ofQ (fkq (P + P) p2))) (R.ofQ 1) := by
  have ep : R.Eqv (R.ofQ px) (R.ofQ (fkq P pm)) := RE.eqv [] (e1 := .const px) (e2 := .const (fkq P pm)) fun v => hp
  have eq : R.Eqv (R.ofQ py * R.ofQ py) (R.ofQ (fkq (P + P) p2)) :=
    R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (RE.eqv [] (e1 := .const (py * py)) (e2 := .const (fkq (P + P) p2)) fun v => hq)
  have es : R.Eqv (u + -R.ofQ px) (u + -R.ofQ (fkq P pm)) := R.add_respects (R.eqv_refl _) (R.neg_respects ep)
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.add_respects (R.mul_respects es es) eq))) (hd u)

theorem fk_hw0 {w : R → R} {py : Q} {P : Nat} {p2 : Int} (hd : ∀ u : R, R.Eqv (w u * (u * u + R.ofQ (py * py))) (R.ofQ 1))
    (hq : Q.Eqv (py * py) (fkq (P + P) p2)) (u : R) :
    R.Eqv (w u * ((u + -R.ofQ (fkq P 0)) * (u + -R.ofQ (fkq P 0)) + R.ofQ (fkq (P + P) p2))) (R.ofQ 1) := by
  have e0 : R.Eqv (u + -R.ofQ (fkq P 0)) u := RE.eqv [u] (e1 := .add (.var 0) (.neg (.const (fkq P 0)))) (e2 := .var 0) fun v => by fkr
  have eq : R.Eqv (R.ofQ (py * py)) (R.ofQ (fkq (P + P) p2)) := RE.eqv [] (e1 := .const (py * py)) (e2 := .const (fkq (P + P) p2)) fun v => hq
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects e0 e0) (R.eqv_symm eq))) (hd u)

/-- `2^{2P}/4`: the mantissa of `1/4` at scale `2^{2P}` (`P ≥ 1`). -/
def fkH (P : Nat) : Int := ((2 ^ (P + P) / 4 : Nat) : Int)

theorem fk_h4 {P : Nat} (hP : 1 ≤ P) : fkH P * 4 = ((2 ^ (P + P) : Nat) : Int) := by
  obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, (Nat.sub_add_cancel hP).symm⟩
  have e : 2 ^ (P' + 1 + (P' + 1)) = 2 ^ (P' + P') * 4 := by
    rw [show P' + 1 + (P' + 1) = (P' + P') + 2 from by omega, Nat.pow_add]
  unfold fkH; rw [e, Nat.mul_div_cancel _ (by decide)]; push_cast; rfl

theorem fk_psy2 {P : Nat} (hP : 1 ≤ P) (k : Nat) :
    Q.Eqv (psy k * psy k) (fkq (P + P) ((4 * (k : Int) + 1) * (4 * (k : Int) + 1) * fkH P)) := by
  have h4 := fk_h4 hP
  unfold Q.Eqv psy mq ofInt invSucc
  simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, fkq, Int.natCast_mul]
  rw [← h4]; push_cast; iring

theorem fk_half2 {P : Nat} (hP : 1 ≤ P) : Q.Eqv (invSucc 1 * invSucc 1) (fkq (P + P) (fkH P)) := by
  have h4 := fk_h4 hP
  unfold Q.Eqv invSucc
  simp only [mul_num, mul_den, fkq, Int.natCast_mul]
  rw [← h4]; push_cast; iring

/-! ## The exponential atoms -/

def fkXs (P : Nat) (x0 x1 : Int) : List WbX → FkQ × FkQ
  | [] => (fkZ, fkZ)
  | e :: L => (fun w r => (fkAdd (fkCm (P + P) (e.c.num * -e.py.num) w) r.1, fkAdd (fkCm P (-e.c.num) w) r.2))
      (fkW P x0 x1 0 (e.py.num * e.py.num)) (fkXs P x0 x1 L)

theorem fk_xs (P : Nat) {x0 x1 : Int} {u : R} (hu0 : R.Le (R.ofQ (fkq P x0)) u) (hu1 : R.Le u (R.ofQ (fkq P x1))) :
    ∀ L : List WbX, fkDX P L = true →
    PsAE (u + -R.ofQ (fkq P x0)) (pyXA L (R.ofQ (fkq P x0))) (pyXA L u) (fkP P (fkXs P x0 x1 L).1) ∧
    PsAE (u + -R.ofQ (fkq P x0)) (pyXB L (R.ofQ (fkq P x0))) (pyXB L u) (fkP P (fkXs P x0 x1 L).2)
  | [], _ => ⟨fk_zero P _ (py_dnn hu0), fk_zero P _ (py_dnn hu0)⟩
  | e :: L, h => by
    simp only [fkDX, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hpy, hc, hm, hL⟩ := h
    have ht : R.Le (R.ofQ 0) (u + -R.ofQ (fkq P x0)) := py_dnn hu0
    have hq : Q.Eqv (e.py * e.py) (fkq (P + P) (e.py.num * e.py.num)) :=
      Q.eqv_trans (Q.mul_respects (fk_den hpy) (fk_den hpy)) (Q.eqv_symm (fkq_mul _ _ _ _))
    have w := fk_w P (w := pxw e.py (e.E + 1)) (fk_sqpos hm) (fk_hw0 (px_wdsq hm) hq) (fun u => pxw_nn _ _ u) hu0 hu1
    have r := fk_xs P hu0 hu1 L hL
    have eA : R.Eqv (R.ofQ (fkq (P + P) (e.c.num * -e.py.num))) (R.ofQ (e.c * -e.py)) :=
      RE.eqv [] (e1 := .const (fkq (P + P) (e.c.num * -e.py.num))) (e2 := .const (e.c * -e.py)) fun v =>
        Q.eqv_trans (fkq_mul _ _ _ _) (Q.eqv_symm (Q.mul_respects (fk_den hc) (Q.neg_respects (fk_den hpy))))
    have eB : R.Eqv (R.ofQ (fkq P (-e.c.num))) (R.ofQ (-e.c)) :=
      RE.eqv [] (e1 := .const (fkq P (-e.c.num))) (e2 := .const (-e.c)) fun v => Q.eqv_symm (Q.neg_respects (fk_den hc))
    exact ⟨fk_add ht (fk_cg (R.mul_respects eA (R.eqv_refl _)) (R.mul_respects eA (R.eqv_refl _)) (fk_cm _ ht w)) r.1,
      fk_add ht (fk_cg (R.mul_respects eB (R.eqv_refl _)) (R.mul_respects eB (R.eqv_refl _)) (fk_cm _ ht w)) r.2⟩

/-! ## The oscillatory pairs -/

/-- Whole-interval enclosure of a nonnegative form, the lower end clipped at `0`. -/
def fkWh0 (P : Nat) (x : FkQ) (h : Int) : Int × Int := (fkM0 (fkWh P x h).1, (fkWh P x h).2)

def fkYs (P : Nat) (x0 x1 : Int) : List WbY → FkQ × FkQ
  | [] => (fkZ, fkZ)
  | e :: Y => (fun w1 w2 r => (fun S Pm => (fkAdd (fkCm (P + P) (e.c.num * -e.py.num) S) r.1,
        fkAdd (fkCm P e.c.num (fkAdd (fkCm (P + P) (4 * (e.om.num * e.om.num)) Pm) (fkNeg S))) r.2))
      (fkAdd w1 w2) (fkMul P w1 w2 (fkWh0 P w2 (x1 + -x0))))
    (fkW P x0 x1 e.om.num (e.py.num * e.py.num)) (fkW P x0 x1 (-e.om.num) (e.py.num * e.py.num)) (fkYs P x0 x1 Y)

theorem fk_ys (P : Nat) {x0 x1 : Int} {u : R} (hu0 : R.Le (R.ofQ (fkq P x0)) u) (hu1 : R.Le u (R.ofQ (fkq P x1))) :
    ∀ Y : List WbY, fkDY P Y = true →
    PsAE (u + -R.ofQ (fkq P x0)) (pzYA Y (R.ofQ (fkq P x0))) (pzYA Y u) (fkP P (fkYs P x0 x1 Y).1) ∧
    PsAE (u + -R.ofQ (fkq P x0)) (pzYB Y (R.ofQ (fkq P x0))) (pzYB Y u) (fkP P (fkYs P x0 x1 Y).2)
  | [], _ => ⟨fk_zero P _ (py_dnn hu0), fk_zero P _ (py_dnn hu0)⟩
  | e :: Y, h => by
    simp only [fkDY, Bool.and_eq_true] at h
    obtain ⟨hom, hpy, hc, hY⟩ := h
    have ht : R.Le (R.ofQ 0) (u + -R.ofQ (fkq P x0)) := py_dnn hu0
    have hth : R.Le (u + -R.ofQ (fkq P x0)) (R.ofQ (fkq P (x1 + -x0))) :=
      R.le_trans (R.add_le_add hu1 (R.le_refl _)) (R.le_of_eqv (R.eqv_symm (fk_subR P x1 x0)))
    have hq : Q.Eqv (e.py * e.py) (fkq (P + P) (e.py.num * e.py.num)) :=
      Q.eqv_trans (Q.mul_respects (fk_den hpy) (fk_den hpy)) (Q.eqv_symm (fkq_mul _ _ _ _))
    have p2 := fk_sqpos e.hm
    have w1 := fk_w P (w := pzw e.om e.py (e.E + 1)) p2 (fk_hw (pzw_one e e.om) (fk_den hom) hq) (fun u => pzw_nn _ _ _ u) hu0 hu1
    have w2 := fk_w P (w := pzw (-e.om) e.py (e.E + 1)) p2 (fk_hw (pm := -e.om.num) (pzw_one e (-e.om)) (Q.neg_respects (fk_den hom)) hq)
      (fun u => pzw_nn _ _ _ u) hu0 hu1
    have r := fk_ys P hu0 hu1 Y hY
    have S := fk_add ht w1 w2
    have W2 := fk_wh w2 ht hth
    have Pm := fk_mul (yw := fkWh0 P (fkW P x0 x1 (-e.om.num) (e.py.num * e.py.num)) (x1 + -x0)) ht w1 w2 (fkW_nn _ _ _ _ _) (fkW_nn _ _ _ _ _) (fkM0_nn _) (fk_m0 W2.1 (pzw_nn _ _ _ u)) W2.2
    have eA : R.Eqv (R.ofQ (fkq (P + P) (e.c.num * -e.py.num))) (R.ofQ (e.c * -e.py)) :=
      RE.eqv [] (e1 := .const (fkq (P + P) (e.c.num * -e.py.num))) (e2 := .const (e.c * -e.py)) fun v =>
        Q.eqv_trans (fkq_mul _ _ _ _) (Q.eqv_symm (Q.mul_respects (fk_den hc) (Q.neg_respects (fk_den hpy))))
    have e4 : R.Eqv (R.ofQ (fkq (P + P) (4 * (e.om.num * e.om.num)))) (R.ofQ (mq 4 * (e.om * e.om))) :=
      RE.eqv [] (e1 := .const (fkq (P + P) (4 * (e.om.num * e.om.num)))) (e2 := .const (mq 4 * (e.om * e.om))) fun v => by
        show Q.Eqv (fkq (P + P) (4 * (e.om.num * e.om.num))) (mq 4 * (e.om * e.om))
        refine Q.eqv_trans ?_ (Q.eqv_symm (Q.mul_respects (Q.eqv_refl _) (Q.mul_respects (fk_den hom) (fk_den hom))))
        unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, fkq, Nat.pow_add, Int.pow_add, Int.natCast_mul, Int.natCast_pow]; iring
    have eC : R.Eqv (R.ofQ (fkq P e.c.num)) (R.ofQ e.c) := R.eqv_symm (fk_denR hc)
    have B1 := fk_cg (R.mul_respects e4 (R.eqv_refl _)) (R.mul_respects e4 (R.eqv_refl _)) (fk_cm (k := P + P) (4 * (e.om.num * e.om.num)) ht Pm)
    have B2 := fk_cm (k := P) e.c.num ht (fk_add ht B1 (fk_neg S))
    exact ⟨fk_add ht (fk_cg (R.mul_respects eA (R.eqv_refl _)) (R.mul_respects eA (R.eqv_refl _)) (fk_cm _ ht S)) r.1,
      fk_add ht (fk_cg (R.mul_respects eC (R.eqv_refl _)) (R.mul_respects eC (R.eqv_refl _)) B2) r.2⟩

/-! ## The near Weierstrass terms -/

/-- The constant `1/(k+1)` as `[⌊2^P/(k+1)⌋, ⌊2^P/(k+1)⌋ + 1]`, slope `0`. -/
def fkIs (P k : Nat) : FkQ := ⟨((2 ^ P / (k + 1) : Nat) : Int), ((2 ^ P / (k + 1) : Nat) : Int) + 1, 0, 0⟩

theorem fk_is (P k : Nat) {t : R} (ht : R.Le (R.ofQ 0) t) : PsAE t (R.ofQ (invSucc k)) (R.ofQ (invSucc k)) (fkP P (fkIs P k)) := by
  have hdm := Nat.div_add_mod (2 ^ P) (k + 1)
  have hml := Nat.mod_lt (2 ^ P) (Nat.succ_pos k)
  have z : R.Eqv (t * R.ofQ (fkq P 0)) (R.ofQ (invSucc k) + -R.ofQ (invSucc k)) :=
    RE.eqv [t] (e1 := .mul (.var 0) (.const (fkq P 0))) (e2 := .add (.const (invSucc k)) (.neg (.const (invSucc k)))) fun v => by fkr
  refine ⟨R.ofQ_le ?_, R.ofQ_le ?_, R.le_of_eqv z, R.le_of_eqv (R.eqv_symm z)⟩
  · show ((2 ^ P / (k + 1) : Nat) : Int) * ((k + 1 : Nat) : Int) ≤ 1 * ((2 ^ P : Nat) : Int)
    rw [Int.one_mul, ← Int.natCast_mul]; exact Int.ofNat_le.2 (Nat.div_mul_le_self _ _)
  · show 1 * ((2 ^ P : Nat) : Int) ≤ (((2 ^ P / (k + 1) : Nat) : Int) + 1) * ((k + 1 : Nat) : Int)
    rw [Int.one_mul, show ((2 ^ P / (k + 1) : Nat) : Int) + 1 = ((2 ^ P / (k + 1) + 1 : Nat) : Int) from rfl, ← Int.natCast_mul]
    refine Int.ofNat_le.2 ?_
    rw [Nat.succ_mul, Nat.mul_comm (2 ^ P / (k + 1)) (k + 1)]
    exact Nat.le_trans (Nat.le_of_eq hdm.symm) (Nat.add_le_add_left (Nat.le_of_lt hml) _)

/-- One near term `1/(k+1) − (4k+1)·w_k`. -/
def fkWt (P : Nat) (x0 x1 : Int) (k : Nat) : FkQ :=
  fkAdd (fkIs P k) (fkCm 0 (-(4 * (k : Int) + 1)) (fkW P x0 x1 0 ((4 * (k : Int) + 1) * (4 * (k : Int) + 1) * fkH P)))

def fkWs (P : Nat) (x0 x1 : Int) : Nat → FkQ
  | 0 => fkWt P x0 x1 0
  | K + 1 => fkAdd (fkWs P x0 x1 K) (fkWt P x0 x1 (K + 1))

theorem fk_wt {P : Nat} (hP : 1 ≤ P) {x0 x1 : Int} {u : R} (hu0 : R.Le (R.ofQ (fkq P x0)) u) (hu1 : R.Le u (R.ofQ (fkq P x1))) (k : Nat) :
    PsAE (u + -R.ofQ (fkq P x0)) (R.ofQ (invSucc k) + R.ofQ (-(mq (4 * k) + 1)) * pxw (psy k) (1 + 1) (R.ofQ (fkq P x0)))
      (R.ofQ (invSucc k) + R.ofQ (-(mq (4 * k) + 1)) * pxw (psy k) (1 + 1) u) (fkP P (fkWt P x0 x1 k)) := by
  have ht : R.Le (R.ofQ 0) (u + -R.ofQ (fkq P x0)) := py_dnn hu0
  have p2 : 0 < (4 * (k : Int) + 1) * (4 * (k : Int) + 1) * fkH P := by
    have h4 := fk_h4 hP
    have : 0 < fkH P := by
      have := fk_pow_pos (P + P)
      omega
    exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) this
  have w := fk_w P (w := pxw (psy k) (1 + 1)) p2 (fk_hw0 (px_wdsq (wf_q4 k)) (fk_psy2 hP k)) (fun u => pxw_nn _ _ u) hu0 hu1
  have ec : R.Eqv (R.ofQ (fkq 0 (-(4 * (k : Int) + 1)))) (R.ofQ (-(mq (4 * k) + 1))) :=
    RE.eqv [] (e1 := .const (fkq 0 (-(4 * (k : Int) + 1)))) (e2 := .const (-(mq (4 * k) + 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [neg_num, neg_den, add_num, add_den, fkq, Int.natCast_mul,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  exact fk_add ht (fk_is P k ht) (fk_cg (R.mul_respects ec (R.eqv_refl _)) (R.mul_respects ec (R.eqv_refl _)) (fk_cm _ ht w))

theorem fk_ws {P : Nat} (hP : 1 ≤ P) {x0 x1 : Int} {u : R} (hu0 : R.Le (R.ofQ (fkq P x0)) u) (hu1 : R.Le u (R.ofQ (fkq P x1))) :
    ∀ K, PsAE (u + -R.ofQ (fkq P x0)) (pxWs K (R.ofQ (fkq P x0))) (pxWs K u) (fkP P (fkWs P x0 x1 K))
  | 0 => fk_wt hP hu0 hu1 0
  | K + 1 => fk_add (py_dnn hu0) (fk_ws hP hu0 hu1 K) (fk_wt hP hu0 hu1 (K + 1))

/-! ## The pole factor `e^{a}·w_{1/2}` -/

def fkPole (P : Nat) (eL eH x0 x1 : Int) : FkQ := fkCmI P eL eH (fkW P x0 x1 0 (fkH P))

theorem fk_pole {P : Nat} (hP : 1 ≤ P) {a : Q} {eL eH : Int} (he0 : 0 ≤ eL) (he1 : R.Le (R.ofQ (fkq P eL)) (R.exp (R.ofQ a)))
    (he2 : R.Le (R.exp (R.ofQ a)) (R.ofQ (fkq P eH))) {x0 x1 : Int} {u : R} (hu0 : R.Le (R.ofQ (fkq P x0)) u)
    (hu1 : R.Le u (R.ofQ (fkq P x1))) :
    PsAE (u + -R.ofQ (fkq P x0)) (R.exp (R.ofQ a) * pxw (invSucc 1) (3 + 1) (R.ofQ (fkq P x0)))
      (R.exp (R.ofQ a) * pxw (invSucc 1) (3 + 1) u) (fkP P (fkPole P eL eH x0 x1)) := by
  have hmh : Q.Le (invSucc 0) (mq ((3 + 1) * (3 + 1)) * (invSucc 1 * invSucc 1)) := by decide
  have p2 : 0 < fkH P := by
    have h4 := fk_h4 hP
    have := fk_pow_pos (P + P)
    omega
  have w := fk_w P (w := pxw (invSucc 1) (3 + 1)) p2 (fk_hw0 (px_wdsq hmh) (fk_half2 hP)) (fun u => pxw_nn _ _ u) hu0 hu1
  exact fk_cmI he0 he1 he2 (py_dnn hu0) w

/-! ## Rational slope forms rounded to the fixed-point layer -/

def fkOf (P : Nat) (x : PsQ) : FkQ := ⟨(rdn P x.vL).num, (rup P x.vH).num, (rdn P x.sL).num, (rup P x.sH).num⟩

theorem fk_of (P : Nat) {t X0 Xu : R} (ht : R.Le (R.ofQ 0) t) {x : PsQ} (hx : PsAE t X0 Xu x) : PsAE t X0 Xu (fkP P (fkOf P x)) :=
  fk_wk ht hx (R.ofQ_le (rdn_le P x.vL)) (R.ofQ_le (rup_ge P x.vH)) (R.ofQ_le (rdn_le P x.sL)) (R.ofQ_le (rup_ge P x.sH))

theorem fk_dnM (P : Nat) (a b : Int) : Q.Le (fkq P (fkDn P (a * b))) (fkq P a * fkq P b) :=
  Q.le_trans (fkq_dn P P _) (Q.le_of_eqv (fkq_mul P P a b))
theorem fk_upM (P : Nat) (a b : Int) : Q.Le (fkq P a * fkq P b) (fkq P (fkUp P (a * b))) :=
  Q.le_trans (Q.le_of_eqv (Q.eqv_symm (fkq_mul P P a b))) (fkq_up P P _)

/-- `u·sin θ` from `sin θ` (`x₀ ≥ 0`). -/
def fkV (P : Nat) (x0 : Int) (s : FkQ) (sw : Int × Int) : FkQ :=
  ⟨fkDn P (x0 * s.vL), fkUp P (x0 * s.vH), sw.1 + fkDn P (x0 * s.sL), sw.2 + fkUp P (x0 * s.sH)⟩

theorem fk_V {P : Nat} {x0 : Int} (h0 : 0 ≤ x0) {u S0 Su : R} {s : FkQ} {sw : Int × Int}
    (hs : PsAE (u + -R.ofQ (fkq P x0)) S0 Su (fkP P s)) (hw1 : R.Le (R.ofQ (fkq P sw.1)) Su) (hw2 : R.Le Su (R.ofQ (fkq P sw.2)))
    (ht : R.Le (R.ofQ 0) (u + -R.ofQ (fkq P x0))) :
    PsAE (u + -R.ofQ (fkq P x0)) (R.ofQ (fkq P x0) * S0) (u * Su) (fkP P (fkV P x0 s sw)) :=
  fk_wk ht (ps_V (sw := (fkq P sw.1, fkq P sw.2)) (fkq_nn h0) hs hw1 hw2 ht) (R.ofQ_le (fk_dnM P _ _)) (R.ofQ_le (fk_upM P _ _))
    (R.ofQ_le (Q.le_trans (Q.le_of_eqv (fkq_add P _ _)) (Q.add_le_add (Q.le_refl _) (fk_dnM P _ _))))
    (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _) (fk_upM P _ _)) (Q.le_of_eqv (Q.eqv_symm (fkq_add P _ _)))))

/-! ## The trig channels -/

theorem fk_absarg {D : PxPar} (ha : Q.Le 0 D.a) {x0 x1 : Q} {u : R} (h0 : Q.Le 0 x0) (hu0 : R.Le (R.ofQ x0) u)
    (hu1 : R.Le u (R.ofQ x1)) (hM : Q.Le (Q.abs ((D.a + D.a) * x1)) (mq D.M')) :
    R.Le (R.abs (R.ofQ (D.a + D.a) * u)) (R.ofQ (mq D.M')) := by
  have ha2 : R.Le (R.ofQ 0) (R.ofQ (D.a + D.a)) := R.ofQ_le (Q.le_trans (Q.le_of_eqv (show Q.Eqv 0 (0 + 0) by decide)) (Q.add_le_add ha ha))
  have hu : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le h0) hu0
  exact R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.mul_nonneg ha2 hu))) (R.le_trans (R.mul_le_mul_left' ha2 hu1)
    (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _))
      (R.ofQ_le hM)))))

theorem fk_trig0 {D : PxPar} (ha : Q.Le 0 D.a) (hM' : 1 ≤ D.M') {x0 x1 : Q} {u : R} (h0 : Q.Le 0 x0) (h01 : Q.Le x0 x1)
    (hu0 : R.Le (R.ofQ x0) u) (hu1 : R.Le u (R.ofQ x1)) (hM : Q.Le (Q.abs ((D.a + D.a) * x1)) (mq D.M')) {CL CH SL SH : Q}
    (hc1 : R.Le (R.ofQ CL) (pxc D.a (R.ofQ x0))) (hc2 : R.Le (pxc D.a (R.ofQ x0)) (R.ofQ CH))
    (hs1 : R.Le (R.ofQ SL) (pxs D.a (R.ofQ x0))) (hs2 : R.Le (pxs D.a (R.ofQ x0)) (R.ofQ SH)) :
    PsAE (u + -R.ofQ x0) (pxc D.a (R.ofQ x0)) (pxc D.a u) (psCq D.a x0 x1 CL CH SL SH) ∧
    PsAE (u + -R.ofQ x0) (pxs D.a (R.ofQ x0)) (pxs D.a u) (psSq D.a x0 x1 CL CH SL SH) := by
  have ht : R.Le (R.ofQ 0) (u + -R.ofQ x0) := py_dnn hu0
  have hk : Q.Le 0 (D.a + D.a) := Q.le_trans (Q.le_of_eqv (show Q.Eqv 0 (0 + 0) by decide)) (Q.add_le_add ha ha)
  have ax := fk_absarg ha h0 hu0 hu1 hM
  have ax0 := fk_absarg ha h0 (R.le_refl (R.ofQ x0)) (R.ofQ_le h01) hM
  have hxy : R.Le (R.ofQ (D.a + D.a) * R.ofQ x0) (R.ofQ (D.a + D.a) * u) := R.mul_le_mul_left' (R.ofQ_le hk) hu0
  have hr : R.Eqv (R.ofQ (D.a + D.a) * u + -(R.ofQ (D.a + D.a) * R.ofQ x0)) (R.ofQ (D.a + D.a) * (u + -R.ofQ x0)) :=
    RE.eqv [u] (e1 := .add (.mul (.const (D.a + D.a)) (.var 0)) (.neg (.mul (.const (D.a + D.a)) (.const x0))))
      (e2 := .mul (.const (D.a + D.a)) (.add (.var 0) (.neg (.const x0)))) fun v => by qrc
  have hρ : R.Le (R.ofQ (D.a + D.a) * u + -(R.ofQ (D.a + D.a) * R.ofQ x0)) (R.ofQ (psRho D.a x0 x1)) := by
    refine R.le_trans (R.le_of_eqv hr) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hk) (R.add_le_add hu1 (R.le_refl _))) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (D.a + D.a)) (.add (.const x1) (.neg (.const x0)))) (e2 := .const (psRho D.a x0 x1)) fun v => by qrc
  have Tc := ps_cos_tay hM' ax0 ax hxy
  have Ts := ps_sin_tay hM' ax0 ax hxy
  have sc := ps_tay_slope ht hk hr hρ Tc (py_negb hs2) (py_negb' hs1)
  have ss := ps_tay_slope ht hk hr hρ Ts hc1 hc2
  exact ⟨⟨hc1, hc2, sc.1, sc.2⟩, ⟨hs1, hs2, ss.1, ss.2⟩⟩

/-- Enclosures of `cos 2ax₀`, `sin 2ax₀` from the block start (period-reduced) and the small angle. -/
theorem fk_t0 {D : PxPar} {G : PyPar} (hP : pyGoodB D G = true) {B : PzB} {xb x0 : Q}
    (hB : R.Le (R.ofQ B.cL) (R.cos (R.ofQ (pxTh D xb))) ∧ R.Le (R.cos (R.ofQ (pxTh D xb))) (R.ofQ B.cH) ∧
      R.Le (R.ofQ B.sL) (R.sin (R.ofQ (pxTh D xb))) ∧ R.Le (R.sin (R.ofQ (pxTh D xb))) (R.ofQ B.sH))
    (hr0 : Q.Le 0 (pyR D xb x0)) (hrM : Q.Le (Q.abs (pyR D xb x0)) (mq G.MR)) :
    R.Le (R.ofQ (rdn D.P (pzC0L D G B xb x0))) (pxc D.a (R.ofQ x0)) ∧ R.Le (pxc D.a (R.ofQ x0)) (R.ofQ (rup D.P (pzC0H D G B xb x0))) ∧
    R.Le (R.ofQ (rdn D.P (pzS0L D G B xb x0))) (pxs D.a (R.ofQ x0)) ∧ R.Le (pxs D.a (R.ofQ x0)) (R.ofQ (rup D.P (pzS0H D G B xb x0))) := by
  simp only [pyGoodB, Bool.and_eq_true, decide_eq_true_eq] at hP
  obtain ⟨_, hNR, heR⟩ := hP
  have rc1 := py_eTadj heR (cos_lo_step hr0 hrM D.P hNR)
  have rc2 := py_eTadj' heR (cos_hi_step hr0 hrM D.P hNR)
  have rs1 := py_eTadj heR (sin_lo_step hr0 hrM D.P hNR)
  have rs2 := py_eTadj' heR (sin_hi_step hr0 hrM D.P hNR)
  have A := py_addtrig hB.1 hB.2.1 hB.2.2.1 hB.2.2.2 rc1 rc2 rs1 rs2
  have eθ : R.Eqv (R.ofQ (pxTh D xb) + R.ofQ (pyR D xb x0)) (R.ofQ (D.a + D.a) * R.ofQ x0) :=
    RE.eqv [] (e1 := .add (.const (pxTh D xb)) (.const (pxTh D x0 + -pxTh D xb))) (e2 := .mul (.const (D.a + D.a)) (.const x0))
      fun v => by qrc
  have ec := R.cos_respects eθ
  have es := R.sin_respects eθ
  exact ⟨R.le_trans (R.ofQ_le (rdn_le D.P _)) (R.le_trans A.1 (R.le_of_eqv ec)),
    R.le_trans (R.le_trans (R.le_of_eqv (R.eqv_symm ec)) A.2.1) (R.ofQ_le (rup_ge D.P _)),
    R.le_trans (R.ofQ_le (rdn_le D.P _)) (R.le_trans A.2.2.1 (R.le_of_eqv es)),
    R.le_trans (R.le_trans (R.le_of_eqv (R.eqv_symm es)) A.2.2.2) (R.ofQ_le (rup_ge D.P _))⟩

/-- The rational slope forms of `cos 2a u`, `sin 2a u` on `[x₀, x₁]` in a block `[x_b, ·]`. -/
abbrev fkCq (D : PxPar) (G : PyPar) (B : PzB) (xb x0 x1 : Q) : PsQ :=
  psCq D.a x0 x1 (rdn D.P (pzC0L D G B xb x0)) (rup D.P (pzC0H D G B xb x0)) (rdn D.P (pzS0L D G B xb x0)) (rup D.P (pzS0H D G B xb x0))
abbrev fkSq (D : PxPar) (G : PyPar) (B : PzB) (xb x0 x1 : Q) : PsQ :=
  psSq D.a x0 x1 (rdn D.P (pzC0L D G B xb x0)) (rup D.P (pzC0H D G B xb x0)) (rdn D.P (pzS0L D G B xb x0)) (rup D.P (pzS0H D G B xb x0))

theorem fk_trig {D : PxPar} {G : PyPar} (ha : Q.Le 0 D.a) (hM' : 1 ≤ D.M') (hP : pyGoodB D G = true) {B : PzB} {xb x0 x1 : Q}
    (hB : R.Le (R.ofQ B.cL) (R.cos (R.ofQ (pxTh D xb))) ∧ R.Le (R.cos (R.ofQ (pxTh D xb))) (R.ofQ B.cH) ∧
      R.Le (R.ofQ B.sL) (R.sin (R.ofQ (pxTh D xb))) ∧ R.Le (R.sin (R.ofQ (pxTh D xb))) (R.ofQ B.sH))
    (hr0 : Q.Le 0 (pyR D xb x0)) (hrM : Q.Le (Q.abs (pyR D xb x0)) (mq G.MR)) (h0 : Q.Le 0 x0) (h01 : Q.Le x0 x1)
    (hM : Q.Le (Q.abs ((D.a + D.a) * x1)) (mq D.M')) {u : R} (hu0 : R.Le (R.ofQ x0) u) (hu1 : R.Le u (R.ofQ x1)) :
    PsAE (u + -R.ofQ x0) (pxc D.a (R.ofQ x0)) (pxc D.a u) (fkP D.P (fkOf D.P (fkCq D G B xb x0 x1))) ∧
    PsAE (u + -R.ofQ x0) (pxs D.a (R.ofQ x0)) (pxs D.a u) (fkP D.P (fkOf D.P (fkSq D G B xb x0 x1))) := by
  have t0 := fk_t0 hP hB hr0 hrM
  have T := fk_trig0 ha hM' h0 h01 hu0 hu1 hM t0.1 t0.2.1 t0.2.2.1 t0.2.2.2
  exact ⟨fk_of D.P (py_dnn hu0) T.1, fk_of D.P (py_dnn hu0) T.2⟩

/-! ## The assembly in integers -/

def fkLn (c lo hi : Int) : Int := cond (fkNn c) (c * lo) (c * hi)
def fkMLo (aL aH bL bH : Int) : Int := fkLn aL bL bH + fkLn bL aL aH + -(aL * bL)

theorem fkq_nn' {e : Nat} {c : Int} (h : Q.Le 0 (fkq e c)) : 0 ≤ c := by
  have h' : 0 * ((2 ^ e : Nat) : Int) ≤ c * 1 := h
  rw [Int.zero_mul, Int.mul_one] at h'; exact h'

theorem fk_lnq (e f : Nat) (c lo hi : Int) : Q.Eqv (pyLin (fkq e c) (fkq f lo) (fkq f hi)) (fkq (e + f) (fkLn c lo hi)) := by
  unfold pyLin fkLn
  cases h : fkNn c
  · rw [if_neg (fun h' => absurd (fkq_nn' h') (Int.not_le.2 (fkNn_f h)))]; exact Q.eqv_symm (fkq_mul _ _ _ _)
  · rw [if_pos (fkq_nn (fkNn_t h))]; exact Q.eqv_symm (fkq_mul _ _ _ _)

theorem fk_mlo (P : Nat) (aL aH bL bH : Int) :
    Q.Eqv (qmulLo (fkq P aL) (fkq P aH) (fkq P bL) (fkq P bH)) (fkq (P + P) (fkMLo aL aH bL bH)) := by
  unfold qmulLo fkMLo
  refine Q.eqv_trans (Q.add_respects (Q.add_respects (fk_lnq P P _ _ _) (fk_lnq P P _ _ _)) (Q.neg_respects (Q.eqv_symm (fkq_mul P P _ _)))) ?_
  exact Q.eqv_symm (Q.eqv_trans (fkq_add _ _ _) (Q.add_respects (fkq_add _ _ _) (Q.eqv_refl _)))

theorem fk_pyLin_resp {c c' : Q} (lo hi : Q) (e : Q.Eqv c c') : Q.Eqv (pyLin c lo hi) (pyLin c' lo hi) := by
  unfold pyLin
  by_cases h : Q.Le 0 c
  · rw [if_pos h, if_pos (Q.le_of_le_of_eqv h e)]; exact Q.mul_respects e (Q.eqv_refl _)
  · rw [if_neg h, if_neg (fun h' => h (Q.le_of_le_of_eqv h' (Q.eqv_symm e)))]; exact Q.mul_respects e (Q.eqv_refl _)

/-- The slope lower bound at scale `2^{2P}`. -/
def fkSlope (P : Nat) (sF : Int) (w a c b v : FkQ) (cw vw : Int × Int) : Int :=
  sF + w.sL * ((2 ^ P : Nat) : Int) + fkMLo cw.1 cw.2 a.sL a.sH + fkMLo a.vL a.vH c.sL c.sH + fkMLo vw.1 vw.2 b.sL b.sH +
    fkMLo b.vL b.vH v.sL v.sH

/-- **The lower bound of generation 4** at scale `2^{2P}`. -/
def fkLBc (P : Nat) (h c0 fL sF : Int) (w a c b v : FkQ) (cw vw : Int × Int) : Int :=
  c0 + fL + w.vL * ((2 ^ P : Nat) : Int) + fkMLo a.vL a.vH c.vL c.vH + fkMLo b.vL b.vH v.vL v.vH +
    fkDn P (fkLn (fkSlope P sF w a c b v cw vw) 0 h)

theorem fk_shl (P : Nat) (a : Int) : Q.Eqv (fkq P a) (fkq (P + P) (a * ((2 ^ P : Nat) : Int))) := Q.eqv_symm (fkq_shl P P a)

theorem fk_slope (P : Nat) (sF : Int) (w a c b v : FkQ) (cw vw : Int × Int) :
    Q.Eqv (psSlope (fkq (P + P) sF) (fkP P w) (fkP P a) (fkP P c) (fkP P b) (fkP P v) (fkq P cw.1, fkq P cw.2) (fkq P vw.1, fkq P vw.2))
      (fkq (P + P) (fkSlope P sF w a c b v cw vw)) := by
  unfold psSlope fkSlope
  refine Q.eqv_trans (Q.add_respects (Q.add_respects (Q.add_respects (Q.add_respects (Q.add_respects (Q.eqv_refl _) (fk_shl P w.sL))
    (fk_mlo P _ _ _ _)) (fk_mlo P _ _ _ _)) (fk_mlo P _ _ _ _)) (fk_mlo P _ _ _ _)) ?_
  refine Q.eqv_symm (Q.eqv_trans (fkq_add _ _ _) (Q.add_respects (Q.eqv_trans (fkq_add _ _ _) (Q.add_respects
    (Q.eqv_trans (fkq_add _ _ _) (Q.add_respects (Q.eqv_trans (fkq_add _ _ _) (Q.add_respects (fkq_add _ _ _) (Q.eqv_refl _)))
      (Q.eqv_refl _))) (Q.eqv_refl _))) (Q.eqv_refl _)))

theorem fk_lin0 (P : Nat) (s h : Int) : Q.Le (fkq (P + P) (fkDn P (fkLn s 0 h))) (pyLin (fkq (P + P) s) 0 (fkq P h)) := by
  refine Q.le_trans (fkq_dn (P + P) P _) (Q.le_of_eqv ?_)
  unfold pyLin fkLn
  cases hs : fkNn s
  · rw [if_neg (fun h' => absurd (fkq_nn' h') (Int.not_le.2 (fkNn_f hs)))]; fkr
  · rw [if_pos (fkq_nn (fkNn_t hs))]; fkr

theorem fk_lbc (P : Nat) (h c0 fL sF : Int) (w a c b v : FkQ) (cw vw : Int × Int) :
    Q.Le (fkq (P + P) (fkLBc P h c0 fL sF w a c b v cw vw))
      (psLBc (fkq P h) (fkq (P + P) c0) (fkq (P + P) fL) (fkq (P + P) sF) (fkP P w) (fkP P a) (fkP P c) (fkP P b) (fkP P v)
        (fkq P cw.1, fkq P cw.2) (fkq P vw.1, fkq P vw.2)) := by
  unfold fkLBc psLBc
  have lin := Q.le_trans (fk_lin0 P (fkSlope P sF w a c b v cw vw) h)
    (Q.le_of_eqv (fk_pyLin_resp 0 (fkq P h) (Q.eqv_symm (fk_slope P sF w a c b v cw vw))))
  refine Q.le_trans (Q.le_of_eqv (fkq_add _ _ _)) (Q.add_le_add (Q.le_of_eqv ?_) lin)
  refine Q.eqv_trans (fkq_add _ _ _) (Q.add_respects (Q.eqv_trans (fkq_add _ _ _) (Q.add_respects (Q.eqv_trans (fkq_add _ _ _)
    (Q.add_respects (fkq_add _ _ _) (Q.eqv_symm (fk_shl P w.vL)))) (Q.eqv_symm (fk_mlo P _ _ _ _)))) (Q.eqv_symm (fk_mlo P _ _ _ _)))

/-! ## The prime cosine -/

theorem fk_dnn {x y : R} (h : R.Le x y) : R.Le (R.ofQ 0) (y + -x) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qrc)) (R.add_le_add h (R.le_refl _))

/-- The second trig channel: frequency `pa + pa`. -/
abbrev fkD2 (D : PxPar) (pa : Q) : PxPar := { D with a := pa }

/-- **The Lipschitz step for the prime cosine**: `−κ cos(ℓ_L u) ≤ −κ cos(ℓu) + κ_H·δℓ·x₁`. -/
theorem fk_prime {P M : Nat} (hM : 1 ≤ M) {κ ℓ u : R} {lL : Q} {kH dl x1 : Int} (hk0 : R.Le (R.ofQ 0) κ)
    (hk2 : R.Le κ (R.ofQ (fkq P kH))) (hl1 : R.Le (R.ofQ lL) ℓ) (hl2 : R.Le ℓ (R.ofQ lL + R.ofQ (fkq P dl))) (hlL : Q.Le 0 lL)
    (hu : R.Le (R.ofQ 0) u) (hu1 : R.Le u (R.ofQ (fkq P x1))) (hdl : 0 ≤ dl) (hb : Q.Le (Q.abs ((lL + fkq P dl) * fkq P x1)) (mq M)) :
    R.Le (-(κ * R.cos (R.ofQ lL * u))) (-(κ * R.cos (ℓ * u)) + R.ofQ (fkq (P + P) (fkUp P (kH * dl * x1)))) := by
  have l0 : R.Le (R.ofQ 0) ℓ := R.le_trans (R.ofQ_le hlL) hl1
  have dlR : R.Le (R.ofQ 0) (R.ofQ (fkq P dl)) := R.ofQ_le (fkq_nn hdl)
  have bnd : R.Le ((R.ofQ lL + R.ofQ (fkq P dl)) * u) (R.ofQ (mq M)) := by
    refine R.le_trans (R.mul_le_mul_left' (R.le_trans l0 hl2) hu1) (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.le_abs_self' _)
      (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.ofQ_le hb))))
    exact RE.eqv [] (e1 := .mul (.add (.const lL) (.const (fkq P dl))) (.const (fkq P x1))) (e2 := .const ((lL + fkq P dl) * fkq P x1))
      fun v => by qrc
  have yv : R.Le (ℓ * u) ((R.ofQ lL + R.ofQ (fkq P dl)) * u) := R.mul_le_mul_nonneg hl2 hu
  have xv : R.Le (R.ofQ lL * u) (ℓ * u) := R.mul_le_mul_nonneg hl1 hu
  have y0 : R.Le (R.ofQ 0) (ℓ * u) := R.mul_nonneg l0 hu
  have x0' : R.Le (R.ofQ 0) (R.ofQ lL * u) := R.mul_nonneg (R.ofQ_le hlL) hu
  have hy : R.Le (R.abs (ℓ * u)) (R.ofQ (mq M)) := R.le_trans (R.le_of_eqv (R.abs_of_nonneg y0)) (R.le_trans yv bnd)
  have hx : R.Le (R.abs (R.ofQ lL * u)) (R.ofQ (mq M)) := R.le_trans (R.le_of_eqv (R.abs_of_nonneg x0')) (R.le_trans xv (R.le_trans yv bnd))
  have lip := cos_lip1 hM hx hy
  have dyx : R.Le (R.ofQ 0) (ℓ * u + -(R.ofQ lL * u)) := fk_dnn xv
  have dyx2 : R.Le (ℓ * u + -(R.ofQ lL * u)) (R.ofQ (fkq P dl) * R.ofQ (fkq P x1)) := by
    have a : R.Le (ℓ * u + -(R.ofQ lL * u)) (R.ofQ (fkq P dl) * u) := by
      refine R.le_trans (R.add_le_add yv (R.le_refl _)) (R.le_of_eqv ?_)
      exact RE.eqv [u] (e1 := .add (.mul (.add (.const lL) (.const (fkq P dl))) (.var 0)) (.neg (.mul (.const lL) (.var 0))))
        (e2 := .mul (.const (fkq P dl)) (.var 0)) fun v => by qrc
    exact R.le_trans a (R.mul_le_mul_left' dlR hu1)
  have c1 : R.Le (R.cos (ℓ * u) + -R.cos (R.ofQ lL * u)) (R.ofQ (fkq P dl) * R.ofQ (fkq P x1)) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans lip (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (ℓ * u + -(R.ofQ lL * u))]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc)) (R.le_trans (R.le_of_eqv (R.abs_of_nonneg dyx)) dyx2)))
  have pos : R.Le (R.ofQ 0) (R.ofQ (fkq P dl) * R.ofQ (fkq P x1)) := R.le_trans dyx dyx2
  have c2 : R.Le (κ * (R.cos (ℓ * u) + -R.cos (R.ofQ lL * u))) (R.ofQ (fkq P kH) * (R.ofQ (fkq P dl) * R.ofQ (fkq P x1))) :=
    R.le_trans (R.mul_le_mul_left' hk0 c1) (R.mul_le_mul_nonneg hk2 pos)
  have c3 : R.Le (R.ofQ (fkq P kH) * (R.ofQ (fkq P dl) * R.ofQ (fkq P x1))) (R.ofQ (fkq (P + P) (fkUp P (kH * dl * x1)))) := by
    refine R.le_trans (R.le_of_eqv ?_) (R.ofQ_le (fkq_up (P + P) P _))
    exact RE.eqv [] (e1 := .mul (.const (fkq P kH)) (.mul (.const (fkq P dl)) (.const (fkq P x1))))
      (e2 := .const (fkq (P + (P + P)) (kH * dl * x1))) fun v => by fkr
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl (-(κ * R.cos (ℓ * u)))) (R.le_trans c2 c3))
  exact RE.eqv [κ, R.cos (ℓ * u), R.cos (R.ofQ lL * u)] (e1 := .neg (.mul (.var 0) (.var 2)))
    (e2 := .add (.neg (.mul (.var 0) (.var 1))) (.mul (.var 0) (.add (.var 1) (.neg (.var 2))))) fun v => by qrc

/-! ## Parameters, blocks and the interval check -/

/-- Fixed-point parameters: `e^{a} ∈ [eL, eH]` (scale `2^P`), `c₀` and `ε` at scale `2^{2P}`, the prime cosine (`pr`):
  `κ ∈ [kL, kH]`, `ℓ ∈ [pa + pa, pa + pa + dl]`. -/
structure FkPar where
  eL : Int
  eH : Int
  c0 : Int
  ep : Int
  pr : Bool
  kL : Int
  kH : Int
  pa : Q
  dl : Int

def fkParOK (D : PxPar) (F : FkPar) : Bool :=
  decide (Q.Le (fkq D.P F.eL) D.eL) && (decide (Q.Le D.eH (fkq D.P F.eH)) && (fkNn F.eL && (decide (Q.Le (fkq (D.P + D.P) F.c0) D.c0L) &&
  (decide (Q.Le D.ε (fkq (D.P + D.P) F.ep)) && (fkNn F.kL && (fkNn F.dl && (decide (Q.Le 0 F.pa) && decide (1 ≤ D.P))))))))

/-- A block of generation 4: end `x_e`, start enclosures `B` (frequency `2a`) and `B2` (prime frequency), far bound `tb`, far
  slope `m` (scale `2^P`), breakpoints in chunks. -/
structure FkBlk where
  xe : Int
  B : PzB
  B2 : PzB
  tb : Int
  m : Int
  cs : List (List Int)

/-- The prime piece `−κ cos(ℓ_L u)` (zero when `pr = false`). -/
def fkZp (D : PxPar) (G : PyPar) (F : FkPar) (B2 : PzB) (xb x0 x1 : Int) : FkQ :=
  cond F.pr (fkNeg (fkCmI D.P F.kL F.kH (fkOf D.P (fkCq (fkD2 D F.pa) G B2 (fkq D.P xb) (fkq D.P x0) (fkq D.P x1))))) fkZ

/-- Its error at scale `2^{2P}`. -/
def fkDl (P : Nat) (F : FkPar) (x1 : Int) : Int := cond F.pr (fkUp P (F.kH * F.dl * x1)) (F.kH * ((2 ^ P : Nat) : Int))

/-- The pieces of the interval bound (named, so that the kernel shares them and the proofs stay small). -/
def fkC (D : PxPar) (G : PyPar) (b : FkBlk) (xb x0 x1 : Int) : FkQ := fkOf D.P (fkCq D G b.B (fkq D.P xb) (fkq D.P x0) (fkq D.P x1))
def fkS (D : PxPar) (G : PyPar) (b : FkBlk) (xb x0 x1 : Int) : FkQ := fkOf D.P (fkSq D G b.B (fkq D.P xb) (fkq D.P x0) (fkq D.P x1))
def fkVv (D : PxPar) (G : PyPar) (b : FkBlk) (xb x0 x1 : Int) : FkQ :=
  fkV D.P x0 (fkS D G b xb x0 x1) (fkWh D.P (fkS D G b xb x0 x1) (x1 + -x0))
def fkAc (D : PxPar) (F : FkPar) (Y : List WbY) (x0 x1 : Int) : FkQ :=
  fkAdd (fkAdd (fkPole D.P F.eL F.eH x0 x1) (fkXs D.P x0 x1 D.L).1) (fkYs D.P x0 x1 Y).1
def fkBc (D : PxPar) (F : FkPar) (Y : List WbY) (x0 x1 : Int) : FkQ :=
  fkAdd (fkAdd (fkAdd (fkPole D.P F.eL F.eH x0 x1) (fkPole D.P F.eL F.eH x0 x1)) (fkXs D.P x0 x1 D.L).2) (fkYs D.P x0 x1 Y).2
def fkWZ (D : PxPar) (G : PyPar) (F : FkPar) (b : FkBlk) (xb x0 x1 : Int) : FkQ :=
  fkAdd (fkWs D.P x0 x1 G.K0) (fkZp D G F b.B2 xb x0 x1)
def fkFL (P : Nat) (b : FkBlk) (xb x0 : Int) : Int := b.tb * ((2 ^ P : Nat) : Int) + fkDn P ((x0 * x0 + -(xb * xb)) * b.m)

/-- **The lower bound of generation 4 on `[x₀, x₁]`** (scale `2^{2P}`). -/
def fkLBI (D : PxPar) (G : PyPar) (F : FkPar) (Y : List WbY) (b : FkBlk) (xb x0 x1 : Int) : Int :=
  fkLBc D.P (x1 + -x0) F.c0 (fkFL D.P b xb x0) ((x0 + x0) * b.m) (fkWZ D G F b xb x0 x1) (fkAc D F Y x0 x1) (fkC D G b xb x0 x1)
    (fkBc D F Y x0 x1) (fkVv D G b xb x0 x1) (fkWh D.P (fkC D G b xb x0 x1) (x1 + -x0)) (fkWh D.P (fkVv D G b xb x0 x1) (x1 + -x0)) +
  -fkDl D.P F x1

/-- The side conditions of the prime channel. -/
def fkPrOK (D : PxPar) (G : PyPar) (F : FkPar) (xb x0 x1 : Int) : Bool :=
  cond F.pr (decide (Q.Le 0 (pyR (fkD2 D F.pa) (fkq D.P xb) (fkq D.P x0))) &&
    (decide (Q.Le (Q.abs (pyR (fkD2 D F.pa) (fkq D.P xb) (fkq D.P x0))) (mq G.MR)) &&
    (decide (Q.Le (Q.abs ((F.pa + F.pa) * fkq D.P x1)) (mq D.M')) &&
    decide (Q.Le (Q.abs ((F.pa + F.pa + fkq D.P F.dl) * fkq D.P x1)) (mq D.M'))))) true

/-- **The interval check of generation 4.** -/
def fkChkI (D : PxPar) (G : PyPar) (F : FkPar) (Y : List WbY) (b : FkBlk) (xb x0 x1 : Int) : Bool :=
  fkNn xb && (fkNn (x0 + -xb) && (fkNn (x1 + -x0) && (fkNn (b.xe + -x1) &&
  (decide (Q.Le 0 (pyR D (fkq D.P xb) (fkq D.P x0))) && (decide (Q.Le (Q.abs (pyR D (fkq D.P xb) (fkq D.P x0))) (mq G.MR)) &&
  (decide (Q.Le (Q.abs ((D.a + D.a) * fkq D.P x1)) (mq D.M')) &&
  (fkPrOK D G F xb x0 x1 && fkNn (fkLBI D G F Y b xb x0 x1 + -F.ep))))))))

abbrev FkEnc (D : PxPar) (B : PzB) (x : Q) : Prop :=
  R.Le (R.ofQ B.cL) (R.cos (R.ofQ (pxTh D x))) ∧ R.Le (R.cos (R.ofQ (pxTh D x))) (R.ofQ B.cH) ∧
  R.Le (R.ofQ B.sL) (R.sin (R.ofQ (pxTh D x))) ∧ R.Le (R.sin (R.ofQ (pxTh D x))) (R.ofQ B.sH)

theorem fk_ileq {P : Nat} {a b : Int} (h : fkNn (b + -a) = true) : R.Le (R.ofQ (fkq P a)) (R.ofQ (fkq P b)) :=
  R.ofQ_le (fkq_le (by have := fkNn_t h; omega))

/-- The prime piece in slope form and its bound. -/
theorem fk_zp {D : PxPar} {G : PyPar} (hG : PxGood D) (hP : pyGoodB D G = true) {F : FkPar} (hF : fkParOK D F = true)
    {κ ℓ : R} (hk1 : R.Le (R.ofQ (fkq D.P F.kL)) κ) (hk2 : R.Le κ (R.ofQ (fkq D.P F.kH)))
    (hl1 : R.Le (R.ofQ (F.pa + F.pa)) ℓ) (hl2 : R.Le ℓ (R.ofQ (F.pa + F.pa) + R.ofQ (fkq D.P F.dl))) {B2 : PzB} {xb x0 x1 : Int}
    (hB2 : F.pr = true → FkEnc (fkD2 D F.pa) B2 (fkq D.P xb)) (hpr : fkPrOK D G F xb x0 x1 = true) (hb0 : 0 ≤ xb) (hb1 : xb ≤ x0)
    (h01 : x0 ≤ x1) {u : R} (hu0 : R.Le (R.ofQ (fkq D.P x0)) u) (hu1 : R.Le u (R.ofQ (fkq D.P x1))) :
    ∃ Z0 Zu : R, PsAE (u + -R.ofQ (fkq D.P x0)) Z0 Zu (fkP D.P (fkZp D G F B2 xb x0 x1)) ∧
      R.Le Zu (-(κ * R.cos (ℓ * u)) + R.ofQ (fkq (D.P + D.P) (fkDl D.P F x1))) := by
  simp only [fkParOK, Bool.and_eq_true, decide_eq_true_eq] at hF
  obtain ⟨_, _, _, _, _, hkL, hdl, hpa, _⟩ := hF
  have hk0 : R.Le (R.ofQ 0) κ := R.le_trans (R.ofQ_le (fkq_nn (fkNn_t hkL))) hk1
  have ht : R.Le (R.ofQ 0) (u + -R.ofQ (fkq D.P x0)) := py_dnn hu0
  have hu : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (fkq_nn (Int.le_trans hb0 hb1))) hu0
  unfold fkZp fkDl
  unfold fkPrOK at hpr
  cases hp : F.pr
  · refine ⟨R.ofQ 0, R.ofQ 0, fk_zero D.P _ ht, ?_⟩
    have cs : R.Le (κ * R.cos (ℓ * u)) (R.ofQ (fkq D.P F.kH)) :=
      R.le_trans (R.mul_le_mul_left' hk0 (R.le_trans (R.le_abs_self' _) (R.abs_cos_le_one _)))
        (R.le_trans (R.le_of_eqv (RE.eqv [κ] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc)) hk2)
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl (-(κ * R.cos (ℓ * u)))) (R.le_trans cs (R.le_of_eqv (RE.eqv []
      (e1 := .const (fkq D.P F.kH)) (e2 := .const (fkq (D.P + D.P) (F.kH * ((2 ^ D.P : Nat) : Int)))) fun v => fk_shl D.P F.kH))))
    exact RE.eqv [κ * R.cos (ℓ * u)] (e1 := .const 0) (e2 := .add (.neg (.var 0)) (.var 0)) fun v => by qrc
  · rw [hp] at hpr
    simp only [cond, Bool.and_eq_true, decide_eq_true_eq] at hpr
    obtain ⟨hr0, hrM, hM, hMb⟩ := hpr
    have T := fk_trig (D := fkD2 D F.pa) hpa hG.hM' hP (hB2 hp) hr0 hrM (fkq_nn (Int.le_trans hb0 hb1)) (fkq_le h01) hM hu0 hu1
    have Z := fk_neg (fk_cmI (fkNn_t hkL) hk1 hk2 ht T.1)
    refine ⟨_, _, Z, ?_⟩
    exact fk_prime hG.hM' hk0 hk2 hl1 hl2 (Q.le_trans (Q.le_of_eqv (show Q.Eqv 0 (0 + 0) by decide)) (Q.add_le_add hpa hpa)) hu hu1
      (fkNn_t hdl) hMb

/-- `Cx.ps_comb` with integer whole-interval enclosures. -/
theorem fk_comb {P : Nat} {t c0 W0 Wu Fu A0 Au C0 Cu B0 Bu V0 Vu : R} {h c0L fL sF : Q} {w a c b v : PsQ} {cw vw : Int × Int}
    (ht : R.Le (R.ofQ 0) t) (hth : R.Le t (R.ofQ h)) (hc0 : R.Le (R.ofQ c0L) c0) (hF : R.Le (R.ofQ fL + t * R.ofQ sF) Fu)
    (hW : PsAE t W0 Wu w) (hA : PsAE t A0 Au a) (hC : PsAE t C0 Cu c) (hcw1 : R.Le (R.ofQ (fkq P cw.1)) Cu)
    (hcw2 : R.Le Cu (R.ofQ (fkq P cw.2))) (hB : PsAE t B0 Bu b) (hV : PsAE t V0 Vu v) (hvw1 : R.Le (R.ofQ (fkq P vw.1)) Vu)
    (hvw2 : R.Le Vu (R.ofQ (fkq P vw.2))) :
    R.Le (R.ofQ (psLBc h c0L fL sF w a c b v (fkq P cw.1, fkq P cw.2) (fkq P vw.1, fkq P vw.2))) (c0 + (Wu + Fu) + (Au * Cu + Bu * Vu)) :=
  ps_comb (cw := (fkq P cw.1, fkq P cw.2)) (vw := (fkq P vw.1, fkq P vw.2)) ht hth hc0 hF hW hA hC hcw1 hcw2 hB hV hvw1 hvw2

set_option maxHeartbeats 2000000 in
/-- **The interval lemma of generation 4**: one evaluation of `Cx.fkChkI` gives `ε ≤ pzR(u) − κ cos(ℓu)` on `[x₀, x₁]`. -/
theorem fk_int {D : PxPar} {G : PyPar} (hG : PxGood D) (hP : pyGoodB D G = true) {F : FkPar} (hF : fkParOK D F = true)
    {κ ℓ : R} (hk1 : R.Le (R.ofQ (fkq D.P F.kL)) κ) (hk2 : R.Le κ (R.ofQ (fkq D.P F.kH)))
    (hl1 : R.Le (R.ofQ (F.pa + F.pa)) ℓ) (hl2 : R.Le ℓ (R.ofQ (F.pa + F.pa) + R.ofQ (fkq D.P F.dl)))
    (Y : List WbY) (hY : fkDY D.P Y = true) (hX : fkDX D.P D.L = true) {b : FkBlk} {xb x0 x1 : Int}
    (hB : FkEnc D b.B (fkq D.P xb)) (hB2 : F.pr = true → FkEnc (fkD2 D F.pa) b.B2 (fkq D.P xb)) (hm : 0 ≤ b.m)
    (hFar : ∀ u : R, R.Le (R.ofQ (fkq D.P xb)) u → R.Le u (R.ofQ (fkq D.P b.xe)) →
      R.Le (R.ofQ (fkq D.P b.tb) + (u * u + -R.ofQ (fkq D.P xb * fkq D.P xb)) * R.ofQ (fkq D.P b.m)) (pyWt G.K0 (D.K - G.K0) u))
    (hchk : fkChkI D G F Y b xb x0 x1 = true) {u : R} (hu0 : R.Le (R.ofQ (fkq D.P x0)) u) (hu1 : R.Le u (R.ofQ (fkq D.P x1))) :
    R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u + -(κ * R.cos (ℓ * u))) := by
  have hF' := hF
  simp only [fkParOK, Bool.and_eq_true, decide_eq_true_eq] at hF'
  obtain ⟨heL, heH, heL0, hc0, hep, _, _, _, hP1⟩ := hF'
  have hPg := hP
  simp only [pyGoodB, Bool.and_eq_true, decide_eq_true_eq] at hPg
  obtain ⟨hK0, _, _⟩ := hPg
  simp only [fkChkI, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hb0, hb1, h01, h1e, hr0, hrM, hM, hpr, hε⟩ := hchk
  have ib0 : 0 ≤ xb := fkNn_t hb0
  have ib1 : xb ≤ x0 := by have := fkNn_t hb1; omega
  have i01 : x0 ≤ x1 := by have := fkNn_t h01; omega
  have i1e : x1 ≤ b.xe := by have := fkNn_t h1e; omega
  have i0 : 0 ≤ x0 := Int.le_trans ib0 ib1
  have ht : R.Le (R.ofQ 0) (u + -R.ofQ (fkq D.P x0)) := py_dnn hu0
  have hth : R.Le (u + -R.ofQ (fkq D.P x0)) (R.ofQ (fkq D.P (x1 + -x0))) :=
    R.le_trans (R.add_le_add hu1 (R.le_refl _)) (R.le_of_eqv (R.eqv_symm (fk_subR D.P x1 x0)))
  -- trig
  have T := fk_trig hG.ha hG.hM' hP hB hr0 hrM (fkq_nn i0) (fkq_le i01) hM hu0 hu1
  have Cw := fk_wh T.1 ht hth
  have Sw := fk_wh T.2 ht hth
  have V := fk_V i0 T.2 Sw.1 Sw.2 ht
  have Vw := fk_wh V ht hth
  -- coefficients
  have he1 : R.Le (R.ofQ (fkq D.P F.eL)) (R.exp (R.ofQ D.a)) := R.le_trans (R.ofQ_le heL) hG.hE1
  have he2 : R.Le (R.exp (R.ofQ D.a)) (R.ofQ (fkq D.P F.eH)) := R.le_trans hG.hE2 (R.ofQ_le heH)
  have E := fk_pole hP1 (fkNn_t heL0) he1 he2 hu0 hu1
  have X := fk_xs D.P hu0 hu1 D.L hX
  have Ys := fk_ys D.P hu0 hu1 Y hY
  have AA := fk_add ht (fk_add ht E X.1) Ys.1
  have e2 : ∀ y : R, R.Eqv (y + y) (R.ofQ (mq 2) * y) := fun y =>
    RE.eqv [y] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by qrc
  have E2 := fk_cg (e2 _) (e2 _) (fk_add ht E E)
  have BB := fk_add ht (fk_add ht E2 X.2) Ys.2
  have W := fk_ws hP1 hu0 hu1 G.K0
  obtain ⟨Z0, Zu, Zf, hZ⟩ := fk_zp hG hP hF hk1 hk2 hl1 hl2 hB2 hpr ib0 ib1 i01 hu0 hu1
  have WZ := fk_add ht W Zf
  -- far terms
  have hxb : R.Le (R.ofQ (fkq D.P xb)) u := R.le_trans (R.ofQ_le (fkq_le ib1)) hu0
  have hxe : R.Le u (R.ofQ (fkq D.P b.xe)) := R.le_trans hu1 (R.ofQ_le (fkq_le i1e))
  have FF := R.le_trans (ps_fslope (tb := fkq D.P b.tb) (xb := fkq D.P xb) (fkq_nn hm) hu0) (hFar u hxb hxe)
  have qfL : Q.Le (fkq (D.P + D.P) (fkFL D.P b xb x0))
      (fkq D.P b.tb + (fkq D.P x0 * fkq D.P x0 + -(fkq D.P xb * fkq D.P xb)) * fkq D.P b.m) := by
    refine Q.le_trans (Q.le_of_eqv (fkq_add _ _ _)) (Q.add_le_add (Q.le_of_eqv (fkq_shl D.P D.P b.tb))
      (Q.le_trans (fkq_dn (D.P + D.P) D.P _) (Q.le_of_eqv ?_)))
    fkr
  have qsF : Q.Eqv (fkq (D.P + D.P) ((x0 + x0) * b.m)) ((fkq D.P x0 + fkq D.P x0) * fkq D.P b.m) := by fkr
  have hFl : R.Le (R.ofQ (fkq (D.P + D.P) (fkFL D.P b xb x0)) +
      (u + -R.ofQ (fkq D.P x0)) * R.ofQ (fkq (D.P + D.P) ((x0 + x0) * b.m))) (pyWt G.K0 (D.K - G.K0) u) :=
    R.le_trans (R.add_le_add (R.ofQ_le qfL) (R.mul_le_mul_left' ht (R.ofQ_le (Q.le_of_eqv qsF)))) FF
  have hc0' : R.Le (R.ofQ (fkq (D.P + D.P) F.c0)) (wbc0 D.K) := R.le_trans (R.ofQ_le hc0) hG.hc0
  have cmb := fk_comb (P := D.P) ht hth hc0' hFl WZ AA T.1 Cw.1 Cw.2 BB V Vw.1 Vw.2
  have lbc := fk_lbc D.P (x1 + -x0) F.c0 (fkFL D.P b xb x0) ((x0 + x0) * b.m) (fkWZ D G F b xb x0 x1) (fkAc D F Y x0 x1)
    (fkC D G b xb x0 x1) (fkBc D F Y x0 x1) (fkVv D G b xb x0 x1) (fkWh D.P (fkC D G b xb x0 x1) (x1 + -x0))
    (fkWh D.P (fkVv D G b xb x0 x1) (x1 + -x0))
  have hle : F.ep ≤ fkLBI D G F Y b xb x0 x1 := by have := fkNn_t hε; omega
  have grp := ps_grp D.a D.K D.L Y hK0 u
  have L1 := R.le_trans (R.ofQ_le (Q.le_trans hep (fkq_le hle))) (R.le_trans (R.le_of_eqv (fk_addR (D.P + D.P) _ _))
      (R.add_le_add (R.ofQ_le lbc) (R.le_of_eqv (fk_negR (D.P + D.P) (fkDl D.P F x1)))))
  refine R.le_trans L1 (R.le_trans (R.add_le_add cmb (R.le_refl _)) ?_)
  have hZ' : R.Le (Zu + -R.ofQ (fkq (D.P + D.P) (fkDl D.P F x1))) (-(κ * R.cos (ℓ * u))) :=
    R.le_trans (R.add_le_add hZ (R.le_refl _)) (R.le_of_eqv (RE.eqv [-(κ * R.cos (ℓ * u)), R.ofQ (fkq (D.P + D.P) (fkDl D.P F x1))]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun v => by qrc))
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_of_eqv (R.eqv_symm grp)) hZ')
  exact RE.eqv [wbc0 D.K, pxWs G.K0 u, Zu, pyWt G.K0 (D.K - G.K0) u,
      (R.exp (R.ofQ D.a) * pxw (invSucc 1) (3 + 1) u + pyXA D.L u + pzYA Y u) * pxc D.a u +
        (R.ofQ (mq 2) * (R.exp (R.ofQ D.a) * pxw (invSucc 1) (3 + 1) u) + pyXB D.L u + pzYB Y u) * (u * pxs D.a u),
      R.ofQ (fkq (D.P + D.P) (fkDl D.P F x1))]
    (e1 := .add (.add (.add (.var 0) (.add (.add (.var 1) (.var 2)) (.var 3))) (.var 4)) (.neg (.var 5)))
    (e2 := .add (.add (.add (.var 0) (.add (.var 1) (.var 3))) (.var 4)) (.add (.var 2) (.neg (.var 5)))) fun v => by qrc

/-! ## Blocks, chains and the cover -/

def fkB2OK (D : PxPar) (F : FkPar) (x : Int) (b : FkBlk) : Bool :=
  cond F.pr (pzBOK (fkD2 D F.pa) (fkq D.P x) && (decide (Q.Le b.B2.cL (pzBlk (fkD2 D F.pa) (fkq D.P x)).cL) &&
    (decide (Q.Le (pzBlk (fkD2 D F.pa) (fkq D.P x)).cH b.B2.cH) && (decide (Q.Le b.B2.sL (pzBlk (fkD2 D F.pa) (fkq D.P x)).sL) &&
    decide (Q.Le (pzBlk (fkD2 D F.pa) (fkq D.P x)).sH b.B2.sH))))) true

/-- The block data are valid for a block starting at `x` (checked once per block). -/
def fkBlkOK (D : PxPar) (G : PyPar) (F : FkPar) (x : Int) (b : FkBlk) : Bool :=
  fkNn x && (pzBOK D (fkq D.P x) && (decide (Q.Le b.B.cL (pzBlk D (fkq D.P x)).cL) && (decide (Q.Le (pzBlk D (fkq D.P x)).cH b.B.cH) &&
  (decide (Q.Le b.B.sL (pzBlk D (fkq D.P x)).sL) && (decide (Q.Le (pzBlk D (fkq D.P x)).sH b.B.sH) && (fkB2OK D F x b &&
  (decide (Q.Le (fkq D.P b.tb) (pyTB D G (fkq D.P x))) &&
  (decide (Q.Le (fkq D.P b.m) (psFm D.P (fkq D.P x) (fkq D.P b.xe) G.K0 (D.K - G.K0))) && fkNn b.m))))))))

theorem fk_blkOK {D : PxPar} {G : PyPar} {F : FkPar} {x : Int} {b : FkBlk} (h : fkBlkOK D G F x b = true) :
    FkEnc D b.B (fkq D.P x) ∧ (F.pr = true → FkEnc (fkD2 D F.pa) b.B2 (fkq D.P x)) ∧ 0 ≤ b.m ∧
    ∀ u : R, R.Le (R.ofQ (fkq D.P x)) u → R.Le u (R.ofQ (fkq D.P b.xe)) →
      R.Le (R.ofQ (fkq D.P b.tb) + (u * u + -R.ofQ (fkq D.P x * fkq D.P x)) * R.ofQ (fkq D.P b.m)) (pyWt G.K0 (D.K - G.K0) u) := by
  simp only [fkBlkOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, hB, c1, c2, s1, s2, h2, htb, hm1, hm0⟩ := h
  have Bk := pz_blk D hB
  have hx0 : Q.Le 0 (fkq D.P x) := fkq_nn (fkNn_t h0)
  refine ⟨⟨R.le_trans (R.ofQ_le c1) Bk.1, R.le_trans Bk.2.1 (R.ofQ_le c2), R.le_trans (R.ofQ_le s1) Bk.2.2.1,
    R.le_trans Bk.2.2.2 (R.ofQ_le s2)⟩, fun hp => ?_, fkNn_t hm0, fun u hb he => ?_⟩
  · unfold fkB2OK at h2; rw [hp] at h2
    simp only [cond, Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨hB2, d1, d2, d3, d4⟩ := h2
    have Bk2 := pz_blk (fkD2 D F.pa) hB2
    exact ⟨R.le_trans (R.ofQ_le d1) Bk2.1, R.le_trans Bk2.2.1 (R.ofQ_le d2), R.le_trans (R.ofQ_le d3) Bk2.2.2.1,
      R.le_trans Bk2.2.2.2 (R.ofQ_le d4)⟩
  · have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le hx0) hb
    have d0 : R.Le (R.ofQ 0) (u * u + -R.ofQ (fkq D.P x * fkq D.P x)) :=
      py_dnn (R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (rmul_le2 hb hb hu0 (R.ofQ_le hx0)))
    exact R.le_trans (R.add_le_add (R.ofQ_le htb) (R.mul_le_mul_left' d0 (R.ofQ_le hm1)))
      (ps_far D.P hx0 G.K0 hb he (D.K - G.K0) (ps_wtok D.P (pz_sq0 _) G.K0 _) (ps_fmok D.P G.K0 _))

def fkLast : Int → List Int → Int
  | x, [] => x
  | _, y :: r => fkLast y r

/-- Intervals `[x_i, x_{i+1} + dk]` of one chunk. -/
def fkChkL (D : PxPar) (G : PyPar) (F : FkPar) (Y : List WbY) (b : FkBlk) (xb dk : Int) : List Int → Bool
  | [] => true
  | [_] => true
  | x :: y :: r => fkChkI D G F Y b xb x (y + dk) && fkChkL D G F Y b xb dk (y :: r)

/-- The hypotheses of the whole cover, bundled. -/
structure FkHyp (D : PxPar) (G : PyPar) (F : FkPar) (κ ℓ : R) (Y : List WbY) : Prop where
  hG : PxGood D
  hP : pyGoodB D G = true
  hF : fkParOK D F = true
  hk1 : R.Le (R.ofQ (fkq D.P F.kL)) κ
  hk2 : R.Le κ (R.ofQ (fkq D.P F.kH))
  hl1 : R.Le (R.ofQ (F.pa + F.pa)) ℓ
  hl2 : R.Le ℓ (R.ofQ (F.pa + F.pa) + R.ofQ (fkq D.P F.dl))
  hY : fkDY D.P Y = true
  hX : fkDX D.P D.L = true

abbrev FkGoal (D : PxPar) (κ ℓ : R) (Y : List WbY) (u : R) : Prop := R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u + -(κ * R.cos (ℓ * u)))

theorem fk_chkL {D : PxPar} {G : PyPar} {F : FkPar} {κ ℓ : R} {Y : List WbY} (H : FkHyp D G F κ ℓ Y) {b : FkBlk} {xb dk : Int}
    {k : Nat} (hdk : Q.Le (invSucc k + invSucc k) (fkq D.P dk)) (hB : FkEnc D b.B (fkq D.P xb))
    (hB2 : F.pr = true → FkEnc (fkD2 D F.pa) b.B2 (fkq D.P xb)) (hm : 0 ≤ b.m)
    (hFar : ∀ u : R, R.Le (R.ofQ (fkq D.P xb)) u → R.Le u (R.ofQ (fkq D.P b.xe)) →
      R.Le (R.ofQ (fkq D.P b.tb) + (u * u + -R.ofQ (fkq D.P xb * fkq D.P xb)) * R.ofQ (fkq D.P b.m)) (pyWt G.K0 (D.K - G.K0) u)) :
    ∀ (xs : List Int) (x : Int), fkChkL D G F Y b xb dk (x :: xs) = true →
    ∀ u : R, R.Le (R.ofQ (fkq D.P x)) u → (R.Le (R.ofQ (fkq D.P (fkLast x xs))) u → FkGoal D κ ℓ Y u) → FkGoal D κ ℓ Y u
  | [], x, _, u, hx, ht => ht hx
  | y :: r, x, h, u, hx, ht => by
    simp only [fkChkL, Bool.and_eq_true] at h
    rcases shDich u (fkq D.P y) k with h1 | h1
    · have h1' : R.Le u (R.ofQ (fkq D.P (y + dk))) := R.le_trans h1 (R.ofQ_le (Q.le_trans
        (Q.le_of_eqv (show Q.Eqv (fkq D.P y + invSucc k + invSucc k) (fkq D.P y + (invSucc k + invSucc k)) by
          unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring))
        (Q.le_trans (Q.add_le_add (Q.le_refl _) hdk) (Q.le_of_eqv (Q.eqv_symm (fkq_add _ _ _))))))
      exact fk_int H.hG H.hP H.hF H.hk1 H.hk2 H.hl1 H.hl2 Y H.hY H.hX hB hB2 hm hFar h.1 hx h1'
    · exact fk_chkL H hdk hB hB2 hm hFar r y h.2 u h1 ht

/-- The chunks of a block. -/
def fkChunks (D : PxPar) (G : PyPar) (F : FkPar) (Y : List WbY) (b : FkBlk) (xb dk : Int) : Int → List (List Int) → Bool
  | _, [] => true
  | x, c :: cs => fkChkL D G F Y b xb dk (x :: c) && fkChunks D G F Y b xb dk (fkLast x c) cs

def fkEndB : Int → List (List Int) → Int
  | x, [] => x
  | x, c :: cs => fkEndB (fkLast x c) cs

/-- **The block check** of generation 4. -/
def fkChkB (D : PxPar) (G : PyPar) (F : FkPar) (Y : List WbY) (dk x : Int) (b : FkBlk) : Bool :=
  fkBlkOK D G F x b && fkChunks D G F Y b x dk x b.cs

def fkChkC (D : PxPar) (G : PyPar) (F : FkPar) (Y : List WbY) (dk : Int) : Int → List FkBlk → Bool
  | _, [] => true
  | x, b :: bs => fkChkB D G F Y dk x b && fkChkC D G F Y dk (fkEndB x b.cs) bs

def fkEnd : Int → List FkBlk → Int
  | x, [] => x
  | x, b :: bs => fkEnd (fkEndB x b.cs) bs

theorem fk_chunks {D : PxPar} {G : PyPar} {F : FkPar} {κ ℓ : R} {Y : List WbY} (H : FkHyp D G F κ ℓ Y) {dk : Int} {k : Nat}
    (hdk : Q.Le (invSucc k + invSucc k) (fkq D.P dk)) {xb : Int} {b : FkBlk} (hb : fkBlkOK D G F xb b = true) :
    ∀ (cs : List (List Int)) (x : Int), fkChunks D G F Y b xb dk x cs = true →
    ∀ u : R, R.Le (R.ofQ (fkq D.P x)) u → (R.Le (R.ofQ (fkq D.P (fkEndB x cs))) u → FkGoal D κ ℓ Y u) → FkGoal D κ ℓ Y u
  | [], x, _, u, hx, ht => ht hx
  | c :: cs, x, h, u, hx, ht => by
    simp only [fkChunks, Bool.and_eq_true] at h
    have V := fk_blkOK hb
    exact fk_chkL H hdk V.1 V.2.1 V.2.2.1 V.2.2.2 c x h.1 u hx (fun h2 => fk_chunks H hdk hb cs (fkLast x c) h.2 u h2 ht)

theorem fk_covB {D : PxPar} {G : PyPar} {F : FkPar} {κ ℓ : R} {Y : List WbY} (H : FkHyp D G F κ ℓ Y) {dk : Int} {k : Nat}
    (hdk : Q.Le (invSucc k + invSucc k) (fkq D.P dk)) :
    ∀ (bs : List FkBlk) (x : Int), fkChkC D G F Y dk x bs = true →
    ∀ u : R, R.Le (R.ofQ (fkq D.P x)) u → (R.Le (R.ofQ (fkq D.P (fkEnd x bs))) u → FkGoal D κ ℓ Y u) → FkGoal D κ ℓ Y u
  | [], x, _, u, hx, ht => ht hx
  | b :: bs, x, h, u, hx, ht => by
    simp only [fkChkC, fkChkB, Bool.and_eq_true] at h
    exact fk_chunks H hdk h.1.1 b.cs x h.1.2 u hx (fun h2 => fk_covB H hdk bs (fkEndB x b.cs) h.2 u h2 ht)

/-- The margin used near `0` and in the tail: `ε + κ_H`. -/
abbrev fkDe (D : PxPar) (F : FkPar) : PxPar := { D with ε := D.ε + fkq D.P F.kH }

theorem fk_shift {D : PxPar} {F : FkPar} {κ ℓ : R} {Y : List WbY} (hk1 : R.Le (R.ofQ (fkq D.P F.kL)) κ)
    (hk2 : R.Le κ (R.ofQ (fkq D.P F.kH))) (hkL : 0 ≤ F.kL) {u : R} (h : R.Le (R.ofQ (fkDe D F).ε) (pzR D.a D.K D.L Y u)) :
    FkGoal D κ ℓ Y u := by
  have hk0 : R.Le (R.ofQ 0) κ := R.le_trans (R.ofQ_le (fkq_nn hkL)) hk1
  have cs : R.Le (κ * R.cos (ℓ * u)) (R.ofQ (fkq D.P F.kH)) :=
    R.le_trans (R.mul_le_mul_left' hk0 (R.le_trans (R.le_abs_self' _) (R.abs_cos_le_one _)))
      (R.le_trans (R.le_of_eqv (RE.eqv [κ] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc)) hk2)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add h (R.neg_le_neg cs)) (R.le_of_eqv ?_))
  · exact RE.eqv [] (e1 := .const D.ε) (e2 := .add (.const (D.ε + fkq D.P F.kH)) (.neg (.const (fkq D.P F.kH)))) fun v => by qrc
  · exact R.eqv_refl _

/-- **The certificate inequality on `ℝ`, generation 4**: `ε ≤ pzR(u) − κ cos(ℓu)` for every real `u`. -/
theorem fk_all {D : PxPar} {G : PyPar} {F : FkPar} {κ ℓ : R} {Y : List WbY} (H : FkHyp D G F κ ℓ Y) {dk : Int} {k : Nat}
    (hdk : Q.Le (invSucc k + invSucc k) (fkq D.P dk)) (bs : List FkBlk) (h0 : pzChk0 (fkDe D F) Y k = true)
    (hL : fkChkC D G F Y dk 0 bs = true) (hT : pzTailOK (fkDe D F) Y (fkq D.P (fkEnd 0 bs)) = true) (u : R) : FkGoal D κ ℓ Y u := by
  have hF := H.hF
  simp only [fkParOK, Bool.and_eq_true, decide_eq_true_eq] at hF
  have hkL : 0 ≤ F.kL := fkNn_t hF.2.2.2.2.2.1
  have G' : PxGood (fkDe D F) := ⟨H.hG.ha, H.hG.hNT, H.hG.heT, H.hG.hM', H.hG.hE1, H.hG.hE2, H.hG.heL, H.hG.hc0⟩
  have main : ∀ v : R, R.Le (R.ofQ 0) v → FkGoal D κ ℓ Y v := fun v hv =>
    fk_covB H hdk bs 0 hL v (R.le_trans (R.ofQ_le (Q.le_of_eqv (fkq_zero D.P))) hv)
      (fun h => fk_shift H.hk1 H.hk2 hkL (pz_tail G' Y hT h))
  rcases shDich u 0 k with h1 | h1
  · rcases shDich (-u) 0 k with h2 | h2
    · exact fk_shift H.hk1 H.hk2 hkL (pz_zero G' Y h0 (R.le_trans h1 (R.le_of_eqv (RE.eqv [] (e1 := .const (0 + invSucc k + invSucc k))
        (e2 := .const (pxDel k)) fun v => by qrc))) (R.le_trans h2 (R.le_of_eqv (RE.eqv [] (e1 := .const (0 + invSucc k + invSucc k))
        (e2 := .const (pxDel k)) fun v => by qrc))))
    · have m := main (-u) h2
      have ec : R.Eqv (R.cos (ℓ * -u)) (R.cos (ℓ * u)) :=
        R.eqv_trans (R.cos_respects (RE.eqv [ℓ, u] (e1 := .mul (.var 0) (.neg (.var 1))) (e2 := .neg (.mul (.var 0) (.var 1)))
          fun v => by qrc)) (R.cos_neg _)
      exact R.le_trans m (R.le_of_eqv (R.add_respects (pz_even D.a D.K D.L Y u) (R.neg_respects (R.mul_respects (R.eqv_refl _) ec))))
  · exact main u h1

end Cx

end TDLean.Constructive
