/-
  TDLean.Constructive.CxDHArch -- **W1190: the archimedean term of the Davenport–Heilbronn explicit formula
  (shift 3/4) and the conductor term `log(5/π)`, in closed form with certified enclosures (the DH control, step 3)**.

  CONTROL, NOT PROGRESS ON RH. The Davenport–Heilbronn function is a function KNOWN TO VIOLATE ITS OWN Riemann
  hypothesis; it has a functional equation of ζ's kind (completed function `(5/π)^{(s+1)/2} Γ((s+1)/2) f(s)`) but no
  Euler product. The control (W1188–W1192) shows that the Weil-positivity criterion of moves 16–18 is a real
  constraint which the functional equation alone does not imply. Nothing here says anything about ζ; RH stays open.

  For a spectral weight `L` (pairs `(λ_j, c_j)`, `λ_j ≥ 0`), with `g(0) = Σ c_jλ_j³/6`, `M₀ = Σ c_j`, `M₁ = Σ c_jλ_j`
  (the tower's `gS0q`, `spM0q`, `spM1q`):
  * **`Cx.dhG3`** `= Σ_k (k+3/4)^{−4}·Σ_j c_j (e^{−λ_j(2k+3/2)} − [λ_j = 0])` (a `dLim`, `Cx.dbE3`) and
    **`Cx.dhGt`** `= dhG3 + (Σ_{λ_j=0} c_j)·ζ(4,¾)`, the full `G′ = Σ_k (k+3/4)^{−4}Σ_j c_j e^{−λ_j(2k+3/2)}` (the
    terms with `λ_j = 0` summed in closed form, so the run converges fast);
  * **`Cx.dhArch L G`** `= πg(0)(S′ − γ) − (π/4)M₁ζ(3,¾) + (π/8)M₀ζ(4,¾) − (π/8)G`, `S′ = ψ(¾) + γ` — the
    W1011 closed form (`Cx.wPsiG`, shift 1/4) at the shift 3/4 of the odd Γ-factor `Γ((s+1)/2)`. It is the
    archimedean term `∫ ĝ(t) Re ψ(¾ + it/2) dt` (Lean units, `×π` like `qSh`) by the computation of W1009–W1011 with
    `2k + ½` replaced by `2k + 3/2`; that identity is classical and is NOT re-proved here: for the DH control the
    closed form is the definition (checked numerically against the integral to `10⁻¹³`,
    `/home/dev/pureport/port308/dh/py/archform.py`);
  * **`Cx.dhLog L`** `= πg(0)(log 5 − log π)` (the conductor term of `(5/π)^{s/2}`);
  * enclosures: **`Cx.dhG3_in`**, `Cx.dhGt_in` (run of `20 + m` terms, `2⁻⁶⁰` rounding of every term and partial sum, tail by `Cx.dhcUZ4`), `Cx.dhArch_in`,
    `Cx.dhLog_in`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDHCoef
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

local macro "dqa" : tactic =>
  `(tactic| ((try simp only [RE.ev]); unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

/-! ## The exponential sum at the shift 3/4 -/

/-- `2k + 3/2`. -/
abbrev pyk3 (k : Nat) : Q := mq (2 * k) + ⟨3, 2, by decide⟩

/-- `e^{−λ(2k+3/2)}`. -/
abbrev eLm3 (l : Q) (k : Nat) : R := R.exp (-R.ofQ (l * pyk3 k))

/-- `1` if `λ = 0`, else `0` (the terms with `λ = 0` are summed in closed form, `ζ(4, 3/4)`). -/
def dhzq (l : Q) : Q := if l.num = 0 then 1 else 0

/-- `Σ_j c_j (e^{−λ_j(2k+3/2)} − [λ_j = 0])`. -/
def spE3 (k : Nat) : List (Q × Q) → R
  | [] => R.ofQ 0
  | p :: L => R.ofQ p.2 * (eLm3 p.1 k + R.ofQ (-dhzq p.1)) + spE3 k L

/-- `Σ_{λ_j = 0} c_j`. -/
def spZq : List (Q × Q) → Q
  | [] => 0
  | p :: L => (if p.1.num = 0 then p.2 else 0) + spZq L

/-- The `k`-th term `(k+3/4)^{−4}·spE3 k L`. -/
abbrev wfE3 (L : List (Q × Q)) (k : Nat) : Cx := ofR (R.ofQ (dhT3 2 k) * spE3 k L)

theorem pyk3_nn (k : Nat) : Q.Le 0 (pyk3 k) := Q.add_nonneg (ofInt_nonneg _) (by decide)

theorem eLm3_arg {l : Q} (h : Q.Le 0 l) (k : Nat) : R.Le (-R.ofQ (l * pyk3 k)) (R.ofQ 0) :=
  R.le_trans (R.neg_le_neg (R.ofQ_le (Q.mul_nonneg h (pyk3_nn k))))
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by dqa))

theorem eLm3_z {l : Q} (h : l.num = 0) (k : Nat) : R.Eqv (eLm3 l k) (R.ofQ 1) := by
  have q0 : Q.Eqv (l * pyk3 k) 0 := by
    unfold Q.Eqv; simp only [mul_num, h, Int.zero_mul, show (0 : Q).num = 0 from rfl]
  have e : R.Eqv (-R.ofQ (l * pyk3 k)) (R.ofQ 0) := R.eqv_trans (R.neg_respects (R.ofQ_eqv q0))
    (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by dqa)
  exact R.eqv_trans (R.exp_respects e) R.exp_zero

theorem ez_zero {l : Q} (h : l.num = 0) (k : Nat) : R.Eqv (eLm3 l k + R.ofQ (-dhzq l)) (R.ofQ 0) := by
  rw [show dhzq l = 1 from if_pos h]
  exact R.eqv_trans (R.add_respects (eLm3_z h k) (R.eqv_refl _))
    (RE.eqv [] (e1 := .add (.const 1) (.const (-1))) (e2 := .const 0) fun _ => by dqa)

theorem ez_pos {l : Q} (h : ¬ l.num = 0) (k : Nat) : R.Eqv (eLm3 l k + R.ofQ (-dhzq l)) (eLm3 l k) := by
  rw [show dhzq l = 0 from if_neg h]
  exact RE.eqv [eLm3 l k] (e1 := .add (.var 0) (.const (-0))) (e2 := .var 0) fun _ => by dqa

theorem ez_bd {l : Q} (h0 : Q.Le 0 l) (k : Nat) : R.Le (R.abs (eLm3 l k + R.ofQ (-dhzq l))) (R.ofQ (mq 1)) := by
  by_cases hz : l.num = 0
  · exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (ez_zero hz k)) (R.abs_of_nonneg (R.le_refl _))))
      (R.ofQ_le (by decide))
  · exact R.le_trans (R.le_of_eqv (R.abs_respects (ez_pos hz k))) (exp_abs1 (eLm3_arg h0 k))

theorem spE3_bd (k : Nat) : ∀ L : List (Q × Q), SpecPos L → R.Le (R.abs (spE3 k L)) (R.ofQ (spAbsq L))
  | [], _ => R.le_of_eqv (R.eqv_trans (R.abs_of_nonneg (R.le_refl _)) (R.eqv_refl _))
  | p :: L, ⟨h0, hL⟩ => by
    have t : R.Le (R.abs (R.ofQ p.2 * (eLm3 p.1 k + R.ofQ (-dhzq p.1)))) (R.ofQ (Q.abs p.2)) :=
      R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (rmul_le2 (R.abs_ofQ_le (Q.le_refl _))
        (ez_bd h0 k) (R.ofQ_le (Q.abs_nonneg _)) (R.abs_nonneg _)) (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const (Q.abs p.2)) (.const (mq 1))) (e2 := .const (Q.abs p.2))
          fun _ => by simp only [RE.ev]; generalize Q.abs p.2 = x; dqa)))
    exact R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add t (spE3_bd k L hL)) (R.le_of_eqv R.ofQ_add))

theorem h3_db (k : Nat) : Q.Le (dhT3 2 k) (mq 256 * (invSucc k * invSucc k)) := by
  unfold Q.Le; simp only [dhT3, mul_num, mul_den, mq, ofInt, invSucc]
  apply le_of_sub_eq_nat (256 * (256 * k * k * k * k + 768 * k * k * k + 863 * k * k + 430 * k + 80)); push_cast; iring

/-- **The `DBound` of the shift-3/4 exponential sum**, given `Σ|c_j| ≤ B`. -/
theorem dbE3 {L : List (Q × Q)} (hp : SpecPos L) {B : Nat} (hB : Q.Le (spAbsq L) (mq B)) :
    DBound (wfE3 L) (256 * B) 0 :=
  fun k => R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans
    (rmul_le2 (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (dh3_nonneg 2 k)))) (R.ofQ_le (h3_db k)))
      (R.le_trans (spE3_bd k L hp) (R.ofQ_le hB))
      (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))))
      (R.abs_nonneg _)) (R.le_of_eqv (dbE_alg k B))))

/-- **`G′_L = Σ_k (k+3/4)^{−4}·Σ_j c_j e^{−λ_j(2k+3/2)}`.** -/
def dhG3 {L : List (Q × Q)} (hp : SpecPos L) {B : Nat} (hB : Q.Le (spAbsq L) (mq B)) : R :=
  (dLim (wfE3 L) (dbE3 hp hB)).re

/-! ## The run -/

theorem eLm3_zero (l : Q) : R.Eqv (eLm3 l 0) (R.exp (-R.ofQ (l * ⟨3, 2, by decide⟩))) :=
  R.exp_respects (R.neg_respects (R.ofQ_eqv (by simp only [pyk3]; generalize l = x; dqa)))

theorem eLm3_succ (l : Q) (k : Nat) : R.Eqv (eLm3 l (k + 1)) (eLm3 l k * R.exp (-R.ofQ (2 * l))) :=
  R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.const (l * pyk3 (k + 1))))
    (e2 := .add (.neg (.const (l * pyk3 k))) (.neg (.const (2 * l)))) fun _ => by
      simp only [RE.ev, pyk3]; generalize l = x; dqa)) (R.exp_add _ _)

abbrev ge30I (l : Q) : Q × Q := (pnLo (l * ⟨3, 2, by decide⟩), pnHi (l * ⟨3, 2, by decide⟩))

def ge3OK1 (l : Q) : Bool :=
  decide (Q.Le 0 l) && pnLoOK (l * ⟨3, 2, by decide⟩) && pnHiOK (l * ⟨3, 2, by decide⟩) && pnLoOK (2 * l) &&
    pnHiOK (2 * l)

def ge3OK : List (Q × Q) → Bool
  | [] => true
  | p :: L => ge3OK1 p.1 && ge3OK L

theorem ge3OK1_spec {l : Q} (h : ge3OK1 l = true) :
    Q.Le 0 l ∧ InIv (eLm3 l 0) (ge30I l) ∧ InIv (R.exp (-R.ofQ (2 * l))) (geWI l) := by
  simp only [ge3OK1, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h0, inIv_respects (R.eqv_symm (eLm3_zero l)) ⟨pnLo_spec h1, pnHi_spec h2⟩, ⟨pnLo_spec h3, pnHi_spec h4⟩⟩

def ge3Inv (k : Nat) : List (Q × Q) → List (Q × Q) → Prop
  | [], [] => True
  | p :: L, I :: Is => InIv (eLm3 p.1 k) I ∧ ge3Inv k L Is
  | _, _ => False

def ge3Init : List (Q × Q) → List (Q × Q)
  | [] => []
  | p :: L => ge30I p.1 :: ge3Init L

theorem ge3Init_inv : ∀ L : List (Q × Q), ge3OK L = true → ge3Inv 0 L (ge3Init L)
  | [], _ => trivial
  | p :: L, h => by
    simp only [ge3OK, Bool.and_eq_true] at h
    exact ⟨(ge3OK1_spec h.1).2.1, ge3Init_inv L h.2⟩

theorem ge3Step_inv (k : Nat) : ∀ (L Is : List (Q × Q)), ge3OK L = true → ge3Inv k L Is →
    ge3Inv (k + 1) L (geStep L Is)
  | [], [], _, _ => trivial
  | p :: L, I :: Is, h, hI => by
    simp only [ge3OK, Bool.and_eq_true] at h
    exact ⟨inIv_respects (R.eqv_symm (eLm3_succ p.1 k)) (geRnd_in (ivMulR_spec hI.1 (ge3OK1_spec h.1).2.2)),
      ge3Step_inv k L Is h.2 hI.2⟩
  | [], _ :: _, _, hI => hI.elim
  | _ :: _, [], _, hI => hI.elim

/-- `Σ_j c_j·(I_j − [λ_j = 0])`. -/
def geSpE3 : List (Q × Q) → List (Q × Q) → Q × Q
  | p :: L, I :: Is => iva (ivMulR (p.2, p.2) (iva I (-dhzq p.1, -dhzq p.1))) (geSpE3 L Is)
  | _, _ => (0, 0)

theorem ge3SpE_in (k : Nat) : ∀ (L Is : List (Q × Q)), ge3Inv k L Is → InIv (spE3 k L) (geSpE3 L Is)
  | [], [], _ => const_in 0
  | p :: L, I :: Is, hI => iva_spec (ivMulR_spec (const_in _) (iva_spec hI.1 (const_in _))) (ge3SpE_in k L Is hI.2)
  | [], _ :: _, hI => hI.elim
  | _ :: _, [], hI => hI.elim

abbrev ge3Tm (L : List (Q × Q)) (k : Nat) : R := R.ofQ (dhT3 2 k) * spE3 k L

def ge3Rs (L : List (Q × Q)) (k : Nat) : Nat → R
  | 0 => ge3Tm L k
  | n + 1 => ge3Tm L k + ge3Rs L (k + 1) n

abbrev ge3TI (L Is : List (Q × Q)) (k : Nat) : Q × Q := geRnd (ivMulR (dhT3 2 k, dhT3 2 k) (geSpE3 L Is))

def ge3Run (L : List (Q × Q)) : Nat → Nat → List (Q × Q) → Q × Q → (Q × Q) × List (Q × Q)
  | k, 0, Is, acc => (geRnd (iva acc (ge3TI L Is k)), geStep L Is)
  | k, n + 1, Is, acc => ge3Run L (k + 1) n (geStep L Is) (geRnd (iva acc (ge3TI L Is k)))

theorem ge3Run_in (L : List (Q × Q)) (hL : ge3OK L = true) : ∀ (n k : Nat) (Is : List (Q × Q)) (acc : Q × Q) (X : R),
    ge3Inv k L Is → InIv X acc →
      InIv (X + ge3Rs L k n) (ge3Run L k n Is acc).1 ∧ ge3Inv (k + n + 1) L (ge3Run L k n Is acc).2
  | 0, k, Is, acc, X, hI, hX =>
    ⟨geRnd_in (iva_spec hX (geRnd_in (ivMulR_spec (const_in _) (ge3SpE_in k L Is hI)))), ge3Step_inv k L Is hL hI⟩
  | n + 1, k, Is, acc, X, hI, hX => by
    have h := ge3Run_in L hL n (k + 1) (geStep L Is) (geRnd (iva acc (ge3TI L Is k))) (X + ge3Tm L k)
      (ge3Step_inv k L Is hL hI) (geRnd_in (iva_spec hX (geRnd_in (ivMulR_spec (const_in _) (ge3SpE_in k L Is hI)))))
    have e : k + 1 + n + 1 = k + (n + 1) + 1 := by rw [Nat.add_right_comm k 1 n]; rfl
    rw [e] at h
    exact ⟨inIv_respects (ge_assoc _ _ _) h.1, h.2⟩

theorem ge3Rs_snoc (L : List (Q × Q)) : ∀ (n k : Nat), R.Eqv (ge3Rs L k (n + 1)) (ge3Rs L k n + ge3Tm L (k + n + 1))
  | 0, k => R.eqv_refl _
  | n + 1, k => by
    have ih := ge3Rs_snoc L n (k + 1)
    have e : k + 1 + n + 1 = k + (n + 1) + 1 := by rw [Nat.add_right_comm k 1 n]; rfl
    rw [e] at ih
    exact R.eqv_trans (R.add_respects (R.eqv_refl _) ih) (R.eqv_symm (ge_assoc _ _ _))

theorem dsum_ge3Rs (L : List (Q × Q)) : ∀ N, R.Eqv (dsum (wfE3 L) N).re (ge3Rs L 0 N)
  | 0 => R.eqv_refl _
  | N + 1 => by
    have h := ge3Rs_snoc L N 0
    rw [Nat.zero_add] at h
    exact R.eqv_trans (R.add_respects (dsum_ge3Rs L N) (R.eqv_refl _)) (R.eqv_symm h)

theorem ge3Sum_in (L : List (Q × Q)) (hL : ge3OK L = true) (K : Nat) :
    InIv (dsum (wfE3 L) K).re (ge3Run L 0 K (ge3Init L) (0, 0)).1 ∧
      ge3Inv (K + 1) L (ge3Run L 0 K (ge3Init L) (0, 0)).2 := by
  have h := ge3Run_in L hL K 0 (ge3Init L) (0, 0) (R.ofQ 0) (ge3Init_inv L hL) (const_in 0)
  rw [Nat.zero_add] at h
  exact ⟨inIv_respects (R.eqv_trans (ge_zero_add _) (R.eqv_symm (dsum_ge3Rs L K))) h.1, h.2⟩

/-! ## The tail -/

theorem eLm3_anti {l : Q} (hl : Q.Le 0 l) (k : Nat) : ∀ d, R.Le (eLm3 l (k + d)) (eLm3 l k)
  | 0 => R.le_refl _
  | d + 1 => by
    have hw : R.Le (R.exp (-R.ofQ (2 * l))) (R.ofQ 1) :=
      exp_le_one_of (R.ofQ_le (Q.mul_nonneg (by decide) hl))
    refine R.le_trans (R.le_of_eqv (eLm3_succ l (k + d))) (R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) hw) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [eLm3 l (k + d)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
      fun _ => by dqa)) (eLm3_anti hl k d)

/-- `Σ_j |c_j|·|hi_j|` over the pairs with `λ_j ≠ 0`. -/
def geTB3 : List (Q × Q) → List (Q × Q) → Q
  | p :: L, I :: Is => Q.abs p.2 * (if p.1.num = 0 then 0 else Q.abs I.2) + geTB3 L Is
  | _, _ => 0

theorem geTB3_nn : ∀ (L Is : List (Q × Q)), Q.Le 0 (geTB3 L Is)
  | p :: L, I :: Is => by
    refine Q.add_nonneg (Q.mul_nonneg (Q.abs_nonneg _) ?_) (geTB3_nn L Is)
    by_cases hz : p.1.num = 0
    · rw [if_pos hz]; exact Q.le_refl _
    · rw [if_neg hz]; exact Q.abs_nonneg _
  | [], _ => Q.le_refl _
  | _ :: _, [] => Q.le_refl _

theorem ge3TB_bd (K : Nat) : ∀ (L Is : List (Q × Q)), ge3OK L = true → ge3Inv K L Is →
    ∀ d, R.Le (R.abs (spE3 (K + d) L)) (R.ofQ (geTB3 L Is))
  | [], [], _, _, d => R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))
  | p :: L, I :: Is, h, hI, d => by
    simp only [ge3OK, Bool.and_eq_true] at h
    have hl := (ge3OK1_spec h.1).1
    have t : R.Le (R.abs (R.ofQ p.2 * (eLm3 p.1 (K + d) + R.ofQ (-dhzq p.1))))
        (R.ofQ (Q.abs p.2 * (if p.1.num = 0 then 0 else Q.abs I.2))) := by
      by_cases hz : p.1.num = 0
      · rw [if_pos hz]
        refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (R.eqv_trans (R.mul_respects (R.eqv_refl _)
          (ez_zero hz _)) (RE.eqv [] (e1 := .mul (.const p.2) (.const 0)) (e2 := .const 0) fun _ => by
            simp only [RE.ev]; generalize p.2 = x; dqa))) (R.abs_of_nonneg (R.le_refl _)))) (R.ofQ_le ?_)
        exact Q.le_of_le_of_eqv (Q.le_refl 0) (by generalize Q.abs p.2 = x; dqa)
      · rw [if_neg hz]
        refine R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (rmul_le2 (R.abs_ofQ_le (Q.le_refl _))
          (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (ez_pos hz _)) (R.abs_of_nonneg (R.exp_nonneg _))))
            (R.le_trans (eLm3_anti hl K d) (R.le_trans hI.1.2 (R.le_abs_self' _)))) (R.ofQ_le (Q.abs_nonneg _))
              (R.abs_nonneg _)) (R.le_of_eqv ?_))
        exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.abs_ofQ_eqv _)) (R.eqv_symm (ofQ_mul2 _ _))
    exact R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add t (ge3TB_bd K L Is h.2 hI.2 d)) (R.le_of_eqv R.ofQ_add))
  | [], _ :: _, _, hI, _ => hI.elim
  | _ :: _, [], _, hI, _ => hI.elim

theorem ge3_tail (L : List (Q × Q)) (K : Nat) {B : Q} (hB : ∀ d, R.Le (R.abs (spE3 (K + 1 + d) L)) (R.ofQ B))
    (hB0 : Q.Le 0 B) : ∀ d, R.Le (norm (dsum (wfE3 L) (K + d) + -dsum (wfE3 L) K))
      (R.ofQ (B * (tqsum (dhT3 2) (K + d) + -tqsum (dhT3 2) K)))
  | 0 => R.le_trans (R.le_of_eqv (norm_zero_eqv (add_neg _))) (R.le_of_eqv (RE.eqv []
      (e1 := .const 0) (e2 := .const (B * (tqsum (dhT3 2) (K + 0) + -tqsum (dhT3 2) K))) fun _ => by
        simp only [RE.ev, Nat.add_zero]; generalize B = b; generalize tqsum (dhT3 2) K = t; dqa))
  | d + 1 => by
    have ih := ge3_tail L K hB hB0 d
    have e : Eqv (dsum (wfE3 L) (K + d) + wfE3 L (K + d + 1) + -dsum (wfE3 L) K)
        ((dsum (wfE3 L) (K + d) + -dsum (wfE3 L) K) + wfE3 L (K + d + 1)) :=
      CE.eqv [dsum (wfE3 L) (K + d), wfE3 L (K + d + 1), dsum (wfE3 L) K]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1))
        (fun v => by cering) (fun v => by cering)
    have hd : K + 1 + d = K + d + 1 := by rw [Nat.add_right_comm]
    have tb : R.Le (norm (wfE3 L (K + d + 1))) (R.ofQ (B * dhT3 2 (K + d + 1))) := by
      refine R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans
        (rmul_le2 (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (dh3_nonneg 2 _)))) (hd ▸ hB d)
          (R.ofQ_le (dh3_nonneg 2 _)) (R.abs_nonneg _)) (R.le_of_eqv ?_)))
      exact R.eqv_trans (R.mul_comm _ _) (R.eqv_symm (ofQ_mul2 _ _))
    show R.Le (norm (dsum (wfE3 L) (K + d) + wfE3 L (K + d + 1) + -dsum (wfE3 L) K))
      (R.ofQ (B * (tqsum (dhT3 2) (K + d) + dhT3 2 (K + d + 1) + -tqsum (dhT3 2) K)))
    refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add ih tb)
      (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.const (B * (tqsum (dhT3 2) (K + d) + -tqsum (dhT3 2) K))) (.const (B * dhT3 2 (K + d + 1))))
      (e2 := .const (B * (tqsum (dhT3 2) (K + d) + dhT3 2 (K + d + 1) + -tqsum (dhT3 2) K))) fun _ => by
        simp only [RE.ev]; generalize B = b; generalize tqsum (dhT3 2) (K + d) = x; generalize dhT3 2 (K + d + 1) = y
        generalize tqsum (dhT3 2) K = z; dqa

theorem dh3_tail (m : Nat) : ∀ d, Q.Le (tqsum (dhT3 2) (20 + m + d) + -tqsum (dhT3 2) (20 + m)) (dhcUZ4 (20 + m)) := by
  intro d
  have h := tele_up (t := dhT3 2) (T := dhcUZ4) (N := 20 + m) (fun e => by
    have s := dhcUZ4_step (m + e); rw [← Nat.add_assoc] at s; exact s) d
  have n := dhcUZ4_nn (m + d); rw [← Nat.add_assoc] at n
  have h2 : Q.Le (tqsum (dhT3 2) (20 + m + d)) (tqsum (dhT3 2) (20 + m) + dhcUZ4 (20 + m)) :=
    Q.le_trans (Q.le_add_of_nonneg_right n) h
  have e : Q.Eqv (tqsum (dhT3 2) (20 + m) + dhcUZ4 (20 + m) + -tqsum (dhT3 2) (20 + m)) (dhcUZ4 (20 + m)) := by
    generalize tqsum (dhT3 2) (20 + m) = a; generalize dhcUZ4 (20 + m) = b; glq
  exact Q.le_of_le_of_eqv (Q.add_le_add h2 (Q.le_refl _)) e

theorem dhG3_near {L : List (Q × Q)} (hp : SpecPos L) {Bn : Nat} (hBn : Q.Le (spAbsq L) (mq Bn)) (hL : ge3OK L = true)
    (m : Nat) :
    R.Le (R.abs (dhG3 hp hBn + -(dsum (wfE3 L) (20 + m)).re))
      (R.ofQ (geTB3 L (ge3Run L 0 (20 + m) (ge3Init L) (0, 0)).2 * dhcUZ4 (20 + m))) := by
  have hs := (ge3Sum_in L hL (20 + m)).2
  have hB := ge3TB_bd (20 + m + 1) L _ hL hs
  have hB0 := geTB3_nn L (ge3Run L 0 (20 + m) (ge3Init L) (0, 0)).2
  have h := dlim_tail (dbE3 hp hBn) (20 + m) (T := geTB3 L (ge3Run L 0 (20 + m) (ge3Init L) (0, 0)).2 * dhcUZ4 (20 + m))
    fun d => R.le_trans (ge3_tail L (20 + m) hB hB0 d) (R.ofQ_le (Q.mul_le_mul_left' hB0 (dh3_tail m d)))
  show R.Le (R.abs ((dLim (wfE3 L) (dbE3 hp hBn)).re + -(dsum (wfE3 L) (20 + m)).re)) _
  exact R.le_trans (abs_re_le (dLim (wfE3 L) (dbE3 hp hBn) + -dsum (wfE3 L) (20 + m))) h

/-- **`G′_L` in a certified interval** (`K = 20 + m` terms). -/
abbrev ge3GI (L : List (Q × Q)) (m : Nat) : Q × Q :=
  ((ge3Run L 0 (20 + m) (ge3Init L) (0, 0)).1.1 + -(geTB3 L (ge3Run L 0 (20 + m) (ge3Init L) (0, 0)).2 * dhcUZ4 (20 + m)),
   (ge3Run L 0 (20 + m) (ge3Init L) (0, 0)).1.2 + geTB3 L (ge3Run L 0 (20 + m) (ge3Init L) (0, 0)).2 * dhcUZ4 (20 + m))

theorem dhG3_in {L : List (Q × Q)} (hp : SpecPos L) {Bn : Nat} (hBn : Q.Le (spAbsq L) (mq Bn)) (hL : ge3OK L = true)
    (m : Nat) : InIv (dhG3 hp hBn) (ge3GI L m) :=
  abs_enc (dhG3_near hp hBn hL m) (ge3Sum_in L hL (20 + m)).1.1 (ge3Sum_in L hL (20 + m)).1.2

/-! ## The archimedean and conductor terms -/

/-- **The full `G′_L`** `= Σ_k (k+3/4)^{−4}Σ_j c_j e^{−λ_j(2k+3/2)}`, the `λ_j = 0` terms in closed form:
  `dhG3 + (Σ_{λ_j=0} c_j)·ζ(4, 3/4)`. -/
abbrev dhGt {L : List (Q × Q)} (hp : SpecPos L) {B : Nat} (hB : Q.Le (spAbsq L) (mq B)) : R :=
  dhG3 hp hB + R.ofQ (spZq L) * dhur3 2

/-- **The DH archimedean term** `πg(0)(S′ − γ) − (π/4)M₁ζ(3,¾) + (π/8)M₀ζ(4,¾) − (π/8)G` (Lean units). -/
abbrev dhArch (L : List (Q × Q)) (G : R) : R :=
  R.ofQ (gS0q L) * R.pi * (dhDig3 + -eulerGamma.re) + -(R.ofQ (spM1q L * invSucc 3) * R.pi * dhur3 1) +
    R.ofQ (spM0q L * invSucc 7) * R.pi * dhur3 2 + -(R.ofQ (invSucc 7) * R.pi * G)

abbrev dig3I : Q × Q := (⟨-50864521488493932, 100000000000000000, by decide⟩, ⟨-50864521488493925, 100000000000000000, by decide⟩)
abbrev dhz3I : Q × Q := (⟨265131660816881971, 100000000000000000, by decide⟩, ⟨265131660816881984, 100000000000000000, by decide⟩)
abbrev dhz4I : Q × Q := (⟨329388542247509995, 100000000000000000, by decide⟩, ⟨329388542247510190, 100000000000000000, by decide⟩)

abbrev ge3GtI (L : List (Q × Q)) (m : Nat) : Q × Q := iva (ge3GI L m) (ivMulR (spZq L, spZq L) dhz4I)

theorem dhGt_in {L : List (Q × Q)} (hp : SpecPos L) {Bn : Nat} (hBn : Q.Le (spAbsq L) (mq Bn)) (hL : ge3OK L = true)
    (m : Nat) : InIv (dhGt hp hBn) (ge3GtI L m) :=
  iva_spec (dhG3_in hp hBn hL m) (ivMulR_spec (const_in _) dhur3_2_in)

abbrev dhArchI (L : List (Q × Q)) (GI : Q × Q) : Q × Q :=
  iva (iva (iva (ivMulR (ivMulR (gS0q L, gS0q L) (piL, piU)) (iva dig3I (ivNegR gamI)))
    (ivNegR (ivMulR (ivMulR (spM1q L * invSucc 3, spM1q L * invSucc 3) (piL, piU)) dhz3I)))
    (ivMulR (ivMulR (spM0q L * invSucc 7, spM0q L * invSucc 7) (piL, piU)) dhz4I))
    (ivNegR (ivMulR (ivMulR (invSucc 7, invSucc 7) (piL, piU)) GI))

theorem dhArch_in (L : List (Q × Q)) {G : R} {GI : Q × Q} (hG : InIv G GI) : InIv (dhArch L G) (dhArchI L GI) :=
  iva_spec (iva_spec (iva_spec (ivMulR_spec (ivMulR_spec (const_in _) pi_in) (iva_spec dhDig3_in (iv_in_negR eulerGamma_in)))
    (iv_in_negR (ivMulR_spec (ivMulR_spec (const_in _) pi_in) dhur3_1_in)))
    (ivMulR_spec (ivMulR_spec (const_in _) pi_in) dhur3_2_in))
    (iv_in_negR (ivMulR_spec (ivMulR_spec (const_in _) pi_in) hG))

/-- **The conductor term** `πg(0)(log 5 − log π)` of `(5/π)^{s/2}` (Lean units). -/
abbrev dhLog (L : List (Q × Q)) : R := R.ofQ (gS0q L) * R.pi * (R.lnat 4 + -R.lpi)

abbrev ln5I : Q × Q := (⟨16094379124341003, 10000000000000000, by decide⟩, ⟨16094379124341004, 10000000000000000, by decide⟩)

theorem ln5_in : InIv (R.lnat 4) ln5I := lnat_in (by decide +kernel)

abbrev dhLogI (L : List (Q × Q)) : Q × Q :=
  ivMulR (ivMulR (gS0q L, gS0q L) (piL, piU)) (iva ln5I (ivNegR logPiI))

theorem dhLog_in (L : List (Q × Q)) : InIv (dhLog L) (dhLogI L) :=
  ivMulR_spec (ivMulR_spec (const_in _) pi_in) (iva_spec ln5_in (iv_in_negR (logpi_in R.piPB)))

end Cx

end TDLean.Constructive
