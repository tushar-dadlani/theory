/-
  TDLean.PureReal.CIdentity2 -- **H79: zeros spread across a disk, with no axioms at all** (the parts of
  `TDLean.Constructive.CxIdentity2` the RH chain uses): derivatives are unique wherever small real shifts stay in the
  set (`C.deriv_resp`), so a function holomorphic on a set containing a box, clamped to the box, satisfies everything
  the Taylor representation needs; vanishing on a small circle then gives vanishing on the quarter disk
  (**`C.zero_spread`**), and along a chain of boxes (**`C.chain_spread`**).

  Guards: `TDLean/Audit/PureRealWave119.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CIdentity
import TDLean.PureReal.CBox
import TDLean.PureReal.CCauchyPrep

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- **Derivatives respect equality** where small real shifts stay in the set. -/
theorem deriv_resp {E : C → Prop} (hEe : ∀ {a b : C}, Eqv a b → E a → E b)
    {F G : (z : C) → E z → C} {ω : Nat → Nat} (hd : HasDerivOnD E F G ω)
    (hFe : ∀ a b (ha : E a) (hb : E b), Eqv a b → Eqv (F a ha) (F b hb)) {p q : C} (hp : E p)
    (hq : E q) (e : Eqv p q) {M0 : Nat} (hsh : ∀ M, M0 ≤ M → E (p + ofR (R.ofQ (invSucc M)))) :
    Eqv (G p hp) (G q hq) := by
  refine eqv_of_n1_sub (R.le_of_le_add_small (c := 2) fun k => ?_)
  have hph := hsh (ω k + M0) (Nat.le_add_left _ _)
  have hqh : E (q + ofR (R.ofQ (invSucc (ω k + M0)))) := hEe (add_respects e (eqv_refl _)) hph
  have hn : R.Le (n1 (ofR (R.ofQ (invSucc (ω k + M0))))) (R.ofQ (invSucc (ω k))) :=
    R.le_of_eqv_of_le (n1_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg _)))
      (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _))))
  have r := deriv_unique_core (hd k p _ hp hph hn) (hd k q _ hq hqh hn)
    (hFe _ _ _ _ (add_respects e (eqv_refl _))) (hFe _ _ _ _ e)
  exact R.le_trans r (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc k + invSucc k))
    (e2 := .add (.const 0) (.const (qn 2 * invSucc k))) fun _ => by
      show Q.Eqv (invSucc k + invSucc k) (0 + qn 2 * invSucc k)
      generalize invSucc k = y; pring))

theorem quarter_le_DB (m : Nat) : Q.Le (invSucc (4 * m + 3)) (qn 4 * rho m) := by
  have h1 : m ≤ 4 * m + 3 := Nat.le_trans (Nat.le_add_left m (3 * m))
    (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul 3 m).symm) (Nat.le_add_right _ 3))
  have e : Q.Eqv (invSucc m + qn 3 * invSucc m) (qn 4 * rho m) := by
    show Q.Eqv (invSucc m + qn 3 * invSucc m) (qn 4 * invSucc m)
    generalize invSucc m = y; pring
  exact Q.le_trans (Q.invSucc_anti h1) (Q.le_trans (Q.le_add_of_nonneg_right
    (Q.mul_nonneg (Q.ofNat_nonneg 3) (Q.invSucc_nonneg m))) (Q.le_of_eqv e))

/-- **Zeros spread**: a function holomorphic on `E ⊇` box (with room for small real shifts)
vanishing on the circle of radius `1/(M+1)` around the box centre vanishes on the quarter disk. -/
theorem zero_spread {E : C → Prop} (hEe : ∀ {a b : C}, Eqv a b → E a → E b)
    {F : (z : C) → E z → C} (hFe : ∀ a b (ha : E a) (hb : E b), Eqv a b → Eqv (F a ha) (F b hb))
    (hH : HoloOn E F) {x0 y0 wb : Q} (hw : Q.Le 0 wb) (hbox : ∀ s, Box x0 y0 wb s → E s) {M0 : Nat}
    (hsh : ∀ s, Box x0 y0 wb s → ∀ M, M0 ≤ M → E (s + ofR (R.ofQ (invSucc M)))) {m M : Nat}
    (hDB : Q.Le (qn 4 * rho m) wb) (hM : Q.Le (rho M * qn 2) (invSucc (4 * m + 3)))
    (h0 : ∀ t (ht : E (cpath (ctr x0 y0) (R.ofQ (rho M)) t)), Eqv (F _ ht) (ofR (R.ofQ 0)))
    {z : C} (hz : R.Le (n1 (z + -ctr x0 y0)) (R.ofQ (invSucc (4 * m + 3)))) (hzE : E z) :
    Eqv (F z hzE) (ofR (R.ofQ 0)) := by
  obtain ⟨G, ω, B, B', hd, hb, hb'⟩ := hH
  have hT := tot_hasDeriv hEe hd hFe hw hbox hDB
  have hFe' : ∀ {a b : C}, Eqv a b → Eqv (F (clampSq x0 y0 wb a) (hbox _ (clampSq_box hw a)))
      (F (clampSq x0 y0 wb b) (hbox _ (clampSq_box hw b))) := fun e =>
    hFe _ _ _ _ (clampSq_respects _ _ _ e)
  have hF'e : ∀ {a b : C}, Eqv a b → Eqv (G (clampSq x0 y0 wb a) (hbox _ (clampSq_box hw a)))
      (G (clampSq x0 y0 wb b) (hbox _ (clampSq_box hw b))) := fun {a} {_} e =>
    deriv_resp hEe hd hFe _ _ (clampSq_respects _ _ _ e) (hsh _ (clampSq_box hw a))
  have hDBz : DB (ctr x0 y0) m z := R.le_trans hz (R.ofQ_le (quarter_le_DB m))
  have hc : ∀ t, DB (ctr x0 y0) m (cpath (ctr x0 y0) (R.ofQ (rho M)) t) := fun t =>
    R.le_trans (norm_cpath_sub _ _ (Q.invSucc_nonneg M) t) (R.ofQ_le (Q.le_trans hM (quarter_le_DB m)))
  have h0' : ∀ t, Eqv (F (clampSq x0 y0 wb (cpath (ctr x0 y0) (R.ofQ (rho M)) t))
      (hbox _ (clampSq_box hw _))) (ofR (R.ofQ 0)) := fun t =>
    eqv_trans (hFe _ _ _ (hbox _ (DB_box hDB (hc t))) (clampSq_eqv (DB_box hDB (hc t)))) (h0 t _)
  have r := ident_zero hT hFe' hF'e (fun w _ => hb _ _) (fun w _ => hb' _ _)
    (deriv_ucF (DB_respects _ m) hT (fun s _ => hb' _ _) hFe' |> fun h k z w hz hw' hzw =>
      h k z w (DS_sub _ m hz) (DS_sub _ m hw') hzw) (fun w _ => hb _ _) hM h0' hz
  exact eqv_trans (hFe _ _ _ _ (eqv_symm (clampSq_eqv (DB_box hDB hDBz)))) r

def tri_algL : CE := (.add (.var 0) (.neg (.var 1)))
def tri_algR : CE := (.add (.add (.var 0) (.neg (.var 2))) (.add (.var 2) (.neg (.var 1))))

theorem tri_alg (c a b : C) : Eqv (c + (-a)) ((c + (-b)) + (b + (-a))) := by
  have e : Eqv (tri_algL.toC [c, a, b]) (tri_algR.toC [c, a, b]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- **Zeros propagate along a chain of boxes** with centres `Pᵢ` at steps `≤ d`. -/
theorem chain_spread {E : C → Prop} (hEe : ∀ {a b : C}, Eqv a b → E a → E b)
    {F : (z : C) → E z → C} (hFe : ∀ a b (ha : E a) (hb : E b), Eqv a b → Eqv (F a ha) (F b hb))
    (hH : HoloOn E F) (P : Nat → Q × Q) {wb d : Q} (hw : Q.Le 0 wb)
    (hbox : ∀ i s, Box (P i).1 (P i).2 wb s → E s) {M0 : Nat}
    (hsh : ∀ i s, Box (P i).1 (P i).2 wb s → ∀ M, M0 ≤ M → E (s + ofR (R.ofQ (invSucc M))))
    {m M : Nat} (hDB : Q.Le (qn 4 * rho m) wb) (hM : Q.Le (rho M * qn 2 + d) (invSucc (4 * m + 3)))
    (hd0 : Q.Le 0 d)
    (hstep : ∀ i, R.Le (n1 (ctr (P (i + 1)).1 (P (i + 1)).2 + -ctr (P i).1 (P i).2)) (R.ofQ d))
    (h0 : ∀ t (ht : E (cpath (ctr (P 0).1 (P 0).2) (R.ofQ (rho M)) t)), Eqv (F _ ht) (ofR (R.ofQ 0))) :
    ∀ i z, R.Le (n1 (z + -ctr (P i).1 (P i).2)) (R.ofQ (invSucc (4 * m + 3))) →
      ∀ hzE : E z, Eqv (F z hzE) (ofR (R.ofQ 0)) := by
  have hM' : Q.Le (rho M * qn 2) (invSucc (4 * m + 3)) :=
    Q.le_trans (Q.le_add_of_nonneg_right hd0) hM
  intro i
  induction i with
  | zero => exact fun z hz hzE => zero_spread hEe hFe hH hw (hbox 0) (hsh 0) hDB hM' h0 hz hzE
  | succ i ih =>
    refine fun z hz hzE => zero_spread hEe hFe hH hw (hbox (i + 1)) (hsh (i + 1)) hDB hM'
      (fun t ht => ih _ ?_ ht) hz hzE
    exact R.le_of_eqv_of_le (n1_respects (tri_alg _ _ (ctr (P (i + 1)).1 (P (i + 1)).2)))
      (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (norm_cpath_sub _ _ (Q.invSucc_nonneg M) t)
        (hstep i)) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le hM))))

end C

end TDLean.PureReal
