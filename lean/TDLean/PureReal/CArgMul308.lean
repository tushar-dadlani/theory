/-
  TDLean.PureReal.CArgMul308 -- **H158: the argument is additive over products, with no axioms at all** (the parts of
  `TDLean.Constructive.CxArgMul` the height-308 chain uses, toward splitting `ξ` into its factors).

  Where `|A|, |B|, |AB|` are bounded below, the regularised log-derivative of `F = AB` with `F' = A'B + AB'` splits
  pointwise: `(A'B + AB')/(AB) = A'/A + B'/B` (`C.ld_mul_pt`, `C.wF_mul`); so the integral of `F'/F` along a side is
  the sum of those of `A'/A` and `B'/B` (`C.intI_ld_mul`, `C.intI_ld_mulI`), and **`∮ F'/F = ∮ A'/A + ∮ B'/B`**
  (`C.windI_mul`).

  Guards: `TDLean/Audit/PureRealWave198.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRouche308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def m4L : CE := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))
def m4R : CE := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))

theorem m4_alg (a b u v : C) : Eqv ((a * b) * (u * v)) ((a * u) * (b * v)) := by
  have e : Eqv (m4L.toC [a, b, u, v]) (m4R.toC [a, b, u, v]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem one11_alg : Eqv (ofR (R.ofQ 1) * ofR (R.ofQ 1)) (ofR (R.ofQ 1)) := by
  have e : Eqv ((CE.mul (.ofQ 1) (.ofQ 1)).toC []) ((CE.ofQ 1).toC []) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def ldpL : CE := .mul (.add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (.mul (.var 4) (.var 5))
def ldpR : CE := .add (.mul (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))) (.mul (.mul (.var 3) (.var 5)) (.mul (.var 2) (.var 4)))

theorem ldp_alg (a' b a b' u v : C) : Eqv ((a' * b + a * b') * (u * v)) (a' * u * (b * v) + b' * v * (a * u)) := by
  have e : Eqv (ldpL.toC [a', b, a, b', u, v]) (ldpR.toC [a', b, a, b', u, v]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def osL : CE := .add (.mul (.var 0) (.ofQ 1)) (.mul (.var 1) (.ofQ 1))
def osR : CE := .add (.var 0) (.var 1)

theorem onesum_alg (x y : C) : Eqv (x * ofR (R.ofQ 1) + y * ofR (R.ofQ 1)) (x + y) := by
  have e : Eqv (osL.toC [x, y]) (osR.toC [x, y]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def amL : CE := .mul (.add (.var 0) (.var 1)) (.var 2)
def amR : CE := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))

theorem addmul_alg308 (x y p : C) : Eqv ((x + y) * p) (x * p + y * p) := by
  have e : Eqv (amL.toC [x, y, p]) (amR.toC [x, y, p]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- `1/(AB) = (1/A)(1/B)`. -/
theorem inv_mul_split {A B : C} (a : Apart0 A) (b : Apart0 B) (ab : Apart0 (A * B)) :
    Eqv (invA (A * B) ab) (invA A a * invA B b) :=
  inv_unique (mul_invA _ ab) (eqv_trans (m4_alg _ _ _ _)
    (eqv_trans (mul_respects (mul_invA A a) (mul_invA B b)) one11_alg))

/-- **`(A'B + AB')/(AB) = A'/A + B'/B`** with the regularised inverses. -/
theorem ld_mul_pt {A B A' B' : C} {cA cB cF EA EB EF : Nat} (hEA : 2 * (2 * cA + 1) + 1 ≤ EA)
    (hEB : 2 * (2 * cB + 1) + 1 ≤ EB) (hEF : 2 * (2 * cF + 1) + 1 ≤ EF)
    (hA : R.Le (R.ofQ (invSucc cA)) (n1 A)) (hB : R.Le (R.ofQ (invSucc cB)) (n1 B))
    (hF : R.Le (R.ofQ (invSucc cF)) (n1 (A * B))) :
    Eqv ((A' * B + A * B') * kern 0 0 (EF + 1) (A * B)) (A' * kern 0 0 (EA + 1) A + B' * kern 0 0 (EB + 1) B) := by
  have kA := kern0_inv hEA hA
  have kB := kern0_inv hEB hB
  have kF := kern0_inv hEF hF
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans kF (inv_mul_split ⟨cA, hA⟩ ⟨cB, hB⟩ _))) ?_
  refine eqv_trans (ldp_alg _ _ _ _ _ _) (eqv_trans (add_respects (mul_respects (eqv_refl _) (mul_invA B _))
    (mul_respects (eqv_refl _) (mul_invA A _))) (eqv_trans (onesum_alg _ _) ?_))
  exact add_respects (mul_respects (eqv_refl _) (eqv_symm kA)) (mul_respects (eqv_refl _) (eqv_symm kB))

/-- The integrand of `∮ F'/F` splits at a point where `F = AB`, `F' = A'B + AB'`. -/
theorem wF_mul {F F' A A' B B' : C → C} {z : C} {cA cB cF EA EB EF : Nat} (hEA : 2 * (2 * cA + 1) + 1 ≤ EA)
    (hEB : 2 * (2 * cB + 1) + 1 ≤ EB) (hEF : 2 * (2 * cF + 1) + 1 ≤ EF)
    (e : Eqv (F z) (A z * B z)) (e' : Eqv (F' z) (A' z * B z + A z * B' z))
    (hA : R.Le (R.ofQ (invSucc cA)) (n1 (A z))) (hB : R.Le (R.ofQ (invSucc cB)) (n1 (B z)))
    (hF : R.Le (R.ofQ (invSucc cF)) (n1 (F z))) :
    Eqv (wF F F' (EF + 1) z) (wF A A' (EA + 1) z + wF B B' (EB + 1) z) :=
  eqv_trans (mul_respects e' (kern_respects 0 0 _ e))
    (ld_mul_pt hEA hEB hEF hA hB (R.le_trans hF (R.le_of_eqv (n1_respects e))))

/-- `∫ f = ∫ g + ∫ h` when `f = g + h` pointwise. -/
theorem intI_split3 {f g h : R → C} {M : Nat} {ωf ωg ωh : Nat → Nat} (hf : UCI f M ωf) (hg : UCI g M ωg)
    (hh : UCI h M ωh) {a b : Q} (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M))
    (pt : ∀ t, Eqv (f t) (g t + h t)) : Eqv (intI f hf ha hb) (intI g hg ha hb + intI h hh ha hb) :=
  eqv_trans (intI_congr hf (uci_add hg hh) ha hb ha hb pt) (intI_add hg hh (uci_add hg hh) ha hb)

/-- **Along a path `γ`, `∫ F'/F = ∫ A'/A + ∫ B'/B`** for `F = AB` bounded below with its factors. -/
theorem intI_ld_mul {F F' A A' B B' : C → C} {γ : R → C} {cA cB cF EA EB EF : Nat}
    (hEA : 2 * (2 * cA + 1) + 1 ≤ EA) (hEB : 2 * (2 * cB + 1) + 1 ≤ EB) (hEF : 2 * (2 * cF + 1) + 1 ≤ EF)
    (e : ∀ t, Eqv (F (γ t)) (A (γ t) * B (γ t))) (e' : ∀ t, Eqv (F' (γ t)) (A' (γ t) * B (γ t) + A (γ t) * B' (γ t)))
    (hA : ∀ t, R.Le (R.ofQ (invSucc cA)) (n1 (A (γ t)))) (hB : ∀ t, R.Le (R.ofQ (invSucc cB)) (n1 (B (γ t))))
    (hF : ∀ t, R.Le (R.ofQ (invSucc cF)) (n1 (F (γ t)))) {M : Nat} {ωF ωA ωB : Nat → Nat}
    (uF : UCI (fun t => wF F F' (EF + 1) (γ t)) M ωF) (uA : UCI (fun t => wF A A' (EA + 1) (γ t)) M ωA)
    (uB : UCI (fun t => wF B B' (EB + 1) (γ t)) M ωB) {a b : Q} (ha : Q.Le (Q.abs a) (qn M))
    (hb : Q.Le (Q.abs b) (qn M)) :
    Eqv (intI _ uF ha hb) (intI _ uA ha hb + intI _ uB ha hb) :=
  intI_split3 uF uA uB ha hb fun t => wF_mul hEA hEB hEF (e t) (e' t) (hA t) (hB t) (hF t)

/-- The same along a vertical path, with the factor `i` of `dz = i dy`. -/
theorem intI_ld_mulI {F F' A A' B B' : C → C} {γ : R → C} {cA cB cF EA EB EF : Nat}
    (hEA : 2 * (2 * cA + 1) + 1 ≤ EA) (hEB : 2 * (2 * cB + 1) + 1 ≤ EB) (hEF : 2 * (2 * cF + 1) + 1 ≤ EF)
    (e : ∀ t, Eqv (F (γ t)) (A (γ t) * B (γ t))) (e' : ∀ t, Eqv (F' (γ t)) (A' (γ t) * B (γ t) + A (γ t) * B' (γ t)))
    (hA : ∀ t, R.Le (R.ofQ (invSucc cA)) (n1 (A (γ t)))) (hB : ∀ t, R.Le (R.ofQ (invSucc cB)) (n1 (B (γ t))))
    (hF : ∀ t, R.Le (R.ofQ (invSucc cF)) (n1 (F (γ t)))) {M : Nat} {ωF ωA ωB : Nat → Nat}
    (uF : UCI (fun t => wF F F' (EF + 1) (γ t) * I) M ωF) (uA : UCI (fun t => wF A A' (EA + 1) (γ t) * I) M ωA)
    (uB : UCI (fun t => wF B B' (EB + 1) (γ t) * I) M ωB) {a b : Q} (ha : Q.Le (Q.abs a) (qn M))
    (hb : Q.Le (Q.abs b) (qn M)) :
    Eqv (intI _ uF ha hb) (intI _ uA ha hb + intI _ uB ha hb) :=
  intI_split3 uF uA uB ha hb fun t => eqv_trans (mul_respects (wF_mul hEA hEB hEF (e t) (e' t) (hA t) (hB t) (hF t))
    (eqv_refl _)) (addmul_alg308 _ _ _)

/-- **`∮_{∂r} F'/F = ∮_{∂r} A'/A + ∮_{∂r} B'/B`** for `F = AB` on `r`, all three bounded below on `∂r`. -/
theorem windI_mul {r : Rct} {F F' A A' B B' : C → C} (hF : HoloR r F F') (hA : HoloR r A A') (hB : HoloR r B B')
    {cA cB cF M : Nat} (hM : r.Bd M) (e : ∀ z, r.In z → Eqv (F z) (A z * B z))
    (e' : ∀ z, r.In z → Eqv (F' z) (A' z * B z + A z * B' z))
    (lA : BdLowF r A cA) (lB : BdLowF r B cB) (lF : BdLowF r F cF) :
    Eqv (windI hF (2 * (2 * cF + 1) + 1 + 1) hM)
      (windI hA (2 * (2 * cA + 1) + 1 + 1) hM + windI hB (2 * (2 * cB + 1) + 1 + 1) hM) := by
  have hS := ucs_add ((hA.ucs (2 * (2 * cA + 1) + 1 + 1)).2) ((hB.ucs (2 * (2 * cB + 1) + 1 + 1)).2)
  have pt : ∀ z, r.In z → (R.Le (R.ofQ (invSucc cA)) (n1 (A z)) ∧ R.Le (R.ofQ (invSucc cB)) (n1 (B z)) ∧
      R.Le (R.ofQ (invSucc cF)) (n1 (F z))) →
      Eqv (wF F F' (2 * (2 * cF + 1) + 1 + 1) z)
        (wF A A' (2 * (2 * cA + 1) + 1 + 1) z + wF B B' (2 * (2 * cB + 1) + 1 + 1) z) :=
    fun z hz h => wF_mul (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (e z hz) (e' z hz) h.1 h.2.1 h.2.2
  refine eqv_trans (rint_congr_bd _ hS hM hM ?_ ?_) (rint_add _ _ hS hM)
  · intro y t hy
    rcases hy with rfl | rfl
    · exact pt _ (hp_in r (Q.le_refl _) (Q.le_of_lt' r.hy) t) ⟨(lA t).1, (lB t).1, (lF t).1⟩
    · exact pt _ (hp_in r (Q.le_of_lt' r.hy) (Q.le_refl _) t) ⟨(lA t).2.1, (lB t).2.1, (lF t).2.1⟩
  · intro x t hx
    rcases hx with rfl | rfl
    · exact pt _ (vp_in r (Q.le_refl _) (Q.le_of_lt' r.hx) t) ⟨(lA t).2.2.1, (lB t).2.2.1, (lF t).2.2.1⟩
    · exact pt _ (vp_in r (Q.le_of_lt' r.hx) (Q.le_refl _) t) ⟨(lA t).2.2.2, (lB t).2.2.2, (lF t).2.2.2⟩

end C

end TDLean.PureReal
