/-
  TDLean.PureReal.CZetaPole -- **H43: `ζ` is differentiable away from `1`, with a simple pole of residue `1`, with no axioms
  at all** (the port of `TDLean.Constructive.CxZetaPole`).

  * `n1 (1/z) = (|re| + |im|)/|z|²` (`C.n1_invA_eqv`) and `n1 (1/z) ≤ 2(k+1)` (`C.n1_invA_le` of `CZero`).
  * **`1/(s−1)` is differentiable** on `n1 (s − 1) ≥ 1/(k+1)` (`C.pinv_hasDeriv`), with derivative `−1/(s−1)²`:
    `B − A + A² h = A² B h²` for `A = 1/u`, `B = 1/(u+h)`, using only `u A = 1`, `(u+h) B = 1` (`C.inv_rem`).
  * **`ζ = 1/(s−1) + η` is differentiable** on the strip `Re s ≥ 1/(j+1)`, the disk `n1 s ≤ S`, away from `1`
    (`C.zetaC_hasDeriv`), with `ζ' = −1/(s−1)² + η'`.
  * **The residue**: `n1 η(s) ≤ B` on strip `∩` disk (`C.eta_n1_le`), so `n1 ((s − 1) ζ(s) − 1) ≤ B n1 (s − 1)`
    (`C.zetaC_residue`).

  Guards: `TDLean/Audit/PureRealWave83.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CEtaDeriv

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def inv_i1_algL : CE := (.add (.add (.mul (.var 1) (.mul (.add (.var 2) (.neg (.ofQ 1))) (.var 0))) (.neg (.mul (.var 0) (.mul (.add (.add (.var 2) (.var 3)) (.neg (.ofQ 1))) (.var 1))))) (.neg (.mul (.neg (.mul (.var 0) (.var 0))) (.var 3))))
def inv_i1_algR : CE := (.mul (.mul (.var 0) (.var 3)) (.add (.var 0) (.neg (.var 1))))

theorem inv_i1_alg (A B s h : C) : Eqv (((B * ((s + (-(ofR (R.ofQ 1)))) * A)) + (-((A * (((s + h) + (-(ofR (R.ofQ 1)))) * B))))) + (-(((-((A * A))) * h)))) ((A * h) * (A + (-B))) := by
  have e : Eqv (inv_i1_algL.toC [A, B, s, h]) (inv_i1_algR.toC [A, B, s, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def inv_i2_algL : CE := (.add (.mul (.var 0) (.mul (.add (.add (.var 2) (.var 3)) (.neg (.ofQ 1))) (.var 1))) (.neg (.mul (.var 1) (.mul (.add (.var 2) (.neg (.ofQ 1))) (.var 0)))))
def inv_i2_algR : CE := (.mul (.mul (.var 0) (.var 1)) (.var 3))

theorem inv_i2_alg (A B s h : C) : Eqv ((A * (((s + h) + (-(ofR (R.ofQ 1)))) * B)) + (-((B * ((s + (-(ofR (R.ofQ 1)))) * A))))) ((A * B) * h) := by
  have e : Eqv (inv_i2_algL.toC [A, B, s, h]) (inv_i2_algR.toC [A, B, s, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def res_algL : CE := (.add (.mul (.var 0) (.add (.var 1) (.var 2))) (.neg (.ofQ 1)))
def res_algR : CE := (.add (.add (.mul (.var 0) (.var 1)) (.neg (.ofQ 1))) (.mul (.var 0) (.var 2)))

theorem res_alg (u Iv E : C) : Eqv ((u * (Iv + E)) + (-(ofR (R.ofQ 1)))) (((u * Iv) + (-(ofR (R.ofQ 1)))) + (u * E)) := by
  have e : Eqv (res_algL.toC [u, Iv, E]) (res_algR.toC [u, Iv, E]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


/-! ### `n1 (1/z)` -/

theorem n1_invA_eqv (z : C) (a : Apart0 z) :
    R.Eqv (n1 (invA z a)) ((R.abs z.re + R.abs z.im) * R.inv (normSq z) (normSqPB a)) := by
  have hI := R.inv_nonneg (normSqPB a)
  show R.Eqv (R.abs (z.re * R.inv (normSq z) (normSqPB a) + -(-z.im * R.ofQ 0)) +
    R.abs (z.re * R.ofQ 0 + -z.im * R.inv (normSq z) (normSqPB a))) _
  generalize R.inv (normSq z) (normSqPB a) = I at hI ⊢
  have a1 : R.Eqv (R.abs (z.re * I + -(-z.im * R.ofQ 0))) (R.abs z.re * I) :=
    R.eqv_trans (R.abs_respects (RE.eqv [z.re, z.im, I] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.neg (.var 1)) (.const 0))))
      (e2 := .mul (.var 0) (.var 2)) fun v => by
        show Q.Eqv (v 0 * v 2 + -(-v 1 * 0)) (v 0 * v 2)
        generalize v 0 = x; generalize v 1 = y; generalize v 2 = w; pring))
      (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg' hI)))
  have a2 : R.Eqv (R.abs (z.re * R.ofQ 0 + -z.im * I)) (R.abs z.im * I) :=
    R.eqv_trans (R.abs_respects (RE.eqv [z.re, z.im, I] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.neg (.var 1)) (.var 2)))
      (e2 := .neg (.mul (.var 1) (.var 2))) fun v => by
        show Q.Eqv (v 0 * 0 + -v 1 * v 2) (-(v 1 * v 2))
        generalize v 0 = x; generalize v 1 = y; generalize v 2 = w; pring))
      (R.eqv_trans (R.abs_neg_eqv _) (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg' hI))))
  exact R.eqv_trans (R.add_respects a1 a2) (RE.eqv [R.abs z.re, R.abs z.im, I] (e1 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.add (.var 0) (.var 1)) (.var 2)) fun v => by
      show Q.Eqv (v 0 * v 2 + v 1 * v 2) ((v 0 + v 1) * v 2)
      generalize v 0 = x; generalize v 1 = y; generalize v 2 = w; pring)

/-! ### `1/(s−1)` is differentiable -/

/-- The domain `n1 (s − 1) ≥ 1/(k+1)`. -/
abbrev PDom (k : Nat) (s : C) : Prop := R.Le (R.ofQ (invSucc k)) (n1 (s + -ofR (R.ofQ 1)))

/-- `1/(s−1)` on `n1 (s − 1) ≥ 1/(k+1)`. -/
def pinv (k : Nat) (s : C) (hs : PDom k s) : C := invA (s + -ofR (R.ofQ 1)) ⟨k, hs⟩

/-- The constant `(2(k+1))³`. -/
def pC (k : Nat) : Nat := 2 * (k + 1) * (2 * (k + 1)) * (2 * (k + 1))

theorem cube_bound {k : Nat} {a b H : R} (ha0 : R.Le (R.ofQ 0) a) (hb0 : R.Le (R.ofQ 0) b)
    (ha : R.Le a (R.ofQ (qn (2 * (k + 1))))) (hb : R.Le b (R.ofQ (qn (2 * (k + 1))))) :
    R.Le ((a * H) * ((a * b) * H)) (R.ofQ (qn (pC k)) * (H * H)) := by
  have hc := R.ofQ_le (Q.ofNat_nonneg (2 * (k + 1)))
  have hab : R.Le (a * b) (R.ofQ (qn (2 * (k + 1))) * R.ofQ (qn (2 * (k + 1)))) :=
    R.le_trans (R.mul_le_mul_right_r ha hb0) (R.mul_le_mul_left hc hb)
  have haab : R.Le (a * (a * b)) (R.ofQ (qn (2 * (k + 1))) * (R.ofQ (qn (2 * (k + 1))) * R.ofQ (qn (2 * (k + 1))))) :=
    R.le_trans (R.mul_le_mul_right_r ha (R.mul_nonneg ha0 hb0)) (R.mul_le_mul_left hc hab)
  refine R.le_of_eqv_of_le (RE.eqv [a, b, H] (e1 := .mul (.mul (.var 0) (.var 2)) (.mul (.mul (.var 0) (.var 1)) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.mul (.var 0) (.var 1))) (.mul (.var 2) (.var 2))) fun v => by
      show Q.Eqv (v 0 * v 2 * (v 0 * v 1 * v 2)) (v 0 * (v 0 * v 1) * (v 2 * v 2))
      generalize v 0 = x; generalize v 1 = y; generalize v 2 = w; pring)
    (R.le_trans (R.mul_le_mul_right_r haab (R.sq_nonneg H)) (R.le_of_eqv ?_))
  exact RE.eqv [H] (e1 := .mul (.mul (.const (qn (2 * (k + 1)))) (.mul (.const (qn (2 * (k + 1)))) (.const (qn (2 * (k + 1)))))) (.mul (.var 0) (.var 0)))
    (e2 := .mul (.const (qn (pC k))) (.mul (.var 0) (.var 0))) fun v => by
      show Q.Eqv (qn (2 * (k + 1)) * (qn (2 * (k + 1)) * qn (2 * (k + 1))) * (v 0 * v 0))
        (qn (2 * (k + 1) * (2 * (k + 1)) * (2 * (k + 1))) * (v 0 * v 0))
      generalize 2 * (k + 1) = c; generalize v 0 = x; pring

/-- **`n1 (1/(s+h−1) − 1/(s−1) + h/(s−1)²) ≤ (2(k+1))³ (n1 h)²`.** -/
theorem inv_rem {k : Nat} {s h : C} (hs : PDom k s) (hsh : PDom k (s + h)) :
    R.Le (n1 (pinv k (s + h) hsh + -pinv k s hs + -((-(pinv k s hs * pinv k s hs)) * h))) (R.ofQ (qn (pC k)) * (n1 h * n1 h)) := by
  have hA : R.Le (n1 (pinv k s hs)) (R.ofQ (qn (2 * (k + 1)))) := n1_invA_le _ ⟨k, hs⟩
  have hB : R.Le (n1 (pinv k (s + h) hsh)) (R.ofQ (qn (2 * (k + 1)))) := n1_invA_le _ ⟨k, hsh⟩
  have uA : Eqv ((s + -ofR (R.ofQ 1)) * pinv k s hs) (ofR (R.ofQ 1)) := mul_invA _ _
  have uB : Eqv (((s + h) + -ofR (R.ofQ 1)) * pinv k (s + h) hsh) (ofR (R.ofQ 1)) := mul_invA _ _
  generalize pinv k s hs = A at hA uA ⊢
  generalize pinv k (s + h) hsh = B at hB uB ⊢
  have hA' : Eqv (A * (((s + h) + -ofR (R.ofQ 1)) * B)) A := eqv_trans (mul_respects (eqv_refl _) uB) (mul_one_eqv _)
  have hB' : Eqv (B * ((s + -ofR (R.ofQ 1)) * A)) B := eqv_trans (mul_respects (eqv_refl _) uA) (mul_one_eqv _)
  have e : Eqv (B + -A + -((-(A * A)) * h)) ((A * h) * ((A * B) * h)) :=
    eqv_trans (add_respects (add_respects (eqv_symm hB') (neg_respects (eqv_symm hA'))) (eqv_refl _))
      (eqv_trans (inv_i1_alg A B s h) (mul_respects (eqv_refl _)
        (eqv_trans (add_respects (eqv_symm hA') (neg_respects (eqv_symm hB'))) (inv_i2_alg A B s h))))
  have hh0 := n1_nonneg h
  refine R.le_of_eqv_of_le (n1_respects e) (R.le_trans (n1_mul_le _ _) (R.le_trans
    (R.mul_le_mul_right_r (n1_mul_le A h) (n1_nonneg _)) (R.le_trans (R.mul_le_mul_left
      (R.mul_nonneg (n1_nonneg A) hh0) (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_right_r (n1_mul_le A B) hh0)))
      (cube_bound (n1_nonneg A) (n1_nonneg B) hA hB))))

/-! ### `ζ` away from `1` -/

/-- The domain of `ζ` away from `1`: strip `∩` disk `∩ {n1 (s − 1) ≥ 1/(k+1)}`. -/
abbrev CDom (j S k : Nat) (s : C) : Prop := EDom j S s ∧ PDom k s

/-- `ζ' = −1/(s−1)² + η'`. -/
def zetaCD (j S k : Nat) (s : C) (hs : CDom j S k s) : C := -(pinv k s hs.2 * pinv k s hs.2) + etaD j S s hs.1.1 hs.1.2

/-- The constant `(2(k+1))³ + eC`. -/
def zpC (j S k : Nat) : Nat := pC k + eC j S

/-- `q (η²)` with `η ≤ 1/(ω k + 1)` gives `≤ η/(k+1)`, for `ω k = q (k+1) + c`. -/
theorem quad_to_lin {q c : Nat} (m : Nat) {η : R} (hn : R.Le (R.ofQ 0) η) (hsm : R.Le η (R.ofQ (invSucc (q * (m + 1) + c)))) :
    R.Le (R.ofQ (qn q) * (η * η)) (R.ofQ (invSucc m) * η) := by
  have hs2 : R.Le η (R.ofQ (invSucc (q * (m + 1)))) := R.le_trans hsm (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _)))
  refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.mul_le_mul_right_r hs2 hn)) ?_
  exact R.le_trans (R.le_of_eqv (RE.eqv [η] (e1 := .mul (.const (qn q)) (.mul (.const (invSucc (q * (m + 1)))) (.var 0)))
    (e2 := .mul (.const (qn q * invSucc (q * (m + 1)))) (.var 0)) fun v => by
      show Q.Eqv (qn q * (invSucc (q * (m + 1)) * v 0)) (qn q * invSucc (q * (m + 1)) * v 0)
      generalize v 0 = x; generalize qn q = a; generalize invSucc (q * (m + 1)) = i; pring))
    (R.mul_le_mul_right_r (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _))) hn)

/-- **`1/(s−1)` is differentiable** on `n1 (s − 1) ≥ 1/(k+1)`, with derivative `−1/(s−1)²`. -/
theorem pinv_hasDeriv (k : Nat) :
    HasDerivOnD (PDom k) (pinv k) (fun s hs => -(pinv k s hs * pinv k s hs)) (fun m => pC k * (m + 1) + 0) :=
  fun _ _ _ hs hsh hsm => R.le_trans (inv_rem hs hsh) (quad_to_lin _ (n1_nonneg _) hsm)

/-- **`ζ = 1/(s−1) + η` is differentiable** away from `1` on strip `∩` disk, with `ζ' = −1/(s−1)² + η'` and the
modulus `ω m = ((2(k+1))³ + eC)(m+1) + 4j + 3`. -/
theorem zetaC_hasDeriv (j S k : Nat) :
    HasDerivOnD (CDom j S k) (fun s hs => zetaC j S s hs.1.1 hs.1.2 ⟨k, hs.2⟩) (zetaCD j S k)
      (fun m => zpC j S k * (m + 1) + (4 * j + 3)) := by
  intro m s h hs hsh hsm
  have hh : R.Le (n1 h) (R.ofQ (invSucc (4 * j + 3))) := R.le_trans hsm (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _)))
  have r1 := inv_rem hs.2 hsh.2
  have r2 := eta_rem hs.1.1 hs.1.2 hsh.1.1 hsh.1.2 hh
  have hn := n1_nonneg h
  refine R.le_of_eqv_of_le (n1_respects (sum_id_alg _ _ _ _ _ _ _)) (R.le_trans
    (n1_add_le _ _) (R.le_trans (R.add_le_add r1 r2) (R.le_trans (R.le_of_eqv ?_) (quad_to_lin _ hn hsm))))
  generalize n1 h * n1 h = H
  exact RE.eqv [H] (e1 := .add (.mul (.const (qn (pC k))) (.var 0)) (.mul (.const (qn (eC j S))) (.var 0)))
    (e2 := .mul (.const (qn (zpC j S k))) (.var 0)) fun v => by
      show Q.Eqv (qn (pC k) * v 0 + qn (eC j S) * v 0) (qn (pC k + eC j S) * v 0)
      generalize pC k = A; generalize eC j S = B; generalize v 0 = x; pring

/-! ### The residue -/

/-- The bound `n1 η ≤ K + K(j+1) + 2`, `K = 2 Kb S`. -/
def etaB (j S : Nat) : Nat := 2 * Kb S + 2 * Kb S * (j + 1) + 2

/-- **`n1 η(s) ≤ etaB`** on strip `∩` disk. -/
theorem eta_n1_le {j S : Nat} {s : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) :
    R.Le (n1 (eta j S s hs hS)) (R.ofQ (qn (etaB j S))) := by
  have e := eta_spec hs hS 0 (dμ (2 * Kb S) j 0) (Nat.le_refl _)
  have t := R.le_trans (dclose (cterm_le hs hS) (Nat.zero_le (dμ (2 * Kb S) j 0)))
    (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (rpow_le_one _ (R.ofQ_le (Q.invSucc_nonneg j)) 0))
  have h01 : R.Le (R.ofQ 0) (R.ofQ 1 + R.ofQ (invSucc j)) :=
    R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => show Q.Eqv 0 (0 + 0) by decide)
      (R.add_le_add (R.ofQ_le (by decide)) (R.ofQ_le (Q.invSucc_nonneg j)))
  have c0 : R.Le (n1 (dsum (cterm s) 0)) (R.ofQ (qn (2 * Kb S)) * R.ofQ 1) :=
    R.le_trans (cterm_le hs hS 0) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (rpow_le_one _ h01 0))
  have hZ : R.Le (n1 (dsum (cterm s) (dμ (2 * Kb S) j 0)))
      (R.ofQ (qn (2 * Kb S)) * R.ofQ 1 + R.ofQ (qn (2 * Kb S * (j + 1))) * R.ofQ 1) :=
    R.le_of_eqv_of_le (n1_respects (sub_back (dsum (cterm s) 0) (dsum (cterm s) (dμ (2 * Kb S) j 0))))
      (R.le_trans (n1_add_le _ _) (R.add_le_add c0 (R.le_of_eqv_of_le (n1_neg _) (R.le_of_eqv_of_le (n1_sub_comm _ _) t))))
  generalize dsum (cterm s) (dμ (2 * Kb S) j 0) = Sv at e hZ
  generalize eta j S s hs hS = W at e ⊢
  refine R.le_of_eqv_of_le (n1_respects (sub_back Sv W)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add hZ (R.le_of_eqv_of_le (n1_neg _) e)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.mul (.const (qn (2 * Kb S))) (.const 1)) (.mul (.const (qn (2 * Kb S * (j + 1)))) (.const 1)))
    (.const (invSucc 0 + invSucc 0))) (e2 := .const (qn (etaB j S))) fun _ => by
      show Q.Eqv (qn (2 * Kb S) * 1 + qn (2 * Kb S * (j + 1)) * 1 + (invSucc 0 + invSucc 0)) (qn (2 * Kb S + 2 * Kb S * (j + 1) + 2))
      generalize Kb S = B; pring

/-- **The residue**: `n1 ((s − 1) ζ(s) − 1) ≤ etaB n1 (s − 1)` -- a simple pole with residue `1`. -/
theorem zetaC_residue {j S : Nat} {s : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) (a : Apart s (ofR (R.ofQ 1))) :
    R.Le (n1 ((s + -ofR (R.ofQ 1)) * zetaC j S s hs hS a + -ofR (R.ofQ 1))) (R.ofQ (qn (etaB j S)) * n1 (s + -ofR (R.ofQ 1))) := by
  have h0 : R.Le (n1 ((s + -ofR (R.ofQ 1)) * invA (s + -ofR (R.ofQ 1)) a + -ofR (R.ofQ 1))) (R.ofQ 0) :=
    R.le_of_eqv (n1_zero_eqv (eqv_trans (add_respects (mul_invA _ a) (eqv_refl _)) (sub_self_zero _)))
  refine R.le_of_eqv_of_le (n1_respects (res_alg _ _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add h0 (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_left (n1_nonneg _) (eta_n1_le hs hS)))) (R.le_of_eqv ?_)))
  exact RE.eqv [n1 (s + -ofR (R.ofQ 1))] (e1 := .add (.const 0) (.mul (.var 0) (.const (qn (etaB j S)))))
    (e2 := .mul (.const (qn (etaB j S))) (.var 0)) fun v => by
      show Q.Eqv (0 + v 0 * qn (etaB j S)) (qn (etaB j S) * v 0)
      generalize qn (etaB j S) = B; generalize v 0 = x; pring

end C

end TDLean.PureReal
