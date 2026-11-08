/-
  TDLean.PureReal.CStirCont308 -- **H184: Stirling's exponent `φ + ρ` is uniformly continuous, with no axioms at
  all** (the rest of `TDLean.Constructive.CxStirCont`, as the height-308 chain uses it; `C.phk_lip` is in H97).

  On `Re w ≥ 1/(2j+2)`, `Z₀ ≤ n1 w ≤ S`: each term `r(w + k)` of the Stirling series is Lipschitz (`C.rk_lip`, with
  the constant `C.rkC`); the series has a tail bound uniform in `w` (`C.rk_dbound`), so limits of uniformly close
  partial sums are close (`C.dLim_close`) and **`ρ` has an explicit modulus** (`C.rhoS_close`); with `φ` Lipschitz,
  **`Sx = φ + ρ` has an explicit modulus** (`C.Sx_close`).

  Guards: `TDLean/Audit/PureRealWave224.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CGamLow
import TDLean.PureReal.CStir2
import TDLean.PureReal.CLineReal
import TDLean.PureReal.CZetaMisc
import TDLean.PureReal.CCircle

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def canc_algL : CE := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 2))))
def canc_algR : CE := .add (.var 0) (.neg (.var 1))

theorem canc_alg (P P' o : C) : Eqv ((P + -o) + -(P' + -o)) (P + -P') := by
  have e : Eqv (canc_algL.toC [P, P', o]) (canc_algR.toC [P, P', o]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def xx_algL : CE := .add (.add (.add (.var 0) (.var 2)) (.var 3)) (.neg (.add (.add (.var 1) (.var 2)) (.var 3)))
def xx_algR : CE := .add (.var 0) (.neg (.var 1))

theorem xx_alg (w w' a h : C) : Eqv (((w + a) + h) + -((w' + a) + h)) (w + -w') := by
  have e : Eqv (xx_algL.toC [w, w', a, h]) (xx_algR.toC [w, w', a, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def dd_algL : CE := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 2) (.neg (.var 3))))
def dd_algR : CE := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 3))))

theorem dd_alg (a b a' b' : C) : Eqv ((a + -b) + -(a' + -b')) ((a + -a') + -(b + -b')) := by
  have e : Eqv (dd_algL.toC [a, b, a', b']) (dd_algR.toC [a, b, a', b']) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def tri3_algL : CE := .add (.var 0) (.neg (.var 3))
def tri3_algR : CE := .add (.add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) (.add (.var 2) (.neg (.var 3)))

theorem tri3_alg (A a b B : C) : Eqv (A + -B) ((A + -a) + (a + -b) + (b + -B)) := by
  have e : Eqv (tri3_algL.toC [A, a, b, B]) (tri3_algR.toC [A, a, b, B]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


theorem sx_alg (p r p' r' : C) : Eqv ((p + r) + -(p' + r')) ((p + -p') + (r + -r')) := by
  have e : Eqv (sx_algL.toC [p, r, p', r']) (sx_algR.toC [p, r, p', r']) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem one_shift_alg (w : C) (k : Nat) : Eqv (wk w (k + 1) + -wk w k) (ofR (R.ofQ 1)) :=
  ⟨RE.eqv [w.re] (e1 := .add (.add (.var 0) (.const (qn (k + 1)))) (.neg (.add (.var 0) (.const (qn k))))) (e2 := .const 1) fun v => by
      show Q.Eqv (v 0 + qn (k + 1) + -(v 0 + qn k)) 1; generalize v 0 = a; pring,
    RE.eqv [w.im] (e1 := .add (.add (.var 0) (.const 0)) (.neg (.add (.var 0) (.const 0)))) (e2 := .const 0) fun v => by
      show Q.Eqv (v 0 + 0 + -(v 0 + 0)) 0; generalize v 0 = a; pring⟩

/-- The Lipschitz constant of `r(w + k)` on `n1 w ≤ T − N`. -/
abbrev rkC (j T : Nat) : Nat := lgK (2 * j + 1) T + (T + 1) * (2 * lgK (2 * j + 1) T)

/-- **`r(w + k)` is Lipschitz** for `k < N`. -/
theorem rk_lip {j S N : Nat} {w w' : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd' : R.Le (R.ofQ (invSucc (2 * j + 1))) w'.re) (hS : R.Le (n1 w) (R.ofQ (qn S)))
    (hS' : R.Le (n1 w') (R.ofQ (qn S))) {k : Nat} (hk : k + 1 ≤ N) :
    R.Le (n1 (rk w hd k + -rk w' hd' k)) (R.ofQ (qn (rkC j (S + N))) * n1 (w + -w')) := by
  have h0 := wk_LD hd hS (Nat.le_of_succ_le hk)
  have h1 := wk_LD hd hS hk
  have h0' := wk_LD hd' hS' (Nat.le_of_succ_le hk)
  have h1' := wk_LD hd' hS' hk
  have hD : R.Le (n1 (lzk w hd (k + 1) + -lzk w hd k)) (R.ofQ (qn (lgK (2 * j + 1) (S + N))) * R.ofQ (qn 1)) :=
    R.le_trans (lg_lip h0 h1) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
      (R.le_of_eqv_of_le (n1_respects (one_shift_alg w k)) one_le_mq1))
  have hX : R.Le (n1 (wk w' k + ofR (R.ofQ qhalf))) (R.ofQ (qn (S + N)) + R.ofQ (qn 1)) :=
    R.le_trans (n1_add_le _ _) (R.add_le_add h0'.2 norm_half_le)
  have hl1 : R.Le (n1 (lzk w hd (k + 1) + -lzk w' hd' (k + 1))) (R.ofQ (qn (lgK (2 * j + 1) (S + N))) * n1 (w + -w')) :=
    R.le_trans (lg_lip h1' h1) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_of_eqv (n1_respects (sc_shift_alg _ _ _))))
  have hl0 : R.Le (n1 (lzk w hd k + -lzk w' hd' k)) (R.ofQ (qn (lgK (2 * j + 1) (S + N))) * n1 (w + -w')) :=
    R.le_trans (lg_lip h0' h0) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_of_eqv (n1_respects (sc_shift_alg _ _ _))))
  have hDD : R.Le (n1 ((lzk w hd (k + 1) + -lzk w hd k) + -(lzk w' hd' (k + 1) + -lzk w' hd' k)))
      (R.ofQ (qn (lgK (2 * j + 1) (S + N))) * n1 (w + -w') + R.ofQ (qn (lgK (2 * j + 1) (S + N))) * n1 (w + -w')) :=
    R.le_of_eqv_of_le (n1_respects (dd_alg _ _ _ _)) (R.le_trans (n1_add_le _ _)
      (R.add_le_add hl1 (R.le_of_eqv_of_le (n1_neg _) hl0)))
  have hP := plip (X := wk w k + ofR (R.ofQ qhalf)) (D' := lzk w' hd' (k + 1) + -lzk w' hd' k) hD hX
  refine R.le_of_eqv_of_le (n1_respects (canc_alg _ _ _)) (R.le_trans hP ?_)
  refine R.le_trans (R.add_le_add (R.le_of_eqv (R.mul_respects (n1_respects (xx_alg _ _ _ _)) (R.eqv_refl _)))
    (R.mul_le_mul_left (R.add_nn (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _))) hDD)) (R.le_of_eqv ?_)
  exact RE.eqv [n1 (w + -w')]
    (e1 := .add (.mul (.var 0) (.mul (.const (qn (lgK (2 * j + 1) (S + N)))) (.const (qn 1))))
      (.mul (.add (.const (qn (S + N))) (.const (qn 1))) (.add (.mul (.const (qn (lgK (2 * j + 1) (S + N)))) (.var 0))
        (.mul (.const (qn (lgK (2 * j + 1) (S + N)))) (.var 0)))))
    (e2 := .mul (.const (qn (rkC j (S + N)))) (.var 0)) fun v => by
      show Q.Eqv (v 0 * (qn (lgK (2 * j + 1) (S + N)) * qn 1) + (qn (S + N) + qn 1) * (qn (lgK (2 * j + 1) (S + N)) * v 0 +
        qn (lgK (2 * j + 1) (S + N)) * v 0))
        (qn (lgK (2 * j + 1) (S + N) + (S + N + 1) * (2 * lgK (2 * j + 1) (S + N))) * v 0)
      generalize lgK (2 * j + 1) (S + N) = L; generalize S + N = T; generalize v 0 = u; pring

/-- Partial sums close term by term. -/
theorem dsum_diff_le {f g : Nat → C} {c : R} (N : Nat) (h : ∀ n, n ≤ N → R.Le (n1 (f n + -g n)) c) :
    R.Le (n1 (dsum f N + -dsum g N)) (R.ofQ (qn (N + 1)) * c) :=
  R.le_of_eqv_of_le (n1_respects (dsum_sub f g N)) (dsum_norm_const N h)

/-- **Limits of close partial sums are close**, with a uniform tail. -/
theorem dLim_close {f g : Nat → C} {K i : Nat} (hf : DBound f K i) (hg : DBound g K i) {k N : Nat}
    (hN : dμ K i (2 * (2 * (2 * k + 1) + 1) + 1) ≤ N)
    (h : R.Le (n1 (dsum f N + -dsum g N)) (R.ofQ (invSucc (2 * k + 1)))) :
    R.Le (n1 (dLim f hf + -dLim g hg)) (R.ofQ (invSucc k)) := by
  have ef := dLim_spec hf _ N hN
  have eg := dLim_spec hg _ N hN
  refine R.le_of_eqv_of_le (n1_respects (tri3_alg _ (dsum f N) (dsum g N) _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (n1_sub_comm _ _) ef) h))
      eg) (R.le_of_eqv (R.eqv_trans (R.add_respects R.ofQ_add (R.eqv_refl _)) (R.eqv_trans R.ofQ_add (R.ofQ_eqv ?_))))))
  show Q.Eqv (invSucc (2 * (2 * (2 * k + 1) + 1) + 1) + invSucc (2 * (2 * (2 * k + 1) + 1) + 1) + invSucc (2 * k + 1) +
    (invSucc (2 * (2 * (2 * k + 1) + 1) + 1) + invSucc (2 * (2 * (2 * k + 1) + 1) + 1))) (invSucc k)
  pring

/-- The truncation index of the modulus of `ρ`. -/
abbrev rhoN (j k : Nat) : Nat := dμ (rhoK j) 0 (2 * (2 * (2 * k + 1) + 1) + 1)
/-- **The modulus of `ρ`** on `n1 w ≤ S`. -/
abbrev rhoW (j S k : Nat) : Nat := (rhoN j k + 1) * rkC j (S + (rhoN j k + 1)) * (2 * k + 1 + 1)

theorem lt_succ_of_le' {n N : Nat} (h : n ≤ N) : n + 1 ≤ N + 1 := Nat.succ_le_succ h

theorem qn_mul_assoc' (a b : Nat) (u : Q) : Q.Eqv (qn a * (qn b * u)) (qn (a * b) * u) := by pring

/-- **`ρ` is uniformly continuous** on `Re w ≥ 1/(2j+2)`, `Z₀ ≤ n1 w ≤ S`. -/
theorem rhoS_close {j S : Nat} {w w' : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd' : R.Le (R.ofQ (invSucc (2 * j + 1))) w'.re) (hZ : R.Le (R.ofQ (qn Z0)) (n1 w))
    (hZ' : R.Le (R.ofQ (qn Z0)) (n1 w')) (hS : R.Le (n1 w) (R.ofQ (qn S)))
    (hS' : R.Le (n1 w') (R.ofQ (qn S))) (k : Nat) (h : R.Le (n1 (w + -w')) (R.ofQ (invSucc (rhoW j S k)))) :
    R.Le (n1 (rhoS w hd hZ + -rhoS w' hd' hZ')) (R.ofQ (invSucc k)) := by
  refine dLim_close (rk_dbound hd hZ) (rk_dbound hd' hZ') (N := rhoN j k) (Nat.le_refl _) ?_
  refine R.le_trans (dsum_diff_le (rhoN j k) fun n hn => rk_lip (N := rhoN j k + 1) hd hd' hS hS' (k := n) (lt_succ_of_le' hn)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [n1 (w + -w')]
    (e1 := .mul (.const (qn (rhoN j k + 1))) (.mul (.const (qn (rkC j (S + (rhoN j k + 1))))) (.var 0)))
    (e2 := .mul (.const (qn ((rhoN j k + 1) * rkC j (S + (rhoN j k + 1))))) (.var 0)) fun v => qn_mul_assoc' _ _ (v 0))) ?_
  exact small_mul h

/-- **The modulus of Stirling's exponent `Sx = φ + ρ`.** -/
abbrev SxW (j S k : Nat) : Nat := phC j S * (2 * k + 1 + 1) + rhoW j S (2 * k + 1)

/-- **`Sx = φ + ρ` is uniformly continuous** on `Re w ≥ 1/(2j+2)`, `Z₀ ≤ n1 w ≤ S`. -/
theorem Sx_close {j S : Nat} {w w' : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd' : R.Le (R.ofQ (invSucc (2 * j + 1))) w'.re) (hZ : R.Le (R.ofQ (qn Z0)) (n1 w))
    (hZ' : R.Le (R.ofQ (qn Z0)) (n1 w')) (hS : R.Le (n1 w) (R.ofQ (qn S)))
    (hS' : R.Le (n1 w') (R.ofQ (qn S))) (k : Nat) (h : R.Le (n1 (w + -w')) (R.ofQ (invSucc (SxW j S k)))) :
    R.Le (n1 (Sx w hd hZ + -Sx w' hd' hZ')) (R.ofQ (invSucc k)) := by
  have hp := R.le_trans (phk_lip hd hd' hS hS') (small_mul (S := phC j S) (W := 2 * k + 1)
    (R.le_trans h (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _)))))
  have hr := rhoS_close hd hd' hZ hZ' hS hS' (2 * k + 1) (R.le_trans h (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _))))
  exact R.le_of_eqv_of_le (n1_respects (sx_alg _ _ _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add hp hr) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (Q.invSucc_double k))))))

end C

end TDLean.PureReal
