/-
  TDLean.Constructive.CxAlPerron -- **A4 (Selberg): Perron's formula for the series of `ζ^{−1/2}`**.

  On the line `w(t) = w₀ + η(c + it)` (`1 < c ≤ 2`), with `g(t) = e^{sℓ_y}/(s(s+1))·i`, `s = c + it`,
  `ℓ_y = η log((N+1)/(E+1))`: each Dirichlet term `α_S(d+1)(d+1)^{−w}` of `F_S(w)` times `g` is `wt_d·pI(ℓ_d)` with
  `wt_d = α_S(d+1)(d+1)^{−w₀}`, `ℓ_d = η log((N+1)/((E+1)(d+1)))` (`termA_g`), so W298 term by term (`termA_bd`) and the
  tail by the rate of `F_S` give **`‖∫ F_S(w(t)) g(t) dt − 2πi Σ_{(d+1)(E+1) ≤ N+1} wt_d(1 − e^{−ℓ_d})‖ ≤
  128/(T+2)·e^{cℓ_y}·(j+2)`** (`al_perron`), whenever `1 + 1/(j+1) ≤ w₀ + ηc`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxAlphaSer
import TDLean.Constructive.CxMuPerron
import TDLean.Constructive.CxPerron1T

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem expo_alg (w0 η : Q) (N E d : Nat) (z : Cx) :
    Eqv (-((ofR (R.ofQ w0) + ofR (R.ofQ η) * z) * ofR (R.lnat d)) + z * ofR (R.ofQ η * (R.lnat N + -R.lnat E)))
      (ofR (-(R.ofQ w0 * R.lnat d)) + z * ofR (R.ofQ η * (R.lnat N + -R.lnat E + -R.lnat d))) :=
  ⟨RE.eqv [(R.ofQ w0), (R.ofQ η), (R.lnat N), (R.lnat E), (R.lnat d), (z).re, (z).im]
      (e1 := (.add (.neg (.add (.mul (.add (.var 0) (.add (.mul (.var 1) (.var 5)) (.neg (.mul (.const 0) (.var 6))))) (.var 4)) (.neg (.mul (.add (.const 0) (.add (.mul (.var 1) (.var 6)) (.mul (.const 0) (.var 5)))) (.const 0))))) (.add (.mul (.var 5) (.mul (.var 1) (.add (.var 2) (.neg (.var 3))))) (.neg (.mul (.var 6) (.const 0))))))
      (e2 := (.add (.neg (.mul (.var 0) (.var 4))) (.add (.mul (.var 5) (.mul (.var 1) (.add (.add (.var 2) (.neg (.var 3))) (.neg (.var 4))))) (.neg (.mul (.var 6) (.const 0))))))
      fun v => by simp only [RE.ev]; qeqA,
    RE.eqv [(R.ofQ w0), (R.ofQ η), (R.lnat N), (R.lnat E), (R.lnat d), (z).re, (z).im]
      (e1 := (.add (.neg (.add (.mul (.add (.var 0) (.add (.mul (.var 1) (.var 5)) (.neg (.mul (.const 0) (.var 6))))) (.const 0)) (.mul (.add (.const 0) (.add (.mul (.var 1) (.var 6)) (.mul (.const 0) (.var 5)))) (.var 4)))) (.add (.mul (.var 5) (.const 0)) (.mul (.var 6) (.mul (.var 1) (.add (.var 2) (.neg (.var 3))))))))
      (e2 := (.add (.const 0) (.add (.mul (.var 5) (.const 0)) (.mul (.var 6) (.mul (.var 1) (.add (.add (.var 2) (.neg (.var 3))) (.neg (.var 4))))))))
      fun v => by simp only [RE.ev]; qeqA⟩

theorem r1A_alg (A B N P K I : Cx) : Eqv ((A * (B * N)) * ((P * K) * I)) ((A * B) * (((N * P) * K) * I)) :=
  ⟨RE.eqv [(A).re, (A).im, (B).re, (B).im, (N).re, (N).im, (P).re, (P).im, (K).re, (K).im, (I).re, (I).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 11))))) (.neg (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 11)) (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 10)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 8))) (.var 11))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 9)))) (.var 11)) (.mul (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 8))) (.var 10)))))))
      fun v => by simp only [RE.ev]; qeqA,
    RE.eqv [(A).re, (A).im, (B).re, (B).im, (N).re, (N).im, (P).re, (P).im, (K).re, (K).im, (I).re, (I).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 11)) (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 10)))) (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 11)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 9)))) (.var 11)) (.mul (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 8))) (.var 10)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 8))) (.var 11)))))))
      fun v => by simp only [RE.ev]; qeqA⟩

theorem r2A_alg (A B Ee Pp K I : Cx) : Eqv ((A * B) * (((Ee * Pp) * K) * I)) (((A * B) * Ee) * ((Pp * K) * I)) :=
  ⟨RE.eqv [(A).re, (A).im, (B).re, (B).im, (Ee).re, (Ee).im, (Pp).re, (Pp).im, (K).re, (K).im, (I).re, (I).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 8))) (.var 11))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 9)))) (.var 11)) (.mul (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 8))) (.var 10)))))))
      (e2 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 11))))) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 11)) (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 10)))))))
      fun v => by simp only [RE.ev]; qeqA,
    RE.eqv [(A).re, (A).im, (B).re, (B).im, (Ee).re, (Ee).im, (Pp).re, (Pp).im, (K).re, (K).im, (I).re, (I).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 9)))) (.var 11)) (.mul (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 8))) (.var 10)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 8))) (.var 11)))))))
      (e2 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 11)) (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 10)))) (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 11)))))))
      fun v => by simp only [RE.ev]; qeqA⟩


theorem ofR_negA (x : R) : Eqv (ofR (-x)) (-ofR x) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => by simp only [RE.ev]; decide⟩

/-! ## The line, the factor and the weights -/

/-- The line `w(t) = w₀ + η·(c + it)`. -/
abbrev wzA (w0 η c : Q) (T : Nat) (t : R) : Cx := ofR (R.ofQ w0) + ofR (R.ofQ η) * pz c T t

theorem wzA_half {w0 η c : Q} {j : Nat} (hj : Q.Le (1 + invSucc j) (w0 + η * c)) (T : Nat) (t : R) :
    ZHalf j (wzA w0 η c T t) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc j))) (e2 := .const (1 + invSucc j))
    fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le hj) (R.le_of_eqv (RE.eqv [R.clampQ (-mq (T + 2)) (mq (T + 2)) t]
      (e1 := .const (w0 + η * c)) (e2 := .add (.const w0) (.add (.mul (.const η) (.const c)) (.neg (.mul (.const 0) (.var 0)))))
      fun _ => by simp only [RE.ev]; qeqA)))

/-- `ℓ_y = η log((N+1)/(E+1))`. -/
abbrev ℓY (η : Q) (N E : Nat) : R := R.ofQ η * (R.lnat N + -R.lnat E)

/-- `ℓ_d = η log((N+1)/((E+1)(d+1)))`. -/
abbrev ℓA (η : Q) (N E d : Nat) : R := R.ofQ η * (R.lnat N + -R.lnat E + -R.lnat d)

/-- `g(t) = e^{sℓ_y}/(s(s+1))·i`. -/
def gAl (η : Q) (N E : Nat) (c : Q) (T : Nat) (t : R) : Cx := ePow (ℓY η N E) (pz c T t) * pk (pz c T t) * cI

/-- The weight `α_S(d+1)(d+1)^{−w₀}`. -/
abbrev wtA (S : Nat → Bool) (w0 : Q) (d : Nat) : R :=
  R.ofQ (ofInt (alC S (d + 1)) * invF4 (d + 1)) * R.exp (-(R.ofQ w0 * R.lnat d))

/-- The main-term weight `1 − e^{−ℓ_d}` for `(d+1)(E+1) ≤ N+1`, else `0`. -/
def mtA (η : Q) (N E d : Nat) : R :=
  if (d + 1) * (E + 1) ≤ N + 1 then R.ofQ 1 + -R.exp (-(ℓA η N E d)) else R.ofQ 0

/-- **The `d`-th term through the factor.** -/
theorem termA_g (S : Nat → Bool) (w0 η c : Q) (N E T d : Nat) (t : R) :
    Eqv (alT S (wzA w0 η c T t) d * gAl η N E c T t) (ofR (wtA S w0 d) * pI (ℓA η N E d) c T t) := by
  have hNP : Eqv (npow (wzA w0 η c T t) d * ePow (ℓY η N E) (pz c T t))
      (ofR (R.exp (-(R.ofQ w0 * R.lnat d))) * ePow (ℓA η N E d) (pz c T t)) := by
    unfold npow ePow
    refine eqv_trans (eqv_symm (exp_add _ _)) (eqv_trans (exp_respects (expo_alg w0 η N E d _)) ?_)
    exact eqv_trans (exp_add _ _) (mul_respects (exp_ofR _) (eqv_refl _))
  unfold alT wF4 gAl pI
  refine eqv_trans (r1A_alg _ _ _ _ _ _) (eqv_trans (mul_respects (eqv_refl _) (mul_respects (mul_respects hNP (eqv_refl _))
    (eqv_refl _))) (eqv_trans (r2A_alg _ _ _ _ _ _) (mul_respects ?_ (eqv_refl _))))
  exact eqv_trans (mul_respects (eqv_symm (ofR_mul' _ _)) (eqv_refl _)) (eqv_trans (eqv_symm (ofR_mul' _ _))
    (ofR_respects (R.mul_respects (R.eqv_symm (ofQ_mulA _ _)) (R.eqv_refl _))))

/-! ## One term -/

theorem ℓA_nonneg {η : Q} (hη : Q.Le 0 η) {N E d : Nat} (h : (d + 1) * (E + 1) ≤ N + 1) : R.Le (R.ofQ 0) (ℓA η N E d) := by
  have e := lnat_add d E
  have hle : R.Le (R.lnat d + R.lnat E) (R.lnat N) := R.le_trans (R.le_of_eqv e) (R.lnat_le (by omega))
  refine R.mul_nonneg (R.ofQ_le hη) ?_
  refine R.le_trans ?_ (R.le_of_eqv (RE.eqv [R.lnat N, R.lnat E, R.lnat d]
    (e1 := .add (.var 0) (.neg (.add (.var 2) (.var 1)))) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2)))
    fun v => by simp only [RE.ev]; qeqA))
  exact R.sub_nonneg hle

theorem ℓA_nonpos {η : Q} (hη : Q.Le 0 η) {N E d : Nat} (h : ¬ (d + 1) * (E + 1) ≤ N + 1) : R.Le (ℓA η N E d) (R.ofQ 0) := by
  have e := lnat_add d E
  have hle : R.Le (R.lnat N) (R.lnat d + R.lnat E) := R.le_trans (R.lnat_le (by
    have : (d + 1) * (E + 1) ≥ N + 2 := by omega
    omega)) (R.le_of_eqv (R.eqv_symm e))
  have h0 : R.Le (R.lnat N + -R.lnat E + -R.lnat d) (R.ofQ 0) := R.le_trans (R.le_of_eqv (RE.eqv [R.lnat N, R.lnat E, R.lnat d]
    (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (e2 := .add (.var 0) (.neg (.add (.var 2) (.var 1))))
    fun v => by simp only [RE.ev]; qeqA)) (R.le_trans (R.add_le_add hle (R.le_refl _)) (R.le_of_eqv (R.sub_self_eqv _)))
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le hη) h0) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const η) (.const 0))
    (e2 := .const 0) fun _ => by simp only [RE.ev]; qeqA))

/-- **One term through the Perron kernel.** -/
theorem termA_bd {η : Q} (hη : Q.Le 0 η) (N E d : Nat) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T : Nat)
    {ω : Nat → Nat} (hg : UCI (pI (ℓA η N E d) c T) (pM T T) ω) :
    R.Le (norm (intI (pI (ℓA η N E d) c T) hg (pI_ha T) (pI_hb T) + -(c2pi * ofR (mtA η N E d))))
      (R.ofQ (mq 128 * invSucc (T + 1)) * R.exp (R.ofQ c * ℓA η N E d)) := by
  by_cases h : (d + 1) * (E + 1) ≤ N + 1
  · have hv : Eqv (prVal (ℓA η N E d)) (c2pi * ofR (mtA η N E d)) := by
      unfold mtA; rw [if_pos h]
      refine mul_respects (eqv_refl _) ?_
      exact eqv_trans (add_respects (eqv_refl _) (neg_respects (exp_ofR _))) (eqv_trans (add_respects (eqv_refl _)
        (eqv_symm (ofR_negA _))) (eqv_symm (ofR_add _ _)))
    exact R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm hv))))
      (perron_pos (ℓA η N E d) hc hc2 T (ℓA_nonneg hη h) hg)
  · have hz : Eqv (c2pi * ofR (mtA η N E d)) (ofR (R.ofQ 0)) := by
      unfold mtA; rw [if_neg h]; exact pc2pi_zero
    exact R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (eqv_trans (neg_respects hz)
      neg_zero_eqv)) (eqv_symm (add_zero' _)))) (perron_neg (ℓA η N E d) hc hc2 T (ℓA_nonpos hη h) hg)

/-! ## Partial sums -/

/-- `Σ_{d ≤ K} wt_d·pI(ℓ_d)`, as an integrand. -/
def JKA (S : Nat → Bool) (w0 η c : Q) (N E T K : Nat) (t : R) : Cx :=
  dsum (fun d => ofR (wtA S w0 d) * pI (ℓA η N E d) c T t) K

theorem JKA_uci (S : Nat → Bool) (w0 η : Q) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (N E T : Nat) :
    ∀ K, ∃ ω, UCI (JKA S w0 η c N E T K) (pM T T) ω
  | 0 => by
    obtain ⟨ω, h⟩ := pI_uci (ℓA η N E 0) hc hc2 T
    exact ⟨_, puci_cmul (ofR (wtA S w0 0)) h⟩
  | K + 1 => by
    obtain ⟨ω1, h1⟩ := JKA_uci S w0 η hc hc2 N E T K
    obtain ⟨ω2, h2⟩ := pI_uci (ℓA η N E (K + 1)) hc hc2 T
    exact ⟨_, uci_add h1 (puci_cmul (ofR (wtA S w0 (K + 1))) h2)⟩

/-- The error of one term. -/
abbrev errTA (S : Nat → Bool) (w0 η c : Q) (N E T d : Nat) : R :=
  R.abs (wtA S w0 d) * (R.ofQ (mq 128 * invSucc (T + 1)) * R.exp (R.ofQ c * ℓA η N E d))

theorem one_termA (S : Nat → Bool) (w0 : Q) {η : Q} (hη : Q.Le 0 η) (N E d : Nat) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2)
    (T : Nat) {ω : Nat → Nat} (hg : UCI (fun t => ofR (wtA S w0 d) * pI (ℓA η N E d) c T t) (pM T T) ω) :
    R.Le (norm (intI (fun t => ofR (wtA S w0 d) * pI (ℓA η N E d) c T t) hg (pI_ha T) (pI_hb T) +
      -(c2pi * ofR (wtA S w0 d * mtA η N E d)))) (errTA S w0 η c N E T d) := by
  obtain ⟨ω0, h0⟩ := pI_uci (ℓA η N E d) hc hc2 T
  exact combo_genA (intI_cmul (ofR (wtA S w0 d)) h0 hg (pI_ha T) (pI_hb T)) (termA_bd hη N E d hc hc2 T h0)

/-- **The partial sums through the Perron kernel.** -/
theorem JKA_bd (S : Nat → Bool) (w0 : Q) {η : Q} (hη : Q.Le 0 η) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (N E T : Nat) :
    ∀ K {ω : Nat → Nat} (hg : UCI (JKA S w0 η c N E T K) (pM T T) ω),
    R.Le (norm (intI (JKA S w0 η c N E T K) hg (pI_ha T) (pI_hb T) +
      -(c2pi * ofR (rs (fun d => wtA S w0 d * mtA η N E d) K)))) (rs (errTA S w0 η c N E T) K)
  | 0, _, hg => one_termA S w0 hη N E 0 hc hc2 T hg
  | K + 1, _, hg => by
    obtain ⟨ω1, h1⟩ := JKA_uci S w0 η hc hc2 N E T K
    obtain ⟨ω2, h2⟩ := pI_uci (ℓA η N E (K + 1)) hc hc2 T
    have h3 := puci_cmul (ofR (wtA S w0 (K + 1))) h2
    have hg' : UCI (fun t => JKA S w0 η c N E T K t + ofR (wtA S w0 (K + 1)) * pI (ℓA η N E (K + 1)) c T t) (pM T T) _ := hg
    have e := intI_add h1 h3 hg' (pI_ha T) (pI_hb T)
    exact step_gen e (JKA_bd S w0 hη hc hc2 N E T K h1) (one_termA S w0 hη N E (K + 1) hc hc2 T h3)

theorem alT_gs (S : Nat → Bool) (w0 η c : Q) (N E T : Nat) (t : R) :
    ∀ K, Eqv (dsum (alT S (wzA w0 η c T t)) K * gAl η N E c T t) (JKA S w0 η c N E T K t)
  | 0 => termA_g S w0 η c N E T 0 t
  | K + 1 => eqv_trans (prdist_alg _ _ _) (add_respects (alT_gs S w0 η c N E T t K) (termA_g S w0 η c N E T (K + 1) t))

/-! ## The errors -/

theorem alQ_abs_le (S : Nat → Bool) (m : Nat) : Q.Le (Q.abs (ofInt (alC S m) * invF4 m)) 1 := by
  have h := alC_le S m
  have hF := F4_pos m
  unfold Q.Le Q.abs invF4 ofInt
  simp only [mul_num, mul_den]
  show (((alC S m) * 1).natAbs : Int) * 1 ≤ 1 * ((1 * (F4 m).toNat : Nat) : Int)
  rw [Int.mul_one, Int.mul_one, Int.one_mul, Nat.one_mul, Int.toNat_of_nonneg (by omega)]
  exact h

theorem abs_wtA_le (S : Nat → Bool) (w0 : Q) (d : Nat) : R.Le (R.abs (wtA S w0 d)) (R.exp (-(R.ofQ w0 * R.lnat d))) := by
  refine R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) ?_
  refine R.le_trans (R.mul_le_mul_nonneg (absQle (alQ_abs_le S (d + 1))) (R.abs_nonneg _)) ?_
  refine R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg (R.exp_nonneg _))) ?_)
  exact RE.eqv [R.exp (-(R.ofQ w0 * R.lnat d))] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
    simp only [RE.ev]; qeqA

/-- The constant of the error: `128/(T+2)·e^{cℓ_y}`. -/
abbrev pBA (η c : Q) (N E T : Nat) : R := R.ofQ (mq 128 * invSucc (T + 1)) * R.exp (R.ofQ c * ℓY η N E)

theorem errTA_le (S : Nat → Bool) {w0 η c : Q} {j : Nat} (hj : Q.Le (1 + invSucc j) (w0 + η * c)) (N E T d : Nat) :
    R.Le (errTA S w0 η c N E T d) (pBA η c N E T * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) d) := by
  have he : R.Eqv (R.exp (R.ofQ c * ℓA η N E d)) (R.exp (R.ofQ c * ℓY η N E) * R.exp (-(R.ofQ (η * c) * R.lnat d))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [R.lnat N, R.lnat E, R.lnat d]
      (e1 := .mul (.const c) (.mul (.const η) (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2)))))
      (e2 := .add (.mul (.const c) (.mul (.const η) (.add (.var 0) (.neg (.var 1))))) (.neg (.mul (.const (η * c)) (.var 2))))
      fun v => by simp only [RE.ev]; qeqA)) (R.exp_add _ _)
  have h0 : R.Le (R.ofQ 0) (R.ofQ (mq 128 * invSucc (T + 1)) * R.exp (R.ofQ c * ℓA η N E d)) :=
    R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) (R.exp_nonneg _)
  refine R.le_trans (R.mul_le_mul_nonneg (abs_wtA_le S w0 d) h0) ?_
  have hmono : R.Le (R.exp (-(R.ofQ w0 * R.lnat d)) * R.exp (-(R.ofQ (η * c) * R.lnat d)))
      (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) d) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_add _ _))) (R.exp_mono ?_)
    have hl := R.lnat_nonneg d
    have hq : R.Le (R.ofQ (1 + invSucc j) * R.lnat d) (R.ofQ (w0 + η * c) * R.lnat d) :=
      R.mul_le_mul_nonneg (R.ofQ_le hj) hl
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.lnat d] (e1 := .add (.neg (.mul (.const w0) (.var 0))) (.neg (.mul (.const (η * c)) (.var 0))))
      (e2 := .neg (.mul (.const (w0 + η * c)) (.var 0))) fun v => by simp only [RE.ev]; qeqA)) ?_
    refine R.le_trans (R.neg_le_neg hq) (R.le_of_eqv (RE.eqv [R.lnat d] (e1 := .neg (.mul (.const (1 + invSucc j)) (.var 0)))
      (e2 := .neg (.mul (.add (.const 1) (.const (invSucc j))) (.var 0))) fun v => Q.eqv_refl _))
  have hnn : R.Le (R.ofQ 0) (R.ofQ (mq 128 * invSucc (T + 1)) * R.exp (R.ofQ c * ℓY η N E)) :=
    R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) (R.exp_nonneg _)
  refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' hnn hmono)
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) he)) ?_
  exact RE.eqv [R.exp (-(R.ofQ w0 * R.lnat d)), R.exp (R.ofQ c * ℓY η N E), R.exp (-(R.ofQ (η * c) * R.lnat d))]
    (e1 := .mul (.var 0) (.mul (.const (mq 128 * invSucc (T + 1))) (.mul (.var 1) (.var 2))))
    (e2 := .mul (.mul (.const (mq 128 * invSucc (T + 1))) (.var 1)) (.mul (.var 0) (.var 2))) fun v => by
      simp only [RE.ev]; qeqA

theorem errsumA_bd (S : Nat → Bool) {w0 η c : Q} {j : Nat} (hj : Q.Le (1 + invSucc j) (w0 + η * c)) (N E T K : Nat) :
    R.Le (rs (errTA S w0 η c N E T) K) (pBA η c N E T * R.ofQ (1 + mq (j + 1))) := by
  have hnn : R.Le (R.ofQ 0) (pBA η c N E T) :=
    R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) (R.exp_nonneg _)
  refine R.le_trans (rs_mono (fun d => errTA_le S hj N E T d) K) (R.le_trans (R.le_of_eqv
    (rs_cmul (pBA η c N E T) (fun d => R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) d) K)) (R.mul_le_mul_left' hnn ?_))
  refine R.le_trans ?_ (rpow_sum j K)
  exact R.le_trans (R.le_of_eqv (RE.eqv [rs (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j))) K]
    (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by simp only [RE.ev]; qeqA)) (R.add_le_add (R.le_refl _)
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)))

/-! ## The size of `g` -/

abbrev pgBA (η c : Q) (N E : Nat) : R :=
  R.ofQ (mq 2) * R.exp (R.ofQ c * ℓY η N E) *
    (R.ofQ (mq 2 * Q.inv (mq 1) (mq_pos 1 (Nat.le_refl 1))) * R.ofQ (mq 2 * Q.inv (mq 2) (mq_pos 2 (by decide))))

theorem pgBA_nonneg (η c : Q) (N E : Nat) : R.Le (R.ofQ 0) (pgBA η c N E) :=
  R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (R.mul_nonneg (R.ofQ_le (by decide)) (R.ofQ_le (by decide)))

theorem gAl_bd (η : Q) (N E : Nat) {c : Q} (hc : Q.Lt 1 c) (T : Nat) (t : R) : R.Le (norm (gAl η N E c T t)) (pgBA η c N E) := by
  have k0 : R.Le (norm (kern 0 0 (0 + 1) (pz c T t))) (R.ofQ (mq 2 * Q.inv (mq 1) (mq_pos 1 (Nat.le_refl 1)))) :=
    kern_bd_far (Nat.le_refl 1) (Or.inl (farLo (show Q.Le (0 + mq 1) c from Q.le_trans
      (show Q.Le (0 + mq 1) 1 by unfold Q.Le mq ofInt; decide) (Q.le_of_lt hc)) (R.le_refl _)))
  have k1 : R.Le (norm (kern (-1) 0 (0 + 1) (pz c T t))) (R.ofQ (mq 2 * Q.inv (mq 2) (mq_pos 2 (by decide)))) :=
    kern_bd_far (by decide) (Or.inl (farLo (show Q.Le (-1 + mq 2) c from Q.le_trans
      (show Q.Le (-1 + mq 2) 1 by unfold Q.Le mq ofInt; decide) (Q.le_of_lt hc)) (R.le_refl _)))
  have hE : R.Le (norm (ePow (ℓY η N E) (pz c T t))) (R.ofQ (mq 2) * R.exp (R.ofQ c * ℓY η N E)) := ePow_bd (R.le_refl _)
  have hk : R.Le (norm (pk (pz c T t))) (R.ofQ (mq 2 * Q.inv (mq 1) (mq_pos 1 (Nat.le_refl 1))) *
      R.ofQ (mq 2 * Q.inv (mq 2) (mq_pos 2 (by decide)))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 k0 k1 (R.ofQ_le (by decide)) (norm_nonneg _))
  unfold gAl
  exact R.le_trans (norm_mul_cI _) (R.le_trans (norm_mul_le _ _) (rmul_le2 hE hk
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (norm_nonneg _)))

/-! ## Perron's formula -/

/-- **The target**: `Σ_{(d+1)(E+1) ≤ N+1} α_S(d+1)(d+1)^{−w₀}(1 − e^{−ℓ_d})`. -/
def alTarget (S : Nat → Bool) (w0 η : Q) (N E : Nat) : R := rs (fun d => wtA S w0 d * mtA η N E d) N

theorem mtA_tail (S : Nat → Bool) (w0 η : Q) (N E d : Nat) (h : N < d) : R.Eqv (wtA S w0 d * mtA η N E d) (R.ofQ 0) := by
  have hn : ¬ (d + 1) * (E + 1) ≤ N + 1 := fun h' => by
    have : d + 1 ≤ (d + 1) * (E + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos E)
    omega
  unfold mtA; rw [if_neg hn]
  exact RE.eqv [wtA S w0 d] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; qeqA

set_option maxHeartbeats 1000000 in
/-- **Perron's formula for `F_S`.** -/
theorem al_perron (S : Nat → Bool) {w0 η c : Q} {j : Nat} (hη : Q.Le 0 η) (hc : Q.Lt 1 c) (hc2 : Q.Le c 2)
    (hj : Q.Le (1 + invSucc j) (w0 + η * c)) (N E T : Nat) (Φ : R → Cx)
    (hΦ : ∀ t, Eqv (Φ t) (alSer S (wzA w0 η c T t) (wzA_half hj T t))) {ω : Nat → Nat}
    (hI : UCI (fun t => Φ t * gAl η N E c T t) (pM T T) ω) :
    R.Le (norm (intI (fun t => Φ t * gAl η N E c T t) hI (pI_ha T) (pI_hb T) + -(c2pi * ofR (alTarget S w0 η N E))))
      (pBA η c N E T * R.ofQ (1 + mq (j + 1))) := by
  refine le_of_small_R (C := R.ofQ (mq 2) * pgBA η c N E * R.ofQ (mq (2 * T + 4)) + R.ofQ (mq 2) * pgBA η c N E * R.ofQ (mq (2 * T + 4)))
    (R.add_nonneg' (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (pgBA_nonneg _ _ _ _)) (R.ofQ_le (ofInt_nonneg _)))
      (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (pgBA_nonneg _ _ _ _)) (R.ofQ_le (ofInt_nonneg _)))) fun k => ?_
  obtain ⟨K, hK⟩ : ∃ K, K = N + dμ 2 j k := ⟨_, rfl⟩
  obtain ⟨ωJ, hJ⟩ := JKA_uci S w0 η hc hc2 N E T K
  have b1 := JKA_bd S w0 hη hc hc2 N E T K hJ
  have b2 := errsumA_bd S hj N E T K
  have eR : R.Eqv (rs (fun d => wtA S w0 d * mtA η N E d) K) (alTarget S w0 η N E) := by
    rw [hK]; exact rs_tail_zero (fun d h => mtA_tail S w0 η N E d h) _
  have hD := uci_add hI (uci_neg hJ)
  have eD := intI_add hI (uci_neg hJ) hD (pI_ha T) (pI_hb T)
  have eN := intI_neg hJ (uci_neg hJ) (pI_ha T) (pI_hb T)
  have hsp : ∀ t, R.Le (norm (dsum (alT S (wzA w0 η c T t)) K + -alSer S (wzA w0 η c T t) (wzA_half hj T t)))
      (R.ofQ (invSucc k + invSucc k)) := fun t =>
    dLim_spec (alT_dbound S (wzA_half hj T t)) k K (by rw [hK]; exact Nat.le_add_left _ _)
  have pw : ∀ t, R.Le (R.abs t) (R.ofQ (mq (pM T T))) →
      R.Le (norm (Φ t * gAl η N E c T t + -JKA S w0 η c N E T K t)) (R.ofQ (invSucc k + invSucc k) * pgBA η c N E) := by
    intro t _
    have e1 : Eqv (Φ t * gAl η N E c T t + -JKA S w0 η c N E T K t)
        ((Φ t + -dsum (alT S (wzA w0 η c T t)) K) * gAl η N E c T t) :=
      eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm (alT_gs S w0 η c N E T t K)))) (subm_alg _ _ _)
    have e2 : R.Le (norm (Φ t + -dsum (alT S (wzA w0 η c T t)) K)) (R.ofQ (invSucc k + invSucc k)) :=
      R.le_of_eqv_of_le (R.eqv_trans (norm_respects (add_respects (hΦ t) (eqv_refl _)))
        (norm_sub_comm _ _)) (hsp t)
    exact R.le_of_eqv_of_le (norm_respects e1) (R.le_trans (norm_mul_le _ _)
      (rmul_le2 e2 (gAl_bd η N E hc T t) (R.ofQ_le (Q.add_nonneg (invSucc_nonneg k) (invSucc_nonneg k))) (norm_nonneg _)))
  have b3 := intI_bound_R hD (pI_ha T) (pI_hb T) (R.mul_nonneg (R.ofQ_le (Q.add_nonneg (invSucc_nonneg k)
    (invSucc_nonneg k))) (pgBA_nonneg _ _ _ _)) pw
  have W := R.ofQ_le (wA_y T)
  have e0 := R.mul_nonneg (R.ofQ_le (Q.add_nonneg (invSucc_nonneg k) (invSucc_nonneg k))) (pgBA_nonneg η c N E)
  have b3' : R.Le (norm (intI (fun t => Φ t * gAl η N E c T t) hI (pI_ha T) (pI_hb T) +
      -intI (JKA S w0 η c N E T K) hJ (pI_ha T) (pI_hb T)))
      (R.ofQ (invSucc k + invSucc k) * pgBA η c N E * R.ofQ (mq (2 * T + 4)) +
        R.ofQ (invSucc k + invSucc k) * pgBA η c N E * R.ofQ (mq (2 * T + 4))) :=
    R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans eD (add_respects (eqv_refl _) eN))))
      (R.le_trans b3 (R.add_le_add (R.mul_le_mul_left' e0 W) (R.mul_le_mul_left' e0 W)))
  have fin := fin_gen eR b3' (R.le_trans b1 b2)
  refine R.le_trans fin (R.add_le_add (R.le_refl _) (R.le_of_eqv ?_))
  exact RE.eqv [pgBA η c N E]
    (e1 := .add (.mul (.mul (.const (invSucc k + invSucc k)) (.var 0)) (.const (mq (2 * T + 4))))
      (.mul (.mul (.const (invSucc k + invSucc k)) (.var 0)) (.const (mq (2 * T + 4)))))
    (e2 := .mul (.add (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq (2 * T + 4))))
      (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq (2 * T + 4))))) (.const (invSucc k))) fun v => by
        simp only [RE.ev]; qeqA

end Cx

end TDLean.Constructive
