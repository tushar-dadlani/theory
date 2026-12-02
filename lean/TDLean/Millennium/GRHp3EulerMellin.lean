/-
  TDLean.Millennium.GRHp3EulerMellin -- **the Mellin identity for `Λ(E_p, w)` down to `Re w > 3/2`** (choice-free).

  `LamP_eq` (`BSDpMellin3`) identifies `Λ_p(w) = I(w) + ε I(2 − w)` with `(√(32p²)/2π)^w Γ(w) Σ cₙ n^{−w}` only on
  `Re w ≥ 3 + 1/(j+1)`, because its product bound `thBc_tpb` uses the linear coefficient bound `|cₙ| ≤ Bn`. Here the
  same identity is proved on

    `SigL t j w : Re w ≥ 3/2 + 2^{−(t+1)} + 2/(j+1)`  (every `Re w > 3/2` for suitable `t, j`),

  for any integer table with the divisor (Hasse) bound `(c_n²)^{2^t} ≤ K_{2^t} n^{2^t + 1}` (`HBd`, `BSDSharp`):
  * `gexpK`: `e^{σx − eˣ} ≤ 6 e^{(σ − k)x}` for any real `0 ≤ k ≤ 3` (sign split: `kx ≤ 0` or `kx ≤ 3x`);
  * **`thBc_tpbL`**: the product bound for `c(m+1) e^{wu − β(m+1)eᵘ}` on `SigL t j`, with the exponent
    `k = 3/2 + 2^{−(t+1)} + 1/(j+1)` on the left (`|c(m+1)| (m+1)^{−k} ≤ K (m+1)^{−1−1/(j+1)}`, `key_bound_gen`);
  * **`mellinL`**, `mellinPL`, `foldPL`, **`LamP_eqL`**: `Λ_p(w) = (√(32p²)/2π)^w Γ(w) LL(w)`, `LL = Σ cₙ n^{−w}`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDpCx
import TDLean.Millennium.BSDSharp

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## The region and the exponent -/

/-- The exponent `k = 3/2 + 2^{−(t+1)} + 1/(j+1)`. -/
def kL (t j : Nat) : Q := CF.hq t + 1 + invSucc j

/-- `Re w ≥ 3/2 + 2^{−(t+1)} + 2/(j+1)`. -/
abbrev SigL (t j : Nat) (w : Cx) : Prop := R.Le (R.ofQ (kL t j + invSucc j)) w.re

/-- The divisor bound `(c_n²)^{2^t} ≤ K_{2^t} n^{2^t+1}`. -/
abbrev HBd (c : Nat → Int) (t : Nat) : Prop :=
  ∀ n : Nat, (c (n + 1) ^ 2) ^ (2 ^ t) ≤ CF.Km (2 ^ t) * ((n + 1 : Nat) : Int) ^ (2 ^ t + 1)

theorem kL_nonneg (t j : Nat) : Q.Le 0 (kL t j) := by
  unfold kL CF.hq Q.Le invSucc
  simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  push_cast
  have hT : (1 : Int) ≤ 2 ^ t := CF.one_le_pow' (by decide) t
  generalize (2 : Int) ^ t = T at *
  have hX : 0 ≤ T * (j : Int) := Int.mul_nonneg (by omega) (by omega)
  ring_nf
  generalize T * (j : Int) = X at *
  omega

theorem kL_le3 (t j : Nat) : Q.Le (kL t j) (mq 3) := by
  unfold kL CF.hq Q.Le invSucc mq ofInt
  simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast
  have hT : (1 : Int) ≤ 2 ^ t := CF.one_le_pow' (by decide) t
  generalize (2 : Int) ^ t = T at *
  have hX : (j : Int) ≤ T * (j : Int) := by
    have := Int.mul_le_mul_of_nonneg_right hT (show (0 : Int) ≤ j by omega); rwa [Int.one_mul] at this
  ring_nf
  generalize T * (j : Int) = X at *
  omega

/-! ## The exponential estimate with a real exponent -/

/-- `e^{kx − eˣ} ≤ 6` for `0 ≤ k ≤ 3`. -/
theorem gexp6 {k : Q} (hk0 : Q.Le 0 k) (hk3 : Q.Le k (mq 3)) (x : R) :
    R.Le (R.exp (R.ofQ k * x + -R.exp x)) (R.ofQ (mq 6)) := by
  refine R.le_cases x (fun hn => ?_) (fun hp => ?_)
  · have h1 : R.Le (R.ofQ k * x + -R.exp x) (R.ofQ 0) := by
      have a : R.Le (R.ofQ k * x) (R.ofQ 0) := by
        have := R.mul_le_mul_left' (R.ofQ_le hk0) hn
        exact R.le_trans this (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const k) (.const 0)) (e2 := .const 0)
          fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
            show (0 : Q).den = 1 from rfl]; ring))
      have b : R.Le (-R.exp x) (R.ofQ 0) := R.le_trans (R.neg_le_neg (R.exp_nonneg x))
        (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qrv))
      exact R.le_trans (R.add_le_add a b) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.const 0))
        (e2 := .const 0) fun v => by qrv))
    exact R.le_trans (R.exp_mono h1) (R.le_trans (R.le_of_eqv R.exp_zero) (R.ofQ_le (by decide)))
  · have h1 : R.Le (R.ofQ k * x + -R.exp x) (R.ofQ (mq 3) * x + -R.exp x) :=
      R.add_le_add (R.mul_le_mul_nonneg (R.ofQ_le hk3) hp) (R.le_refl _)
    refine R.le_trans (R.exp_mono h1) (R.le_trans (gexp_bound _ x 3) (R.le_of_eqv ?_))
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_respects (RE.eqv [x]
      (e1 := .mul (.add (.const (mq 3)) (.neg (.const (mq 3)))) (.var 0)) (e2 := .const 0) fun v => by qrv))
      R.exp_zero)) ?_
    exact RE.eqv [] (e1 := .mul (.const (mq (fact 3))) (.const 1)) (e2 := .const (mq 6)) fun v => by
      simp only [RE.ev, fact]; decide

/-- `e^{σx − eˣ} ≤ 6 e^{(σ − k)x}` for `0 ≤ k ≤ 3`. -/
theorem gexpK {k : Q} (hk0 : Q.Le 0 k) (hk3 : Q.Le k (mq 3)) (σ x : R) :
    R.Le (R.exp (σ * x + -R.exp x)) (R.ofQ (mq 6) * R.exp ((σ + -R.ofQ k) * x)) := by
  have e : R.Eqv (R.exp (σ * x + -R.exp x)) (R.exp (R.ofQ k * x + -R.exp x) * R.exp ((σ + -R.ofQ k) * x)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [σ, x, R.exp x] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.var 2)))
      (e2 := .add (.add (.mul (.const k) (.var 1)) (.neg (.var 2))) (.mul (.add (.var 0) (.neg (.const k))) (.var 1)))
      fun v => by qring)) (R.exp_add _ _)
  exact R.le_trans (R.le_of_eqv e) (R.mul_le_mul_nonneg (gexp6 hk0 hk3 x) (R.exp_nonneg _))

/-- `e^{σu − e^{L_m}eᵘ} ≤ 6 e^{(σ − k)u − kL_m}` for `0 ≤ k ≤ 3`. -/
theorem thB_expK {k : Q} (hk0 : Q.Le 0 k) (hk3 : Q.Le k (mq 3)) (σ u : R) (m : Nat) :
    R.Le (R.exp (σ * u + -(R.exp (Lb m) * R.exp u)))
      (R.ofQ (mq 6) * R.exp ((σ + -R.ofQ k) * u + -(R.ofQ k * Lb m))) := by
  have hx : R.Eqv (R.exp (Lb m) * R.exp u) (R.exp (u + Lb m)) :=
    R.eqv_trans (R.mul_comm _ _) (R.eqv_symm (R.exp_add _ _))
  have e1 : R.Eqv (R.exp (σ * u + -(R.exp (Lb m) * R.exp u)))
      (R.exp (σ * (u + Lb m) + -R.exp (u + Lb m)) * R.exp (-(σ * Lb m))) := by
    refine R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _)
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects hx)) ?_
    exact RE.eqv [σ, u, Lb m, R.exp (u + Lb m)]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.var 3)))
      (e2 := .add (.add (.mul (.var 0) (.add (.var 1) (.var 2))) (.neg (.var 3)))
        (.neg (.mul (.var 0) (.var 2)))) fun v => by qring
  have e2 : R.Eqv ((R.ofQ (mq 6) * R.exp ((σ + -R.ofQ k) * (u + Lb m))) * R.exp (-(σ * Lb m)))
      (R.ofQ (mq 6) * R.exp ((σ + -R.ofQ k) * u + -(R.ofQ k * Lb m))) :=
    R.eqv_trans (R.mul_assoc _ _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans
      (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [σ, u, Lb m]
        (e1 := .add (.mul (.add (.var 0) (.neg (.const k))) (.add (.var 1) (.var 2)))
          (.neg (.mul (.var 0) (.var 2))))
        (e2 := .add (.mul (.add (.var 0) (.neg (.const k))) (.var 1)) (.neg (.mul (.const k) (.var 2))))
        fun v => by qring))))
  exact R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_nonneg (gexpK hk0 hk3 σ (u + Lb m))
    (R.exp_nonneg _)) (R.le_of_eqv e2))

/-! ## The product bound on `SigL t j` -/

/-- **The coefficient hypothesis**: `|c(m+1)| (m+1)^{−k} ≤ K (m+1)^{−1−1/(j+1)}`. -/
abbrev CoefL (c : Nat → Int) (K t j : Nat) : Prop :=
  ∀ m, R.Le (R.ofQ (ofInt ((c (m + 1)).natAbs : Int)) * R.rpowNeg (R.ofQ (kL t j)) m)
    (R.ofQ (mq K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m)

/-- The divisor bound gives `CoefL` with `K = K_{2^t}` (`key_bound_gen`). -/
theorem coefL_of {c : Nat → Int} {t : Nat} (hA : HBd c t) (j : Nat) : CoefL c (CF.KmN (2 ^ t)) t j := fun m => by
  have hs : CF.ZSharp t j (ofR (R.ofQ (kL t j))) :=
    R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const (CF.hq t)) (.const 1)) (.const (invSucc j)))
      (e2 := .const (kL t j)) fun _ => by unfold kL; exact Q.eqv_refl _)
  have h := CF.key_bound_gen c t j hA hs m
  rw [CF.Km_eq] at h
  exact h

theorem norm_ofZ_abs (z : Int) : R.Le (norm (ofZ z)) (R.ofQ (ofInt (z.natAbs : Int))) :=
  R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_ofQ_eqv _))

/-- `‖c(m+1) e^{wu − β(m+1)eᵘ}‖ ≤ 2|c(m+1)| e^{σu − β(m+1)eᵘ}`. -/
theorem thBc_normA (c : Nat → Int) (w : Cx) (m : Nat) (u : R) :
    R.Le (norm (thBc c w m u)) (R.ofQ (mq 2) *
      (R.ofQ (ofInt ((c (m + 1)).natAbs : Int)) * R.exp (w.re * u + -(R.exp (Lb m) * R.exp u)))) := by
  have h2 : R.Le (R.ofQ 0) (R.ofQ (mq 2)) := R.ofQ_le (ofInt_nonneg _)
  have n2 : R.Le (norm (thB w m u)) (R.ofQ (mq 2) * R.exp (w.re * u + -(R.exp (Lb m) * R.exp u))) :=
    R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' h2 (R.le_of_eqv (R.exp_respects (thB_re w m u))))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (norm_ofZ_abs _) n2
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ (ofInt ((c (m + 1)).natAbs : Int)), R.exp (w.re * u + -(R.exp (Lb m) * R.exp u))]
    (e1 := .mul (.var 0) (.mul (.const (mq 2)) (.var 1)))
    (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1))) fun v => by qrv

/-- **The left estimate on `SigL t j`**, `u ≤ −n`. -/
theorem thB_leftL {c : Nat → Int} {K t j m n : Nat} (hK : CoefL c K t j) {σ u : R}
    (hσ : R.Le (R.ofQ (kL t j + invSucc j)) σ) (hu : R.Le u (-R.ofQ (mq n))) :
    R.Le (R.ofQ (ofInt ((c (m + 1)).natAbs : Int)) * R.exp (σ * u + -(R.exp (Lb m) * R.exp u)))
      (R.ofQ (mq (36 * (j + 1) * (j + 1) * K)) * (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m * r2 n)) := by
  have hk0 := kL_nonneg t j
  have hk3 := kL_le3 t j
  have hu0 : R.Le u (R.ofQ 0) := R.le_trans hu (R.le_trans (R.neg_le_neg (R.ofQ_le (ofInt_nonneg n)))
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qrv)))
  have hnu : R.Le (R.ofQ 0) (-u) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .neg (.const 0)) fun v => by qrv)) (R.neg_le_neg hu0)
  have hd : R.Le (R.ofQ (invSucc j)) (σ + -R.ofQ (kL t j)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc j))
      (e2 := .add (.const (kL t j + invSucc j)) (.neg (.const (kL t j)))) fun v => by qrv))
      (R.add_le_add hσ (R.le_refl _))
  have h3 : R.Le ((σ + -R.ofQ (kL t j)) * u) (-R.ofQ (invSucc j * mq n)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [σ + -R.ofQ (kL t j), u]
      (e1 := .mul (.var 0) (.var 1))
      (e2 := .add (.mul (.const (invSucc j)) (.var 1))
        (.neg (.mul (.add (.var 0) (.neg (.const (invSucc j)))) (.neg (.var 1)))))
      fun v => by qring)) ?_
    refine R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hu)
      (R.neg_le_neg (R.mul_nonneg (R.sub_nonneg hd) hnu))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.mul (.const (invSucc j)) (.neg (.const (mq n)))) (.neg (.const 0)))
      (e2 := .neg (.const (invSucc j * mq n))) fun v => by qrv
  have hL : R.Le (R.exp (-(R.ofQ (kL t j) * Lb m))) (R.rpowNeg (R.ofQ (kL t j)) m) :=
    R.exp_mono (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le hk0) (Lb_ge m)))
  have hb := thB_expK hk0 hk3 σ u m
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (ofInt ((c (m + 1)).natAbs : Int))) := R.ofQ_le (ofInt_nonneg _)
  set C := R.ofQ (ofInt ((c (m + 1)).natAbs : Int))
  have e1 : R.Eqv (C * (R.ofQ (mq 6) * R.exp ((σ + -R.ofQ (kL t j)) * u + -(R.ofQ (kL t j) * Lb m))))
      (R.ofQ (mq 6) * (R.exp ((σ + -R.ofQ (kL t j)) * u) * (C * R.exp (-(R.ofQ (kL t j) * Lb m))))) := by
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.exp_add _ _))) ?_
    exact RE.eqv [C, R.exp ((σ + -R.ofQ (kL t j)) * u), R.exp (-(R.ofQ (kL t j) * Lb m))]
      (e1 := .mul (.var 0) (.mul (.const (mq 6)) (.mul (.var 1) (.var 2))))
      (e2 := .mul (.const (mq 6)) (.mul (.var 1) (.mul (.var 0) (.var 2)))) fun v => by qring
  have hcm : R.Le (C * R.exp (-(R.ofQ (kL t j) * Lb m))) (R.ofQ (mq K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m) :=
    R.le_trans (R.mul_le_mul_left' hc0 hL) (hK m)
  refine R.le_trans (R.mul_le_mul_left' hc0 hb) (R.le_trans (R.le_of_eqv e1) ?_)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (rmul_le2 (R.le_trans (R.exp_mono h3)
    (exp_neg_lin_le j n)) hcm (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _))
    (R.mul_nonneg hc0 (R.exp_nonneg _)))) (R.le_of_eqv ?_)
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m, r2 n]
    (e1 := .mul (.const (mq 6)) (.mul (.mul (.const (mq (6 * (j + 1) * (j + 1)))) (.var 1))
      (.mul (.const (mq K)) (.var 0))))
    (e2 := .mul (.const (mq (36 * (j + 1) * (j + 1) * K))) (.mul (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; ring

theorem r2_le_rpj (j m : Nat) : R.Le (r2 m) (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m) :=
  R.rpow_anti (R.add_le_add (R.le_refl _) (R.ofQ_le (by
    unfold Q.Le invSucc; simp only; push_cast; omega))) m

/-- The constant of the product bound. -/
abbrev tbL (K B j S : Nat) : Nat := 2 * (36 * (j + 1) * (j + 1) * K) + 2 * (B * fact (S + 3))

/-- **The product bound** on `SigL t j`, `‖w‖ ≤ S`. -/
theorem thBc_tpbL {c : Nat → Int} {B K t j : Nat} (hc : CBd c B) (hK : CoefL c K t j) {S : Nat} {w : Cx}
    (hσ : SigL t j w) (hS : R.Le (norm w) (R.ofQ (mq S))) : TPB (thBc c w) (tbL K B j S) j := fun m n u hu => by
  have hAB : R.Le (R.ofQ 0) (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m * r2 n) :=
    R.mul_nonneg (R.rpow_nonneg _ _) (R.rpow_nonneg _ _)
  have hsplit : ∀ {a b : Nat}, R.Le (R.ofQ (mq a)) (R.ofQ (mq (a + b))) := fun {a b} =>
    R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_add_right _ _)))
  have hsplit' : ∀ {a b : Nat}, R.Le (R.ofQ (mq b)) (R.ofQ (mq (a + b))) := fun {a b} =>
    R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_add_left _ _)))
  refine R.le_cases u (fun hneg => ?_) (fun hpos => ?_)
  · have hun : R.Le u (-R.ofQ (mq n)) := R.le_trans (R.le_of_eqv (RE.eqv [u]
      (e1 := .var 0) (e2 := .neg (.neg (.var 0))) fun v => by qring))
      (R.neg_le_neg (R.le_trans hu (R.le_of_eqv (abs_of_nonpos' hneg))))
    refine R.le_trans (thBc_normA c w m u) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (thB_leftL hK hσ hun)) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m * r2 n]
      (e1 := .mul (.const (mq 2)) (.mul (.const (mq (36 * (j + 1) * (j + 1) * K))) (.var 0)))
      (e2 := .mul (.const (mq (2 * (36 * (j + 1) * (j + 1) * K)))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = a
        unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; ring)) ?_
    exact R.le_trans (R.mul_le_mul_nonneg hsplit hAB) (R.le_of_eqv (R.eqv_symm (R.mul_assoc _ _ _)))
  · have hun : R.Le (R.ofQ (mq n)) u := R.le_trans hu (R.le_of_eqv (R.abs_of_nonneg hpos))
    refine R.le_trans (thBc_norm hc w m u) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_trans (thB_right (re_le_S hS) hun) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
        (R.mul_le_mul_nonneg (r2_le_rpj j m) (R.rpow_nonneg _ _))))) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m * r2 n]
      (e1 := .mul (.const (mq (2 * B))) (.mul (.const (mq (fact (S + 3)))) (.var 0)))
      (e2 := .mul (.const (mq (2 * (B * fact (S + 3))))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = a
        unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; ring)) ?_
    exact R.le_trans (R.mul_le_mul_nonneg hsplit' hAB) (R.le_of_eqv (R.eqv_symm (R.mul_assoc _ _ _)))

/-! ## The Dirichlet series on `SigL t j` and the Mellin transform -/

theorem q_le_add_inv (a : Q) (j : Nat) : Q.Le a (a + invSucc j) := by
  unfold Q.Le invSucc; simp only [add_num, add_den]; push_cast
  have h2 : (0 : Int) ≤ a.den := by omega
  generalize a.num = x; generalize (a.den : Int) = d at *
  have e : (x * ((j : Int) + 1) + 1 * d) * d = x * (d * ((j : Int) + 1)) + d * d := by ring
  rw [e]; have := Int.mul_nonneg h2 h2; omega

theorem half_le_kL (t j : Nat) : Q.Le (invSucc 1) (kL t j) := by
  unfold kL CF.hq Q.Le invSucc
  simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast
  have hT : (1 : Int) ≤ 2 ^ t := CF.one_le_pow' (by decide) t
  generalize (2 : Int) ^ t = T at *
  have hX : 0 ≤ T * (j : Int) := Int.mul_nonneg (by omega) (by omega)
  ring_nf
  generalize T * (j : Int) = X at *
  omega

theorem kL_le_re {t j : Nat} {w : Cx} (hσ : SigL t j w) : R.Le (R.ofQ (kL t j)) w.re :=
  R.le_trans (R.ofQ_le (q_le_add_inv _ j)) hσ

theorem npowL_dbound {c : Nat → Int} {K t j : Nat} (hK : CoefL c K t j) {w : Cx} (hσ : SigL t j w) :
    DBound (fun m => ofZ (c (m + 1)) * npow w m) (2 * K) j := fun m => by
  have hk := kL_le_re hσ
  have hC0 : R.Le (R.ofQ 0) (R.ofQ (ofInt ((c (m + 1)).natAbs : Int))) := R.ofQ_le (ofInt_nonneg _)
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (norm_ofZ_abs _) (R.le_trans (norm_npow_le w m)
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.rpow_anti hk m))) hC0 (norm_nonneg _)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (ofInt ((c (m + 1)).natAbs : Int)), R.rpowNeg (R.ofQ (kL t j)) m]
    (e1 := .mul (.var 0) (.mul (.const (mq 2)) (.var 1)))
    (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1))) fun v => by qrv))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (hK m)) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m]
    (e1 := .mul (.const (mq 2)) (.mul (.const (mq K)) (.var 0)))
    (e2 := .mul (.const (mq (2 * K))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = a
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; ring

/-- **`L_c(w) = Σ_{m≥1} c(m) m^{−w}`** on `SigL t j`. -/
def LL (c : Nat → Int) {K t j : Nat} (hK : CoefL c K t j) {w : Cx} (hσ : SigL t j w) : Cx :=
  dLim (fun m => ofZ (c (m + 1)) * npow w m) (npowL_dbound hK hσ)

theorem zstripL {t j : Nat} {w : Cx} (hσ : SigL t j w) : ZStrip 1 w :=
  R.le_trans (R.ofQ_le (half_le_kL t j)) (kL_le_re hσ)

/-- **The Mellin transform of the theta series on `SigL t j`**:
  `∫_ℝ Σ_{m≥1} c(m) e^{wu − βm eᵘ} du = β^{−w} Γ(w) Σ_{m≥1} c(m) m^{−w}`. -/
theorem mellinL {c : Nat → Int} {B K t j : Nat} (hc : CBd c B) (hK : CoefL c K t j) {S : Nat} {w : Cx}
    (hσ : SigL t j w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LInt (tsumF (thBc c w) (thBc_tpbL hc hK hσ hS))
        (locuc_tsum (fun m => thBc_locuc c w m) (thBc_tpbL hc hK hσ hS)) (tdecay_tsum (thBc_tpbL hc hK hσ hS)))
      ((exp (-(w * ofR lB)) * Gam 1 S w (zstripL hσ) hS) * LL c hK hσ) := by
  have hP := thBc_tpbL hc hK hσ hS
  have eT := LInt_tsum (fun m => thBc_locuc c w m) hP
  have hN := npowL_dbound hK hσ
  have term : ∀ m, Eqv (LInt (thBc c w m) (thBc_locuc c w m) (tdecay_m hP m))
      ((exp (-(w * ofR lB)) * Gam 1 S w (zstripL hσ) hS) * (ofZ (c (m + 1)) * npow w m)) :=
    fun m => by
      have hD0 : TDecay (thB w m) (cxM (exp (-(w * ofR (Lb m)))) * gK 1 S (2 ^ (m + 4))) :=
        decay_congr (thB_eqv w m) (tdecay_cmul _ (gu_tdecay (zstripL hσ) hS (Lb_nonneg m) (Lb_le_pow m)))
      exact eqv_trans (LInt_cmul (ofZ (c (m + 1))) (thB_locuc w m) hD0 (thBc_locuc c w m) (tdecay_m hP m))
        (eqv_trans (mul_respects (eqv_refl _) (thB_LInt (zstripL hσ) hS m _ _)) (lmc_alg _ _ _))
  have hC := dLim_congr (lint_dbound (fun m => thBc_locuc c w m) hP)
    (DBound_cmul (exp (-(w * ofR lB)) * Gam 1 S w (zstripL hσ) hS) hN) term
  have hM := dLim_cmul (exp (-(w * ofR lB)) * Gam 1 S w (zstripL hσ) hS) hN
    (DBound_cmul (exp (-(w * ofR lB)) * Gam 1 S w (zstripL hσ) hS) hN)
  exact eqv_trans eT (eqv_trans hC hM)

/-! ## The shifted theta function `Ψ` and the fold -/

section LPL

variable (p : Nat) {c : Nat → Int} {B K t j : Nat} (hc : CBd c B) (hK : CoefL c K t j)

/-- The integrand `e^{wu} Ψ(u)` on `SigL t j`. -/
abbrev FPL {S : Nat} {w : Cx} (hσ : SigL t j w) (hS : R.Le (norm w) (R.ofQ (mq S))) (u : R) : Cx :=
  exp (w * ofR (R.lnat (p - 1))) * tsumF (thBc c w) (thBc_tpbL hc hK hσ hS) (u + -R.lnat (p - 1))

theorem FPL_locuc {S : Nat} {w : Cx} (hσ : SigL t j w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    LocUC (FPL p hc hK hσ hS) (fun A k => ωS (thBcω c w) (dμ (tbL K B j S) j (3 * (cxM (exp (w * ofR (R.lnat (p - 1))))
      * (k + 1)) + 2)) (A + 2 ^ (p - 1)) (3 * (cxM (exp (w * ofR (R.lnat (p - 1)))) * (k + 1)) + 2)) := by
  have h := locuc_cmul (exp (w * ofR (R.lnat (p - 1))))
    (locuc_shift (locuc_tsum (fun m => thBc_locuc c w m) (thBc_tpbL hc hK hσ hS)) (lnat_abs_neg (p - 1)))
  exact fun A k x y hx hy hxy => h A k x y hx hy hxy

theorem FPL_tdecay {S : Nat} {w : Cx} (hσ : SigL t j w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    TDecay (FPL p hc hK hσ hS)
      (cxM (exp (w * ofR (R.lnat (p - 1)))) * (tbL K B j S * (j + 2) * ((2 ^ (p - 1) + 1) * (2 ^ (p - 1) + 1)))) :=
  tdecay_cmul _ (decay_shiftC (tdecay_tsum (thBc_tpbL hc hK hσ hS)) (lnat_abs_neg (p - 1)))

/-- **The Mellin transform of `Ψ` on `SigL t j`**. -/
theorem mellinPL {S : Nat} {w : Cx} (hσ : SigL t j w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LInt (FPL p hc hK hσ hS) (FPL_locuc p hc hK hσ hS) (FPL_tdecay p hc hK hσ hS))
      (exp (w * ofR (R.lnat (p - 1))) * ((exp (-(w * ofR lB)) * Gam 1 S w (zstripL hσ) hS) * LL c hK hσ)) := by
  have hP := thBc_tpbL hc hK hσ hS
  have hU := locuc_tsum (fun m => thBc_locuc c w m) hP
  have hD := tdecay_tsum hP
  have hU1 := locuc_shift hU (lnat_abs_neg (p - 1))
  have hD1 := decay_shiftC hD (lnat_abs_neg (p - 1))
  exact eqv_trans (LInt_cmul _ hU1 hD1 _ _) (mul_respects (eqv_refl _) (eqv_trans
    (LInt_shiftNeg hU hD (R.lnat_nonneg (p - 1)) (lnat_le_pow (p - 1)) hU1 hD1) (mellinL hc hK hσ hS)))

variable (ε : Int)

/-- **The fold on `SigL t j`**: `∫_ℝ e^{wu} Ψ(u) du = I(w) + ε I(2 − w)`. -/
theorem foldPL (hΨ : ThetaFEP p ε c hc) {S S' S'' : Nat} {w : Cx} (hσ : SigL t j w)
    (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : R.Le (norm w) (R.ofQ (mq S'))) (hS'' : R.Le (norm (two + -w)) (R.ofQ (mq S''))) :
    Eqv (LInt (FPL p hc hK hσ hS) (FPL_locuc p hc hK hσ hS) (FPL_tdecay p hc hK hσ hS))
      (IvP p c hc w hS' + ofZ ε * IvP p c hc (two + -w) hS'') := by
  have hP := thBc_tpbL hc hK hσ hS
  unfold LInt
  refine add_respects (HInt_congr_nonneg _ _ _ _ fun u hu => ?_) (eqv_trans (HInt_congr_nonneg _ _
    (locuc_cmul (ofZ ε) (HvP_locuc p c hc (two + -w) hS''))
    (rdecay_cmul' (ofZ ε) (HvP_rdecay p c hc (two + -w) hS'')) fun u hu => ?_)
    (HInt_cmul _ _ _ _ _))
  · refine eqv_trans (mul_respects (eqv_refl _) (tsumF_splitB hc hP (u + -R.lnat (p - 1)))) ?_
    refine eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_trans
      (eqv_symm (exp_add _ _)) (exp_respects (shPb_alg w (R.lnat (p - 1)) u))) (eqv_refl _)) ?_)
    exact eqv_symm (HvP_split p hc w hS' hu)
  · refine eqv_trans (mul_respects (eqv_refl _) (tsumF_splitB hc hP (-u + -R.lnat (p - 1)))) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (hΨ u))) ?_
    refine eqv_trans (foldP_rearr _ _ _ _ _) (mul_respects (eqv_refl _) ?_)
    refine eqv_trans (mul_respects (eqv_trans (mul_respects (eqv_symm (exp_add _ _)) (eqv_refl _))
      (eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (foldP_alg w u (R.lnat (p - 1)))))) (eqv_refl _)) ?_
    exact eqv_symm (HvP_split p hc (two + -w) hS'' hu)

/-- **`Λ` is the completed `L`-function on `Re w ≥ 3/2 + 2^{−(t+1)} + 2/(j+1)`**: under the theta transformation
  with root number `ε` and the coefficient bound `CoefL`,
  `Λ(w) = (√(32p²)/2π)^w Γ(w) Σ_{n≥1} cₙ n^{−w}`. -/
theorem LamP_eqL (hΨ : ThetaFEP p ε c hc) {S : Nat} {w : Cx} (hσ : SigL t j w)
    (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LamP p ε c hc w)
      ((exp (-(w * ofR (lB + -R.lnat (p - 1)))) * Gam 1 S w (zstripL hσ) hS) * LL c hK hσ) := by
  refine eqv_trans (eqv_symm (foldPL p hc hK ε hΨ hσ hS (norm_le_cxM w) (norm_le_cxM (two + -w))))
    (eqv_trans (mellinPL p hc hK hσ hS) ?_)
  refine eqv_trans ?_ (mul_respects (mul_respects (eqv_symm (lP_alg p w)) (eqv_refl _)) (eqv_refl _))
  exact CE.eqv [exp (w * ofR (R.lnat (p - 1))), exp (-(w * ofR lB)), Gam 1 S w (zstripL hσ) hS, LL c hK hσ]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (fun v => by cering) (fun v => by cering)

end LPL

end TDLean.Millennium.BSD.MCx
