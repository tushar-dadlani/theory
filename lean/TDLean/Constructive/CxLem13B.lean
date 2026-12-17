/-
  TDLean.Constructive.CxLem13B -- **A5e (Selberg): the Perron integrand of `F_S`, pointwise**.

  With `λ = √(64 B_S η)`: on the line `w(t) = 1 − ε + η(2 + it)`,
  * **`‖F_S(w(t))‖ ≤ λ·2^{k+1}`** for `|t| ≤ 4^{k+1}` when `2^{2k+5}η_B ≤ m+1` (`Phi_near`), and **`≤ λ(m+1)`** always
    (`Phi_far`), from W482 by comparing squares;
  * `‖g(t)‖ ≤ 2e^{2ℓ_y}·4/D²` for `D ≤ |t| ≤ T+2` and `≤ 8e^{2ℓ_y}` everywhere (`gAl_far`, `gAl_any`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLem13A
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- Comparing squares against a positive real. -/
theorem R.le_of_sq_le_pos {x y : R} (hy : R.PosBound y) (hx : R.Le (R.ofQ 0) x) (h : R.Le (x * x) (y * y)) : R.Le x y :=
  R.le_of_le_imp fun hyx => by
    have h1 : R.Le (y * x) (y * y) := R.le_trans (R.mul_le_mul_nonneg hyx hx) h
    have hi := R.inv_nonneg y hy
    have h2 := R.mul_le_mul_left' hi h1
    have hm := R.mul_inv y hy
    refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv h2 ?_)
    · refine R.eqv_trans (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun _ => by simp only [RE.ev]; qeqA) ?_
      refine R.eqv_trans (R.mul_respects (R.eqv_symm hm) (R.eqv_refl _)) ?_
      exact RE.eqv [y, R.inv y hy, x] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
        fun _ => by simp only [RE.ev]; qeqA
    · refine R.eqv_trans (RE.eqv [y, R.inv y hy] (e1 := .mul (.var 1) (.mul (.var 0) (.var 0))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 0))
        fun _ => by simp only [RE.ev]; qeqA) ?_
      exact R.eqv_trans (R.mul_respects hm (R.eqv_refl _)) (RE.eqv [y] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
        fun _ => by simp only [RE.ev]; qeqA)

/-- A positive rational as a `PosBound`. -/
def ofQPB {q : Q} {c : Nat} (h : Q.Le (invSucc c) q) : R.PosBound (R.ofQ q) := ⟨0, c, fun _ _ => h⟩

theorem BS_ge_one (S : Nat → Bool) (L : Nat) : Q.Le 1 (BS S L) := by
  have hle : FSp S L ≤ RSp S L := zprod_le (fun i => by
      have hp := nthPrime_two i; show 0 ≤ (if S i = true then (TDLean.Factor.nthPrime i : Int) - 1 else 1); split <;> omega)
    (fun i => by show (if S i = true then (TDLean.Factor.nthPrime i : Int) - 1 else 1) ≤ (if S i = true then (TDLean.Factor.nthPrime i : Int) else 1)
                 split <;> omega) L
  have hF := FSp_pos S L
  unfold Q.Le BS; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  rw [Int.toNat_of_nonneg (by omega)]; omega

theorem FSp_le_RSp (S : Nat → Bool) (L : Nat) : FSp S L ≤ RSp S L :=
  zprod_le (fun i => by
      have hp := nthPrime_two i; show 0 ≤ (if S i = true then (TDLean.Factor.nthPrime i : Int) - 1 else 1); split <;> omega)
    (fun i => by show (if S i = true then (TDLean.Factor.nthPrime i : Int) - 1 else 1) ≤ (if S i = true then (TDLean.Factor.nthPrime i : Int) else 1)
                 split <;> omega) L

/-- `64 B η ≥ η`. -/
theorem lam2_ge (S : Nat → Bool) (L m : Nat) : Q.Le (invSucc m) (mq 64 * BS S L * invSucc m) := by
  have hle := FSp_le_RSp S L
  have hF := FSp_pos S L
  unfold Q.Le BS mq ofInt invSucc; simp only [mul_num, mul_den]
  push_cast
  rw [Int.toNat_of_nonneg (by omega)]
  have hm : (0 : Int) ≤ (m : Int) + 1 := by omega
  have : 1 * ((1 * FSp S L * ((m : Int) + 1))) ≤ 64 * RSp S L * 1 * ((m : Int) + 1) := by
    have h64 : FSp S L ≤ 64 * RSp S L := by omega
    have := Int.mul_le_mul_of_nonneg_right h64 hm
    simpa [Int.mul_one, Int.one_mul, Int.mul_assoc] using this
  simpa [Int.mul_one, Int.one_mul] using this

/-- **`λ = √(64 B_S η)`.** -/
def lam (S : Nat → Bool) (L m : Nat) : R := R.sqrtP (R.ofQ (mq 64 * BS S L * invSucc m)) (ofQPB (lam2_ge S L m))

theorem lam_sq (S : Nat → Bool) (L m : Nat) : R.Eqv (lam S L m * lam S L m) (R.ofQ (mq 64 * BS S L * invSucc m)) :=
  R.sqrtP_sq _ _

def lam_pos (S : Nat → Bool) (L m : Nat) : R.PosBound (lam S L m) := R.sqrtP_pos _ _

theorem lamS_nonneg (S : Nat → Bool) (L m : Nat) : R.Le (R.ofQ 0) (lam S L m) := R.exp_nonneg _

/-- `x² ≤ λ²(n+1)² ⇒ x ≤ λ(n+1)`. -/
theorem le_lam_mul {S : Nat → Bool} {L m : Nat} {x : R} (hx : R.Le (R.ofQ 0) x) (n : Nat)
    (h : R.Le (x * x) (lam S L m * lam S L m * R.ofQ (mq (n + 1) * mq (n + 1)))) : R.Le x (lam S L m * R.ofQ (mq (n + 1))) := by
  have hi := invSucc_nonneg n
  have hx' : R.Le (R.ofQ 0) (R.ofQ (invSucc n) * x) := R.mul_nonneg (R.ofQ_le hi) hx
  have h2 : R.Le ((R.ofQ (invSucc n) * x) * (R.ofQ (invSucc n) * x)) (lam S L m * lam S L m) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .mul (.mul (.const (invSucc n)) (.var 0)) (.mul (.const (invSucc n)) (.var 0)))
      (e2 := .mul (.const (invSucc n * invSucc n)) (.mul (.var 0) (.var 0))) fun _ => by simp only [RE.ev]; qeqA))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg hi hi)) h) (R.le_of_eqv ?_))
    exact RE.eqv [lam S L m * lam S L m] (e1 := .mul (.const (invSucc n * invSucc n)) (.mul (.var 0) (.const (mq (n + 1) * mq (n + 1)))))
      (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA
  have h3 := R.le_of_sq_le_pos (lam_pos S L m) hx' h2
  refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.const (mq (n + 1))) (.mul (.const (invSucc n)) (.var 0)))
    fun _ => by simp only [RE.ev]; qeqA)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h3) (R.le_of_eqv ?_))
  exact RE.eqv [lam S L m] (e1 := .mul (.const (mq (n + 1))) (.var 0)) (e2 := .mul (.var 0) (.const (mq (n + 1))))
    fun _ => by simp only [RE.ev]; qeqA

/-- **Near `w = 1`: `‖F_S(w(t))‖ ≤ λ·2^{k+1}`** for `|t| ≤ 4^{k+1}`. -/
theorem Phi_near (S : Nat → Bool) {L : Nat} (hL : ∀ i, L ≤ i → S i = false) {m : Nat} {ε : Q} (hε0 : Q.Le 0 ε)
    (hε : Q.Le (ε + ε) (invSucc m)) (T : Nat) (k : Nat) (hnear : 2 ^ (2 * k + 5) * etaB 0 2 ≤ m + 1) (t : R)
    (ht : R.Le (R.abs t) (R.ofQ (mq (4 ^ (k + 1))))) :
    R.Le (norm (alSer S (wL m ε T t) (wL_half hε0 hε T t))) (lam S L m * R.ofQ (mq (2 ^ (k + 1) - 1 + 1))) := by
  have h4 : (4 : Nat) ^ (k + 1) = 2 ^ ((2 * k + 1) + 1) := by
    rw [show (2 * k + 1) + 1 = 2 * (k + 1) by iring, Nat.pow_mul]
  rw [h4] at ht
  have hF := F_near S hL hε0 hε T (2 * k + 1) (by rw [show 2 * k + 1 + 4 = 2 * k + 5 by iring]; exact hnear) t ht
  refine le_lam_mul (norm_nonneg _) _ (R.le_trans hF (R.le_trans (R.le_of_eqv (R.eqv_trans (ofQ_mulA _ _)
    (R.mul_respects (R.eqv_symm (lam_sq S L m)) (R.eqv_refl _)))) (R.mul_le_mul_left' (R.mul_self_nonneg _) (R.ofQ_le ?_))))
  have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  rw [Nat.sub_add_cancel hp]
  unfold Q.Le mq ofInt; simp only [mul_num, mul_den]; push_cast
  have e : (2 : Int) ^ (2 * k + 1) * 2 = 2 ^ (k + 1) * 2 ^ (k + 1) := by
    rw [← Int.pow_succ, ← Int.pow_add]; congr 1; omega
  have hpos : (0 : Int) ≤ 2 ^ (2 * k + 1) := Int.pow_nonneg (by decide)
  omega

/-- **Anywhere: `‖F_S(w(t))‖ ≤ λ(m+1)`.** -/
theorem Phi_far (S : Nat → Bool) {L : Nat} (hL : ∀ i, L ≤ i → S i = false) {m : Nat} {ε : Q} (hε0 : Q.Le 0 ε)
    (hε : Q.Le (ε + ε) (invSucc m)) (T : Nat) (t : R) :
    R.Le (norm (alSer S (wL m ε T t) (wL_half hε0 hε T t))) (lam S L m * R.ofQ (mq (m + 1))) := by
  have hF := F_far S hL hε0 hε T t
  refine le_lam_mul (norm_nonneg _) m (R.le_trans hF (R.le_of_eqv ?_))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_symm (lam_sq S L m)) (R.eqv_refl _))
  refine R.eqv_trans ?_ (ofQ_mulA _ _)
  refine R.ofQ_eqv ?_
  unfold Q.Eqv mq ofInt invSucc BS; simp only [mul_num, mul_den]; push_cast; iring

theorem negc_le {x : R} {c : Q} (h : R.Le (R.abs x) (R.ofQ c)) : R.Le (R.ofQ (-c)) x := by
  have h1 : R.Le (-x) (R.ofQ c) := R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv x))) h
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-c)) (e2 := .neg (.const c)) fun _ => Q.eqv_refl _))
    (R.le_trans (R.neg_le_neg h1) (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun _ => by
      simp only [RE.ev]; qeqA)))

theorem clamp_id {T : Nat} {t : R} (hT : R.Le (R.abs t) (R.ofQ (mq (T + 2)))) :
    R.Eqv (R.clampQ (-mq (T + 2)) (mq (T + 2)) t) t :=
  R.clampQ_eqv (negc_le hT) (R.le_trans (R.le_abs_self' _) hT)

/-- **`‖g(t)‖ ≤ 2e^{2ℓ_y}·(2/D)²`** for `D ≤ |t| ≤ T+2`. -/
theorem gAl_far (η : Q) (N E T : Nat) {D : Nat} (hD : 1 ≤ D) (t : R) (hDt : R.Le (R.ofQ (mq D)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (mq (T + 2)))) :
    R.Le (norm (gAl η N E 2 T t)) (R.ofQ (mq 2) * R.exp (R.ofQ 2 * ℓY η N E) *
      (R.ofQ (mq 2 * Q.inv (mq D) (mq_pos D hD)) * R.ofQ (mq 2 * Q.inv (mq D) (mq_pos D hD)))) := by
  have hcl := clamp_id hT
  have him : R.Le (R.ofQ (mq D)) (R.abs ((pz 2 T t).im + -R.ofQ 0)) := by
    show R.Le _ (R.abs (R.clampQ (-mq (T + 2)) (mq (T + 2)) t + -R.ofQ 0))
    refine R.le_trans hDt (R.le_of_eqv (R.abs_respects (R.eqv_symm (R.eqv_trans (R.add_respects hcl (R.eqv_refl _))
      (RE.eqv [t] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA)))))
  have k0 := kern_bd_far (px := 0) (py := 0) hD (z := pz 2 T t) (Or.inr him)
  have k1 := kern_bd_far (px := -1) (py := 0) hD (z := pz 2 T t) (Or.inr him)
  have hE : R.Le (norm (ePow (ℓY η N E) (pz 2 T t))) (R.ofQ (mq 2) * R.exp (R.ofQ 2 * ℓY η N E)) := ePow_bd (R.le_refl _)
  have hk : R.Le (norm (pk (pz 2 T t))) (R.ofQ (mq 2 * Q.inv (mq D) (mq_pos D hD)) * R.ofQ (mq 2 * Q.inv (mq D) (mq_pos D hD))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 k0 k1 (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (qinv_nonneg (mq_pos D hD)))) (norm_nonneg _))
  unfold gAl
  exact R.le_trans (norm_mul_cI _) (R.le_trans (norm_mul_le _ _) (rmul_le2 hE hk
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (norm_nonneg _)))

end Cx

end TDLean.Constructive
