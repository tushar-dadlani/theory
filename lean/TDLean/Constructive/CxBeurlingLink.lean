/-
  TDLean.Constructive.CxBeurlingLink -- **W1394: the prime side meets the integer side: the Euler factor
  `exp(Σ_{k≥1} xᵏ/k)·(1 − x) = 1`, the finite Euler product for generalized primes, and an evenly spaced system that is
  not `ℤ`** (move 21, explicit formula, step E7g).

  UNCONDITIONAL.
  * **`Cx.seg_const`**: a function with a zero derivative on a set containing the segment `[0, x]`, `‖x‖ ≤ 1`, takes
    the same value at `x` and `0`, by telescoping the derivative bound over `ω(k) + 1` equal steps (no integral needed);
    `Cx.seg_step` is the telescoping estimate.
  * `Cx.psumT_le`: `‖Σ aₙ zⁿ‖ ≤ B(m+1)` for terms `≤ B(m/(m+1))ⁿ`.
  * `Cx.Lgs`: `Σ_{k≥1} zᵏ/k` (that is `−log(1 − z)`) on `‖z‖ ≤ m/(m+1)`, differentiable (`Cx.Lgs_hasDeriv`) with
    derivative the geometric series, so **`Cx.Lgs'_geo`**: `Lgs'(z)(1 − z) = 1`; `Cx.Lgs_zero`: `Lgs(0) = 0`.
  * **`Cx.beur_euler_factor`**: `exp(Σ_{k≥1} xᵏ/k)·(1 − x) = 1` for `‖x‖ ≤ m/(m+1)`: `H = e^{Lgs}(1 − z)` has derivative
    `e^{Lgs}(Lgs'(1 − z) − 1) = 0` (`Cx.compD`, `Cx.mulD`), and `H(0) = 1`.
  * **`Cx.finite_euler`**: for any finitely many generalized primes with `x_i = N_i^{−w}`, `‖x_i‖ ≤ m/(m+1)`:
    `Π_{i<r}(1 − x_i) · exp(Σ_{i<r} Σ_k x_iᵏ/k) = 1`. The prime series here is the prime measure of W1392 with atoms the
    prime powers `N_iᵏ`, weights `1/k`; so `ζ_P = exp(prime series) = Π (1 − N_i^{−w})^{−1}`, and the product of the
    geometric series `Σ_n N_i^{−nw}` is the sum over the generalized integers `Π N_i^{n_i}` (in Beurling's setting the
    integers are these formal products, so that last step is a rearrangement, not proved here). The passage to
    infinitely many primes (a limit of the finite products) is also not done here.
  * **`Cx.halfSys`**, **`Cx.halfSys_D`**: the generalized integers `N_k = (k+1)e^{(k+1)^{−1/2}}` (not the integers)
    form an evenly spaced system (W1393) with `θ = 1/2`, and their correction term `D` is differentiable on
    `Re w ≥ 1/2 + 4/(j+1)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBeurlingInt
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Cx

/-! ## A zero derivative along a segment -/

theorem lk_seg_alg (q d : Q) (x : Cx) :
    Eqv (ofR (R.ofQ (q + d)) * x) (ofR (R.ofQ q) * x + ofR (R.ofQ d) * x) :=
  ⟨RE.eqv [x.re, x.im] (e1 := .add (.mul (.const (q + d)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (e2 := .add (.add (.mul (.const q) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
        (.add (.mul (.const d) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) fun v => by qringc,
   RE.eqv [x.re, x.im] (e1 := .add (.mul (.const (q + d)) (.var 1)) (.mul (.const 0) (.var 0)))
      (e2 := .add (.add (.mul (.const q) (.var 1)) (.mul (.const 0) (.var 0)))
        (.add (.mul (.const d) (.var 1)) (.mul (.const 0) (.var 0)))) fun v => by qringc⟩

theorem lk_tele_alg (A B C : Cx) : Eqv (A + -C) ((A + -B) + (B + -C)) :=
  CE.eqv [A, B, C] (e1 := .add (.var 0) (.neg (.var 2)))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering)

section Seg

variable {D : Cx → Prop} (hDe : ∀ {a b : Cx}, Eqv a b → D a → D b) {H H' : (z : Cx) → D z → Cx} {ω : Nat → Nat}
  (hH : HasDerivOnD D H H' ω) (h0 : ∀ z hz, Eqv (H' z hz) (ofR (R.ofQ 0)))
  (hHe : ∀ a b (ha : D a) (hb : D b), Eqv a b → Eqv (H a ha) (H b hb))
  {x : Cx} (hx1 : R.Le (norm x) (R.ofQ 1)) (hseg : ∀ i N : Nat, i ≤ N + 1 → D (ofR (R.ofQ (mq i * invSucc N)) * x))

theorem norm_qx {q : Q} (hq : Q.Le 0 q) (hx1 : R.Le (norm x) (R.ofQ 1)) : R.Le (norm (ofR (R.ofQ q) * x)) (R.ofQ q) :=
  R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) hx1)
    (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.abs_of_nonneg (R.ofQ_le hq)) (R.eqv_refl _))
      (RE.eqv [] (e1 := .mul (.const q) (.const 1)) (e2 := .const q) fun v => by qringc))))

theorem lk_qeqv {q q' : Q} (h : Q.Eqv q q') : R.Eqv (R.ofQ q) (R.ofQ q') :=
  RE.eqv [] (e1 := .const q) (e2 := .const q') fun _ => h

include hDe hH h0 hHe hx1 hseg in
theorem seg_step (k : Nat) : ∀ i (hi : i ≤ ω k + 1),
    R.Le (norm (H _ (hseg i (ω k) hi) + -H _ (hseg 0 (ω k) (Nat.zero_le _))))
      (R.ofQ (mq i * (invSucc (ω k) * invSucc k)))
  | 0, _ => R.le_of_eqv_of_le (norm_zero_eqv (sub_self_zero _))
      (R.ofQ_le (mul_nonneg (ofInt_nonneg 0) (mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))))
  | i + 1, hi => by
    have ih := seg_step k i (by omega)
    have qe : Q.Eqv (mq (i + 1) * invSucc (ω k)) (mq i * invSucc (ω k) + invSucc (ω k)) := by
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; push_cast; iring
    have ep : Eqv (ofR (R.ofQ (mq (i + 1) * invSucc (ω k))) * x)
        (ofR (R.ofQ (mq i * invSucc (ω k))) * x + ofR (R.ofQ (invSucc (ω k))) * x) :=
      eqv_trans (mul_respects (ofR_respects (lk_qeqv qe)) (eqv_refl x)) (lk_seg_alg _ _ x)
    have hzh := hDe ep (hseg (i + 1) (ω k) hi)
    have hd := hH k _ _ (hseg i (ω k) (by omega)) hzh (norm_qx (invSucc_nonneg _) hx1)
    have hn := norm_qx (x := x) (invSucc_nonneg (ω k)) hx1
    have hGh : Eqv (H' _ (hseg i (ω k) (by omega)) * (ofR (R.ofQ (invSucc (ω k))) * x)) (ofR (R.ofQ 0)) :=
      eqv_trans (mul_respects (h0 _ _) (eqv_refl _)) (CE.eqv [ofR (R.ofQ (invSucc (ω k))) * x]
        (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) (fun v => by cering) (fun v => by cering))
    have hstep : R.Le (norm (H _ hzh + -H _ (hseg i (ω k) (by omega)))) (R.ofQ (invSucc k * invSucc (ω k))) := by
      refine R.le_of_eqv_of_le (norm_respects (CE.eqv [H _ hzh, H _ (hseg i (ω k) (by omega)),
        H' _ (hseg i (ω k) (by omega)) * (ofR (R.ofQ (invSucc (ω k))) * x)]
        (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (.var 2)) (fun v => by cering) (fun v => by cering)))
        (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans hd (R.mul_le_mul_left'
          (R.ofQ_le (invSucc_nonneg k)) hn)) (R.le_of_eqv (norm_zero_eqv hGh))) (R.le_of_eqv ?_)))
      exact RE.eqv [] (e1 := .add (.mul (.const (invSucc k)) (.const (invSucc (ω k)))) (.const 0))
        (e2 := .const (invSucc k * invSucc (ω k))) fun v => by qringc
    refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (hHe _ _ _ hzh ep) (eqv_refl _))
      (lk_tele_alg _ (H _ (hseg i (ω k) (by omega))) _))) (R.le_trans (norm_add_le _ _)
        (R.le_trans (R.add_le_add hstep ih) (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.const (invSucc k * invSucc (ω k))) (.const (mq i * (invSucc (ω k) * invSucc k))))
      (e2 := .const (mq (i + 1) * (invSucc (ω k) * invSucc k))) fun v => by qringc

include hDe hH h0 hHe hx1 hseg in
/-- **A zero derivative along the segment `[0, x]` makes `H` constant**: `H(x) = H(0)`. -/
theorem seg_const (hxD : D x) (h0D : D (ofR (R.ofQ 0))) : Eqv (H x hxD) (H _ h0D) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 1) fun k => ?_)
  have hs := seg_step hDe hH h0 hHe hx1 hseg k (ω k + 1) (Nat.le_refl _)
  have e1 : Eqv (ofR (R.ofQ (mq (ω k + 1) * invSucc (ω k))) * x) x :=
    eqv_trans (mul_respects (ofR_respects (lk_qeqv (by unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring : Q.Eqv _ 1))) (eqv_refl x))
      (CE.eqv [x] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering))
  have e0 : Eqv (ofR (R.ofQ (mq 0 * invSucc (ω k))) * x) (ofR (R.ofQ 0)) :=
    eqv_trans (mul_respects (ofR_respects (lk_qeqv (by unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring : Q.Eqv _ 0))) (eqv_refl x))
      (CE.eqv [x] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) (fun v => by cering) (fun v => by cering))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (hHe _ _ hxD _ (eqv_symm e1))
    (neg_respects (hHe _ _ h0D _ (eqv_symm e0))))) (R.le_trans hs (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .const (mq (ω k + 1) * (invSucc (ω k) * invSucc k)))
    (e2 := .add (.const 0) (.const (ofInt ((1 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring

end Seg

/-! ## Power-series bounds -/

theorem psumN_le {a : Nat → Cx} {B m : Nat} {z : Cx}
    (hT : ∀ n, R.Le (norm (a n * pow z n)) (R.ofQ (mq B * Constructive.qpw (rad m) n))) :
    ∀ N, R.Le (norm (psumN a z N)) (R.ofQ (mq B) * R.ofQ (Constructive.qsum (Constructive.qpw (rad m)) N))
  | 0 => R.le_trans (hT 0) (R.le_of_eqv (RE.eqv [] (e1 := .const (mq B * Constructive.qpw (rad m) 0))
      (e2 := .mul (.const (mq B)) (.const (Constructive.qsum (Constructive.qpw (rad m)) 0))) fun _ => Q.eqv_refl _))
  | N + 1 => R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (psumN_le hT N) (hT (N + 1)))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (mq B)) (.const (Constructive.qsum (Constructive.qpw (rad m)) N)))
        (.const (mq B * Constructive.qpw (rad m) (N + 1))))
        (e2 := .mul (.const (mq B)) (.const (Constructive.qsum (Constructive.qpw (rad m)) N + Constructive.qpw (rad m) (N + 1)))) fun v => by
          simp only [RE.ev]; generalize Constructive.qsum (Constructive.qpw (rad m)) N = A; generalize Constructive.qpw (rad m) (N + 1) = W
          unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt]; push_cast; iring)))

/-- `‖Σ aₙ zⁿ‖ ≤ B (m + 1)` for terms `≤ B (m/(m+1))ⁿ`. -/
theorem psumT_le {a : Nat → Cx} {B m : Nat} {z : Cx}
    (hT : ∀ n, R.Le (norm (a n * pow z n)) (R.ofQ (mq B * Constructive.qpw (rad m) n))) :
    R.Le (norm (psumT a B m z hT)) (R.ofQ (mq (B * (m + 1)))) := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := psumT_spec hT k (radμ B m k) (Nat.le_refl _)
  have b := R.le_trans (psumN_le hT (radμ B m k)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg B))
    (R.ofQ_le (geo_sum_le m (radμ B m k))))
  refine R.le_of_eqv_of_le (norm_respects (CE.eqv [psumN a z (radμ B m k), psumT a B m z hT]
    (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) (fun v => by cering) (fun v => by cering)))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add b (R.le_of_eqv_of_le (norm_neg _) e)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.mul (.const (mq B)) (.const (mq (m + 1)))) (.const (invSucc k + invSucc k)))
    (e2 := .add (.const (mq (B * (m + 1)))) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]
      push_cast; iring

/-! ## The series `Σ_{m ≥ 1} zᵐ/m` -/

/-- Its coefficients: `0, 1, 1/2, 1/3, …`. -/
def lco : Nat → Cx
  | 0 => ofR (R.ofQ 0)
  | n + 1 => ofR (R.ofQ (invSucc n))

theorem lco_le (n : Nat) : R.Le (norm (lco n)) (R.ofQ 1) := by
  cases n with
  | zero => exact R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (Q.le_refl 0)))) (R.ofQ_le one_nonneg)
  | succ n => exact R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg n)))) (R.ofQ_le (invSucc_le_one n))

theorem lco_rho : RhoCoeffs lco 1 1 := fun n =>
  R.le_trans (R.mul_le_mul_nonneg (lco_le n) (R.ofQ_le (qpw_nonneg' one_nonneg n)))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const (Constructive.qpw 1 n))) (e2 := .const (mq 1)) fun _ => by
      simp only [RE.ev]; refine Q.eqv_trans (Q.mul_respects (Q.eqv_refl 1) (qpw_one n)) ?_; decide))

theorem lk_hj0 : Q.Le (invSucc 0) 1 := by unfold Q.Le invSucc; decide

/-- The disk `‖z‖ ≤ m/(m+1)`. -/
abbrev Dkr (m : Nat) (z : Cx) : Prop := R.Le (norm z) (R.ofQ (1 * rad m))

/-- **`Lgs(z) = Σ_{m≥1} zᵐ/m`** (that is, `−log(1 − z)`) on `‖z‖ ≤ m/(m+1)`. -/
def Lgs (m : Nat) (z : Cx) (hz : Dkr m z) : Cx := psumRho lco 1 1 one_nonneg lco_rho m z hz

/-- Its derivative `Σ zⁿ`. -/
def Lgs' (m : Nat) (z : Cx) (hz : Dkr m z) : Cx := psumRhoD (j := 0) one_nonneg lk_hj0 lco_rho m z hz

theorem Lgs_hasDeriv (m : Nat) : HasDerivOnD (Dkr m) (Lgs m) (Lgs' m) (fun k => dC 1 0 m * (k + 1)) :=
  psumRho_hasDeriv one_nonneg lk_hj0 lco_rho m

theorem psumN_congr {a b : Nat → Cx} (h : ∀ n, Eqv (a n) (b n)) (z : Cx) : ∀ N, Eqv (psumN a z N) (psumN b z N)
  | 0 => mul_respects (h 0) (eqv_refl _)
  | N + 1 => add_respects (psumN_congr h z N) (mul_respects (h _) (eqv_refl _))

theorem dco_one (n : Nat) : Eqv (dCoeffs lco n) (ofR (R.ofQ 1)) :=
  eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects (RE.eqv [] (e1 := .mul (.const (ofInt ((n + 1 : Nat) : Int)))
    (.const (invSucc n))) (e2 := .const 1) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, ofInt, invSucc, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring))

theorem Dkr_le1 {m : Nat} {z : Cx} (hz : Dkr m z) : R.Le (norm z) (R.ofQ (rad m)) :=
  R.le_of_le_of_eqv hz (lk_qeqv (by unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring))

theorem lk_one_sub_le {m : Nat} {z : Cx} (hz : Dkr m z) : R.Le (norm (ofR (R.ofQ 1) + -z)) (R.ofQ (mq 2)) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv norm_ofR_one)
    (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (Dkr_le1 hz) (R.ofQ_le (rad_le_one m)))))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const 1)) (e2 := .const (mq 2)) fun _ => by simp only [RE.ev]; unfold Q.Eqv; rfl)))

theorem geo_fin_alg (L S z P : Cx) : Eqv (L * (ofR (R.ofQ 1) + -z) + -ofR (R.ofQ 1))
    ((L + -S) * (ofR (R.ofQ 1) + -z) + ((ofR (R.ofQ 1) + -z) * S + -ofR (R.ofQ 1))) :=
  CE.eqv [L, S, z] (e1 := .add (.mul (.var 0) (.add (.const 1) (.neg (.var 2)))) (.neg (.const 1)))
    (e2 := .add (.mul (.add (.var 0) (.neg (.var 1))) (.add (.const 1) (.neg (.var 2))))
      (.add (.mul (.add (.const 1) (.neg (.var 2))) (.var 1)) (.neg (.const 1)))) (fun v => by cering) (fun v => by cering)
    |> fun e => let _ := P; e

theorem geo_tail_alg (z P : Cx) : Eqv (ofR (R.ofQ 1) + -P + -ofR (R.ofQ 1)) (-P) :=
  CE.eqv [z, P] (e1 := .add (.add (.const 1) (.neg (.var 1))) (.neg (.const 1))) (e2 := .neg (.var 1))
    (fun v => by cering) (fun v => by cering)

/-- **`Lg'(z)·(1 − z) = 1`**: the derivative of `Σ zᵐ/m` is the geometric series. -/
theorem Lgs'_geo (m : Nat) (z : Cx) (hz : Dkr m z) : Eqv (Lgs' m z hz * (ofR (R.ofQ 1) + -z)) (ofR (R.ofQ 1)) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 5) fun k => ?_)
  obtain ⟨N, hN⟩ : ∃ N, N = radμ (1 * (0 + 1) * (2 * m + 2)) (2 * m) k + (m + 1) * (k + 1) := ⟨_, rfl⟩
  have e : R.Le (norm (psumN (dCoeffs lco) z N + -Lgs' m z hz)) (R.ofQ (invSucc k + invSucc k)) :=
    psumRho_spec (a := dCoeffs lco) (rho_d_nonneg one_nonneg m) (dCoeffs_rho one_nonneg lk_hj0 lco_rho m) (disk_d hz) k N
      (by omega)
  have hS := psumN_congr dco_one z N
  have hg := eqv_trans (mul_respects (eqv_refl _) hS) (geo_partial z N)
  have hp := R.le_trans (pow_bound_q (rad_nonneg m) (Dkr_le1 hz) (N + 1)) (R.ofQ_le (qpw_small m k (N + 1) (by
    rw [hN]; exact Nat.le_succ_of_le (Nat.le_add_left _ _))))
  have h2 : R.Le (norm ((ofR (R.ofQ 1) + -z) * psumN (dCoeffs lco) z N + -ofR (R.ofQ 1))) (R.ofQ (invSucc k)) :=
    R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects hg (eqv_refl _)) (geo_tail_alg z _)))
      (R.le_of_eqv_of_le (norm_neg _) hp)
  have h1 : R.Le (norm ((Lgs' m z hz + -psumN (dCoeffs lco) z N) * (ofR (R.ofQ 1) + -z)))
      (R.ofQ (invSucc k + invSucc k) * R.ofQ (mq 2)) :=
    ev_nmul (R.le_of_eqv_of_le (R.eqv_trans (R.eqv_symm (norm_neg _)) (norm_respects (CE.eqv
      [Lgs' m z hz, psumN (dCoeffs lco) z N] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.var 1) (.neg (.var 0))) (fun v => by cering) (fun v => by cering)))) e) (lk_one_sub_le hz)
  refine R.le_of_eqv_of_le (norm_respects (geo_fin_alg _ (psumN (dCoeffs lco) z N) z z))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add h1 h2) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.mul (.const (invSucc k + invSucc k)) (.const (mq 2))) (.const (invSucc k)))
    (e2 := .add (.const 0) (.const (ofInt ((5 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring

theorem lco_zero_sum : ∀ N, Eqv (psumN lco (ofR (R.ofQ 0)) N) (ofR (R.ofQ 0))
  | 0 => CE.eqv [] (e1 := .mul (.const 0) (.const 1)) (e2 := .const 0) (fun v => by first | (simp only [CE.ri, RE.ev]; done) | (simp only [CE.ri, RE.ev]; unfold Q.Eqv; rfl)) (fun v => by first | (simp only [CE.ri, RE.ev]; done) | (simp only [CE.ri, RE.ev]; unfold Q.Eqv; rfl))
  | N + 1 => eqv_trans (add_respects (lco_zero_sum N) (mul_respects (eqv_refl _)
      (eqv_trans (mul_respects (eqv_refl (pow (ofR (R.ofQ 0)) N)) (eqv_refl _))
        (CE.eqv [pow (ofR (R.ofQ 0)) N] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0)
          (fun v => by cering) (fun v => by cering)))))
      (CE.eqv [lco (N + 1)] (e1 := .add (.const 0) (.mul (.var 0) (.const 0))) (e2 := .const 0)
        (fun v => by cering) (fun v => by cering))

theorem Dkr_zero (m : Nat) : Dkr m (ofR (R.ofQ 0)) :=
  R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (Q.le_refl 0))))
    (R.ofQ_le (mul_nonneg one_nonneg (rad_nonneg m)))

/-- `Lg(0) = 0`. -/
theorem Lgs_zero (m : Nat) : Eqv (Lgs m _ (Dkr_zero m)) (ofR (R.ofQ 0)) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 2) fun k => ?_)
  have e : R.Le (norm (psumN lco (ofR (R.ofQ 0)) (radμ 1 m k) + -Lgs m _ (Dkr_zero m))) (R.ofQ (invSucc k + invSucc k)) :=
    psumRho_spec one_nonneg lco_rho (Dkr_zero m) k _ (Nat.le_refl _)
  refine R.le_of_eqv_of_le (norm_respects (CE.eqv [Lgs m _ (Dkr_zero m), psumN lco (ofR (R.ofQ 0)) (radμ 1 m k)]
    (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .add (.neg (.add (.var 1) (.neg (.var 0)))) (.add (.var 1) (.neg (.const 0))))
    (fun v => by cering) (fun v => by cering))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (R.le_of_eqv_of_le (norm_neg _) e) (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (lco_zero_sum _) (eqv_refl _))
        (sub_self_zero _))))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc k + invSucc k)) (.const 0))
    (e2 := .add (.const 0) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring

theorem Lgs_bd {m : Nat} {z : Cx} (hz : Dkr m z) : R.Le (norm (Lgs m z hz)) (R.ofQ (mq (m + 1))) := by
  have h := psumT_le (term_bound_rho one_nonneg lco_rho hz)
  rw [Nat.one_mul] at h; exact h

abbrev BLd (m : Nat) : Nat := 1 * (0 + 1) * (2 * m + 2) * (2 * m + 1)

theorem Lgs'_bd {m : Nat} {z : Cx} (hz : Dkr m z) : R.Le (norm (Lgs' m z hz)) (R.ofQ (mq (BLd m))) :=
  psumT_le (term_bound_rho (rho_d_nonneg one_nonneg m) (dCoeffs_rho one_nonneg lk_hj0 lco_rho m) (disk_d hz))

theorem Lgs_respects {m : Nat} {a b : Cx} (ha : Dkr m a) (hb : Dkr m b) (h : Eqv a b) : Eqv (Lgs m a ha) (Lgs m b hb) :=
  psumT_eqv _ _ h

abbrev BBm (m : Nat) : Nat := 2 * eB (m + 1) + BLd m

theorem mq_mul_le {a b c d : Nat} (h1 : a ≤ c) (h2 : b ≤ d) : R.Le (R.ofQ (mq a) * R.ofQ (mq b)) (R.ofQ (mq (c * d))) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .mul (.const (mq a)) (.const (mq b))) (e2 := .const (mq (a * b))) fun v => by qringc)
    (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.mul_le_mul h1 h2))))

theorem seg_q_le {i N : Nat} (hi : i ≤ N + 1) : Q.Le (mq i * invSucc N) 1 := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; omega

/-- **The Euler factor**: `exp(Σ_{m≥1} xᵐ/m) · (1 − x) = 1` for `‖x‖ ≤ m/(m+1)`. -/
theorem beur_euler_factor (m : Nat) {x : Cx} (hx : Dkr m x) :
    Eqv (exp (Lgs m x hx) * (ofR (R.ofQ 1) + -x)) (ofR (R.ofQ 1)) := by
  have hE := compD (D := Dkr m) (E := fun z => R.Le (norm z) (R.ofQ (mq (m + 1))))
    (fun e hz => R.le_of_eqv_of_le (R.eqv_symm (norm_respects e)) hz) (exp_hasDerivOnD (m + 1)) (fun e => exp_respects e)
    (Lgs_hasDeriv m) (fun _ hz => Lgs_bd hz) (B := BBm m)
    (fun _ hz => R.le_trans (norm_exp_ball (Lgs_bd hz)) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_add_right _ _)))))
    (fun _ hz => R.le_trans (Lgs'_bd hz) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_add_left _ _)))))
  have hO : HasDerivOnD (Dkr m) (fun z _ => ofR (R.ofQ 1) + -z) (fun _ _ => -ofR (R.ofQ 1)) (fun _ => 0) :=
    fun k z h _ _ _ => R.le_of_eqv_of_le (norm_zero_eqv (CE.eqv [z, h]
      (e1 := .add (.add (.add (.const 1) (.neg (.add (.var 0) (.var 1)))) (.neg (.add (.const 1) (.neg (.var 0)))))
        (.neg (.mul (.neg (.const 1)) (.var 1)))) (e2 := .const 0) (fun v => by cering) (fun v => by cering)))
      (R.mul_nonneg (R.ofQ_le (invSucc_nonneg k)) (norm_nonneg h))
  have hH := mulD hE hO (BF := 2 * eB (m + 1)) (BF' := BBm m * BBm m) (BG := 2) (BG' := 1)
    (fun _ hz => norm_exp_ball (Lgs_bd hz))
    (fun _ hz => R.le_trans (ev_nmul (norm_exp_ball (Lgs_bd hz)) (Lgs'_bd hz))
      (mq_mul_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)))
    (fun _ hz => lk_one_sub_le hz) (fun _ _ => R.le_of_eqv_of_le (norm_neg _) norm_ofR_one')
  have h0 : ∀ z (hz : Dkr m z), Eqv (exp (Lgs m z hz) * Lgs' m z hz * (ofR (R.ofQ 1) + -z) +
      exp (Lgs m z hz) * -ofR (R.ofQ 1)) (ofR (R.ofQ 0)) := fun z hz =>
    eqv_trans (CE.eqv [exp (Lgs m z hz), Lgs' m z hz, z]
      (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.add (.const 1) (.neg (.var 2)))) (.mul (.var 0) (.neg (.const 1))))
      (e2 := .mul (.var 0) (.add (.mul (.var 1) (.add (.const 1) (.neg (.var 2)))) (.neg (.const 1))))
      (fun v => by cering) (fun v => by cering))
      (eqv_trans (mul_respects (eqv_refl _) (add_respects (Lgs'_geo m z hz) (eqv_refl _)))
        (CE.eqv [exp (Lgs m z hz)] (e1 := .mul (.var 0) (.add (.const 1) (.neg (.const 1)))) (e2 := .const 0)
          (fun v => by cering) (fun v => by cering)))
  have hc := seg_const (D := Dkr m) (fun e hz => R.le_of_eqv_of_le (R.eqv_symm (norm_respects e)) hz) hH h0
    (fun a b ha hb e => mul_respects (exp_respects (Lgs_respects ha hb e)) (add_respects (eqv_refl _) (neg_respects e)))
    (x := x) (R.le_trans (Dkr_le1 hx) (R.ofQ_le (rad_le_one m)))
    (fun i N hi => R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg
      (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (mul_nonneg (ofInt_nonneg i) (invSucc_nonneg N)))) (R.ofQ_le (seg_q_le hi)))
      (norm_nonneg x)) (R.le_of_eqv_of_le (RE.eqv [norm x] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc) hx)))
    hx (Dkr_zero m)
  refine eqv_trans hc (eqv_trans (mul_respects (eqv_trans (exp_respects (Lgs_zero m)) exp_zero) (eqv_refl _)) ?_)
  exact CE.eqv [] (e1 := .mul (.const 1) (.add (.const 1) (.neg (.const 0)))) (e2 := .const 1)
    (fun v => by simp only [CE.ri, RE.ev] <;> unfold Q.Eqv <;> simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl] <;> push_cast) (fun v => by simp only [CE.ri, RE.ev] <;> unfold Q.Eqv <;> simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl] <;> push_cast)

/-! ## The finite Euler product -/

section Fin

variable {m : Nat} (x : Nat → Cx) (hx : ∀ i, Dkr m (x i))

/-- `Σ_{i<r} Σ_{k≥1} x_iᵏ/k`, the prime series of the first `r` primes. -/
def blsum : Nat → Cx
  | 0 => ofR (R.ofQ 0)
  | r + 1 => blsum r + Lgs m (x r) (hx r)

/-- `Π_{i<r} (1 − x_i)`. -/
def bprod : Nat → Cx
  | 0 => ofR (R.ofQ 1)
  | r + 1 => bprod r * (ofR (R.ofQ 1) + -x r)

theorem bfe_alg (P S E a : Cx) : Eqv (P * a * (S * E)) (P * S * (E * a)) :=
  CE.eqv [P, S, E, a] (e1 := .mul (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (fun v => by cering) (fun v => by cering)

/-- **The Euler product for any finite set of generalized primes**: `Π_{i<r}(1 − x_i) · exp(Σ_{i<r} Σ_k x_iᵏ/k) = 1`,
  i.e. `exp(prime series) = Π_{i<r} (1 − N_i^{−w})^{−1}` with `x_i = N_i^{−w}`. -/
theorem finite_euler : ∀ r, Eqv (bprod x r * exp (blsum x hx r)) (ofR (R.ofQ 1))
  | 0 => eqv_trans (mul_respects (eqv_refl _) exp_zero) (CE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1)
      (fun v => by simp only [CE.ri, RE.ev]; decide)
      (fun v => by simp only [CE.ri, RE.ev]; decide))
  | r + 1 => by
    show Eqv (bprod x r * (ofR (R.ofQ 1) + -x r) * exp (blsum x hx r + Lgs m (x r) (hx r))) (ofR (R.ofQ 1))
    refine eqv_trans (mul_respects (eqv_refl _) (exp_add _ _)) (eqv_trans (bfe_alg _ _ _ _) ?_)
    refine eqv_trans (mul_respects (finite_euler r) (beur_euler_factor m (hx r))) ?_
    exact CE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1)
      (fun v => by simp only [CE.ri, RE.ev]; decide)
      (fun v => by simp only [CE.ri, RE.ev]; decide)

end Fin

/-! ## An evenly spaced system that is not `ℤ` -/

/-- **`N_k = (k+1)·e^{(k+1)^{−1/2}}`**: generalized integers within relative error `(k+1)^{−1/2}` of `k + 1`, so `θ = 1/2`;
  the correction `D` is differentiable on `Re w ≥ 1/2 + 4/(j+1)`, `‖w‖ ≤ S`. -/
def halfSys (j S : Nat) : ESys where
  ℓ k := R.lnat k + R.rpowNeg (R.ofQ (invSucc 1)) k
  τ := invSucc 1
  hτ := invSucc_nonneg 1
  C := 1
  hε k := R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [R.lnat k, R.rpowNeg (R.ofQ (invSucc 1)) k]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qringc))
      (R.abs_of_nonneg (R.rpow_nonneg _ _)))
    (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ (invSucc 1)) k] (e1 := .var 0) (e2 := .mul (.const (mq 1)) (.var 0))
      fun v => by qringc))
  σ := invSucc 1 + mq 4 * invSucc j
  S := S
  j := j
  hσ := Q.le_of_eqv (by unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]; push_cast; iring)

/-- **Its correction term is differentiable down to `Re w = 1/2 + 4/(j+1)`.** -/
theorem halfSys_D (j S : Nat) : HasDerivOnD (halfSys j S).Dm (halfSys j S).D (halfSys j S).D'
    (fun k => 2 * (halfSys j S).cR * (1 * ((j + 2) * (j + 2))) * (j + 2) * (k + 1) + j) :=
  (halfSys j S).D_hasDeriv

end Cx

end TDLean.Constructive
