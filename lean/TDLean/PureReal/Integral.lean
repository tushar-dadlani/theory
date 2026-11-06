/-
  TDLean.PureReal.Integral -- **H1: the fundamental theorem of calculus, the integral carried as data, with no
  axioms at all** (the port of `TDLean.Constructive.FTC`).

  An integral of `f` over `[a, b]` (rational ends) is a real `I` with a modulus `δ`:

      mesh ≤ 1/(δ k + 1)   ⟹   |I − RS_N| ≤ |b − a|/(k+1),

  `RS_N` the left Riemann sum on `N + 1` equal steps (`R.IsIntegralOn`).
  * finite sums of reals (`R.sumR`), telescoping, bounds;
  * **`R.ftc`**: if `F' = f` on `[−M, M]` with modulus `ω`, then `F(b) − F(a)` is an integral of `f`, with modulus `ω`
    (the sum of the `N + 1` remainders `F(tᵢ₊₁) − F(tᵢ) − f(tᵢ) h`, each at most `|h|/(k+1)`);
  * **integrals are unique** (`R.integral_unique`); `∫ₐᵇ exp = exp b − exp a` (`R.integral_exp`).

  Guards: `TDLean/Audit/PureRealWave39.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.ZCertN

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Finite sums of reals -/

/-- `g 0 + ⋯ + g n`. -/
def R.sumR (g : Nat → R) : Nat → R
  | 0 => g 0
  | n + 1 => R.sumR g n + g (n + 1)

/-- **Telescoping**: `Σ_{i ≤ n} (F(i+1) − F(i) − g(i)) = F(n+1) − F(0) − Σ_{i ≤ n} g(i)`. -/
theorem R.sumR_telescope (F g : Nat → R) : ∀ n,
    R.Eqv (R.sumR (fun i => F (i + 1) + -F i + -g i) n) (F (n + 1) + -F 0 + -R.sumR g n)
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans (R.add_respects (R.sumR_telescope F g n) (R.eqv_refl _))
      (RE.eqv [F (n + 1), F 0, R.sumR g n, F (n + 1 + 1), g (n + 1)]
        (e1 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2)))
          (.add (.add (.var 3) (.neg (.var 0))) (.neg (.var 4))))
        (e2 := .add (.add (.var 3) (.neg (.var 1))) (.neg (.add (.var 2) (.var 4)))) fun v => by
        show Q.Eqv (v 0 + -v 1 + -v 2 + (v 3 + -v 0 + -v 4)) (v 3 + -v 1 + -(v 2 + v 4))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; generalize v 4 = e; pring)

theorem R.abs_sumR_le (g : Nat → R) : ∀ n,
    R.Le (R.abs (R.sumR g n)) (R.sumR (fun i => R.abs (g i)) n)
  | 0 => R.le_refl _
  | n + 1 => R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.abs_sumR_le g n) (R.le_refl _))

theorem R.sumR_le {g c : Nat → R} : ∀ {n : Nat}, (∀ i, i ≤ n → R.Le (g i) (c i)) →
    R.Le (R.sumR g n) (R.sumR c n)
  | 0, h => h 0 (Nat.le_refl 0)
  | _ + 1, h => R.add_le_add (R.sumR_le fun i hi => h i (Nat.le_succ_of_le hi)) (h _ (Nat.le_refl _))

theorem R.ofQ_add {p q : Q} : R.Eqv (R.ofQ p + R.ofQ q) (R.ofQ (p + q)) :=
  RE.eqv [] (e1 := .add (.const p) (.const q)) (e2 := .const (p + q)) fun _ => Q.eqv_refl' _

theorem R.sumR_const (q : Q) : ∀ n, R.Eqv (R.sumR (fun _ => R.ofQ q) n) (R.ofQ (qn (n + 1) * q))
  | 0 => R.ofQ_eqv (show Q.Eqv q (qn (0 + 1) * q) by generalize q = x; pring)
  | n + 1 => R.eqv_trans (R.add_respects (R.sumR_const q n) (R.eqv_refl _))
      (R.eqv_trans R.ofQ_add (R.ofQ_eqv (show Q.Eqv (qn (n + 1) * q + q) (qn (n + 1 + 1) * q) by generalize q = x; pring)))

/-! ### Riemann sums and the integral as data -/

/-- The step `(b − a)/(N + 1)`. -/
def R.step (a b : Q) (N : Nat) : Q := (b - a) * invSucc N

/-- The `i`-th point `a + i (b − a)/(N + 1)`. -/
def R.pt (a b : Q) (N i : Nat) : Q := a + qn i * R.step a b N

/-- The left Riemann sum of `f` on `N + 1` equal steps. -/
def R.RS (f : R → R) (a b : Q) (N : Nat) : R :=
  R.sumR (fun i => f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N)) N

/-- **An integral of `f` over `[a, b]`, with its modulus `δ` as data**: on every partition of mesh `≤ 1/(δ k + 1)`,
`|I − RS| ≤ |b − a|/(k+1)`. -/
def R.IsIntegralOn (f : R → R) (a b : Q) (I : R) (δ : Nat → Nat) : Prop :=
  ∀ k N, Q.Le (Q.abs (R.step a b N)) (invSucc (δ k)) →
    R.Le (R.abs (I + -R.RS f a b N)) (R.ofQ (invSucc k * Q.abs (b - a)))

theorem pt_succ (a b : Q) (N i : Nat) : Q.Eqv (R.pt a b N i + R.step a b N) (R.pt a b N (i + 1)) := by
  unfold R.pt
  generalize R.step a b N = h; generalize a = x
  pring

theorem pt_zero (a b : Q) (N : Nat) : Q.Eqv (R.pt a b N 0) a := by
  unfold R.pt
  generalize R.step a b N = h; generalize a = x
  pring

theorem pt_top (a b : Q) (N : Nat) : Q.Eqv (R.pt a b N (N + 1)) b := by
  unfold R.pt R.step
  generalize a = x; generalize b = y
  pring

/-- The partition points stay in `[−M, M]`: `pt i = (1 − s) a + s b` with `s = i/(N+1) ∈ [0, 1]`. -/
theorem pt_le {a b : Q} {M N i : Nat} (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M))
    (hi : i ≤ N + 1) : Q.Le (Q.abs (R.pt a b N i)) (qn M) := by
  have hs0 : Q.Le 0 (qn i * invSucc N) := Q.mul_nonneg (Q.ofNat_nonneg i) (Q.invSucc_nonneg N)
  have hs1 : Q.Le (qn i * invSucc N) 1 :=
    Q.le_trans (Q.ofNat_mul_invSucc_le (S := i) (m := 0) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one i)) hi)) (by decide)
  have h1s : Q.Le 0 (1 - qn i * invSucc N) := Q.sub_nonneg_of_le hs1
  have e : Q.Eqv (R.pt a b N i) ((1 - qn i * invSucc N) * a + qn i * invSucc N * b) := by
    unfold R.pt R.step
    generalize a = x; generalize b = y
    pring
  generalize qn i * invSucc N = s at hs0 h1s e
  have t1 : Q.Le (Q.abs ((1 - s) * a)) ((1 - s) * qn M) :=
    Q.le_of_eqv_of_le (Q.eqv_symm' (Q.eqv_trans' (Q.abs_mul _ _) (Q.mul_respects (Q.abs_of_nonneg h1s) (Q.eqv_refl' _))))
      (Q.mul_le_mul h1s (Q.le_refl _) (Q.abs_nonneg _) ha)
  have t2 : Q.Le (Q.abs (s * b)) (s * qn M) :=
    Q.le_of_eqv_of_le (Q.eqv_symm' (Q.eqv_trans' (Q.abs_mul _ _) (Q.mul_respects (Q.abs_of_nonneg hs0) (Q.eqv_refl' _))))
      (Q.mul_le_mul hs0 (Q.le_refl _) (Q.abs_nonneg _) hb)
  refine Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects e)) (Q.le_trans (Q.abs_add_le _ _)
    (Q.le_of_le_of_eqv (Q.add_le_add t1 t2) ?_))
  generalize qn M = m; generalize s = x
  pring

/-! ### The fundamental theorem of calculus -/

theorem abs_step (a b : Q) (N : Nat) : Q.Eqv (Q.abs (R.step a b N)) (Q.abs (b - a) * invSucc N) :=
  Q.eqv_trans' (Q.abs_mul _ _) (Q.mul_respects (Q.eqv_refl' _) (Q.abs_of_nonneg (Q.invSucc_nonneg N)))

theorem total_eqv (N k : Nat) (a b : Q) :
    Q.Eqv (qn (N + 1) * (invSucc k * Q.abs (R.step a b N))) (invSucc k * Q.abs (b - a)) := by
  refine Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (Q.mul_respects (Q.eqv_refl' _) (abs_step a b N))) ?_
  generalize Q.abs (b - a) = A
  pring

/-- **The fundamental theorem of calculus**: if `F' = f` on `[−M, M]` with modulus `ω` (`F` respecting equality,
`M ≥ 1`), then for rationals `a, b ∈ [−M, M]`, `F(b) − F(a)` is an integral of `f` over `[a, b]`, with modulus `ω`. -/
theorem R.ftc {F f : R → R} {M : Nat} {ω : Nat → Nat} (hF : R.HasDerivOnR F f M ω)
    (hFe : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v)) (hM : 1 ≤ M) {a b : Q}
    (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) :
    R.IsIntegralOn f a b (F (R.ofQ b) + -F (R.ofQ a)) ω := by
  intro k N hmesh
  have hhM : Q.Le (Q.abs (R.step a b N)) (qn M) :=
    Q.le_trans hmesh (Q.le_trans (Q.invSucc_le_one _) (Q.le_trans (by decide : Q.Le 1 (qn 1)) (Q.ofZ_le (Z.ofNat_le hM))))
  have hD : ∀ i, i ≤ N → R.Le (R.abs (F (R.ofQ (R.pt a b N (i + 1))) + -F (R.ofQ (R.pt a b N i)) +
      -(f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N))))
      (R.ofQ (invSucc k * Q.abs (R.step a b N))) := fun i hi => by
    have d := hF k (R.ofQ (R.pt a b N i)) (R.ofQ (R.step a b N))
      (R.abs_ofQ_le (pt_le ha hb (Nat.le_succ_of_le hi))) (R.abs_ofQ_le hhM) (R.abs_ofQ_le hmesh)
    have e1 : R.Eqv (R.ofQ (R.pt a b N i) + R.ofQ (R.step a b N)) (R.ofQ (R.pt a b N (i + 1))) :=
      R.eqv_trans R.ofQ_add (R.ofQ_eqv (pt_succ a b N i))
    refine R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.add_respects
      (hFe (R.eqv_symm e1)) (R.eqv_refl _)) (R.eqv_refl _))) (R.le_of_le_of_eqv d ?_)
    exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.abs_ofQ_eqv _)) (R.ofQ_mulE _ _)
  have tele := R.sumR_telescope (fun i => F (R.ofQ (R.pt a b N i)))
    (fun i => f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N)) N
  have eb := hFe (R.ofQ_eqv (pt_top a b N))
  have ea := hFe (R.ofQ_eqv (pt_zero a b N))
  have eG : R.Eqv (F (R.ofQ b) + -F (R.ofQ a) + -R.RS f a b N)
      (R.sumR (fun i => F (R.ofQ (R.pt a b N (i + 1))) + -F (R.ofQ (R.pt a b N i)) +
        -(f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N))) N) :=
    R.eqv_trans (R.add_respects (R.add_respects (R.eqv_symm eb) (R.neg_respects (R.eqv_symm ea))) (R.eqv_refl _))
      (R.eqv_symm tele)
  exact R.le_of_eqv_of_le (R.abs_respects eG) (R.le_trans (R.abs_sumR_le _ N)
    (R.le_trans (R.sumR_le hD) (R.le_of_eqv (R.eqv_trans (R.sumR_const _ N) (R.ofQ_eqv (total_eqv N k a b))))))

/-! ### Integrals are unique -/

/-- Reals within `C/(k+1)` of each other for every `k` are equal. -/
theorem R.eqv_of_small {X Z : R} (K : Nat) (h : ∀ j, R.Le (R.abs (X + -Z)) (R.ofQ (qn K * invSucc j))) : R.Eqv X Z := by
  have hz : R.Le (R.abs (X + -Z)) (R.ofQ 0) := R.le_of_le_add_small (c := K) fun j =>
    R.le_trans (h j) (R.le_of_eqv (RE.eqv [] (e1 := .const (qn K * invSucc j)) (e2 := .add (.const 0) (.const (qn K * invSucc j)))
      fun _ => show Q.Eqv (qn K * invSucc j) (0 + qn K * invSucc j) by generalize qn K * invSucc j = a; pring))
  have z := R.eqv_zero_of_abs_le hz
  exact R.eqv_trans (RE.eqv [X, Z] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by
      show Q.Eqv (v 0) (v 0 + -v 1 + v 1); generalize v 0 = a; generalize v 1 = b; pring)
    (R.eqv_trans (R.add_respects z (R.eqv_refl _)) (RE.eqv [Z] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
      show Q.Eqv (0 + v 0) (v 0); generalize v 0 = a; pring))

theorem mesh_le (a b : Q) {N d : Nat} (h : Q.ceilQ (Q.abs (b - a)) * (d + 1) ≤ N + 1) :
    Q.Le (Q.abs (R.step a b N)) (invSucc d) :=
  Q.le_trans (Q.le_of_eqv (abs_step a b N))
    (Q.le_trans (Q.mul_le_mul (Q.abs_nonneg _) (Q.le_trans (Q.le_of_eqv (Q.eqv_symm' (Q.abs_of_nonneg (Q.abs_nonneg _))))
      (Q.abs_le_ceil _)) (Q.invSucc_nonneg _) (Q.le_refl _)) (Q.ofNat_mul_invSucc_le h))

/-- **Integrals are unique**: two integrals of `f` over `[a, b]`, with any moduli, are equal. -/
theorem R.integral_unique {f : R → R} {a b : Q} {I I' : R} {δ1 δ2 : Nat → Nat}
    (h1 : R.IsIntegralOn f a b I δ1) (h2 : R.IsIntegralOn f a b I' δ2) : R.Eqv I I' :=
  R.eqv_of_small (2 * Q.ceilQ (Q.abs (b - a))) fun k => by
    have m1 := mesh_le a b (N := Q.ceilQ (Q.abs (b - a)) * (δ1 k + δ2 k + 1)) (d := δ1 k)
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.le_add_right _ _))) (Nat.le_succ _))
    have m2 := mesh_le a b (N := Q.ceilQ (Q.abs (b - a)) * (δ1 k + δ2 k + 1)) (d := δ2 k)
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.le_add_left _ _))) (Nat.le_succ _))
    have s1 := h1 k _ m1
    have s2 := h2 k _ m2
    generalize R.RS f a b (Q.ceilQ (Q.abs (b - a)) * (δ1 k + δ2 k + 1)) = S at s1 s2
    have eD : R.Eqv (I + -I') ((I + -S) + -(I' + -S)) :=
      RE.eqv [I, I', S] (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 2))))) fun v => by
        show Q.Eqv (v 0 + -v 1) (v 0 + -v 2 + -(v 1 + -v 2)); generalize v 0 = x; generalize v 1 = y; generalize v 2 = z; pring
    refine R.le_of_eqv_of_le (R.abs_respects eD) (R.le_trans (R.abs_add_le _ _)
      (R.le_trans (R.add_le_add s1 (R.le_of_eqv_of_le (R.abs_neg_eqv _) s2)) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le ?_))))
    have hc : Q.Le (Q.abs (b - a)) (qn (Q.ceilQ (Q.abs (b - a)))) :=
      Q.le_trans (Q.le_of_eqv (Q.eqv_symm' (Q.abs_of_nonneg (Q.abs_nonneg _)))) (Q.abs_le_ceil _)
    generalize Q.ceilQ (Q.abs (b - a)) = c at hc ⊢
    refine Q.le_trans (Q.add_le_add (Q.mul_le_mul_left' (Q.invSucc_nonneg k) hc)
      (Q.mul_le_mul_left' (Q.invSucc_nonneg k) hc)) (Q.le_of_eqv ?_)
    generalize invSucc k = i
    pring

/-- **`∫ₐᵇ exp = exp b − exp a`**, with the modulus of `exp' = exp`. -/
theorem R.integral_exp {M : Nat} (hM : 1 ≤ M) {a b : Q} (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) :
    R.IsIntegralOn R.exp a b (R.exp (R.ofQ b) + -R.exp (R.ofQ a)) (fun k => dC M * dC M * (k + 1)) :=
  R.ftc (R.exp_hasDerivR M) R.exp_respects hM ha hb

end TDLean.PureReal
