/-
  TDLean.Constructive.FTC -- the fundamental theorem of calculus, the integral carried as data.

  An integral of `f` over `[a, b]` (rational ends) is a real `I` with a modulus `δ`:

      mesh ≤ 1/(δ k + 1)   ⟹   |I − RS_N| ≤ |b − a|/(k+1),

  `RS_N` the left Riemann sum on `N + 1` equal steps (`R.IsIntegralOn`). Integrals are unique
  (`R.integral_unique`), and **`R.ftc`**: if `F' = f` with modulus `ω`, then `F(b) − F(a)` is an
  integral of `f`, with modulus `ω`. The proof telescopes: `F(b) − F(a) − RS_N` is the sum of the
  `N + 1` remainders `F(tᵢ₊₁) − F(tᵢ) − f(tᵢ) h`, each at most `|h|/(k+1)`. Hence
  `∫ₐᵇ exp = exp b − exp a`. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.LogDeriv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## Finite sums of reals -/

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
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          Int.natCast_mul]; iring)

theorem R.abs_sumR_le (g : Nat → R) : ∀ n,
    R.Le (R.abs (R.sumR g n)) (R.sumR (fun i => R.abs (g i)) n)
  | 0 => R.le_refl _
  | n + 1 => R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.abs_sumR_le g n) (R.le_refl _))

theorem R.sumR_le {g c : Nat → R} : ∀ {n : Nat}, (∀ i, i ≤ n → R.Le (g i) (c i)) →
    R.Le (R.sumR g n) (R.sumR c n)
  | 0, h => h 0 (Nat.le_refl 0)
  | _ + 1, h => R.add_le_add (R.sumR_le fun i hi => h i (Nat.le_succ_of_le hi))
      (h _ (Nat.le_refl _))

theorem R.ofQ_eqv {p q : Q} (h : Q.Eqv p q) : R.Eqv (R.ofQ p) (R.ofQ q) := fun n =>
  Q.le_of_eqv_of_le (Q.abs_respects (Q.add_respects (Q.eqv_symm h) (Q.eqv_refl _)))
    (abs_sub_self_le (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

theorem R.ofQ_add {p q : Q} : R.Eqv (R.ofQ p + R.ofQ q) (R.ofQ (p + q)) :=
  RE.eqv [] (e1 := .add (.const p) (.const q)) (e2 := .const (p + q)) fun _ => Q.eqv_refl _

theorem R.sumR_const (q : Q) : ∀ n,
    R.Eqv (R.sumR (fun _ => R.ofQ q) n) (R.ofQ (ofInt ((n + 1 : Nat) : Int) * q))
  | 0 => R.ofQ_eqv (Q.eqv_symm (one_mul' q))
  | n + 1 => R.eqv_trans (R.add_respects (R.sumR_const q n) (R.eqv_refl _))
      (R.eqv_trans R.ofQ_add (R.ofQ_eqv (succ_mul_eqv (n + 1) q)))

/-! ## Riemann sums and the integral as data -/

/-- The step `(b − a)/(N + 1)`. -/
def R.step (a b : Q) (N : Nat) : Q := (b - a) * invSucc N

/-- The `i`-th point `a + i (b − a)/(N + 1)`. -/
def R.pt (a b : Q) (N i : Nat) : Q := a + ofInt (i : Int) * R.step a b N

/-- The left Riemann sum of `f` on `N + 1` equal steps. -/
def R.RS (f : R → R) (a b : Q) (N : Nat) : R :=
  R.sumR (fun i => f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N)) N

/-- **An integral of `f` over `[a, b]`, with its modulus `δ` as data**: on every partition of
  mesh `≤ 1/(δ k + 1)`, `|I − RS| ≤ |b − a|/(k+1)`. -/
def R.IsIntegralOn (f : R → R) (a b : Q) (I : R) (δ : Nat → Nat) : Prop :=
  ∀ k N, Q.Le (Q.abs (R.step a b N)) (invSucc (δ k)) →
    R.Le (R.abs (I + -R.RS f a b N)) (R.ofQ (invSucc k * Q.abs (b - a)))

theorem pt_succ (a b : Q) (N i : Nat) :
    Q.Eqv (R.pt a b N i + R.step a b N) (R.pt a b N (i + 1)) := by
  unfold R.pt
  generalize R.step a b N = h
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, Int.natCast_mul]
  first | iring | (push_cast; iring)

theorem pt_zero (a b : Q) (N : Nat) : Q.Eqv (R.pt a b N 0) a := by
  unfold R.pt
  generalize R.step a b N = h
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, Int.natCast_mul]
  first | iring | (push_cast; iring)

theorem pt_top (a b : Q) (N : Nat) : Q.Eqv (R.pt a b N (N + 1)) b := by
  unfold R.pt R.step Q.Eqv
  simp only [add_num, add_den, sub_def, neg_num, neg_den, mul_num, mul_den, ofInt, invSucc,
    Int.natCast_mul]
  first | iring | (push_cast; iring)

/-- The partition points stay in `[−M, M]`: `pt i = (1 − s) a + s b` with
  `s = i/(N+1) ∈ [0, 1]`. -/
theorem pt_le {a b : Q} {M N i : Nat} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    (hi : i ≤ N + 1) : Q.Le (Q.abs (R.pt a b N i)) (mq M) := by
  have hs0 : Q.Le 0 (ofInt (i : Int) * invSucc N) :=
    Q.mul_nonneg (ofInt_nonneg i) (invSucc_nonneg N)
  have hs1 : Q.Le (ofInt (i : Int) * invSucc N + 0) 1 := by
    unfold Q.Le; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    have := Int.ofNat_le.2 hi
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at this ⊢
    omega
  have h1s := le_sub_of_add_le hs1
  have e : Q.Eqv (R.pt a b N i) ((1 - ofInt (i : Int) * invSucc N) * a +
      ofInt (i : Int) * invSucc N * b) := by
    unfold R.pt R.step Q.Eqv
    simp only [add_num, add_den, sub_def, neg_num, neg_den, mul_num, mul_den, ofInt, invSucc,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
    first | iring | (push_cast; iring)
  generalize ofInt (i : Int) * invSucc N = s at hs0 h1s e
  have t1 : Q.Le (Q.abs ((1 - s) * a)) ((1 - s) * mq M) :=
    Q.le_of_eqv_of_le (Q.eqv_symm (Q.eqv_trans (abs_mul _ _)
      (Q.mul_respects (Q.abs_of_nonneg h1s) (Q.eqv_refl _))))
      (Q.mul_le_mul h1s (Q.le_refl _) (abs_nonneg _) ha)
  have t2 : Q.Le (Q.abs (s * b)) (s * mq M) :=
    Q.le_of_eqv_of_le (Q.eqv_symm (Q.eqv_trans (abs_mul _ _)
      (Q.mul_respects (Q.abs_of_nonneg hs0) (Q.eqv_refl _))))
      (Q.mul_le_mul hs0 (Q.le_refl _) (abs_nonneg _) hb)
  refine Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_respects e)) (Q.le_trans (Q.abs_add_le _ _)
    (Q.le_of_le_of_eqv (Q.add_le_add t1 t2) ?_))
  unfold Q.Eqv; simp only [add_num, add_den, sub_def, neg_num, neg_den, mul_num, mul_den, mq,
    ofInt, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
  iring

/-! ## The fundamental theorem of calculus -/

theorem total_eqv (N k : Nat) (a b : Q) :
    Q.Eqv (ofInt ((N + 1 : Nat) : Int) * (invSucc k * Q.abs (R.step a b N)))
      (invSucc k * Q.abs (b - a)) := by
  have e : Q.Eqv (Q.abs (R.step a b N)) (Q.abs (b - a) * invSucc N) :=
    Q.eqv_trans (abs_mul _ _) (Q.mul_respects (Q.eqv_refl _) (abs_invSucc N))
  refine Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (Q.mul_respects (Q.eqv_refl _) e)) ?_
  generalize Q.abs (b - a) = A
  unfold Q.Eqv; simp only [mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **The fundamental theorem of calculus**: if `F' = f` on `[−M, M]` with modulus `ω`
  (`F` respecting equality, `M ≥ 1`), then for rationals `a, b ∈ [−M, M]`, `F(b) − F(a)` is an
  integral of `f` over `[a, b]`, with modulus `ω`. By telescoping, `F(b) − F(a) − RS_N` is the sum
  of the `N + 1` remainders, each at most `|h|/(k+1)`, `h = (b − a)/(N + 1)`. -/
theorem R.ftc {F f : R → R} {M : Nat} {ω : Nat → Nat} (hF : R.HasDerivOnR F f M ω)
    (hFe : ∀ x y, R.Eqv x y → R.Eqv (F x) (F y)) (hM : 1 ≤ M) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    R.IsIntegralOn f a b (F (R.ofQ b) + -F (R.ofQ a)) ω := by
  intro k N hmesh
  have hhM : Q.Le (Q.abs (R.step a b N)) (mq M) :=
    Q.le_trans hmesh (Q.le_trans (invSucc_le_one _) (ofInt_le (Int.ofNat_le.2 hM)))
  -- each remainder is at most `|h|/(k+1)`
  have hD : ∀ i, i ≤ N → R.Le (R.abs (F (R.ofQ (R.pt a b N (i + 1))) + -F (R.ofQ (R.pt a b N i)) +
      -(f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N))))
      (R.ofQ (invSucc k * Q.abs (R.step a b N))) := fun i hi => by
    have d := hF k (R.ofQ (R.pt a b N i)) (R.ofQ (R.step a b N))
      (R.ofQ_le (pt_le ha hb (by omega))) (R.ofQ_le hhM) (R.ofQ_le hmesh)
    have e1 : R.Eqv (R.ofQ (R.pt a b N i) + R.ofQ (R.step a b N)) (R.ofQ (R.pt a b N (i + 1))) :=
      R.eqv_trans R.ofQ_add (R.ofQ_eqv (pt_succ a b N i))
    refine R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.add_respects
      (hFe _ _ (R.eqv_symm e1)) (R.eqv_refl _)) (R.eqv_refl _))) (R.le_of_le_of_eqv d ?_)
    exact RE.eqv [] (e1 := .mul (.const (invSucc k)) (.abs (.const (R.step a b N))))
      (e2 := .const (invSucc k * Q.abs (R.step a b N))) fun _ => Q.eqv_refl _
  -- telescope, and replace the end points
  have tele := R.sumR_telescope (fun i => F (R.ofQ (R.pt a b N i)))
    (fun i => f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N)) N
  have eb := hFe _ _ (R.ofQ_eqv (pt_top a b N))
  have ea := hFe _ _ (R.ofQ_eqv (pt_zero a b N))
  have eG : R.Eqv (F (R.ofQ b) + -F (R.ofQ a) + -R.RS f a b N)
      (R.sumR (fun i => F (R.ofQ (R.pt a b N (i + 1))) + -F (R.ofQ (R.pt a b N i)) +
        -(f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N))) N) :=
    R.eqv_trans (R.add_respects (R.add_respects (R.eqv_symm eb) (R.neg_respects (R.eqv_symm ea)))
      (R.eqv_refl _)) (R.eqv_symm tele)
  refine R.le_of_eqv_of_le (R.abs_respects eG) (R.le_trans (R.abs_sumR_le _ N)
    (R.le_trans (R.sumR_le hD) (R.le_of_eqv (R.eqv_trans (R.sumR_const _ N)
      (R.ofQ_eqv (total_eqv N k a b))))))

/-! ## Integrals are unique -/

theorem six_le (m j : Nat) (h : 6 * (2 * j + 1 + 1) ≤ m + 1) :
    Q.Le (((invSucc m + invSucc m) + (invSucc m + invSucc m)) + (invSucc m + invSucc m))
      (invSucc (2 * j + 1)) := by
  refine Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le (S := 6) h)
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]
  first | iring | (push_cast; iring)

theorem small_rearr (P J : Q) : Q.Eqv (P + ((J + P) + P)) (((P + P) + P) + J) := by
  unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

/-- Reals within `C/(k+1)` of each other for every `k` are equal. -/
theorem R.eqv_of_small {X Y : R} {C : Nat}
    (h : ∀ k, R.Le (R.abs (X + -Y)) (R.ofQ (ofInt (C : Int) * invSucc k))) : R.Eqv X Y :=
  R.eqv_of_eventually _ _ (fun j => 12 * (j + 1)) fun j m hm => by
    dsimp only at hm
    have hk : Q.Le (Q.abs (X.seq (2 * m + 1) + -Y.seq (2 * m + 1)))
        (ofInt (C : Int) * invSucc (C * (2 * j + 1 + 1)) + (invSucc m + invSucc m)) :=
      h (C * (2 * j + 1 + 1)) m
    have hC : Q.Le (ofInt (C : Int) * invSucc (C * (2 * j + 1 + 1))) (invSucc (2 * j + 1)) :=
      ofInt_mul_invSucc_le (Nat.le_succ _)
    have rg : ∀ (z : R) {p q : Nat}, m ≤ p → m ≤ q →
        Q.Le (Q.abs (z.seq p - z.seq q)) (invSucc m + invSucc m) := fun z p q hp hq =>
      Q.le_trans (z.reg p q) (Q.add_le_add (invSucc_anti hp) (invSucc_anti hq))
    have tri := Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_respects (sub_split3 (X.seq m)
        (X.seq (2 * m + 1)) (Y.seq (2 * m + 1)) (Y.seq m))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (rg X (Nat.le_refl _) (by omega))
        (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_trans hk (Q.add_le_add hC
          (Q.le_refl _))) (rg Y (by omega) (Nat.le_refl _))))))
    refine Q.le_trans (Q.le_of_le_of_eqv tri (small_rearr _ _)) ?_
    exact Q.le_trans (Q.add_le_add (six_le m j (by omega)) (Q.le_refl _))
      (Q.le_of_eqv (invSucc_double j))

theorem mesh_le (a b : Q) {N d : Nat} (h : ceilQ (Q.abs (b - a)) * (d + 1) ≤ N + 1) :
    Q.Le (Q.abs (R.step a b N)) (invSucc d) := by
  refine Q.le_trans (Q.le_of_eqv (Q.eqv_trans (abs_mul _ _)
    (Q.mul_respects (Q.eqv_refl _) (abs_invSucc N)))) ?_
  exact Q.le_trans (Q.mul_le_mul (abs_nonneg _) (Q.le_ceil _) (invSucc_nonneg _) (Q.le_refl _))
    (ofInt_mul_invSucc_le h)

/-- **Integrals are unique**: two integrals of `f` over `[a, b]`, with any moduli, are equal. -/
theorem R.integral_unique {f : R → R} {a b : Q} {I I' : R} {δ1 δ2 : Nat → Nat}
    (h1 : R.IsIntegralOn f a b I δ1) (h2 : R.IsIntegralOn f a b I' δ2) : R.Eqv I I' :=
  R.eqv_of_small (C := 2 * ceilQ (Q.abs (b - a))) fun k => by
    have m1 := mesh_le a b (N := ceilQ (Q.abs (b - a)) * (δ1 k + δ2 k + 1)) (d := δ1 k) (by
      have := Nat.mul_le_mul_left (ceilQ (Q.abs (b - a))) (show δ1 k + 1 ≤ δ1 k + δ2 k + 1 by omega)
      omega)
    have m2 := mesh_le a b (N := ceilQ (Q.abs (b - a)) * (δ1 k + δ2 k + 1)) (d := δ2 k) (by
      have := Nat.mul_le_mul_left (ceilQ (Q.abs (b - a))) (show δ2 k + 1 ≤ δ1 k + δ2 k + 1 by omega)
      omega)
    have s1 := h1 k _ m1
    have s2 := h2 k _ m2
    generalize R.RS f a b (ceilQ (Q.abs (b - a)) * (δ1 k + δ2 k + 1)) = S at s1 s2
    have eD : R.Eqv (I + -I') ((I + -S) + -(I' + -S)) :=
      RE.eqv [I, I', S] (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 2)))))
        fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          Int.natCast_mul]; iring
    have eN : R.Eqv (R.abs (-(I' + -S))) (R.abs (I' + -S)) :=
      RE.eqv [I' + -S] (e1 := .abs (.neg (.var 0))) (e2 := .abs (.var 0)) fun _ => by
        simp only [RE.ev]; exact abs_neg _
    refine R.le_of_eqv_of_le (R.abs_respects eD) (R.le_trans (R.abs_add_le _ _)
      (R.le_trans (R.add_le_add s1 (R.le_of_eqv_of_le eN s2)) (R.le_of_eqv_of_le R.ofQ_add
        (R.ofQ_le ?_))))
    have hc : Q.Le (Q.abs (b - a)) (ofInt ((ceilQ (Q.abs (b - a)) : Nat) : Int)) := Q.le_ceil _
    generalize ceilQ (Q.abs (b - a)) = c at hc ⊢
    refine Q.le_trans (Q.add_le_add (Q.mul_le_mul_left' (invSucc_nonneg k) hc)
      (Q.mul_le_mul_left' (invSucc_nonneg k) hc)) (Q.le_of_eqv ?_)
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc,
      Int.natCast_mul]; first | iring | (push_cast; iring)

/-! ## A first integral -/

/-- **`∫ₐᵇ exp = exp b − exp a`**, with the modulus of `exp' = exp`. -/
theorem R.integral_exp {M : Nat} (hM : 1 ≤ M) {a b : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) :
    R.IsIntegralOn R.exp a b (R.exp (R.ofQ b) + -R.exp (R.ofQ a))
      (fun k => dC M * dC M * (k + 1)) :=
  R.ftc (R.exp_hasDerivR M) (fun _ _ h => R.exp_respects h) hM ha hb

end TDLean.Constructive
