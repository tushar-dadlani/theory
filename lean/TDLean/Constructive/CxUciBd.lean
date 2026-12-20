/-
  TDLean.Constructive.CxUciBd -- **uniformly continuous functions on `[−M, M]` are bounded, explicitly**.

  Walking from `0` to `x` in `K = (M+1)(ω₀+1)` steps of size `|x|/K ≤ 1/(ω₀+1)`, each step changes `f` by at most `1`:
  **`‖f(x)‖ ≤ ⌈‖f(0)‖⌉ + (M+1)(ω₀+1)`** (`Cx.uci_bounded`).  So products of uniformly continuous functions are
  uniformly continuous with no separate bounds (`Cx.uci_mulB`), and `f f̄` is (`Cx.uci_sqB`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBlockSum

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The explicit bound of a uniformly continuous function on `[−M, M]`. -/
abbrev uB (f : R → Cx) (M : Nat) (ω : Nat → Nat) : Nat := R.bound (norm (f (R.ofQ 0))) + (M + 1) * (ω 0 + 1)

/-- **`‖f(x)‖ ≤ ⌈‖f(0)‖⌉ + (M+1)(ω₀+1)`** on `[−M, M]`. -/
theorem uci_bounded {f : R → Cx} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Le (norm (f x)) (R.ofQ (mq (uB f M ω))) := by
  have hK : 1 ≤ (M + 1) * (ω 0 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  generalize hKd : (M + 1) * (ω 0 + 1) = K at hK
  have hx0 := R.abs_nonneg x
  -- the points `t_j = (j/K)x`
  have hr1 : ∀ j, j ≤ K → Q.Le (mq j * invSucc (K - 1)) 1 := fun j hj => by
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast [Int.natCast_sub hK]; omega
  have hr0 : ∀ j, Q.Le 0 (mq j * invSucc (K - 1)) := fun j => Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have ht : ∀ j, j ≤ K → R.Le (R.abs (R.ofQ (mq j * invSucc (K - 1)) * x)) (R.ofQ (mq M)) := fun j hj =>
    R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.le_of_eqv (R.abs_of_nonneg
      (R.ofQ_le (hr0 j)))) (R.ofQ_le (hr1 j hj))) hx0) (R.le_trans (R.le_of_eqv (RE.eqv [R.abs x] (e1 := .mul (.const 1) (.var 0))
        (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA)) hx))
  have hstep : ∀ j, R.Le (R.abs (R.ofQ (mq (j + 1) * invSucc (K - 1)) * x + -(R.ofQ (mq j * invSucc (K - 1)) * x)))
      (R.ofQ (invSucc (ω 0))) := fun j => by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [x]
      (e1 := .add (.mul (.const (mq (j + 1) * invSucc (K - 1))) (.var 0)) (.neg (.mul (.const (mq j * invSucc (K - 1))) (.var 0))))
      (e2 := .mul (.const (invSucc (K - 1))) (.var 0)) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]
        push_cast; iring)) (R.abs_mul_eqv _ _))) ?_
    refine R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _)))) hx0)
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hx) (R.le_of_eqv_of_le (ofQ_mulE _ _) (R.ofQ_le ?_)))
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]
    push_cast [Int.natCast_sub hK]
    have hKi : (K : Int) = (M : Int) * ((ω 0 : Int) + 1) + ((ω 0 : Int) + 1) := by rw [← hKd]; push_cast; iring
    have h0 : (0 : Int) ≤ (M : Int) * ((ω 0 : Int) + 1) := Int.mul_nonneg (Int.ofNat_nonneg _) (by omega)
    have e1 : (1 : Int) * (M : Int) * ((ω 0 : Int) + 1) = (M : Int) * ((ω 0 : Int) + 1) := by iring
    omega
  -- induction along the points
  have hind : ∀ j, j ≤ K → R.Le (norm (f (R.ofQ (mq j * invSucc (K - 1)) * x))) (norm (f (R.ofQ 0)) + R.ofQ (mq j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have e0 : R.Eqv (R.ofQ (mq 0 * invSucc (K - 1)) * x) (R.ofQ 0) := RE.eqv [x] (e1 := .mul (.const (mq 0 * invSucc (K - 1))) (.var 0))
        (e2 := .const 0) fun _ => by simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring
      have hz : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq M)) := R.le_trans (R.le_of_eqv R.abs_zero_eqv) (mq_nn M)
      refine R.le_of_eqv_of_le (norm_respects (uci_eqv hf (ht 0 (Nat.zero_le _)) hz e0)) (R.le_of_eqv ?_)
      exact RE.eqv [norm (f (R.ofQ 0))] (e1 := .var 0) (e2 := .add (.var 0) (.const (mq 0))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have hd := hf 0 _ _ (ht (j + 1) hj) (ht j (by omega)) (hstep j)
      refine R.le_trans (R.le_of_eqv_of_le (norm_respects (show Eqv (f (R.ofQ (mq (j + 1) * invSucc (K - 1)) * x))
        (f (R.ofQ (mq j * invSucc (K - 1)) * x) + (f (R.ofQ (mq (j + 1) * invSucc (K - 1)) * x) + -f (R.ofQ (mq j * invSucc (K - 1)) * x)))
        from ⟨RE.eqv [(f (R.ofQ (mq (j + 1) * invSucc (K - 1)) * x)).re, (f (R.ofQ (mq j * invSucc (K - 1)) * x)).re]
            (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun _ => by simp only [RE.ev]; qeqA,
          RE.eqv [(f (R.ofQ (mq (j + 1) * invSucc (K - 1)) * x)).im, (f (R.ofQ (mq j * invSucc (K - 1)) * x)).im]
            (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun _ => by simp only [RE.ev]; qeqA⟩))
        (norm_add_le _ _)) (R.le_trans (R.add_le_add h1 hd) (R.le_of_eqv ?_))
      exact RE.eqv [norm (f (R.ofQ 0))] (e1 := .add (.add (.var 0) (.const (mq j))) (.const (invSucc 0)))
        (e2 := .add (.var 0) (.const (mq (j + 1)))) fun _ => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den]; push_cast; iring
  have hKx : R.Eqv (R.ofQ (mq K * invSucc (K - 1)) * x) x := RE.eqv [x] (e1 := .mul (.const (mq K * invSucc (K - 1))) (.var 0))
    (e2 := .var 0) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast [Int.natCast_sub hK]; iring
  refine R.le_of_eqv_of_le (norm_respects (uci_eqv hf hx (ht K (Nat.le_refl K)) (R.eqv_symm hKx)))
    (R.le_trans (hind K (Nat.le_refl K)) (R.le_trans (R.add_le_add (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)) (R.le_refl _))
      (R.le_of_eqv ?_)))
  rw [← hKd]
  exact RE.eqv [] (e1 := .add (.const (mq (R.bound (norm (f (R.ofQ 0)))))) (.const (mq ((M + 1) * (ω 0 + 1)))))
    (e2 := .const (mq (uB f M ω))) fun _ => by simp only [RE.ev]; unfold Q.Eqv uB mq ofInt; simp only [add_num, add_den]; push_cast; iring

/-- **Products of uniformly continuous functions** (no separate bounds needed). -/
theorem uci_mulB {f g : R → Cx} {M : Nat} {ω1 ω2 : Nat → Nat} (hf : UCI f M ω1) (hg : UCI g M ω2) :
    UCI (fun t => f t * g t) M (fun k => ω1 (uB g M ω2 * (2 * k + 1 + 1)) + ω2 (uB f M ω1 * (2 * k + 1 + 1))) :=
  uci_mul_loc hf hg (fun _ ht => uci_bounded hf ht) (fun _ ht => uci_bounded hg ht)

/-- **`f f̄` is uniformly continuous.** -/
theorem uci_sqB {f : R → Cx} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) :
    UCI (fun t => f t * conj (f t)) M (fun k => ω (uB (fun t => conj (f t)) M ω * (2 * k + 1 + 1)) + ω (uB f M ω * (2 * k + 1 + 1))) :=
  uci_mulB hf (uci_conj hf)

theorem para_pt (r : R) (u v : Cx) :
    Eqv (ofR r * ((u + -v) * conj (u + -v))) (ofR (R.ofQ (mq 2)) * (ofR r * (u * conj u)) + ofR (R.ofQ (mq 2)) * (ofR r * (v * conj v)) +
      -(ofR r * ((u + v) * conj (u + v)))) :=
  ⟨RE.eqv [r, (u).re, (u).im, (v).re, (v).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.add (.var 1) (.neg (.var 3))) (.add (.var 1) (.neg (.var 3)))) (.neg (.mul (.add (.var 2) (.neg (.var 4))) (.neg (.add (.var 2) (.neg (.var 4)))))))) (.neg (.mul (.const 0) (.add (.mul (.add (.var 1) (.neg (.var 3))) (.neg (.add (.var 2) (.neg (.var 4))))) (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 1) (.neg (.var 3)))))))))
      (e2 := (.add (.add (.add (.mul (.const (mq 2)) (.add (.mul (.var 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.neg (.var 2)))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.neg (.var 2))) (.mul (.var 2) (.var 1))))))) (.neg (.mul (.const 0) (.add (.mul (.var 0) (.add (.mul (.var 1) (.neg (.var 2))) (.mul (.var 2) (.var 1)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.neg (.var 2)))))))))) (.add (.mul (.const (mq 2)) (.add (.mul (.var 0) (.add (.mul (.var 3) (.var 3)) (.neg (.mul (.var 4) (.neg (.var 4)))))) (.neg (.mul (.const 0) (.add (.mul (.var 3) (.neg (.var 4))) (.mul (.var 4) (.var 3))))))) (.neg (.mul (.const 0) (.add (.mul (.var 0) (.add (.mul (.var 3) (.neg (.var 4))) (.mul (.var 4) (.var 3)))) (.mul (.const 0) (.add (.mul (.var 3) (.var 3)) (.neg (.mul (.var 4) (.neg (.var 4))))))))))) (.neg (.add (.mul (.var 0) (.add (.mul (.add (.var 1) (.var 3)) (.add (.var 1) (.var 3))) (.neg (.mul (.add (.var 2) (.var 4)) (.neg (.add (.var 2) (.var 4))))))) (.neg (.mul (.const 0) (.add (.mul (.add (.var 1) (.var 3)) (.neg (.add (.var 2) (.var 4)))) (.mul (.add (.var 2) (.var 4)) (.add (.var 1) (.var 3)))))))))) fun _ => by simp only [RE.ev]; qeqA,
    RE.eqv [r, (u).re, (u).im, (v).re, (v).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.add (.var 1) (.neg (.var 3))) (.neg (.add (.var 2) (.neg (.var 4))))) (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 1) (.neg (.var 3)))))) (.mul (.const 0) (.add (.mul (.add (.var 1) (.neg (.var 3))) (.add (.var 1) (.neg (.var 3)))) (.neg (.mul (.add (.var 2) (.neg (.var 4))) (.neg (.add (.var 2) (.neg (.var 4))))))))))
      (e2 := (.add (.add (.add (.mul (.const (mq 2)) (.add (.mul (.var 0) (.add (.mul (.var 1) (.neg (.var 2))) (.mul (.var 2) (.var 1)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.neg (.var 2)))))))) (.mul (.const 0) (.add (.mul (.var 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.neg (.var 2)))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.neg (.var 2))) (.mul (.var 2) (.var 1)))))))) (.add (.mul (.const (mq 2)) (.add (.mul (.var 0) (.add (.mul (.var 3) (.neg (.var 4))) (.mul (.var 4) (.var 3)))) (.mul (.const 0) (.add (.mul (.var 3) (.var 3)) (.neg (.mul (.var 4) (.neg (.var 4)))))))) (.mul (.const 0) (.add (.mul (.var 0) (.add (.mul (.var 3) (.var 3)) (.neg (.mul (.var 4) (.neg (.var 4)))))) (.neg (.mul (.const 0) (.add (.mul (.var 3) (.neg (.var 4))) (.mul (.var 4) (.var 3))))))))) (.neg (.add (.mul (.var 0) (.add (.mul (.add (.var 1) (.var 3)) (.neg (.add (.var 2) (.var 4)))) (.mul (.add (.var 2) (.var 4)) (.add (.var 1) (.var 3))))) (.mul (.const 0) (.add (.mul (.add (.var 1) (.var 3)) (.add (.var 1) (.var 3))) (.neg (.mul (.add (.var 2) (.var 4)) (.neg (.add (.var 2) (.var 4))))))))))) fun _ => by simp only [RE.ev]; qeqA⟩

theorem re_ofR_sq_nonneg (r : R) (hr : R.Le (R.ofQ 0) r) (z : Cx) : R.Le (R.ofQ 0) (ofR r * (z * conj z)).re :=
  R.le_trans (R.mul_nonneg hr (R.add_nonneg' (R.mul_self_nonneg z.re) (R.mul_self_nonneg z.im))) (R.le_of_eqv (R.eqv_symm
    (RE.eqv [r, z.re, z.im]
      (e1 := .add (.mul (.var 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.neg (.var 2))))))
        (.neg (.mul (.const 0) (.add (.mul (.var 1) (.neg (.var 2))) (.mul (.var 2) (.var 1))))))
      (e2 := .mul (.var 0) (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2)))) fun _ => by simp only [RE.ev]; qeqA)))

/-- **`Re ∫ f ≥ 0`** from `Re f ≥ 0` on `[a, b]`. -/
theorem intI_re_nonneg {f : R → Cx} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) (hM : 1 ≤ M) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hab : Q.Le a b)
    (hlo : ∀ y, R.Le (R.ofQ a) y → R.Le y (R.ofQ b) → R.Le (R.ofQ 0) (f y).re) : R.Le (R.ofQ 0) (intI f hf ha hb).re := by
  have h := intI_re_ge hf hM ha hb hab (C := R.ofQ (mq (uB f M ω))) hlo (fun y h1 h2 => by
    have hy : R.Le (R.abs y) (R.ofQ (mq M)) := R.abs_le_of_both (R.le_trans h2 (R.le_trans (R.le_abs_self' _) (R.abs_ofQ_le hb)))
      (R.le_trans (R.neg_le_neg h1) (R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.abs_ofQ_le ha))))
    exact R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le _) (uci_bounded hf hy)))
  exact R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (Q.abs (b - a))] (e1 := .const 0) (e2 := .mul (.const 0) (.var 0)) fun _ => by
    simp only [RE.ev]; qeqA)) h

/-- **The parallelogram inequality under a nonnegative weight**: `Re∫ρ|u−v|² ≤ 2Re∫ρ|u|² + 2Re∫ρ|v|²`. -/
theorem para_int {ρ : R → R} {u v : R → Cx} {M : Nat} {ωρ ω1 ω2 ωL : Nat → Nat} (hρ : UCI (fun x => ofR (ρ x)) M ωρ)
    (hρ0 : ∀ x, R.Le (R.ofQ 0) (ρ x)) (hu : UCI u M ω1) (hv : UCI v M ω2) (hM : 1 ≤ M) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hab : Q.Le a b)
    (hL : UCI (fun x => ofR (ρ x) * ((u x + -v x) * conj (u x + -v x))) M ωL) :
    R.Le (intI _ hL ha hb).re
      (R.ofQ (mq 2) * (intI (fun x => ofR (ρ x) * (u x * conj (u x))) (uci_mulB hρ (uci_sqB hu)) ha hb).re +
        R.ofQ (mq 2) * (intI (fun x => ofR (ρ x) * (v x * conj (v x))) (uci_mulB hρ (uci_sqB hv)) ha hb).re) := by
  have hU := uci_mulB hρ (uci_sqB hu)
  have hV := uci_mulB hρ (uci_sqB hv)
  have hW := uci_mulB hρ (uci_sqB (uci_add hu hv))
  have h2U := uci_cmul (ofR (R.ofQ (mq 2))) hU
  have h2V := uci_cmul (ofR (R.ofQ (mq 2))) hV
  have hnW := uci_neg hW
  have hUV := uci_add h2U h2V
  have hS := uci_add hUV hnW
  have e1 := intI_congr hL hS ha hb ha hb (fun x => para_pt (ρ x) (u x) (v x))
  have e2 := intI_add hUV hnW hS ha hb
  have e3 := intI_add h2U h2V hUV ha hb
  have e4 := intI_cmul _ hU h2U ha hb
  have e5 := intI_cmul _ hV h2V ha hb
  have e6 := intI_neg hW hnW ha hb
  have hW0' : R.Le (R.ofQ 0) (intI _ hW ha hb).re := intI_re_nonneg hW hM ha hb hab (fun y _ _ =>
    re_ofR_sq_nonneg _ (hρ0 y) (u y + v y))
  have hall := (eqv_trans e1 (eqv_trans e2 (add_respects (eqv_trans e3 (add_respects e4 e5)) e6))).1
  refine R.le_of_eqv_of_le hall ?_
  show R.Le ((ofR (R.ofQ (mq 2)) * intI _ hU ha hb).re + (ofR (R.ofQ (mq 2)) * intI _ hV ha hb).re + -(intI _ hW ha hb).re) _
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.neg_le_neg hW0') (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0))
    (e2 := .const 0) fun _ => by simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA)))) (R.le_of_eqv ?_)
  generalize intI _ hU ha hb = IU; generalize intI _ hV ha hb = IV
  exact RE.eqv [IU.re, IU.im, IV.re, IV.im]
    (e1 := .add (.add (.add (.mul (.const (mq 2)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (.add (.mul (.const (mq 2)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.const 0))
    (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.var 2))) fun _ => by simp only [RE.ev]; qeqA

end Cx

end TDLean.Constructive
