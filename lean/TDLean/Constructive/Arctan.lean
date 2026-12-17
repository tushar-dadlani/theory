/-
  TDLean.Constructive.Arctan -- `arctan x = ∫₀ˣ dt/(1 + t²)`.

  The integrand `1/(1 + t²)` is `R.invC 0 (1 + t²)` (the clamp at `1` changes nothing), bounded
  by `1` and uniformly continuous on every `[−(K+1), K+1]`. With `R.Gr` (the integral to a real
  end point) from the base `−(K+1)`:

  * **`R.atanK K x = ∫₀ˣ`**, with derivative `1/(1 + x²)` on `[−M, M]` for `2M + 4 ≤ K` (`R.ftcR`);
  * the choice of `K` does not matter: two antiderivatives of the same function differ by a
    constant (`R.const_of_deriv_zero`), and both vanish at `0`;
  * **`R.arctan x`** takes `K` from `R.bound x`; it agrees with every `R.atanK K` on `[−M, M]`,
    so `arctan' = 1/(1 + x²)` and `arctan 0 = 0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.TaylorLeft
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## The integrand `1/(1 + t²)` -/

/-- `1/(1 + t²)`. -/
def R.atanF (t : R) : R := R.invC 0 (R.ofQ 1 + t * t)

theorem Q.mul_self_nonneg (v : Q) : Q.Le 0 (v * v) := by
  unfold Q.Le; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, Int.zero_mul]
  refine Int.mul_nonneg ?_ (Int.natCast_nonneg _)
  rcases Int.le_total 0 v.num with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem R.mul_self_nonneg (t : R) : R.Le (R.ofQ 0) (t * t) :=
  R.le_of_le_of_eqv (R.mul_nonneg (R.abs_nonneg t) (R.abs_nonneg t))
    (RE.eqv [t] (e1 := .mul (.abs (.var 0)) (.abs (.var 0))) (e2 := .mul (.var 0) (.var 0))
      fun v => by
        simp only [RE.ev]
        exact Q.eqv_trans (Q.eqv_symm (abs_mul _ _)) (Q.abs_of_nonneg (Q.mul_self_nonneg _)))

theorem R.one_le_one_add_sq (t : R) : R.Le (R.ofQ (invSucc 0)) (R.ofQ 1 + t * t) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc 0)) (e2 := .add (.const 1) (.const 0))
    fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)
    (R.add_le_add (R.le_refl _) (R.mul_self_nonneg t))

/-- **`(1 + t²) · atanF t = 1`.** -/
theorem R.one_add_sq_mul_atanF (t : R) : R.Eqv ((R.ofQ 1 + t * t) * R.atanF t) (R.ofQ 1) :=
  R.eqv_trans (R.mul_respects (R.eqv_symm (R.clamp_eqv (R.one_le_one_add_sq t))) (R.eqv_refl _))
    (R.mul_inv _ _)

/-- `|A − B| ≤ 0` gives `A = B`. -/
theorem R.eqv_of_abs_sub_le_zero {A B : R} (h : R.Le (R.abs (A + -B)) (R.ofQ 0)) : R.Eqv A B :=
  R.eqv_trans (RE.eqv [A, B] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
    fun v => by qring) (R.eqv_trans (R.add_respects (R.eqv_zero_of_abs_le h) (R.eqv_refl _))
    (RE.eqv [B] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
      simp only [RE.ev]; exact Q.zero_add_eqv _))

theorem R.atanF_lip (x y : R) :
    R.Le (R.abs (R.atanF x + -R.atanF y)) (R.ofQ (mq 1) * R.abs (x * x + -(y * y))) :=
  R.le_of_le_of_eqv (R.invC_lip 0 _ _) (R.mul_respects (R.eqv_refl _) (R.abs_respects
    (RE.eqv [x, y] (e1 := .add (.add (.const 1) (.mul (.var 0) (.var 0)))
      (.neg (.add (.const 1) (.mul (.var 1) (.var 1)))))
      (e2 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))) fun v => by qring)))

theorem R.atanF_respects (x y : R) (h : R.Eqv x y) : R.Eqv (R.atanF x) (R.atanF y) :=
  R.eqv_of_abs_sub_le_zero (R.le_trans (R.le_of_le_of_eqv (R.invC_lip 0 _ _)
    (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.abs_respects (R.eqv_trans
      (R.add_respects (R.add_respects (R.eqv_refl _) (R.mul_respects h h)) (R.eqv_refl _))
      (R.sub_self_eqv _))) (RE.eqv [] (e1 := .abs (.const 0)) (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide))))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq ((0 + 1) * (0 + 1)))) (.const 0))
      (e2 := .const 0) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)))

theorem R.atanF_bound (y : R) : R.Le (R.abs (R.atanF y)) (R.ofQ (mq 1)) := R.invC_bound 0 _

/-- The modulus of `atanF` on `[−(K+1), K+1]`. -/
def atanω (K : Nat) (k : Nat) : Nat := (2 * K + 2) * (k + 1)

theorem R.atanF_ucOn (K : Nat) : R.UCOn R.atanF (K + 1) (atanω K) := by
  intro k x y hx hy hxy
  have s : R.Le (R.abs (x * x + -(y * y))) (R.ofQ (mq (2 * K + 2)) * R.abs (x + -y)) :=
    R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [x, y]
      (e1 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))
      (e2 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.neg (.var 1)))) fun v => by qring))
      (R.eqv_refl _)) (R.abs_mul_le_of (ofInt_nonneg _) (R.le_mq_up (R.abs_add_mq hx hy)
        (by omega)))
  refine R.le_trans (R.atanF_lip x y) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (R.le_trans s (R.mul_le_mul_ofQ (ofInt_nonneg _) hxy))) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq 1)) (.mul (.const (mq (2 * K + 2))) (.const (invSucc (atanω K k)))))
      (e2 := .const (ofInt ((2 * K + 2 : Nat) : Int) * invSucc (atanω K k))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
          Int.natCast_mul]; first | iring | (push_cast; iring)))
    (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))

/-! ## `R.Gr` respects equality -/

theorem R.Gr_respects {f : R → R} {K B : Nat} {ω : Nat → Nat} (hf : R.UCOn f (K + 1) ω)
    (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y))
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq (K + 1))) → R.Le (R.abs (f y)) (R.ofQ (mq B)))
    {x y : R} (h : R.Eqv x y) : R.Eqv (R.Gr hf hfe hB x) (R.Gr hf hfe hB y) := by
  refine R.eqv_of_abs_sub_le_zero (R.le_of_le_add_small (c := 4 * B) fun r => ?_)
  have a1 := R.Gr_approx hf hfe hB x r
  have a2 := R.Gr_approx hf hfe hB y r
  have mid := R.Gq_lip hf hfe hB (abs_base_le K) (abs_clamp_le' K (y.seq r))
    (abs_clamp_le' K (x.seq r)) (Q.lt_clampK K _) (Q.lt_clampK K _)
  change R.Le (R.abs (R.Gq hf x r + -R.Gq hf y r)) _ at mid
  have mid' := R.le_trans mid (R.ofQ_le (Q.mul_le_mul_left' (ofInt_nonneg _)
    (Q.le_trans (Q.abs_clampK_sub K _ _) (h r))))
  generalize R.Gr hf hfe hB x = X at a1 ⊢
  generalize R.Gr hf hfe hB y = Y at a2 ⊢
  generalize R.Gq hf x r = P at a1 mid'
  generalize R.Gq hf y r = P' at a2 mid'
  refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [X, Y, P, P']
    (e1 := .add (.var 0) (.neg (.var 1)))
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.add (.var 2) (.neg (.var 3)))
      (.neg (.add (.var 1) (.neg (.var 3)))))) fun v => by qring)) ?_
  refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add a1 (R.le_trans (R.abs_add_le _ _)
    (R.add_le_add mid' (R.le_of_eqv_of_le (R.abs_neg_eqv _) a2)))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const (mq B * invSucc r)) (.add
      (.const (mq B * (invSucc r + invSucc r))) (.const (mq B * invSucc r))))
    (e2 := .add (.const 0) (.const (ofInt ((4 * B : Nat) : Int) * invSucc r))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
      invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
    first | iring | (push_cast; iring)

/-! ## `arctan` -/

/-- `∫₀ˣ dt/(1 + t²)`, from the base `−(K+1)`. -/
def R.atanK (K : Nat) (x : R) : R :=
  R.Gr (R.atanF_ucOn K) R.atanF_respects (fun y _ => R.atanF_bound y) x +
    -R.Gr (R.atanF_ucOn K) R.atanF_respects (fun y _ => R.atanF_bound y) (R.ofQ 0)

theorem R.atanK_respects (K : Nat) {x y : R} (h : R.Eqv x y) :
    R.Eqv (R.atanK K x) (R.atanK K y) :=
  R.add_respects (R.Gr_respects _ _ _ h) (R.eqv_refl _)

theorem R.atanK_zero (K : Nat) : R.Eqv (R.atanK K (R.ofQ 0)) (R.ofQ 0) := R.sub_self_eqv _

/-- **`(atanK K)' = 1/(1 + x²)`** on `[−M, M]`, `2M + 4 ≤ K`. -/
theorem R.atanK_hasDeriv {K M : Nat} (hK : 2 * M + 4 ≤ K) :
    ∃ ω, R.HasDerivOnR (R.atanK K) R.atanF M ω :=
  ⟨_, R.HasDerivOnR.congr (R.HasDerivOnR.add (R.ftcR (R.atanF_ucOn K) R.atanF_respects
    (fun y _ => R.atanF_bound y) hK) (R.HasDerivOnR.const _ M (fun _ => 0))) fun t =>
    RE.eqv [R.atanF t] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring⟩

theorem R.abs_zero_le (M : Nat) : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq M)) :=
  R.abs_ofQ_le (Q.le_trans (by unfold Q.Le; decide) (ofInt_nonneg _))

theorem R.abs_zero_eqv : R.Eqv (R.abs (R.ofQ 0)) (R.ofQ 0) :=
  RE.eqv [] (e1 := .abs (.const 0)) (e2 := .const 0) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; decide

/-- **The base does not matter**: `atanK K = atanK K'` on `[−M, M]` when `2M + 4 ≤ K, K'`. -/
theorem R.atanK_indep {K K' M : Nat} (hK : 2 * M + 4 ≤ K) (hK' : 2 * M + 4 ≤ K') (hM : 1 ≤ M)
    {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) : R.Eqv (R.atanK K x) (R.atanK K' x) := by
  obtain ⟨ω, h1⟩ := R.atanK_hasDeriv hK
  obtain ⟨ω', h2⟩ := R.atanK_hasDeriv hK'
  have D := R.HasDerivOnR.congr (R.HasDerivOnR.add h1 (R.HasDerivOnR.neg h2))
    fun t => R.sub_self_eqv (R.atanF t)
  have c : R.Eqv (R.atanK K x + -R.atanK K' x)
      (R.atanK K (R.ofQ 0) + -R.atanK K' (R.ofQ 0)) :=
    R.const_of_deriv_zero (F := fun t => R.atanK K t + -R.atanK K' t) D
      (fun h => R.add_respects (R.atanK_respects K h) (R.neg_respects (R.atanK_respects K' h)))
      hM (R.abs_zero_le M) hx
  have z : R.Eqv (R.atanK K (R.ofQ 0) + -R.atanK K' (R.ofQ 0)) (R.ofQ 0) :=
    R.eqv_trans (R.add_respects (R.atanK_zero K) (R.neg_respects (R.atanK_zero K')))
      (R.sub_self_eqv _)
  exact R.eqv_of_abs_sub_le_zero (R.le_of_eqv (R.eqv_trans (R.abs_respects (R.eqv_trans c z))
    R.abs_zero_eqv))

/-- The base used for `x`: `K = 2(bound x + 1) + 4`. -/
def atanBase (x : R) : Nat := 2 * (R.bound x + 1) + 4

/-- **`arctan x = ∫₀ˣ dt/(1 + t²)`**, a function on all of `R`. -/
def R.arctan (x : R) : R := R.atanK (atanBase x) x

theorem R.abs_le_bound1 (x : R) : R.Le (R.abs x) (R.ofQ (mq (R.bound x + 1))) :=
  R.le_mq_up (R.abs_le_bound x) (Nat.le_succ _)

/-- `arctan` agrees with `atanK K` on `[−M, M]` for `2M + 4 ≤ K`. -/
theorem R.arctan_eqv_atanK {K M : Nat} (hK : 2 * M + 4 ≤ K) (hM : 1 ≤ M) {x : R}
    (hx : R.Le (R.abs x) (R.ofQ (mq M))) : R.Eqv (R.arctan x) (R.atanK K x) :=
  R.eqv_trans (R.atanK_indep (K' := 2 * (R.bound x + 1 + M) + 4) (M := R.bound x + 1)
      (Nat.le_refl _) (by omega) (by omega) (R.abs_le_bound1 x))
    (R.eqv_symm (R.atanK_indep (K' := 2 * (R.bound x + 1 + M) + 4) hK (by omega) hM hx))

/-- Values may be changed where the function is evaluated (`|t| ≤ 2M`). -/
theorem R.HasDerivOnR.congrF {F F' G : R → R} {M : Nat} {ω : Nat → Nat}
    (hD : R.HasDerivOnR F G M ω)
    (hF : ∀ t, R.Le (R.abs t) (R.ofQ (mq (2 * M))) → R.Eqv (F t) (F' t)) :
    R.HasDerivOnR F' G M ω := fun k x h hx hh hsm =>
  R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.add_respects
    (R.eqv_symm (hF _ (R.le_mq_up (R.abs_add_mq hx hh) (by omega))))
    (R.neg_respects (R.eqv_symm (hF x (R.le_mq_up hx (by omega)))))) (R.eqv_refl _)))
    (hD k x h hx hh hsm)

/-- **`arctan' = 1/(1 + x²)`** on `[−M, M]` (`1 ≤ M`). -/
theorem R.arctan_hasDeriv {M : Nat} (hM : 1 ≤ M) : ∃ ω, R.HasDerivOnR R.arctan R.atanF M ω := by
  obtain ⟨ω, hD⟩ := R.atanK_hasDeriv (K := 4 * M + 4) (M := M) (by omega)
  exact ⟨ω, R.HasDerivOnR.congrF hD fun t ht =>
    R.eqv_symm (R.arctan_eqv_atanK (M := 2 * M) (by omega) (by omega) ht)⟩

/-- **`arctan 0 = 0`.** -/
theorem R.arctan_zero : R.Eqv (R.arctan (R.ofQ 0)) (R.ofQ 0) := R.atanK_zero _

theorem R.arctan_respects {x y : R} (h : R.Eqv x y) : R.Eqv (R.arctan x) (R.arctan y) := by
  have hx := R.le_mq_up (R.abs_le_bound1 x) (Nat.le_add_right _ (R.bound y + 1))
  have hy := R.le_mq_up (R.abs_le_bound1 y)
    (show R.bound y + 1 ≤ R.bound x + 1 + (R.bound y + 1) by omega)
  exact R.eqv_trans (R.arctan_eqv_atanK (K := 2 * (R.bound x + 1 + (R.bound y + 1)) + 4)
    (Nat.le_refl _) (by omega) hx) (R.eqv_trans (R.atanK_respects _ h)
      (R.eqv_symm (R.arctan_eqv_atanK (Nat.le_refl _) (by omega) hy)))

/-- **`|arctan x| ≤ |x|`** on `[−M, M]` (`1 ≤ M`), by the mean value inequality with `|f| ≤ 1`. -/
theorem R.abs_arctan_le {M : Nat} (hM : 1 ≤ M) {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Le (R.abs (R.arctan x)) (R.abs x) := by
  obtain ⟨ω, hD⟩ := R.arctan_hasDeriv hM
  have m := R.mean_value_le hD (fun h => R.arctan_respects h) (B := 1)
    (fun z _ => R.atanF_bound z) (by unfold Q.Le; decide) hM (R.abs_zero_le M) hx
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm (R.eqv_trans (R.add_respects
    (R.eqv_refl _) (R.neg_respects R.arctan_zero)) (RE.eqv [R.arctan x]
      (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring))))
    (R.le_of_le_of_eqv m (RE.eqv [x]
      (e1 := .mul (.const 1) (.abs (.add (.var 0) (.neg (.const 0)))))
      (e2 := .abs (.var 0)) fun v => by
        simp only [RE.ev]
        exact Q.eqv_trans (one_mul' _) (Q.abs_respects (by
          unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring))))

theorem R.atanF_neg (t : R) : R.Eqv (R.atanF (-t)) (R.atanF t) :=
  R.eqv_of_abs_sub_le_zero (R.le_trans (R.atanF_lip (-t) t) (R.le_of_eqv
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.abs_respects (RE.eqv [t]
      (e1 := .add (.mul (.neg (.var 0)) (.neg (.var 0))) (.neg (.mul (.var 0) (.var 0))))
      (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          mul_num, mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring)) R.abs_zero_eqv))
      (RE.eqv [] (e1 := .mul (.const (mq 1)) (.const 0)) (e2 := .const 0)
        fun v => by simp only [RE.ev]; unfold Q.Eqv; decide))))

/-- **`arctan` is odd.** -/
theorem R.arctan_neg {M : Nat} (hM : 1 ≤ M) {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Eqv (R.arctan (-x)) (-R.arctan x) := by
  obtain ⟨ω, hD⟩ := R.arctan_hasDeriv hM
  have hN := R.HasDerivOnR.comp_neg hD (fun h => R.arctan_respects h)
  have hA := R.HasDerivOnR.add hN hD
  have D : R.HasDerivOnR (fun t => R.arctan (-t) + R.arctan t) (fun _ => R.ofQ 0) M
      (fun k => ω (2 * k + 1) + ω (2 * k + 1)) :=
    R.HasDerivOnR.congr hA fun t =>
      R.eqv_trans (R.add_respects (R.neg_respects (R.atanF_neg t)) (R.eqv_refl _))
        (RE.eqv [R.atanF t] (e1 := .add (.neg (.var 0)) (.var 0)) (e2 := .const 0) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
            Int.natCast_mul, show (0 : Q).num = 0 from rfl,
            show (0 : Q).den = 1 from rfl]; iring)
  have c : R.Eqv (R.arctan (-x) + R.arctan x) (R.arctan (-R.ofQ 0) + R.arctan (R.ofQ 0)) :=
    R.const_of_deriv_zero (F := fun t => R.arctan (-t) + R.arctan t) D
      (fun h => R.add_respects (R.arctan_respects (R.neg_respects h)) (R.arctan_respects h))
      hM (R.abs_zero_le M) hx
  have n0 : R.Eqv (-R.ofQ 0) (R.ofQ 0) := RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
    fun v => by simp only [RE.ev]; unfold Q.Eqv; decide
  have z1 : R.Eqv (R.arctan (-R.ofQ 0)) (R.ofQ 0) :=
    R.eqv_trans (R.arctan_respects n0) R.arctan_zero
  have z : R.Eqv (R.arctan (-R.ofQ 0) + R.arctan (R.ofQ 0)) (R.ofQ 0) :=
    R.eqv_trans (R.add_respects z1 R.arctan_zero) (RE.eqv []
      (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide)
  have s0 := R.eqv_trans c z
  generalize R.arctan (-x) = A at s0 ⊢
  generalize R.arctan x = B at s0 ⊢
  exact R.eqv_trans (RE.eqv [A, B] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) fun v => by qring)
    (R.eqv_trans (R.add_respects s0 (R.eqv_refl _)) (RE.eqv [B]
      (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0)) fun v => by
        simp only [RE.ev]; exact Q.zero_add_eqv _))

end TDLean.Constructive
