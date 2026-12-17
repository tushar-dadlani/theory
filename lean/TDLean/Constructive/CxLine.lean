/-
  TDLean.Constructive.CxLine -- **integrals over a half-line and the line**.

  `∫_0^∞ f = Σₙ ∫_n^{n+1} f`, for `f` locally uniformly continuous (moduli `ω A` on `[−A, A]`) with
  the decay `‖f(u)‖ ≤ K (n+1)^{−2}` for `u ≥ n`: congruence, linearity, and the index shift
  `∫_0^∞ f = ∫_0^1 f + ∫_0^∞ f(· + 1)`. The series limits `dLim` are handled through one
  criterion (`Cx.dLim_eqv_of`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSubst
import TDLean.Constructive.CxZetaLip
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Limits of series -/

theorem dlim_alg (L D X : Cx) : Eqv (L + -X) (-(D + -L) + (D + -X)) :=
  ⟨RE.eqv [L.re, D.re, X.re] (e1 := .add (.var 0) (.neg (.var 2)))
      (e2 := .add (.neg (.add (.var 1) (.neg (.var 0)))) (.add (.var 1) (.neg (.var 2))))
      fun v => by qring,
   RE.eqv [L.im, D.im, X.im] (e1 := .add (.var 0) (.neg (.var 2)))
      (e2 := .add (.neg (.add (.var 1) (.neg (.var 0)))) (.add (.var 1) (.neg (.var 2))))
      fun v => by qring⟩

/-- **A criterion for the sum of a series**: partial sums eventually within `C/(k+1)` of `X`. -/
theorem dLim_eqv_of {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) {X : Cx} {C : Nat}
    (φ : Nat → Nat)
    (h : ∀ k N, φ k ≤ N → R.Le (norm (dsum f N + -X)) (R.ofQ (ofInt (C : Int) * invSucc k))) :
    Eqv (dLim f hf) X := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := C + 2) fun k => ?_)
  have e := dLim_spec hf k (dμ K j k + φ k) (Nat.le_add_right _ _)
  have h2 := h k (dμ K j k + φ k) (Nat.le_add_left _ _)
  refine R.le_of_eqv_of_le (norm_respects (dlim_alg _ (dsum f (dμ K j k + φ k)) _))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) e)
      h2) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc k + invSucc k))
      (.const (ofInt (C : Int) * invSucc k)))
    (e2 := .add (.const 0) (.const (ofInt ((C + 2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl, Int.natCast_add]; first | iring | (push_cast; iring)

theorem addsub4_alg (A B C D : Cx) : Eqv ((A + B) + -(C + D)) ((A + -C) + (B + -D)) :=
  ⟨RE.eqv [A.re, B.re, C.re, D.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) fun v => by qring,
   RE.eqv [A.im, B.im, C.im, D.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) fun v => by qring⟩

theorem dsum_add' (f g : Nat → Cx) : ∀ N,
    Eqv (dsum (fun n => f n + g n) N) (dsum f N + dsum g N)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (add_respects (dsum_add' f g N) (eqv_refl _))
      ⟨RE.eqv [(dsum f N).re, (dsum g N).re, (f (N + 1)).re, (g (N + 1)).re]
          (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
          (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) fun v => by qring,
       RE.eqv [(dsum f N).im, (dsum g N).im, (f (N + 1)).im, (g (N + 1)).im]
          (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
          (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) fun v => by qring⟩

theorem dsum_cmul (c : Cx) (f : Nat → Cx) : ∀ N,
    Eqv (dsum (fun n => c * f n) N) (c * dsum f N)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (add_respects (dsum_cmul c f N) (eqv_refl _)) (cadd_alg _ _ _)

theorem dsum_succ (f : Nat → Cx) : ∀ N,
    Eqv (dsum f (N + 1)) (f 0 + dsum (fun n => f (n + 1)) N)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (add_respects (dsum_succ f N) (eqv_refl _))
      ⟨RE.eqv [(f 0).re, (dsum (fun n => f (n + 1)) N).re, (f (N + 1 + 1)).re]
          (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
          (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by qring,
       RE.eqv [(f 0).im, (dsum (fun n => f (n + 1)) N).im, (f (N + 1 + 1)).im]
          (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
          (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by qring⟩

theorem two_k_eqv (k : Nat) : R.Eqv (R.ofQ (invSucc k + invSucc k))
    (R.ofQ (ofInt ((2 : Nat) : Int) * invSucc k)) :=
  R.ofQ_eqv (by unfold Q.Eqv ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]
                first | iring | (push_cast; iring))

theorem four_k_eqv (k : Nat) : R.Eqv (R.ofQ (invSucc k + invSucc k) + R.ofQ (invSucc k + invSucc k))
    (R.ofQ (ofInt ((4 : Nat) : Int) * invSucc k)) :=
  RE.eqv [] (e1 := .add (.const (invSucc k + invSucc k)) (.const (invSucc k + invSucc k)))
    (e2 := .const (ofInt ((4 : Nat) : Int) * invSucc k)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]
      first | iring | (push_cast; iring)

/-- **Congruence of sums.** -/
theorem dLim_congr {f g : Nat → Cx} {K K' j j' : Nat} (hf : DBound f K j) (hg : DBound g K' j')
    (h : ∀ n, Eqv (f n) (g n)) : Eqv (dLim f hf) (dLim g hg) :=
  dLim_eqv_of hf (C := 2) (fun k => dμ K' j' k) fun k N hN =>
    R.le_of_eqv_of_le (norm_respects (add_respects (dsum_respects h N) (eqv_refl _)))
      (R.le_trans (dLim_spec hg k N hN) (R.le_of_eqv (two_k_eqv k)))

/-- **Sums add.** -/
theorem dLim_add {f g : Nat → Cx} {K K' K'' j j' j'' : Nat} (hf : DBound f K j)
    (hg : DBound g K' j') (hfg : DBound (fun n => f n + g n) K'' j'') :
    Eqv (dLim (fun n => f n + g n) hfg) (dLim f hf + dLim g hg) :=
  dLim_eqv_of hfg (C := 4) (fun k => dμ K j k + dμ K' j' k) fun k N hN' => by
    have hN : dμ K j k + dμ K' j' k ≤ N := hN'
    exact R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (dsum_add' f g N) (eqv_refl _))
      (addsub4_alg _ _ _ _))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
        (dLim_spec hf k N (by omega)) (dLim_spec hg k N (by omega))) (R.le_of_eqv (four_k_eqv k))))

/-- **Constants factor out of sums.** -/
theorem dLim_cmul (c : Cx) {f : Nat → Cx} {K K' j j' : Nat} (hf : DBound f K j)
    (hcf : DBound (fun n => c * f n) K' j') :
    Eqv (dLim (fun n => c * f n) hcf) (c * dLim f hf) :=
  dLim_eqv_of hcf (C := 2 * cxM c) (fun k => dμ K j k) fun k N hN =>
    R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (dsum_cmul c f N) (eqv_refl _))
      (cmsub_alg _ _ _))) (R.le_trans (norm_mul_le_of (norm_le_cxM c)) (R.le_trans
        (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (dLim_spec hf k N hN)) (R.le_of_eqv
          (RE.eqv [] (e1 := .mul (.const (mq (cxM c))) (.const (invSucc k + invSucc k)))
            (e2 := .const (ofInt ((2 * cxM c : Nat) : Int) * invSucc k)) fun v => by
              simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
              simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)))))

theorem dsucc_alg (a D L : Cx) : Eqv ((a + D) + -(a + L)) (D + -L) :=
  ⟨RE.eqv [a.re, D.re, L.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2))))
      (e2 := .add (.var 1) (.neg (.var 2))) fun v => by qring,
   RE.eqv [a.im, D.im, L.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2))))
      (e2 := .add (.var 1) (.neg (.var 2))) fun v => by qring⟩

/-- **Splitting off the first term**: `Σ fₙ = f₀ + Σ fₙ₊₁`. -/
theorem dLim_succ {f : Nat → Cx} {K K' j j' : Nat} (hf : DBound f K j)
    (hf' : DBound (fun n => f (n + 1)) K' j') :
    Eqv (dLim f hf) (f 0 + dLim (fun n => f (n + 1)) hf') :=
  dLim_eqv_of hf (C := 2) (fun k => dμ K' j' k + 1) fun k N hN' => by
    have hN : dμ K' j' k + 1 ≤ N := hN'
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    exact R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (dsum_succ f M) (eqv_refl _))
      (dsucc_alg _ _ _))) (R.le_trans (dLim_spec hf' k M (by omega)) (R.le_of_eqv (two_k_eqv k)))

theorem DBound_add {f g : Nat → Cx} {K K' j : Nat} (hf : DBound f K j) (hg : DBound g K' j) :
    DBound (fun n => f n + g n) (K + K') j := fun n =>
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (hf n) (hg n)) (R.le_of_eqv
    (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n]
      (e1 := .add (.mul (.const (mq K)) (.var 0)) (.mul (.const (mq K')) (.var 0)))
      (e2 := .mul (.const (mq (K + K'))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [add_num, add_den, mul_num, mul_den, Int.natCast_add]; first | iring | (push_cast; iring))))

theorem DBound_cmul (c : Cx) {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) :
    DBound (fun n => c * f n) (cxM c * K) j := fun n =>
  R.le_trans (norm_mul_le_of (norm_le_cxM c)) (R.le_trans (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) (hf n)) (R.le_of_eqv
    (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n]
      (e1 := .mul (.const (mq (cxM c))) (.mul (.const (mq K)) (.var 0)))
      (e2 := .mul (.const (mq (cxM c * K))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring))))

/-! ## Half-line integrals -/

/-- **Local uniform continuity**: modulus `ω A` on `[−A, A]`. -/
def LocUC (f : R → Cx) (ω : Nat → Nat → Nat) : Prop :=
  ∀ A k x y, R.Le (R.abs x) (R.ofQ (mq A)) → R.Le (R.abs y) (R.ofQ (mq A)) →
    R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω A k))) → R.Le (norm (f x + -f y)) (R.ofQ (invSucc k))

/-- **Decay on the right**: `‖f(u)‖ ≤ K (n+1)^{−2}` for `u ≥ n`. -/
def RDecay (f : R → Cx) (K : Nat) : Prop :=
  ∀ n u, R.Le (R.ofQ (mq n)) u →
    R.Le (norm (f u)) (R.ofQ (mq K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n)

theorem locuc_respects {f : R → Cx} {ω : Nat → Nat → Nat} (hU : LocUC f ω) {x y : R}
    (h : R.Eqv x y) : Eqv (f x) (f y) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 1) fun k => ?_)
  have hx := R.abs_le_bound x
  have hy : R.Le (R.abs y) (R.ofQ (mq (R.bound x))) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_symm h))) hx
  have hxy : R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω (R.bound x) k))) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects h
      (R.eqv_refl _)) (R.add_neg_eqv y))) R.abs_zero_eqv)) (R.ofQ_le (invSucc_nonneg _))
  exact R.le_trans (hU _ k x y hx hy hxy) (R.le_of_eqv (RE.eqv []
    (e1 := .const (invSucc k)) (e2 := .add (.const 0) (.const (ofInt ((1 : Nat) : Int) * invSucc k)))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))

/-- A piece `τ ↦ f(a + τ)` on `[0, 1]` is uniformly continuous. -/
theorem pc_uc {f : R → Cx} {ω : Nat → Nat → Nat} (hU : LocUC f ω) {a : R} {A : Nat}
    (ha : ∀ τ, R.Le (R.abs (a + R.clampQ 0 1 τ)) (R.ofQ (mq A))) :
    UCI (fun τ => f (a + R.clampQ 0 1 τ)) 1 (ω A) := fun k x y _ _ h =>
  hU A k _ _ (ha x) (ha y) (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv
    [a, R.clampQ 0 1 x, R.clampQ 0 1 y]
    (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2))))
    (e2 := .add (.var 1) (.neg (.var 2))) fun v => by qring)))
    (R.le_trans (R.abs_clampQ_sub _ _ x y) h))

/-- **The `n`-th piece** `∫_n^{n+1} f`. -/
def hpiece (f : R → Cx) {ω : Nat → Nat → Nat} (hU : LocUC f ω) (n : Nat) : Cx :=
  intI (fun τ => f (R.ofQ (mq n) + R.clampQ 0 1 τ)) (pc_uc hU (argR_abs n)) q_abs0 q_abs1

theorem hpiece_bound {f : R → Cx} {ω : Nat → Nat → Nat} (hU : LocUC f ω) {K : Nat}
    (hD : RDecay f K) : DBound (hpiece f hU) (2 * K) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ n)
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => hD n _ (argR_ge n τ))
    (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

/-- **`∫_0^∞ f`.** -/
def HInt (f : R → Cx) {ω : Nat → Nat → Nat} (hU : LocUC f ω) {K : Nat} (hD : RDecay f K) : Cx :=
  dLim (hpiece f hU) (hpiece_bound hU hD)

theorem HInt_congr {f g : R → Cx} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC f ω)
    (hD : RDecay f K) (hU' : LocUC g ω') (hD' : RDecay g K') (h : ∀ u, Eqv (f u) (g u)) :
    Eqv (HInt f hU hD) (HInt g hU' hD') :=
  dLim_congr _ _ fun _ => intI_congr _ _ _ _ _ _ fun _ => h _

theorem HInt_add {f g : R → Cx} {ω ω' ω'' : Nat → Nat → Nat} {K K' K'' : Nat} (hU : LocUC f ω)
    (hD : RDecay f K) (hU' : LocUC g ω') (hD' : RDecay g K')
    (hU'' : LocUC (fun u => f u + g u) ω'') (hD'' : RDecay (fun u => f u + g u) K'') :
    Eqv (HInt (fun u => f u + g u) hU'' hD'') (HInt f hU hD + HInt g hU' hD') :=
  eqv_trans (dLim_congr (hpiece_bound hU'' hD'')
    (DBound_add (hpiece_bound hU hD) (hpiece_bound hU' hD')) fun n =>
      intI_add (pc_uc hU (argR_abs n)) (pc_uc hU' (argR_abs n)) (pc_uc hU'' (argR_abs n))
        q_abs0 q_abs1) (dLim_add _ _ _)

theorem HInt_cmul (c : Cx) {f : R → Cx} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC f ω)
    (hD : RDecay f K) (hU' : LocUC (fun u => c * f u) ω') (hD' : RDecay (fun u => c * f u) K') :
    Eqv (HInt (fun u => c * f u) hU' hD') (c * HInt f hU hD) :=
  eqv_trans (dLim_congr (hpiece_bound hU' hD') (DBound_cmul c (hpiece_bound hU hD)) fun n =>
    intI_cmul c (pc_uc hU (argR_abs n)) (pc_uc hU' (argR_abs n)) q_abs0 q_abs1)
    (dLim_cmul c _ _)

end Cx

/-! ## Endpoints up to equality -/

theorem step_eqv {a b a' b' : Q} (ha : Q.Eqv a a') (hb : Q.Eqv b b') (N : Nat) :
    Q.Eqv (R.step a b N) (R.step a' b' N) := by
  unfold R.step; exact Q.mul_respects (Q.add_respects hb (Q.neg_respects ha)) (Q.eqv_refl _)

theorem pt_eqv {a b a' b' : Q} (ha : Q.Eqv a a') (hb : Q.Eqv b b') (N i : Nat) :
    Q.Eqv (R.pt a b N i) (R.pt a' b' N i) := by
  unfold R.pt; exact Q.add_respects ha (Q.mul_respects (Q.eqv_refl _) (step_eqv ha hb N))

/-- **The integral only depends on the endpoints up to equality.** -/
theorem R.integral_endpoints {f : R → R} {M M' : Nat} {ω ω' : Nat → Nat} (hf : R.UCOn f M ω)
    (hf' : R.UCOn f M' ω') (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y)) {a b a' b' : Q}
    (eA : Q.Eqv a a') (eB : Q.Eqv b b') (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    (ha' : Q.Le (Q.abs a') (mq M')) (hb' : Q.Le (Q.abs b') (mq M')) :
    R.Eqv (R.integral hf ha hb) (R.integral hf' ha' hb') := by
  refine R.integral_unique (R.integral_spec hf ha hb) (δ2 := fun k => ω' (2 * k + 1)) ?_
  intro k N hm
  have hs := step_eqv eA eB N
  have sp := R.integral_spec hf' ha' hb' k N (Q.le_of_eqv_of_le (Q.abs_respects hs) hm)
  have hRS : R.Eqv (R.RS f a' b' N) (R.RS f a b N) :=
    R.sumR_congr fun i _ => R.mul_respects (hfe _ _ (R.ofQ_eqv (Q.eqv_symm (pt_eqv eA eB N i))))
      (R.ofQ_eqv (Q.eqv_symm hs))
  refine R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects
    (R.eqv_symm hRS)))) (R.le_trans sp (R.ofQ_le (Q.le_of_eqv (Q.mul_respects (Q.eqv_refl _)
      (Q.abs_respects (Q.add_respects (Q.eqv_symm eB) (Q.neg_respects (Q.eqv_symm eA))))))))

namespace Cx

theorem intI_endpoints {g : R → Cx} {M M' : Nat} {ω ω' : Nat → Nat} (hg : UCI g M ω)
    (hg' : UCI g M' ω') (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y)) {a b a' b' : Q}
    (eA : Q.Eqv a a') (eB : Q.Eqv b b') (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    (ha' : Q.Le (Q.abs a') (mq M')) (hb' : Q.Le (Q.abs b') (mq M')) :
    Eqv (intI g hg ha hb) (intI g hg' ha' hb') :=
  ⟨R.integral_endpoints (reUCI hg) (reUCI hg') (fun x y h => (hge x y h).1) eA eB ha hb ha' hb',
   R.integral_endpoints (imUCI hg) (imUCI hg') (fun x y h => (hge x y h).2) eA eB ha hb ha' hb'⟩

end Cx

end TDLean.Constructive
