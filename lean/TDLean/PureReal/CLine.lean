/-
  TDLean.PureReal.CLine -- **H34: integrals over a half-line, with no axioms at all** (the parts of
  `TDLean.Constructive.CxLine` the RH chain uses).

  `∫_0^∞ f = Σₙ ∫_n^{n+1} f` (`C.HInt`), for `f` locally uniformly continuous (moduli `ω A` on `[−A, A]`, `C.LocUC`)
  with the decay `n1 (f u) ≤ K (n+1)^{−2}` for `u ≥ n` (`C.RDecay`): congruence and linearity. The series limits `dLim`
  are handled through one criterion (`C.dLim_eqv_of`); integrals only depend on their endpoints up to equality
  (`R.integral_endpoints`, `C.intI_endpoints`).

  Guards: `TDLean/Audit/PureRealWave72.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CSubst

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def dlim_algL : CE := (.add (.var 0) (.neg (.var 2)))
def dlim_algR : CE := (.add (.neg (.add (.var 1) (.neg (.var 0)))) (.add (.var 1) (.neg (.var 2))))

theorem dlim_alg (L D X : C) : Eqv (L + (-X)) ((-((D + (-L)))) + (D + (-X))) := by
  have e : Eqv (dlim_algL.toC [L, D, X]) (dlim_algR.toC [L, D, X]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def addsub4_algL : CE := (.add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
def addsub4_algR : CE := (.add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3))))

theorem addsub4_alg (A B Cc D : C) : Eqv ((A + B) + (-((Cc + D)))) ((A + (-Cc)) + (B + (-D))) := by
  have e : Eqv (addsub4_algL.toC [A, B, Cc, D]) (addsub4_algR.toC [A, B, Cc, D]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def dsucc_algL : CE := (.add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2))))
def dsucc_algR : CE := (.add (.var 1) (.neg (.var 2)))

theorem dsucc_alg (a D L : C) : Eqv ((a + D) + (-((a + L)))) (D + (-L)) := by
  have e : Eqv (dsucc_algL.toC [a, D, L]) (dsucc_algR.toC [a, D, L]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def swapL4_algL : CE := (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
def swapL4_algR : CE := (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3)))

theorem swapL4_alg (A B Cc D : C) : Eqv ((A + B) + (Cc + D)) ((A + Cc) + (B + D)) := by
  have e : Eqv (swapL4_algL.toC [A, B, Cc, D]) (swapL4_algR.toC [A, B, Cc, D]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def assocL3_algL : CE := (.add (.add (.var 0) (.var 1)) (.var 2))
def assocL3_algR : CE := (.add (.var 0) (.add (.var 1) (.var 2)))

theorem assocL3_alg (A B Cc : C) : Eqv ((A + B) + Cc) (A + (B + Cc)) := by
  have e : Eqv (assocL3_algL.toC [A, B, Cc]) (assocL3_algR.toC [A, B, Cc]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


/-! ### Limits of series -/

/-- **A criterion for the sum of a series**: partial sums eventually within `C/(k+1)` of `X`. -/
theorem dLim_eqv_of {f : Nat → C} {K j : Nat} (hf : DBound f K j) {X : C} {Cn : Nat} (φ : Nat → Nat)
    (h : ∀ k N, φ k ≤ N → R.Le (n1 (dsum f N + -X)) (R.ofQ (qn Cn * invSucc k))) : Eqv (dLim f hf) X := by
  refine eqv_of_n1_sub (R.le_of_le_add_small (c := Cn + 2) fun k => ?_)
  have e := dLim_spec hf k (dμ K j k + φ k) (Nat.le_add_right _ _)
  have h2 := h k (dμ K j k + φ k) (Nat.le_add_left _ _)
  refine R.le_of_eqv_of_le (n1_respects (dlim_alg _ (dsum f (dμ K j k + φ k)) _))
    (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (n1_neg _) e) h2) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc k + invSucc k)) (.const (qn Cn * invSucc k)))
    (e2 := .add (.const 0) (.const (qn (Cn + 2) * invSucc k))) fun _ => by
      show Q.Eqv (invSucc k + invSucc k + qn Cn * invSucc k) (0 + qn (Cn + 2) * invSucc k)
      generalize invSucc k = i; pring

theorem dsum_add' (f g : Nat → C) : ∀ N, Eqv (dsum (fun n => f n + g n) N) (dsum f N + dsum g N)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (add_respects (dsum_add' f g N) (eqv_refl _)) (swapL4_alg _ _ _ _)

theorem dsum_cmul (c : C) (f : Nat → C) : ∀ N, Eqv (dsum (fun n => c * f n) N) (c * dsum f N)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (add_respects (dsum_cmul c f N) (eqv_refl _)) (cadd_alg _ _ _)

theorem dsum_succ (f : Nat → C) : ∀ N, Eqv (dsum f (N + 1)) (f 0 + dsum (fun n => f (n + 1)) N)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (add_respects (dsum_succ f N) (eqv_refl _)) (assocL3_alg _ _ _)

theorem two_k_eqv (k : Nat) : R.Eqv (R.ofQ (invSucc k + invSucc k)) (R.ofQ (qn 2 * invSucc k)) :=
  R.ofQ_eqv (by generalize invSucc k = i; pring)

theorem four_k_eqv (k : Nat) : R.Eqv (R.ofQ (invSucc k + invSucc k) + R.ofQ (invSucc k + invSucc k)) (R.ofQ (qn 4 * invSucc k)) :=
  R.eqv_trans R.ofQ_add (R.ofQ_eqv (by generalize invSucc k = i; pring))

/-- **Congruence of sums.** -/
theorem dLim_congr {f g : Nat → C} {K K' j j' : Nat} (hf : DBound f K j) (hg : DBound g K' j') (h : ∀ n, Eqv (f n) (g n)) :
    Eqv (dLim f hf) (dLim g hg) :=
  dLim_eqv_of hf (Cn := 2) (fun k => dμ K' j' k) fun k N hN =>
    R.le_of_eqv_of_le (n1_respects (add_respects (dsum_respects h N) (eqv_refl _))) (R.le_trans (dLim_spec hg k N hN) (R.le_of_eqv (two_k_eqv k)))

/-- **Sums add.** -/
theorem dLim_add {f g : Nat → C} {K K' K'' j j' j'' : Nat} (hf : DBound f K j) (hg : DBound g K' j')
    (hfg : DBound (fun n => f n + g n) K'' j'') : Eqv (dLim (fun n => f n + g n) hfg) (dLim f hf + dLim g hg) :=
  dLim_eqv_of hfg (Cn := 4) (fun k => dμ K j k + dμ K' j' k) fun k N hN =>
    R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects (dsum_add' f g N) (eqv_refl _)) (addsub4_alg _ _ _ _)))
      (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (dLim_spec hf k N (Nat.le_trans (Nat.le_add_right _ _) hN))
        (dLim_spec hg k N (Nat.le_trans (Nat.le_add_left _ _) hN))) (R.le_of_eqv (four_k_eqv k))))

/-- **Constants factor out of sums.** -/
theorem dLim_cmul (c : C) {f : Nat → C} {K K' j j' : Nat} (hf : DBound f K j) (hcf : DBound (fun n => c * f n) K' j') :
    Eqv (dLim (fun n => c * f n) hcf) (c * dLim f hf) :=
  dLim_eqv_of hcf (Cn := 2 * cxM c) (fun k => dμ K j k) fun k N hN =>
    R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects (dsum_cmul c f N) (eqv_refl _)) (cmsub_alg _ _ _)))
      (R.le_trans (n1_mul_le_of (n1_le_cxM c) (dLim_spec hf k N hN)) (R.le_of_eqv (R.ofQ_eqv (by
        generalize invSucc k = i; generalize cxM c = m; pring))))

/-- **Splitting off the first term**: `Σ fₙ = f₀ + Σ fₙ₊₁`. -/
theorem dLim_succ {f : Nat → C} {K K' j j' : Nat} (hf : DBound f K j) (hf' : DBound (fun n => f (n + 1)) K' j') :
    Eqv (dLim f hf) (f 0 + dLim (fun n => f (n + 1)) hf') :=
  dLim_eqv_of hf (Cn := 2) (fun k => dμ K' j' k + 1) fun k N hN => by
    cases N with
    | zero => exact absurd hN (Nat.not_succ_le_zero _)
    | succ M =>
      exact R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects (dsum_succ f M) (eqv_refl _)) (dsucc_alg _ _ _)))
        (R.le_trans (dLim_spec hf' k M (Nat.le_of_succ_le_succ hN)) (R.le_of_eqv (two_k_eqv k)))

theorem DBound_add {f g : Nat → C} {K K' j : Nat} (hf : DBound f K j) (hg : DBound g K' j) : DBound (fun n => f n + g n) (K + K') j :=
  fun n => R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (hf n) (hg n)) (R.le_of_eqv
    (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n] (e1 := .add (.mul (.const (qn K)) (.var 0)) (.mul (.const (qn K')) (.var 0)))
      (e2 := .mul (.const (qn (K + K'))) (.var 0)) fun v => by
        show Q.Eqv (qn K * v 0 + qn K' * v 0) (qn (K + K') * v 0)
        generalize v 0 = x; pring)))

theorem DBound_cmul (c : C) {f : Nat → C} {K j : Nat} (hf : DBound f K j) : DBound (fun n => c * f n) (cxM c * K) j :=
  fun n => R.le_trans (n1_mul_le_ofQ (n1_le_cxM c)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (hf n))
    (R.le_of_eqv (qmul_c _ _ _)))

/-! ### Half-line integrals -/

/-- **Local uniform continuity**: modulus `ω A` on `[−A, A]`. -/
def LocUC (f : R → C) (ω : Nat → Nat → Nat) : Prop :=
  ∀ A k x y, R.Le (R.abs x) (R.ofQ (qn A)) → R.Le (R.abs y) (R.ofQ (qn A)) →
    R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω A k))) → R.Le (n1 (f x + -f y)) (R.ofQ (invSucc k))

/-- **Decay on the right**: `n1 (f u) ≤ K (n+1)^{−2}` for `u ≥ n`. -/
def RDecay (f : R → C) (K : Nat) : Prop :=
  ∀ n u, R.Le (R.ofQ (qn n)) u → R.Le (n1 (f u)) (R.ofQ (qn K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n)

theorem R.self_sub_eqv (y : R) : R.Eqv (y + -y) (R.ofQ 0) :=
  RE.eqv [y] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by
    show Q.Eqv (v 0 + -v 0) 0
    generalize v 0 = x; pring

theorem locuc_respects {f : R → C} {ω : Nat → Nat → Nat} (hU : LocUC f ω) {x y : R} (h : R.Eqv x y) : Eqv (f x) (f y) := by
  refine eqv_of_n1_sub (R.le_of_le_add_small (c := 1) fun k => ?_)
  have hx := R.abs_le_bound x
  have hy : R.Le (R.abs y) (R.ofQ (qn (R.bound x))) := R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_symm h))) hx
  have hxy : R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω (R.bound x) k))) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects h (R.eqv_refl _)) (R.self_sub_eqv y)))
      R.abs_zero_eqv)) (R.ofQ_le (Q.invSucc_nonneg _))
  exact R.le_trans (hU _ k x y hx hy hxy) (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc k))
    (e2 := .add (.const 0) (.const (qn 1 * invSucc k))) fun _ => by
      show Q.Eqv (invSucc k) (0 + qn 1 * invSucc k)
      generalize invSucc k = i; pring))

/-- A piece `τ ↦ f(a + τ)` on `[0, 1]` is uniformly continuous. -/
theorem pc_uc {f : R → C} {ω : Nat → Nat → Nat} (hU : LocUC f ω) {a : R} {A : Nat}
    (ha : ∀ τ, R.Le (R.abs (a + R.clampQ 0 1 τ)) (R.ofQ (qn A))) : UCI (fun τ => f (a + R.clampQ 0 1 τ)) 1 (ω A) := fun k x y _ _ h =>
  hU A k _ _ (ha x) (ha y) (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [a, R.clampQ 0 1 x, R.clampQ 0 1 y]
    (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2)))) (e2 := .add (.var 1) (.neg (.var 2))) fun v => by
      show Q.Eqv (v 0 + v 1 + -(v 0 + v 2)) (v 1 + -v 2)
      generalize v 0 = p; generalize v 1 = q; generalize v 2 = r; pring))) (R.le_trans (R.clampQ_lip _ _ x y) h))

/-- **The `n`-th piece** `∫_n^{n+1} f`. -/
def hpiece (f : R → C) {ω : Nat → Nat → Nat} (hU : LocUC f ω) (n : Nat) : C :=
  intI (fun τ => f (R.ofQ (qn n) + R.clampQ 0 1 τ)) (pc_uc hU (argR_abs n)) q_abs0 q_abs1

theorem hpiece_bound {f : R → C} {ω : Nat → Nat → Nat} (hU : LocUC f ω) {K : Nat} (hD : RDecay f K) : DBound (hpiece f hU) (2 * K) 0 := by
  intro n
  have hC : R.Le (R.ofQ 0) (R.ofQ (qn K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.rpow_nonneg _ n)
  exact R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => hD n _ (argR_ge n τ)) (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

/-- **`∫_0^∞ f`.** -/
def HInt (f : R → C) {ω : Nat → Nat → Nat} (hU : LocUC f ω) {K : Nat} (hD : RDecay f K) : C :=
  dLim (hpiece f hU) (hpiece_bound hU hD)

theorem HInt_congr {f g : R → C} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC f ω) (hD : RDecay f K) (hU' : LocUC g ω')
    (hD' : RDecay g K') (h : ∀ u, Eqv (f u) (g u)) : Eqv (HInt f hU hD) (HInt g hU' hD') :=
  dLim_congr _ _ fun _ => intI_congr _ _ _ _ _ _ fun _ => h _

theorem HInt_add {f g : R → C} {ω ω' ω'' : Nat → Nat → Nat} {K K' K'' : Nat} (hU : LocUC f ω) (hD : RDecay f K) (hU' : LocUC g ω')
    (hD' : RDecay g K') (hU'' : LocUC (fun u => f u + g u) ω'') (hD'' : RDecay (fun u => f u + g u) K'') :
    Eqv (HInt (fun u => f u + g u) hU'' hD'') (HInt f hU hD + HInt g hU' hD') :=
  eqv_trans (dLim_congr (hpiece_bound hU'' hD'') (DBound_add (hpiece_bound hU hD) (hpiece_bound hU' hD')) fun n =>
    intI_add (pc_uc hU (argR_abs n)) (pc_uc hU' (argR_abs n)) (pc_uc hU'' (argR_abs n)) q_abs0 q_abs1) (dLim_add _ _ _)

theorem HInt_cmul (c : C) {f : R → C} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC f ω) (hD : RDecay f K)
    (hU' : LocUC (fun u => c * f u) ω') (hD' : RDecay (fun u => c * f u) K') : Eqv (HInt (fun u => c * f u) hU' hD') (c * HInt f hU hD) :=
  eqv_trans (dLim_congr (hpiece_bound hU' hD') (DBound_cmul c (hpiece_bound hU hD)) fun n =>
    intI_cmul c (pc_uc hU (argR_abs n)) (pc_uc hU' (argR_abs n)) q_abs0 q_abs1) (dLim_cmul c _ _)

end C

/-! ### Endpoints up to equality -/

theorem step_eqv {a b a' b' : Q} (ha : Q.Eqv a a') (hb : Q.Eqv b b') (N : Nat) : Q.Eqv (R.step a b N) (R.step a' b' N) :=
  Q.mul_respects (Q.add_respects hb (Q.neg_respects ha)) (Q.eqv_refl' _)

theorem pt_eqv {a b a' b' : Q} (ha : Q.Eqv a a') (hb : Q.Eqv b b') (N i : Nat) : Q.Eqv (R.pt a b N i) (R.pt a' b' N i) :=
  Q.add_respects ha (Q.mul_respects (Q.eqv_refl' _) (step_eqv ha hb N))

/-- **The integral only depends on the endpoints up to equality.** -/
theorem R.integral_endpoints {f : R → R} {M M' : Nat} {ω ω' : Nat → Nat} (hf : R.UCOn f M ω) (hf' : R.UCOn f M' ω')
    (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y)) {a b a' b' : Q} (eA : Q.Eqv a a') (eB : Q.Eqv b b')
    (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) (ha' : Q.Le (Q.abs a') (qn M')) (hb' : Q.Le (Q.abs b') (qn M')) :
    R.Eqv (R.integral hf ha hb) (R.integral hf' ha' hb') := by
  refine R.integral_unique (R.integral_spec hf ha hb) (δ2 := fun k => ω' (2 * k + 1)) ?_
  intro k N hm
  have hs := step_eqv eA eB N
  have sp := R.integral_spec hf' ha' hb' k N (Q.le_of_eqv_of_le (Q.abs_respects hs) hm)
  have hRS : R.Eqv (R.RS f a' b' N) (R.RS f a b N) :=
    R.sumR_congr fun i _ => R.mul_respects (hfe _ _ (R.ofQ_eqv (Q.eqv_symm' (pt_eqv eA eB N i)))) (R.ofQ_eqv (Q.eqv_symm' hs))
  refine R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm hRS))))
    (R.le_trans sp (R.ofQ_le (Q.le_of_eqv (Q.mul_respects (Q.eqv_refl' _)
      (Q.abs_respects (Q.add_respects (Q.eqv_symm' eB) (Q.neg_respects (Q.eqv_symm' eA))))))))

namespace C

theorem intI_endpoints {g : R → C} {M M' : Nat} {ω ω' : Nat → Nat} (hg : UCI g M ω) (hg' : UCI g M' ω')
    (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y)) {a b a' b' : Q} (eA : Q.Eqv a a') (eB : Q.Eqv b b')
    (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) (ha' : Q.Le (Q.abs a') (qn M')) (hb' : Q.Le (Q.abs b') (qn M')) :
    Eqv (intI g hg ha hb) (intI g hg' ha' hb') :=
  ⟨R.integral_endpoints (reUCI hg) (reUCI hg') (fun x y h => (hge x y h).1) eA eB ha hb ha' hb',
   R.integral_endpoints (imUCI hg) (imUCI hg') (fun x y h => (hge x y h).2) eA eB ha hb ha' hb'⟩

end C

end TDLean.PureReal
