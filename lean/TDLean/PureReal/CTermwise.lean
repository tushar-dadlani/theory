/-
  TDLean.PureReal.CTermwise -- **H29: bounds of integrals with real bounds, and term-by-term differentiation of
  Dirichlet-type series, with no axioms at all** (the parts of `TDLean.Constructive.CxTailBound` and `CxTermwise` the RH
  chain uses).

  * **`|∫ₚ^q f| ≤ C |q − p|`** for `|f| ≤ C`, `C` real (`R.integral_abs_le_R`), so `n1 (∫ₐᵇ g) ≤ 2C|b − a|`
    (`C.intI_bound_R`); a bounded derivative along `[−1, 1]` gives uniform continuity (`C.uc_of_hasDerivR`).
  * For a series `Σ fₙ(s)` of `C.DBound` type with termwise derivatives and second-order remainders
    `≤ K₂ n1(h)² (n+1)^{−1−δ}`: **`(Σ fₙ)' = Σ fₙ'`** (`C.series_hasDeriv`, via `C.series_rem`).

  Guards: `TDLean/Audit/PureRealWave67.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRealPow
import TDLean.PureReal.CZetaCont

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

theorem Q.steps_eqv (N : Nat) (p q : Q) : Q.Eqv (qn (N + 1) * Q.abs (R.step p q N)) (Q.abs (q - p)) := by
  refine Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (abs_step p q N)) ?_
  generalize Q.abs (q - p) = A; pring

/-- `|u · s| = |u| · |s|` for a rational `s`. -/
theorem R.abs_mul_ofQ (u : R) (s : Q) : R.Eqv (R.abs (u * R.ofQ s)) (R.abs u * R.ofQ (Q.abs s)) :=
  RE.eqv [u] (e1 := .abs (.mul (.var 0) (.const s))) (e2 := .mul (.abs (.var 0)) (.const (Q.abs s))) fun v =>
    show Q.Eqv (Q.abs (v 0 * s)) (Q.abs (v 0) * Q.abs s) from Q.abs_mul _ _

/-- **`|∫ₚ^q f| ≤ C |q − p|`** for `|f| ≤ C`, `C` real. -/
theorem R.integral_abs_le_R {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω) {C : R}
    (_hC : R.Le (R.ofQ 0) C) (hB : ∀ y, R.Le (R.abs y) (R.ofQ (qn M)) → R.Le (R.abs (f y)) C) {p q : Q}
    (hp : Q.Le (Q.abs p) (qn M)) (hq : Q.Le (Q.abs q) (qn M)) :
    R.Le (R.abs (R.integral hf hp hq)) (C * R.ofQ (Q.abs (q - p))) :=
  R.le_of_le_add_small (c := 1) fun i => by
    have sp := R.integral_spec hf hp hq (Q.ceilQ (Q.abs (q - p)) * (i + 1))
      (Q.ceilQ (Q.abs (q - p)) * (ω (2 * (Q.ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1)) (mesh_le p q (Nat.le_succ _))
    generalize Q.ceilQ (Q.abs (q - p)) * (ω (2 * (Q.ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1) = N at sp
    have hRS : R.Le (R.abs (R.RS f p q N)) (C * R.ofQ (Q.abs (q - p))) := by
      refine R.le_trans (R.abs_sumR_le _ N) (R.le_trans (R.sumR_le (c := fun _ => C * R.ofQ (Q.abs (R.step p q N))) fun j hj => ?_)
        (R.le_of_eqv (R.eqv_trans (R.sumR_const_mul C _ N) (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (Q.steps_eqv N p q))))))
      exact R.le_of_eqv_of_le (R.abs_mul_ofQ _ _) (R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv
        (R.mul_le_mul_left (R.ofQ_le (Q.abs_nonneg _)) (hB _ (R.abs_ofQ_le (pt_le hp hq (Nat.le_succ_of_le hj))))) (R.mul_comm _ _)))
    have hc' := Q.abs_le_ceil (Q.abs (q - p))
    have ha' : Q.Le (Q.abs (q - p)) (qn (Q.ceilQ (Q.abs (q - p)))) :=
      Q.le_trans (Q.le_of_eqv (Q.eqv_symm' (Q.abs_of_nonneg (Q.abs_nonneg _)))) hc'
    have t : Q.Le (invSucc (Q.ceilQ (Q.abs (q - p)) * (i + 1)) * Q.abs (q - p)) (qn 1 * invSucc i) :=
      Q.le_trans (Q.mul_le_mul_left' (Q.invSucc_nonneg _) ha') (Q.le_trans (Q.le_of_eqv (Q.mul_comm _ _))
        (Q.le_trans (Q.ofNat_mul_invSucc_le (Nat.le_succ _)) (Q.le_of_eqv (by generalize invSucc i = u; pring))))
    generalize R.integral hf hp hq = I at sp ⊢
    generalize R.RS f p q N = S at sp hRS
    refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [I, S] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
      fun v => by
        show Q.Eqv (v 0) (v 0 + -v 1 + v 1)
        generalize v 0 = a; generalize v 1 = b; pring))
      (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans sp (R.ofQ_le t)) hRS) (R.le_of_eqv ?_)))
    exact RE.eqv [C * R.ofQ (Q.abs (q - p))] (e1 := .add (.const (qn 1 * invSucc i)) (.var 0))
      (e2 := .add (.var 0) (.const (qn 1 * invSucc i))) fun v => by
        show Q.Eqv (qn 1 * invSucc i + v 0) (v 0 + qn 1 * invSucc i)
        generalize v 0 = a; generalize invSucc i = u; pring

namespace C

def tsplit_algL : CE := (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3))))
def tsplit_algR : CE := (.add (.add (.add (.add (.add (.var 4) (.neg (.var 5))) (.neg (.mul (.var 6) (.var 3)))) (.neg (.add (.var 4) (.neg (.var 0))))) (.add (.var 5) (.neg (.var 1)))) (.mul (.add (.var 6) (.neg (.var 2))) (.var 3)))

theorem tsplit_alg (F1 F0 Fd h A1 A0 B : C) : Eqv ((F1 + (-F0)) + (-((Fd * h)))) (((((A1 + (-A0)) + (-((B * h)))) + (-((A1 + (-F1))))) + (A0 + (-F0))) + ((B + (-Fd)) * h)) := by
  have e : Eqv (tsplit_algL.toC [F1, F0, Fd, h, A1, A0, B]) (tsplit_algR.toC [F1, F0, Fd, h, A1, A0, B]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def tstep_algL : CE := (.add (.add (.add (.var 0) (.var 3)) (.neg (.add (.var 1) (.var 4)))) (.neg (.mul (.add (.var 2) (.var 5)) (.var 6))))
def tstep_algR : CE := (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 6)))) (.add (.add (.var 3) (.neg (.var 4))) (.neg (.mul (.var 5) (.var 6)))))

theorem tstep_alg (A1 A0 B a1 a0 b h : C) : Eqv (((A1 + a1) + (-((A0 + a0)))) + (-(((B + b) * h)))) (((A1 + (-A0)) + (-((B * h)))) + ((a1 + (-a0)) + (-((b * h))))) := by
  have e : Eqv (tstep_algL.toC [A1, A0, B, a1, a0, b, h]) (tstep_algR.toC [A1, A0, B, a1, a0, b, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


/-- **`n1 (∫ₐᵇ g) ≤ 2C|b − a|`** for `n1 g ≤ C`, `C` real. -/
theorem intI_bound_R {g : R → C} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) {a b : Q}
    (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) {Cr : R} (hC : R.Le (R.ofQ 0) Cr)
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (qn M)) → R.Le (n1 (g y)) Cr) :
    R.Le (n1 (intI g hg ha hb)) (Cr * R.ofQ (Q.abs (b - a)) + Cr * R.ofQ (Q.abs (b - a))) :=
  R.add_le_add (R.integral_abs_le_R (reUCI hg) hC (fun y hy => R.le_trans (abs_re_le _) (hB y hy)) ha hb)
    (R.integral_abs_le_R (imUCI hg) hC (fun y hy => R.le_trans (abs_im_le _) (hB y hy)) ha hb)

theorem norm_ofR_sub (a b : R) : R.Le (n1 (ofR a + -ofR b)) (R.abs (a + -b)) := by
  show R.Le (R.abs (a + -b) + R.abs (R.ofQ 0 + -R.ofQ 0)) _
  exact R.le_trans (R.add_le_add (R.le_refl _) (R.le_of_eqv (abs_self_sub 0))) (R.le_of_eqv (add_zero_r _))

theorem clamp01_abs (τ : R) : R.Le (R.abs (R.clampQ 0 1 τ)) (R.ofQ (qn 1)) :=
  R.abs_le_of_two (R.le_trans (R.ofQ_le (show Q.Le (-qn 1) 0 by decide)) (R.clampQ_lo 0 1 τ))
    (R.le_trans (R.clampQ_hi (by decide) τ) (R.ofQ_le (by decide)))

/-- **A bounded derivative along `[−1, 1]` gives uniform continuity.** -/
theorem uc_of_hasDerivR {G g : R → C} {ω : Nat → Nat} {B : Nat} (hG : HasDerivR G g ω)
    (hGe : ∀ {x y : R}, R.Eqv x y → Eqv (G x) (G y))
    (hb : ∀ t, R.Le (R.abs t) (R.ofQ (qn 1)) → R.Le (n1 (g t)) (R.ofQ (qn B))) :
    UCI G 1 (fun k => ω 0 + (B + 1) * (k + 1)) := by
  intro k x y hx hy hxy
  have hd : R.Le (R.abs (y + -x)) (R.ofQ (invSucc (ω 0 + (B + 1) * (k + 1)))) :=
    R.le_trans (R.le_of_eqv (R.abs_sub_comm' x y)) hxy
  have h1 : R.Le (R.abs (y + -x)) (R.ofQ (qn 1)) := R.le_trans hd (R.ofQ_le (Q.le_trans (Q.invSucc_le_one _) (by decide)))
  have d : R.Le (n1 (G (x + (y + -x)) + -G x + -(g x * ofR (y + -x)))) (R.ofQ (invSucc 0) * R.abs (y + -x)) :=
    hG 0 x (y + -x) hx h1 (R.le_trans hd (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _))))
  have d' : R.Le (n1 (G (x + (y + -x)) + -G x + -(g x * ofR (y + -x)))) (R.ofQ (invSucc 0) * n1 (ofR (y + -x))) :=
    R.le_trans d (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 0)) (R.le_of_eqv (R.eqv_symm (n1_ofR (y + -x)))))
  have dl0 : R.Le (n1 (G (x + (y + -x)) + -G x)) (R.ofQ (qn (B + 1)) * n1 (ofR (y + -x))) := diff_le_of_rem (hb x hx) d'
  have dl : R.Le (n1 (G (x + (y + -x)) + -G x)) (R.ofQ (qn (B + 1)) * R.abs (y + -x)) :=
    R.le_trans dl0 (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (n1_ofR _)))
  have ey : R.Eqv (x + (y + -x)) y := RE.eqv [x, y] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by
    show Q.Eqv (v 0 + (v 1 + -v 0)) (v 1)
    generalize v 0 = a; generalize v 1 = b; pring
  have hs := small_mul (S := B + 1) (W := k) (R.le_trans hd (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _))))
  have e2 : Eqv (G (x + (y + -x)) + -G x) (G y + -G x) := add_respects (hGe ey) (eqv_refl _)
  have f1 : R.Le (n1 (G y + -G x)) (R.ofQ (invSucc k)) := R.le_of_eqv_of_le (n1_respects (eqv_symm e2)) (R.le_trans dl hs)
  exact R.le_of_eqv_of_le (n1_sub_comm _ _) f1

/-! ### Term-by-term differentiation -/

/-- The limit of a Dirichlet-type series. -/
def dLim (f : Nat → C) {K j : Nat} (hf : DBound f K j) : C := (dSeq f K j hf).lim

theorem dLim_spec {f : Nat → C} {K j : Nat} (hf : DBound f K j) (k N : Nat) (hN : dμ K j k ≤ N) :
    R.Le (n1 (dsum f N + -dLim f hf)) (R.ofQ (invSucc k + invSucc k)) :=
  (dSeq f K j hf).lim_spec k N hN

theorem rpow_zero_eqv (x : R) : R.Eqv (R.rpowNeg x 0) (R.ofQ 1) :=
  R.eqv_trans (R.exp_respects (R.eqv_trans (R.neg_respects (R.mul_respects (R.eqv_refl x) R.lnat_zero))
    (RE.eqv [x] (e1 := .neg (.mul (.var 0) (.const 0))) (e2 := .const 0) fun v => by
      show Q.Eqv (-(v 0 * 0)) 0
      generalize v 0 = a; pring))) R.exp_zero

/-- **`n1 (Σ_{n ≤ N} gₙ) ≤ c(1 + (j+1)(1 − (N+1)^{−δ}))`** for `n1 gₙ ≤ c (n+1)^{−1−δ}`, `c ≥ 0`. -/
theorem dsum_le_real {g : Nat → C} {c : R} {j : Nat} (hc : R.Le (R.ofQ 0) c)
    (hg : ∀ n, R.Le (n1 (g n)) (c * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n)) :
    ∀ N, R.Le (n1 (dsum g N)) (c * (R.ofQ 1 + R.ofQ (qn (j + 1)) * (R.ofQ 1 + -R.rpowNeg (R.ofQ (invSucc j)) N)))
  | 0 => R.le_trans (hg 0) (R.mul_le_mul_left hc (R.le_of_eqv (R.eqv_trans (rpow_zero_eqv _) (R.eqv_symm (R.eqv_trans
      (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (R.neg_respects (rpow_zero_eqv _)))))
      (RE.eqv [] (e1 := .add (.const 1) (.mul (.const (qn (j + 1))) (.add (.const 1) (.neg (.const 1))))) (e2 := .const 1) fun _ => by
        show Q.Eqv (1 + qn (j + 1) * (1 + -1)) 1
        pring))))))
  | N + 1 => by
    have ih := dsum_le_real hc hg N
    have ht := R.rpow_tele' j N
    refine R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add ih (R.le_trans (hg (N + 1)) (R.mul_le_mul_left hc ht))) (R.le_of_eqv ?_))
    exact RE.eqv [c, R.rpowNeg (R.ofQ (invSucc j)) N, R.rpowNeg (R.ofQ (invSucc j)) (N + 1)]
      (e1 := .add (.mul (.var 0) (.add (.const 1) (.mul (.const (qn (j + 1))) (.add (.const 1) (.neg (.var 1))))))
        (.mul (.var 0) (.mul (.const (qn (j + 1))) (.add (.var 1) (.neg (.var 2))))))
      (e2 := .mul (.var 0) (.add (.const 1) (.mul (.const (qn (j + 1))) (.add (.const 1) (.neg (.var 2)))))) fun v => by
        show Q.Eqv (v 0 * (1 + qn (j + 1) * (1 + -v 1)) + v 0 * (qn (j + 1) * (v 1 + -v 2))) (v 0 * (1 + qn (j + 1) * (1 + -v 2)))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; generalize qn (j + 1) = e; pring

theorem dsum_le_real' {g : Nat → C} {c : R} {j : Nat} (hc : R.Le (R.ofQ 0) c)
    (hg : ∀ n, R.Le (n1 (g n)) (c * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n)) (N : Nat) :
    R.Le (n1 (dsum g N)) (c * R.ofQ (qn (j + 2))) := by
  refine R.le_trans (dsum_le_real hc hg N) (R.mul_le_mul_left hc ?_)
  have hr := R.rpow_nonneg (R.ofQ (invSucc j)) N
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hr)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 0)))
      (e2 := .const 1) fun _ => show Q.Eqv (1 + -0) 1 by decide)))))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.mul (.const (qn (j + 1))) (.const 1))) (e2 := .const (qn (j + 2))) fun _ => by
      show Q.Eqv (1 + qn (j + 1) * 1) (qn (j + 2))
      pring))

theorem dsum_trem (g1 g0 g' : Nat → C) (h : C) :
    ∀ N, Eqv (dsum g1 N + -dsum g0 N + -(dsum g' N * h)) (dsum (fun n => g1 n + -g0 n + -(g' n * h)) N)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (tstep_alg _ _ _ _ _ _ _) (add_respects (dsum_trem g1 g0 g' h N) (eqv_refl _))

section
variable {D : C → Prop} (f f' : Nat → C → C) {K K' K2 j m : Nat}
  (hf : ∀ s, D s → DBound (fun n => f n s) K j) (hf' : ∀ s, D s → DBound (fun n => f' n s) K' j)
  (hrem : ∀ n s h, D s → D (s + h) → R.Le (n1 h) (R.ofQ (invSucc m)) →
    R.Le (n1 (f n (s + h) + -f n s + -(f' n s * h))) ((n1 h * n1 h * R.ofQ (qn K2)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n))

/-- The sum `Σ fₙ(s)`. -/
def sF (s : C) (hs : D s) : C := dLim (fun n => f n s) (hf s hs)

/-- The termwise derivative `Σ fₙ'(s)`. -/
def sF' (s : C) (hs : D s) : C := dLim (fun n => f' n s) (hf' s hs)

include hrem in
/-- **The second-order remainder of a series**: `≤ K₂ (j+2) n1(h)²` for `n1 h ≤ 1/(m+1)`. -/
theorem series_rem {s h : C} (hs : D s) (hsh : D (s + h)) (hh : R.Le (n1 h) (R.ofQ (invSucc m))) :
    R.Le (n1 (sF f hf (s + h) hsh + -sF f hf s hs + -(sF' f' hf' s hs * h))) ((n1 h * n1 h * R.ofQ (qn K2)) * R.ofQ (qn (j + 2))) := by
  have hc : R.Le (R.ofQ 0) (n1 h * n1 h * R.ofQ (qn K2)) :=
    R.mul_nonneg (R.mul_nonneg (n1_nonneg _) (n1_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _))
  refine R.le_of_le_add_small (c := 6) fun k => ?_
  obtain ⟨N, hN⟩ : ∃ N, N = dμ K j k + dμ K' j k := ⟨_, rfl⟩
  have e1 := dLim_spec (hf (s + h) hsh) k N (hN ▸ Nat.le_add_right _ _)
  have e0 := dLim_spec (hf s hs) k N (hN ▸ Nat.le_add_right _ _)
  have ed := dLim_spec (hf' s hs) k N (hN ▸ Nat.le_add_left _ _)
  have hr := dsum_le_real' hc (fun n => hrem n s h hs hsh hh) N
  have hA : R.Le (n1 (dsum (fun n => f n (s + h)) N + -dsum (fun n => f n s) N + -(dsum (fun n => f' n s) N * h)))
      ((n1 h * n1 h * R.ofQ (qn K2)) * R.ofQ (qn (j + 2))) := R.le_of_eqv_of_le (n1_respects (dsum_trem _ _ _ h N)) hr
  have hB : R.Le (n1 ((dsum (fun n => f' n s) N + -sF' f' hf' s hs) * h)) (R.ofQ (invSucc k + invSucc k) * R.ofQ 1) :=
    R.le_trans (n1_mul_le _ _) (rmul_le2 ed (R.le_trans hh (R.ofQ_le (Q.invSucc_le_one _)))
      (R.ofQ_le (Q.add_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))) (n1_nonneg _))
  refine R.le_of_eqv_of_le (n1_respects (tsplit_alg _ _ _ _ (dsum (fun n => f n (s + h)) N) (dsum (fun n => f n s) N) (dsum (fun n => f' n s) N)))
    (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_trans (n1_add_le _ _)
      (R.add_le_add hA (R.le_of_eqv_of_le (n1_neg _) e1))) e0)) hB) (R.le_of_eqv ?_)))
  exact RE.eqv [(n1 h * n1 h * R.ofQ (qn K2)) * R.ofQ (qn (j + 2))]
    (e1 := .add (.add (.add (.var 0) (.const (invSucc k + invSucc k))) (.const (invSucc k + invSucc k))) (.mul (.const (invSucc k + invSucc k)) (.const 1)))
    (e2 := .add (.var 0) (.const (qn 6 * invSucc k))) fun v => by
      show Q.Eqv (v 0 + (invSucc k + invSucc k) + (invSucc k + invSucc k) + (invSucc k + invSucc k) * 1) (v 0 + qn 6 * invSucc k)
      generalize v 0 = x; generalize invSucc k = i; pring

include hrem in
/-- **Term-by-term differentiation**: `(Σ fₙ)' = Σ fₙ'` on `D`, modulus `K₂(j+2)(k+1) + m`. -/
theorem series_hasDeriv :
    HasDerivOnD D (fun s hs => sF f hf s hs) (fun s hs => sF' f' hf' s hs) (fun k => K2 * (j + 2) * (k + 1) + m) := by
  intro k s h hs hsh hh'
  have hn := n1_nonneg h
  have hh1 : R.Le (n1 h) (R.ofQ (invSucc m)) := R.le_trans hh' (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _)))
  have hh : R.Le (n1 h) (R.ofQ (invSucc (K2 * (j + 2) * (k + 1)))) := R.le_trans hh' (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _)))
  have r := series_rem f f' hf hf' hrem hs hsh hh1
  refine R.le_trans r ?_
  have hq : R.Le (R.ofQ (qn (K2 * (j + 2))) * n1 h) (R.ofQ (invSucc k)) := small_mul hh
  refine R.le_trans (R.le_of_eqv (RE.eqv [n1 h] (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (qn K2))) (.const (qn (j + 2))))
    (e2 := .mul (.mul (.const (qn (K2 * (j + 2)))) (.var 0)) (.var 0)) fun v => by
      show Q.Eqv (v 0 * v 0 * qn K2 * qn (j + 2)) (qn (K2 * (j + 2)) * v 0 * v 0)
      generalize v 0 = x; pring)) ?_
  exact R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.mul_le_mul_left hn hq) (R.mul_comm _ _))

end

end C

end TDLean.PureReal
