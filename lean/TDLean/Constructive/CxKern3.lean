/-
  TDLean.Constructive.CxKern3 -- **P3d (Selberg): the whole mollified kernel**.

  For real weights `c_{ab}` and real shifts `θ_{ab}` (`|θ| ≤ R_b`), `a, b ≤ N`:
  `F(t) = Σ_{a,b} c_{ab} e^{itθ_{ab}/2}·∫_{−(U+1)}^{U+1} H(s + iy)e^{its/2} ds` is within `Σ|c_{ab}|·ε` of
  **`F_K(t) = ∫_{−S}^{S} K(x)e^{itx/2} dx`, `K(x) = Σ_{a,b} c_{ab} H(x − θ_{ab} + iy)`** (`sum_id`): a single function `K`
  carries all the pairs, as Plancherel needs.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxKern2
import TDLean.Core.Ring
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **A finite sum needs moduli only for its own terms.** -/
theorem uci_dsum_le {F : Nat → R → Cx} {M : Nat} {ω : Nat → Nat → Nat} :
    ∀ N, (∀ k, k ≤ N → UCI (F k) M (ω k)) → UCI (fun t => dsum (fun k => F k t) N) M (ωDS ω N)
  | 0, hF => hF 0 (Nat.le_refl _)
  | N + 1, hF => uci_add (uci_dsum_le N fun k hk => hF k (by omega)) (hF (N + 1) (Nat.le_refl _))

section Sum
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {ωH : Nat → Nat}
  (hH : HasDerivOnD (sBox A y0) (fun u _ => HT A hy0 hcos u) (fun u _ => HT' A hy0 hcos u) ωH)
  {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)
  (yq : Q) (hyq : Q.Le (Q.abs yq) y1) (c θ : Nat → Nat → R) (N : Nat)

/-- **The kernel** `K(x) = Σ_{a,b ≤ N} c_{ab} H(x − θ_{ab} + iy)`. -/
abbrev Kmol (x : R) : Cx := dsum (fun a => dsum (fun b => ofR (c a b) * Hline A hy0 hcos yq (θ a b) x) N) N

/-- The `F_K` integrand as a double sum of pair integrands. -/
abbrev Fsum (t x : R) : Cx := dsum (fun a => dsum (fun b => ofR (c a b) * Fpair A hy0 hcos yq (θ a b) t x) N) N

theorem Fsum_eq (t x : R) : Eqv (Fsum A hy0 hcos yq c θ N t x) (Kmol A hy0 hcos yq c θ N x * phH t x) := by
  refine eqv_trans (dsum_congr_le N fun a _ => dsum_congr_le N fun b _ => eqv_symm (mul_assoc _ _ _)) ?_
  exact eqv_trans (dsum_congr_le N fun a _ => dsum_mulr _ _ N) (dsum_mulr _ _ N)

/-- The modulus of the `F_K` integrand. -/
abbrev ωFs (A C0 : Nat) (ωH : Nat → Nat) (c : Nat → Nat → R) (N M T : Nat) : Nat → Nat :=
  ωDS (fun a => ωDS (fun b m' => ωFp A C0 ωH M T (cxM (ofR (c a b)) * (m' + 1))) N) N

include hy hH hm hA hy1 hyq in
theorem Fsum_uci {Rb M : Nat} (hθ : ∀ a b, R.Le (R.abs (θ a b)) (R.ofQ (mq Rb))) (hM : M + Rb ≤ A') (t : R) {T : Nat}
    (hT : R.Le (R.abs t) (R.ofQ (mq T))) : UCI (Fsum A hy0 hcos yq c θ N t) M (ωFs A C0 ωH c N M T) :=
  uci_dsum (fun a => uci_dsum (fun b => uci_cmul (ofR (c a b))
    (Fpair_uci A hy0 hcos hy hH hm hA hy1 yq hyq (θ a b) (hθ a b) hM t hT)) N) N

include hy hH hm hA hy1 hyq in
/-- `Fsum_uci` with the shifts bounded only for `a, b ≤ N`. -/
theorem Fsum_uci_r {Rb M : Nat} (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θ a b)) (R.ofQ (mq Rb))) (hM : M + Rb ≤ A') (t : R)
    {T : Nat} (hT : R.Le (R.abs t) (R.ofQ (mq T))) : UCI (Fsum A hy0 hcos yq c θ N t) M (ωFs A C0 ωH c N M T) :=
  uci_dsum_le N fun a _ => uci_dsum_le N fun b hb => uci_cmul (ofR (c a b))
    (Fpair_uci A hy0 hcos hy hH hm hA hy1 yq hyq (θ a b) (hθ a b (by assumption) hb) hM t hT)

/-- The total pair error `Σ_{a,b}|c_{ab}|·ε`. -/
abbrev epsSum (A C0 U D Rb : Nat) (c : Nat → Nat → R) (N : Nat) : R :=
  R.sumR (fun a => R.sumR (fun b => R.abs (c a b) * epsPair A C0 U D Rb) N) N

include hy hH hm hA hy1 hyq in
/-- **`F(t) ≈ F_K(t)`**: `‖Σ c_{ab}e^{itθ_{ab}/2}·Top(t) − ∫_{−S}^{S} Σ c_{ab}H(x−θ_{ab}+iy)e^{itx/2}dx‖ ≤ Σ|c_{ab}|ε`. -/
theorem sum_id {Rb : Nat} (hθ : ∀ a b, R.Le (R.abs (θ a b)) (R.ofQ (mq Rb))) (t : R) {T : Nat} (hT : R.Le (R.abs t) (R.ofQ (mq T)))
    {U D : Nat} (hD1 : 1 ≤ D) (hSR : 2 * Rb + 1 < U + 1 + D) (hSA : (U + 1 + D) + Rb + 1 + Rb ≤ A')
    {M' : Nat} {ω1 : Nat → Nat} (h1 : UCI (Kf A hy0 hcos U yq t) M' ω1)
    (ha : Q.Le (Q.abs (-(mq (U + 1)))) (mq M')) (hb : Q.Le (Q.abs (mq (U + 1))) (mq M')) :
    R.Le (norm (dsum (fun a => dsum (fun b => ofR (c a b) * (phH t (θ a b) * intI (Kf A hy0 hcos U yq t) h1 ha hb)) N) N +
      -intI (Fsum A hy0 hcos yq c θ N t) (Fsum_uci A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ (show U + 1 + D + Rb ≤ A' by omega) t hT)
        (negmq_abs_le (U + 1 + D)) (mq_abs_le (U + 1 + D))))
      (epsSum A C0 U D Rb c N) := by
  iset S := U + 1 + D
  have hP : ∀ a b, UCI (Fpair A hy0 hcos yq (θ a b) t) S (ωFp A C0 ωH S T) := fun a b =>
    Fpair_uci A hy0 hcos hy hH hm hA hy1 yq hyq (θ a b) (hθ a b) (show S + Rb ≤ A' by omega) t hT
  have hcP : ∀ a b, UCI (fun x => ofR (c a b) * Fpair A hy0 hcos yq (θ a b) t x) S
      (fun m' => ωFp A C0 ωH S T (cxM (ofR (c a b)) * (m' + 1))) := fun a b => uci_cmul _ (hP a b)
  have hrow : ∀ a, UCI (fun x => dsum (fun b => ofR (c a b) * Fpair A hy0 hcos yq (θ a b) t x) N) S
      (ωDS (fun b m' => ωFp A C0 ωH S T (cxM (ofR (c a b)) * (m' + 1))) N) := fun a => uci_dsum (hcP a) N
  -- the integral of the double sum is the double sum of the integrals
  have hI : Eqv (intI (Fsum A hy0 hcos yq c θ N t) (Fsum_uci A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ (show S + Rb ≤ A' by omega) t hT)
        (negmq_abs_le S) (mq_abs_le S))
      (dsum (fun a => dsum (fun b => ofR (c a b) * intI (Fpair A hy0 hcos yq (θ a b) t) (hP a b) (negmq_abs_le S) (mq_abs_le S)) N) N) := by
    refine eqv_trans (intI_dsum hrow (negmq_abs_le S) (mq_abs_le S) N) (dsum_congr_le N fun a _ => ?_)
    refine eqv_trans (intI_dsum (hcP a) (negmq_abs_le S) (mq_abs_le S) N) (dsum_congr_le N fun b _ => ?_)
    exact intI_cmul _ (hP a b) (hcP a b) (negmq_abs_le S) (mq_abs_le S)
  -- termwise
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects hI))) ?_
  refine R.le_of_eqv_of_le (norm_respects (show Eqv _ (dsum (fun a => dsum (fun b => ofR (c a b) * (phH t (θ a b) *
      intI (Kf A hy0 hcos U yq t) h1 ha hb + -intI (Fpair A hy0 hcos yq (θ a b) t) (hP a b) (negmq_abs_le S) (mq_abs_le S))) N) N) from ?_))
    (R.le_trans (norm_dsum_le _ N) (R.sumR_le fun a _ => R.le_trans (norm_dsum_le _ N) (R.sumR_le fun b _ =>
      R.le_trans (R.le_of_eqv (norm_ofR_mul _ _)) (R.mul_le_mul_left' (R.abs_nonneg _)
        (pair_id A hy0 hcos hy hH hm hA hy1 yq hyq (θ a b) (hθ a b) t hT hD1 hSR hSA h1 ha hb)))))
  -- the algebra of finite sums
  have dsub : ∀ (f g : Nat → Cx) (n : Nat), Eqv (dsum f n + -dsum g n) (dsum (fun i => f i + -g i) n) := by
    intro f g n
    induction n with
    | zero => exact eqv_refl _
    | succ k ih =>
      refine eqv_trans ?_ (add_respects ih (eqv_refl _))
      exact ⟨RE.eqv [(dsum f k).re, (f (k + 1)).re, (dsum g k).re, (g (k + 1)).re]
          (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
          (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) fun _ => by simp only [RE.ev]; qeqA,
        RE.eqv [(dsum f k).im, (f (k + 1)).im, (dsum g k).im, (g (k + 1)).im]
          (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
          (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) fun _ => by simp only [RE.ev]; qeqA⟩
  refine eqv_trans (dsub _ _ N) (dsum_congr_le N fun a _ => eqv_trans (dsub _ _ N) (dsum_congr_le N fun b _ => ?_))
  exact cmsub_alg _ _ _

end Sum

/-! ## Averaging over `[t, t + h]` -/

theorem phH_add1 (t v x : R) : Eqv (phH (t + v) x) (phH t x * phH v x) := by
  refine eqv_trans (exp_respects ?_) (exp_add _ _)
  exact ⟨RE.eqv [t, v, x] (e1 := .add (.mul (.const 0) (.var 2)) (.neg (.mul (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1))) (.const 0))))
      (e2 := .add (.add (.mul (.const 0) (.var 2)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const 0))))
        (.add (.mul (.const 0) (.var 2)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 1)) (.const 0))))) fun _ => by simp only [RE.ev]; qeq,
    RE.eqv [t, v, x] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1))) (.var 2)))
      (e2 := .add (.add (.mul (.const 0) (.const 0)) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 2)))
        (.add (.mul (.const 0) (.const 0)) (.mul (.mul (.const (invSucc 1)) (.var 1)) (.var 2)))) fun _ => by simp only [RE.ev]; qeq⟩

/-- `(v, x) ↦ e^{i(t+v)x/2}` is jointly uniformly continuous on `[−M, M]²`. -/
theorem uc2_phase_t (t : R) {T M : Nat} (hT : R.Le (R.abs t) (R.ofQ (mq T))) :
    UC2 (fun v x => phH (t + v) x) M (ωph (M + T)) := by
  intro k v v' x x' hv hv' hx hx' hvv hxx
  have b : ∀ w : R, R.Le (R.abs w) (R.ofQ (mq M)) → R.Le (R.abs (t + w)) (R.ofQ (mq (M + T))) := fun w hw =>
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hT hw) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (by
      unfold Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega))))
  have mM : ∀ w : R, R.Le (R.abs w) (R.ofQ (mq M)) → R.Le (R.abs w) (R.ofQ (mq (M + T))) := fun w hw =>
    R.le_trans hw (R.ofQ_le (by unfold Q.Le mq ofInt; push_cast; omega))
  refine uc2_phase (M + T) k _ _ _ _ (b v hv) (b v' hv') (mM x hx) (mM x' hx') ?_ hxx
  exact R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [t, v, v'] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2))))
    (e2 := .add (.var 1) (.neg (.var 2))) fun _ => by simp only [RE.ev]; qeqA))) hvv

/-- **The multiplier** `m_h(x) = ∫_0^h e^{ivx/2} dv` (with `x` clamped to `[−S, S]`). -/
abbrev mhS (S : Nat) (hq : Q) (hb : Q.Le (Q.abs hq) (mq S)) (x : R) : Cx :=
  intI (fun v => phH v (clM S x)) (uc2_t (uc2_phase S) x) (zero_abs_le S) hb

theorem mhS_uci (S : Nat) (hq : Q) (hb : Q.Le (Q.abs hq) (mq S)) : UCI (mhS S hq hb) S (fun k => ωph S (4 * (S + 1) * (k + 1))) :=
  PsiF_uci (uc2_phase S) (zero_abs_le S) hb

theorem mhS_bd (S : Nat) {hq : Q} (hb : Q.Le (Q.abs hq) (mq S)) (h0 : Q.Le 0 hq) (h1 : Q.Le hq 1) (x : R) :
    R.Le (norm (mhS S hq hb x)) (R.ofQ (mq 4)) := by
  refine R.le_trans (intI_bound _ _ _ (ofInt_nonneg 2) fun v _ => phH_norm v _) (R.ofQ_le ?_)
  have ha : Q.Le (Q.abs (hq - 0)) 1 := by
    have e : Q.Eqv (hq - 0) hq := by unfold Q.Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring
    exact Q.le_trans (Q.le_of_eqv (Q.eqv_trans (Q.abs_respects e) (Q.abs_of_nonneg h0))) h1
  have := Q.mul_le_mul_left' (ofInt_nonneg 2) ha
  refine Q.le_trans (Q.add_le_add this this) (Q.le_of_eqv ?_)
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast

theorem rabsdiff_le {x θ : R} {M Rb A' : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hθ : R.Le (R.abs θ) (R.ofQ (mq Rb)))
    (h : M + Rb ≤ A') : R.Le (R.abs (x + -θ)) (R.ofQ (mq A')) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx (R.le_of_eqv_of_le (R.abs_neg_eqv _) hθ))
    (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega))))

section Avg
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {ωH : Nat → Nat}
  (hH : HasDerivOnD (sBox A y0) (fun u _ => HT A hy0 hcos u) (fun u _ => HT' A hy0 hcos u) ωH)
  {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)
  (yq : Q) (hyq : Q.Le (Q.abs yq) y1) (c θ : Nat → Nat → R) (N : Nat) {Rb Cb : Nat}
  (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θ a b)) (R.ofQ (mq Rb))) (hcB : ∀ a b, R.Le (R.abs (c a b)) (R.ofQ (mq Cb)))

/-- The modulus of `K`. -/
abbrev ωK (A C0 : Nat) (ωH : Nat → Nat) (c : Nat → Nat → R) (N : Nat) : Nat → Nat :=
  ωDS (fun a => ωDS (fun b m' => ωHT A C0 ωH (cxM (ofR (c a b)) * (m' + 1))) N) N

include hy hH hm hA hy1 hyq hθ in
theorem Kmol_uci {M : Nat} (hM : M + Rb ≤ A') : UCI (Kmol A hy0 hcos yq c θ N) M (ωK A C0 ωH c N) :=
  uci_dsum_le N fun a ha => uci_dsum_le N fun b hb => uci_cmul (ofR (c a b))
    (Hline_uci A hy0 hcos hy hH hm hA hy1 yq hyq (θ a b) (hθ a b ha hb) hM)

include hy hm hA hy1 hyq hθ hcB in
/-- `‖K(x)‖ ≤ (N+1)²C_b K₂` on `[−M, M]`. -/
theorem Kmol_bd {M : Nat} (hM : M + Rb ≤ A') (x : R) (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Le (norm (Kmol A hy0 hcos yq c θ N x)) (R.ofQ (mq ((N + 1) * ((N + 1) * (Cb * bHT A C0))))) := by
  have hterm : ∀ a b, a ≤ N → b ≤ N → R.Le (norm (ofR (c a b) * Hline A hy0 hcos yq (θ a b) x)) (R.ofQ (mq (Cb * bHT A C0))) :=
      fun a b ha hb => by
    have hxb : R.Le (R.abs (x + -θ a b)) (R.ofQ (mq A')) := rabsdiff_le hx (hθ a b ha hb) hM
    refine R.le_trans (R.le_of_eqv (norm_ofR_mul _ _)) (R.le_trans (rmul_le2 (hcB a b) (HT_bd A hy0 hcos hy
      (line_box A hy hm hA hy1 yq hyq hxb)) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (mqmul_eqv Cb (bHT A C0))))
  refine R.le_trans (norm_dsum_le _ N) (R.le_trans (R.sumR_le fun a ha => R.le_trans (norm_dsum_le _ N)
    (R.le_trans (R.sumR_le fun b hb => hterm a b ha hb) (R.le_of_eqv (R.sumR_constR _ N)))) (R.le_trans (R.le_of_eqv (R.sumR_constR _ N))
      (R.le_of_eqv ?_)))
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (mqmul_eqv (N + 1) (Cb * bHT A C0))) (mqmul_eqv (N + 1) ((N + 1) * (Cb * bHT A C0)))

/-- A clamp makes a modulus valid on every interval. -/
theorem uci_of_clamp {f : R → Cx} {S : Nat} {ω : Nat → Nat} (hf : UCI f S ω) (M : Nat) : UCI (fun u => f (clM S u)) M ω :=
  fun k u u' _ _ h => hf k _ _ (clM_abs S u) (clM_abs S u') (R.le_trans (R.abs_clampQ_sub _ _ u u') h)

/-- `k(w) = K(w)·m_h(w)`. -/
abbrev kfun (S : Nat) (hq : Q) (hbS : Q.Le (Q.abs hq) (mq S)) (w : R) : Cx :=
  Kmol A hy0 hcos yq c θ N w * mhS S hq hbS w

include hy hH hm hA hy1 hyq hθ hcB in
theorem kfun_uci {S : Nat} (hS : S + Rb ≤ A') (hq : Q) (hbS : Q.Le (Q.abs hq) (mq S)) (h0 : Q.Le 0 hq) (h1 : Q.Le hq 1) :
    UCI (kfun A hy0 hcos yq c θ N S hq hbS) S
      (fun k => ωK A C0 ωH c N (4 * (2 * k + 1 + 1)) + ωph S (4 * (S + 1) * ((N + 1) * ((N + 1) * (Cb * bHT A C0)) * (2 * k + 1 + 1) + 1))) := by
  have h := uci_mul_loc (Kmol_uci A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hS) (mhS_uci S hq hbS)
    (B1 := (N + 1) * ((N + 1) * (Cb * bHT A C0))) (B2 := 4)
    (fun x hx => Kmol_bd A hy0 hcos hy hm hA hy1 yq hyq c θ N hθ hcB hS x hx) (fun x _ => mhS_bd S hbS h0 h1 x)
  exact h

/-- The clamped `k`, globally bounded. -/
abbrev kmol (S : Nat) (hq : Q) (hbS : Q.Le (Q.abs hq) (mq S)) (u : R) : Cx := kfun A hy0 hcos yq c θ N S hq hbS (clM S u)

include hy hm hA hy1 hyq hθ hcB in
theorem kmol_bd {S : Nat} (hS : S + Rb ≤ A') (hq : Q) (hbS : Q.Le (Q.abs hq) (mq S)) (h0 : Q.Le 0 hq) (h1 : Q.Le hq 1) (u : R) :
    R.Le (norm (kmol A hy0 hcos yq c θ N S hq hbS u)) (R.ofQ (mq ((N + 1) * ((N + 1) * (Cb * bHT A C0)) * 4))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (Kmol_bd A hy0 hcos hy hm hA hy1 yq hyq c θ N hθ hcB hS _ (clM_abs S u))
    (mhS_bd S hbS h0 h1 _) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (mqmul_eqv _ 4)))

theorem Kmol_resp {x x' : R} (e : R.Eqv x x') : Eqv (Kmol A hy0 hcos yq c θ N x) (Kmol A hy0 hcos yq c θ N x') := by
  have hl : ∀ θ' : R, Eqv (Hline A hy0 hcos yq θ' x) (Hline A hy0 hcos yq θ' x') := fun θ' =>
    HT_resp A hy0 hcos (show Eqv (⟨x + -θ', R.ofQ yq⟩ : Cx) ⟨x' + -θ', R.ofQ yq⟩ from ⟨R.add_respects e (R.eqv_refl _), R.eqv_refl _⟩)
  exact dsum_congr_le N fun a _ => dsum_congr_le N fun b _ => mul_respects (eqv_refl _) (hl (θ a b))

/-- The joint modulus of `(v, x) ↦ K(x)e^{i(t+v)x/2}`. -/
abbrev ωG (A C0 : Nat) (ωH : Nat → Nat) (c : Nat → Nat → R) (N Cb M T : Nat) : Nat → Nat :=
  fun k => ωK A C0 ωH c N (2 * (2 + 1) * (k + 1)) + ωph (M + T) (2 * ((N + 1) * ((N + 1) * (Cb * bHT A C0)) + 1) * (k + 1))

include hy hH hm hA hy1 hyq hθ hcB in
theorem G_uc2 {M : Nat} (hM : M + Rb ≤ A') (t : R) {T : Nat} (hT : R.Le (R.abs t) (R.ofQ (mq T))) :
    UC2 (fun v x => Kmol A hy0 hcos yq c θ N x * phH (t + v) x) M (ωG A C0 ωH c N Cb M T) := by
  have h := uc2_mul (uc2_of_s (Kmol_uci A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hM)) (uc2_phase_t t hT)
    (Bf := (N + 1) * ((N + 1) * (Cb * bHT A C0))) (Bg := 2)
    (fun _ x _ hx => Kmol_bd A hy0 hcos hy hm hA hy1 yq hyq c θ N hθ hcB hM x hx) (fun v x _ _ => phH_norm _ _)
  exact h

include hy hH hm hA hy1 hyq hθ hcB in
/-- **Averaging**: `∫_0^h F_K(t + v) dv = ∫_{−S}^{S} k(u)e^{iut/2} du`, `k = K·m_h` (Fubini). -/
theorem avg_eq {S M : Nat} (hS : S + Rb ≤ A') (hSM : S ≤ M) (hM : M + Rb ≤ A') (hq : Q) (hbS : Q.Le (Q.abs hq) (mq S))
    (hbM : Q.Le (Q.abs hq) (mq M)) (h0 : Q.Le 0 hq) (h1 : Q.Le hq 1) (t : R) {T : Nat} (hT : R.Le (R.abs t) (R.ofQ (mq T)))
    (htM : R.Le (R.abs t) (R.ofQ (mq M))) :
    Eqv (intI (PhiF (G_uc2 A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hM t hT) (negmq_abs_le' hSM) (mq_abs_le' hSM))
          (PhiF_uci (G_uc2 A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hM t hT) (negmq_abs_le' hSM) (mq_abs_le' hSM))
          (zero_abs_le M) hbM)
      (IkP (kmol A hy0 hcos yq c θ N S hq hbS) (uci_of_clamp (kfun_uci A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hS hq hbS h0 h1) M)
        (kmol_bd A hy0 hcos hy hm hA hy1 yq hyq c θ N hθ hcB hS hq hbS h0 h1) S hSM t) := by
  iset hG := G_uc2 A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hM t hT
  have fub := fubini_rect hG (zero_abs_le M) hbM (negmq_abs_le' hSM) (mq_abs_le' hSM)
  refine eqv_trans fub ?_
  have hab : Q.Le (-mq S) (mq S) := by unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
  refine intI_congr_on _ _ _ _ _ _ hab fun q hq1 hq2 => ?_
  iset x := R.ofQ q
  have hxS : R.Le (R.abs x) (R.ofQ (mq S)) := R.abs_le_of_both (R.ofQ_le hq2) (R.le_trans (R.neg_le_neg (R.ofQ_le hq1))
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-mq S))) (e2 := .const (mq S)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring)))
  have hxM : R.Le (R.abs x) (R.ofQ (mq M)) := R.le_trans hxS (R.ofQ_le (by unfold Q.Le mq ofInt; push_cast; omega))
  have eM : R.Eqv (clM M x) x := clM_fix hxM
  have eS : R.Eqv (clM S x) x := clM_fix hxS
  have eSS : R.Eqv (clM S (clM S x)) x := R.eqv_trans (clM_fix (clM_abs S x)) eS
  -- the inner `v`-integral
  have hph : UCI (fun v => phH v (clM M x)) M (ωph (M + M)) := phx_locuc (clM M x) (clM_abs M x) M
  have hcm := uci_cmul (Kmol A hy0 hcos yq c θ N (clM M x) * phH t (clM M x)) hph
  have e1 : Eqv (PsiF hG (zero_abs_le M) hbM x)
      (intI (fun v => (Kmol A hy0 hcos yq c θ N (clM M x) * phH t (clM M x)) * phH v (clM M x)) hcm (zero_abs_le M) hbM) :=
    intI_congr _ _ _ _ _ _ fun v => eqv_trans (mul_respects (eqv_refl _) (phH_add1 _ _ _)) (eqv_symm (mul_assoc _ _ _))
  have e2 := intI_cmul (Kmol A hy0 hcos yq c θ N (clM M x) * phH t (clM M x)) hph hcm (zero_abs_le M) hbM
  have e3 : Eqv (intI (fun v => phH v (clM M x)) hph (zero_abs_le M) hbM) (mhS S hq hbS (clM S x)) :=
    intI_congr _ _ _ _ _ _ fun v => phH_resp2 v (R.eqv_trans eM (R.eqv_symm eSS))
  refine eqv_trans e1 (eqv_trans e2 (eqv_trans (mul_respects (eqv_refl _) e3) ?_))
  show Eqv _ (Kmol A hy0 hcos yq c θ N (clM S x) * mhS S hq hbS (clM S x) * phH x (clM M t))
  have eK : Eqv (Kmol A hy0 hcos yq c θ N (clM M x)) (Kmol A hy0 hcos yq c θ N (clM S x)) :=
    Kmol_resp A hy0 hcos yq c θ N (R.eqv_trans eM (R.eqv_symm eS))
  have eP : Eqv (phH t (clM M x)) (phH x (clM M t)) :=
    eqv_trans (phH_resp2 t eM) (eqv_trans (phH_comm t x) (phH_resp2 x (R.eqv_symm (clM_fix htM))))
  refine eqv_trans (mul_respects (mul_respects eK eP) (eqv_refl _)) ?_
  exact eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _) (mul_comm _ _)) (eqv_symm (mul_assoc _ _ _)))

end Avg

end Cx

end TDLean.Constructive
