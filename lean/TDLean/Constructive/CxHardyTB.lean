/-
  TDLean.Constructive.CxHardyTB -- **G7b (Hardy): the transform side, pointwise**.

  Bounds on `−½Δ′ⁿ⁺¹E(x + 2iβⱼ)`: by `2ⁿ⁺¹K e^{−|x|/4}` for `x ≥ 0` and `x ≤ 0` (it equals `Δ′ⁿ⁺¹H`, and `H` decays and is
  even), and by `2ⁿ⁺¹·(the near-`i` bound)` for `|x| ≤ ξ` when every `2βⱼ` sits just below `π/2`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyGeo
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The near-`i` bound of `E` for `|x| ≤ 1`. -/
abbrev nearBd (K : Nat) : R :=
  (R.ofQ (mq 2) * R.exp (R.ofQ (invSucc 3) * R.ofQ 1)) *
    ((R.ofQ (mq 4) * R.ofQ (mq ((4 * K + 4) * (4 * K + 4)))) *
      ((R.ofQ (mq 2) * R.exp (-R.ofQ (mq (K + 1) * invSucc 79))) * R.ofQ (mq (0 + 2)) +
        (R.ofQ (mq 2) * R.exp (-R.ofQ (mq (K + 1) * invSucc 79))) * R.ofQ (mq (0 + 2))))

theorem nearBd_nonneg (K : Nat) : R.Le (R.ofQ 0) (nearBd K) := by
  have e := R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.exp_nonneg (-R.ofQ (mq (K + 1) * invSucc 79)))
  have e2 := R.mul_nonneg e (R.ofQ_le (ofInt_nonneg (0 + 2)))
  exact R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _))
    (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (R.add_nonneg' e2 e2))

theorem sbox_ofQ {A : Nat} {y0 : Q} {x : R} {y : Q} (hx : R.Le (R.abs x) (R.ofQ (mq A))) (hy : Q.Le (Q.abs y) y0) :
    sBox A y0 ⟨x, R.ofQ y⟩ :=
  ⟨⟨R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_neg_eqv _))) (R.le_trans (R.neg_le_neg hx) (Cx.fb_negabs_le _)),
    R.le_trans (R.le_abs_self' _) hx⟩, ⟨R.ofQ_le (Q.neg_le_of_abs_le hy), R.ofQ_le (Q.le_trans (le_abs_self y) hy)⟩⟩

theorem far_mul {g d : Cx} {Gf c B X Y : R} (hg : R.Le (norm g) Gf) (hd : R.Le (norm d) (c * (B * X))) (hXY : R.Le X Y)
    (hGf : R.Le (R.ofQ 0) Gf) (hc : R.Le (R.ofQ 0) c) (hB : R.Le (R.ofQ 0) B) :
    R.Le (norm (g * d)) ((Gf * (c * B)) * Y) := by
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hg (R.le_trans hd (R.mul_le_mul_left' hc (R.mul_le_mul_left' hB hXY)))
    hGf (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [Gf, c, B, Y] (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
    (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.var 3)) fun v => by qring

theorem exp_le_e0 {x : R} (hx : R.Le (R.ofQ 0) x) : R.Le (R.exp (-(R.ofQ (invSucc 3) * x))) (R.exp (-R.ofQ (mq 0))) :=
  R.exp_mono (R.neg_le_neg (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 0)) (e2 := .const 0) fun v => by
    simp only [RE.ev]; decide)) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) hx)))

theorem mul_e0 (B : R) : R.Eqv (B * R.exp (-R.ofQ (mq 0))) B :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.const (mq 0))) (e2 := .const 0)
    fun v => by simp only [RE.ev]; decide)) R.exp_zero)) (RE.eqv [B] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by
      simp only [RE.ev]; qeq)

theorem neg_ofQ_le {a : Q} {y : R} (h : R.Le (R.ofQ (-a)) y) : R.Le (-y) (R.ofQ a) :=
  R.le_trans (R.neg_le_neg h) (R.le_of_eqv (R.eqv_trans (R.neg_respects (R.eqv_symm (ofQ_neg_eqv a)))
    (RE.eqv [] (e1 := .neg (.neg (.const a))) (e2 := .const a) fun v => by simp only [RE.ev]; qeq)))

theorem le_neg_ofQ {a : Q} {y : R} (h : R.Le y (R.ofQ (-a))) : R.Le (R.ofQ a) (-y) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const a) (e2 := .neg (.neg (.const a))) fun v => by simp only [RE.ev]; qeq))
    (R.neg_le_neg (R.le_trans h (R.le_of_eqv (R.eqv_symm (ofQ_neg_eqv a)))))

theorem xs_eqv {U M : Nat} (hUM : U + 1 ≤ M) {y : R} (h1 : R.Le (R.ofQ (-(mq (U + 1)))) y)
    (h2 : R.Le y (R.ofQ (mq (U + 1)))) : R.Eqv (R.clampQ (-(mq (U + 1))) (mq (U + 1)) (clM M y)) y := by
  have hy : R.Le (R.abs y) (R.ofQ (mq (U + 1))) := R.abs_le_of_both h2 (neg_ofQ_le h1)
  have qUM : Q.Le (mq (U + 1)) (mq M) := by unfold Q.Le mq ofInt; simp only []; push_cast; omega
  have c := clM_fix (R.le_trans hy (R.ofQ_le qUM))
  exact R.eqv_trans (R.clampQ_eqv (R.le_of_le_of_eqv h1 (R.eqv_symm c)) (R.le_of_eqv_of_le c h2)) c

theorem ofR_respE {x y : R} (h : R.Eqv x y) : Eqv (ofR x) (ofR y) := ⟨h, R.eqv_refl _⟩

theorem ptE {x x' : R} (c : R) (h : R.Eqv x x') : Eqv (⟨x, c⟩ : Cx) ⟨x', c⟩ := ⟨h, R.eqv_refl _⟩

theorem GPk_resp (E U T0 : Nat) (t : R) {s s' : R} (e : R.Eqv s s') : Eqv (GPk E U T0 t s) (GPk E U T0 t s') :=
  mul_respects (eqv_refl _) (exp_respects (mul_respects (eqv_refl _) (ofR_respE (R.clampQ_respects _ _ e))))

section TB
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

include hy0 hcos in
theorem HJ_far_pos {α h : Q} {x : R} (hx0 : R.Le (R.ofQ 0) x) (hxA : R.Le (R.abs x) (R.ofQ (mq A))) {j : Int}
    (hj : Q.Le (Q.abs (bJ α h j + bJ α h j)) y0) :
    R.Le (norm (HJ A hy0 hcos α h x j)) (R.ofQ (mq (bHD A C0)) * R.exp (-(R.ofQ (invSucc 3) * x))) :=
  HT_decay A hy0 hcos (sbox_ofQ hxA hj) hx0

include hy0 hcos in
theorem HJ_far_neg (hy : Q.Le y0 2) {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A)
    (hy1 : Q.Le (y1 + mq 4 * rho m) y0) {α h : Q} {x : R} (hx0 : R.Le x (R.ofQ 0)) (hxA : R.Le (R.abs x) (R.ofQ (mq A')))
    {j : Int} (hj : Q.Le (Q.abs (bJ α h j + bJ α h j)) y1) :
    R.Le (norm (HJ A hy0 hcos α h x j)) (R.ofQ (mq (bHD A C0)) * R.exp (-(R.ofQ (invSucc 3) * -x))) := by
  have h4 : Q.Le 0 (mq 4 * rho m) := by
    unfold Q.Le rho mq ofInt invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hy10 : Q.Le y1 y0 := Q.le_trans (Q.le_add_of_nonneg_right h4) hy1
  have hnA : R.Le (R.abs (-x)) (R.ofQ (mq A')) := R.le_of_eqv_of_le (R.abs_neg_eqv x) hxA
  have hnA' : R.Le (R.abs (-x)) (R.ofQ (mq A)) :=
    R.le_trans hnA (R.ofQ_le (show Q.Le (mq A') (mq A) by unfold Q.Le mq ofInt; simp only []; push_cast; omega))
  have hjn : Q.Le (Q.abs (-(bJ α h j + bJ α h j))) y1 := Q.le_trans (Q.le_of_eqv (abs_neg _)) hj
  let u : Cx := ⟨-x, R.ofQ (-(bJ α h j + bJ α h j))⟩
  have hre : R.Le (R.abs u.re) (R.ofQ (mq A')) := hnA
  have him : R.Le (R.abs u.im) (R.ofQ y1) := R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.ofQ_le hjn)
  have ev := HT_even A hy0 hcos hy hm hA hy1 hre him
  have nn : Eqv (-u) ⟨x, R.ofQ (bJ α h j + bJ α h j)⟩ :=
    ⟨RE.eqv [x] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qring,
      RE.eqv [] (e1 := .neg (.const (-(bJ α h j + bJ α h j)))) (e2 := .const (bJ α h j + bJ α h j)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring⟩
  have dec := HT_decay A hy0 hcos (sbox_ofQ hnA' (Q.le_trans hjn hy10)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by simp only [RE.ev]; decide)) (R.neg_le_neg hx0))
  exact R.le_of_eqv_of_le (norm_respects (eqv_trans (HT_resp A hy0 hcos (eqv_symm nn)) ev)) dec

include hy0 hcos in
/-- **`|−½Δ′ⁿ⁺¹E| ≤ 2ⁿ⁺¹K e^{−x/4}`** for `x ≥ 0`. -/
theorem dltE_far_pos {α h : Q} (n : Nat) {x : R} (hx0 : R.Le (R.ofQ 0) x) (hxA : R.Le (R.abs x) (R.ofQ (mq A)))
    (hfam : ∀ j : Int, -((n + 1 : Nat) : Int) ≤ j - 0 → j - 0 ≤ ((n + 1 : Nat) : Int) → Q.Le (Q.abs (bJ α h j + bJ α h j)) y0) :
    R.Le (norm (ofR (R.ofQ (-(invSucc 1))) * dltN (cHf h) (n + 1) (EJ A hy0 hcos α h x) 0))
      (R.ofQ (mq (2 ^ (n + 1))) * (R.ofQ (mq (bHD A C0)) * R.exp (-(R.ofQ (invSucc 3) * x)))) :=
  R.le_of_eqv_of_le (norm_respects (eqv_symm (dltN_HJ A hy0 hcos α h x n 0)))
    (dltN_bd (cHf_norm h) (n + 1) _ _ 0 fun j h1 h2 => HJ_far_pos A hy0 hcos hx0 hxA (hfam j h1 h2))

include hy0 hcos in
/-- **`|−½Δ′ⁿ⁺¹E| ≤ 2ⁿ⁺¹K e^{x/4}`** for `x ≤ 0`. -/
theorem dltE_far_neg (hy : Q.Le y0 2) {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A)
    (hy1 : Q.Le (y1 + mq 4 * rho m) y0) {α h : Q} (n : Nat) {x : R} (hx0 : R.Le x (R.ofQ 0)) (hxA : R.Le (R.abs x) (R.ofQ (mq A')))
    (hfam : ∀ j : Int, -((n + 1 : Nat) : Int) ≤ j - 0 → j - 0 ≤ ((n + 1 : Nat) : Int) → Q.Le (Q.abs (bJ α h j + bJ α h j)) y1) :
    R.Le (norm (ofR (R.ofQ (-(invSucc 1))) * dltN (cHf h) (n + 1) (EJ A hy0 hcos α h x) 0))
      (R.ofQ (mq (2 ^ (n + 1))) * (R.ofQ (mq (bHD A C0)) * R.exp (-(R.ofQ (invSucc 3) * -x)))) :=
  R.le_of_eqv_of_le (norm_respects (eqv_symm (dltN_HJ A hy0 hcos α h x n 0)))
    (dltN_bd (cHf_norm h) (n + 1) _ _ 0 fun j h1 h2 => HJ_far_neg A hy0 hcos hy hm hA hy1 hx0 hxA (hfam j h1 h2))

include hy0 hcos in
/-- **Near `i`**: `|−½Δ′ⁿ⁺¹E(x + 2iβⱼ)| ≤ 2ⁿ⁺¹·nearBd K` for `|x| ≤ ξ` when `π/2 − 2βⱼ ∈ [η, 3η/2]`, `η = 1/(K+1)`. -/
theorem dltE_near {K N : Nat} (hK : 79 ≤ K) (hN : 3 * (K + 1) ≤ N) {p : Q}
    (hp : R.Le (R.abs (R.piHalf + -R.ofQ p)) (R.ofQ (invSucc N))) {ξ : Q}
    (hξ : Q.Le (mq E1 * ξ) (invSucc 1 * (invSucc K * invSucc K))) (hξ1 : Q.Le ξ 1) (hA1 : 1 ≤ A)
    {α h : Q} (n : Nat) {x : R} (hx : R.Le (R.abs x) (R.ofQ ξ))
    (hfam : ∀ j : Int, -((n + 1 : Nat) : Int) ≤ j - 0 → j - 0 ≤ ((n + 1 : Nat) : Int) →
      Q.Le (Q.abs (bJ α h j + bJ α h j)) y0 ∧ Q.Le (bJ α h j + bJ α h j + invSucc K) p ∧
        Q.Le p (bJ α h j + bJ α h j + mq 3 * invSucc 1 * invSucc K)) :
    R.Le (norm (ofR (R.ofQ (-(invSucc 1))) * dltN (cHf h) (n + 1) (EJ A hy0 hcos α h x) 0))
      (R.ofQ (mq (2 ^ (n + 1))) * nearBd K) := by
  have hx1 : R.Le (R.abs x) (R.ofQ 1) := R.le_trans hx (R.ofQ_le hξ1)
  have q1A : Q.Le 1 (mq A) := by
    unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega
  have hxA : R.Le (R.abs x) (R.ofQ (mq A)) := R.le_trans hx1 (R.ofQ_le q1A)
  have hD : R.Le (norm (dltN (cHf h) (n + 1) (EJ A hy0 hcos α h x) 0)) (R.ofQ (mq (2 ^ (n + 1))) * nearBd K) := by
    refine dltN_bd (cHf_norm h) (n + 1) _ _ 0 fun j h1 h2 => ?_
    obtain ⟨hj0, hj1, hj2⟩ := hfam j h1 h2
    obtain ⟨r1, r2, ri⟩ := delta_est hK hN hp hj1 hj2 hx hξ hξ1
    refine R.le_trans (ET_nearI A hy0 hcos hK (sbox_ofQ hxA hj0) r1 r2 ri) (R.mul_le_mul_nonneg ?_ ?_)
    · exact R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.exp_mono (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _))
        (R.le_trans (R.le_abs_self' _) hx1)))
    · have e := R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.exp_nonneg (-R.ofQ (mq (K + 1) * invSucc 79)))
      have e2 := R.mul_nonneg e (R.ofQ_le (ofInt_nonneg (0 + 2)))
      exact R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (R.add_nonneg' e2 e2)
  have hh : R.Le (R.abs (R.ofQ (-(invSucc 1)))) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.ofQ_le (by unfold Q.Le Q.abs invSucc; decide))
  refine R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (rmul_le2 hh hD (R.ofQ_le (by decide)) (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ (mq (2 ^ (n + 1))) * nearBd K] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by simp only [RE.ev]; qeq

/-- The `t`-integral `G(s) = ∫_{−T₀}^{T₀} e^{−εt²}e^{its/2} dt`. -/
abbrev GsF (E U T0 M : Nat) {ωG : Nat → Nat} (hGP : UC2 (GPk E U T0) M ωG) (ha : Q.Le (Q.abs (-(mq T0))) (mq M))
    (hb : Q.Le (Q.abs (mq T0)) (mq M)) (s : R) : Cx :=
  intI (fun t => GPk E U T0 t (clM M s)) (uc2_t hGP s) ha hb

theorem GsF_resp (E U T0 M : Nat) {ωG : Nat → Nat} (hGP : UC2 (GPk E U T0) M ωG) (ha : Q.Le (Q.abs (-(mq T0))) (mq M))
    (hb : Q.Le (Q.abs (mq T0)) (mq M)) {s s' : R} (e : R.Eqv s s') : Eqv (GsF E U T0 M hGP ha hb s) (GsF E U T0 M hGP ha hb s') :=
  intI_congr (uc2_t hGP s) (uc2_t hGP s') ha hb ha hb fun t => GPk_resp E U T0 _ (R.clampQ_respects _ _ e)

include hy0 hcos in
theorem fR_resp (E U T0 M : Nat) {ωG : Nat → Nat} (hGP : UC2 (GPk E U T0) M ωG) (ha : Q.Le (Q.abs (-(mq T0))) (mq M))
    (hb : Q.Le (Q.abs (mq T0)) (mq M)) (α h : Q) (n : Nat) (s s' : R) (e : R.Eqv s s') :
    Eqv (GsF E U T0 M hGP ha hb s * (ofR (R.ofQ (-(invSucc 1))) *
        dltN (cHf h) (n + 1) (EJ A hy0 hcos α h (R.clampQ (-(mq (U + 1))) (mq (U + 1)) (clM M s))) 0))
      (GsF E U T0 M hGP ha hb s' * (ofR (R.ofQ (-(invSucc 1))) *
        dltN (cHf h) (n + 1) (EJ A hy0 hcos α h (R.clampQ (-(mq (U + 1))) (mq (U + 1)) (clM M s'))) 0)) :=
  mul_respects (GsF_resp E U T0 M hGP ha hb e) (mul_respects (eqv_refl _) (dltN_resp _ (n + 1)
    (fun j => ET_resp A hy0 hcos (ptE _ (R.clampQ_respects _ _ (R.clampQ_respects _ _ e)))) 0))

include hy0 hcos in
/-- **The transform side**: `|∫_{−(U+1)}^{U+1} G(s)·(−½)Δ′ⁿ⁺¹E(s + 2iβ) ds| ≤ 36·G_f 2ⁿ⁺¹K + 4ξ·G_a 2ⁿ⁺¹·nearB`, where
  `|G| ≤ G_a` everywhere and `|G(s)| ≤ G_f` for `|s| ≥ ξ`. -/
theorem trans_bd (hy : Q.Le y0 2) {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)
    {E U T0 M L : Nat} (hUL : U + 1 = 1 + 4 * (L + 1)) (hUM : U + 1 ≤ M) (hUA : U + 1 ≤ A')
    (ha : Q.Le (Q.abs (-(mq T0))) (mq M)) (hb : Q.Le (Q.abs (mq T0)) (mq M))
    (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M)) (hd : Q.Le (Q.abs (mq (U + 1))) (mq M))
    {ωG : Nat → Nat} (hGP : UC2 (GPk E U T0) M ωG) {α h : Q} (n : Nat) {ωW : Nat → Nat}
    (hW : UCI (fun s => GsF E U T0 M hGP ha hb s *
        (ofR (R.ofQ (-(invSucc 1))) * dltN (cHf h) (n + 1) (EJ A hy0 hcos α h (R.clampQ (-(mq (U + 1))) (mq (U + 1)) (clM M s))) 0)) M ωW)
    {K N : Nat} (hK : 79 ≤ K) (hN : 3 * (K + 1) ≤ N) {p : Q}
    (hp : R.Le (R.abs (R.piHalf + -R.ofQ p)) (R.ofQ (invSucc N))) {ξ : Q} (hξ0 : Q.Lt 0 ξ) (hξ1 : Q.Lt ξ (mq 1))
    (hξ : Q.Le (mq E1 * ξ) (invSucc 1 * (invSucc K * invSucc K)))
    (hfam : ∀ j : Int, -((n + 1 : Nat) : Int) ≤ j - 0 → j - 0 ≤ ((n + 1 : Nat) : Int) →
      Q.Le (Q.abs (bJ α h j + bJ α h j)) y1 ∧ Q.Le (bJ α h j + bJ α h j + invSucc K) p ∧
        Q.Le p (bJ α h j + bJ α h j + mq 3 * invSucc 1 * invSucc K))
    {Ga Gf : R} (hGa : R.Le (R.ofQ 0) Ga) (hGf : R.Le (R.ofQ 0) Gf) (hGall : ∀ s, R.Le (norm (GsF E U T0 M hGP ha hb s)) Ga)
    (hGfar : ∀ s, R.Le (R.ofQ ξ) (R.abs s) → R.Le (R.abs s) (R.ofQ (mq (U + 1))) → R.Le (norm (GsF E U T0 M hGP ha hb s)) Gf) :
    R.Le (norm (intI _ hW hc hd))
      (R.ofQ (mq 36) * (Gf * (R.ofQ (mq (2 ^ (n + 1))) * R.ofQ (mq (bHD A C0)))) +
        (R.ofQ (mq 4) * R.ofQ ξ) * (Ga * (R.ofQ (mq (2 ^ (n + 1))) * nearBd K))) := by
  have h4 : Q.Le 0 (mq 4 * rho m) := by
    unfold Q.Le rho mq ofInt invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hy10 : Q.Le y1 y0 := Q.le_trans (Q.le_add_of_nonneg_right h4) hy1
  have fam0 : ∀ j : Int, -((n + 1 : Nat) : Int) ≤ j - 0 → j - 0 ≤ ((n + 1 : Nat) : Int) →
      Q.Le (Q.abs (bJ α h j + bJ α h j)) y0 := fun j a b => Q.le_trans (hfam j a b).1 hy10
  have famN : ∀ j : Int, -((n + 1 : Nat) : Int) ≤ j - 0 → j - 0 ≤ ((n + 1 : Nat) : Int) →
      Q.Le (Q.abs (bJ α h j + bJ α h j)) y0 ∧ Q.Le (bJ α h j + bJ α h j + invSucc K) p ∧
        Q.Le p (bJ α h j + bJ α h j + mq 3 * invSucc 1 * invSucc K) := fun j a b => ⟨fam0 j a b, (hfam j a b).2⟩
  have famY : ∀ j : Int, -((n + 1 : Nat) : Int) ≤ j - 0 → j - 0 ≤ ((n + 1 : Nat) : Int) →
      Q.Le (Q.abs (bJ α h j + bJ α h j)) y1 := fun j a b => (hfam j a b).1
  have hA1 : 1 ≤ A := by omega
  have hc2 : R.Le (R.ofQ 0) (R.ofQ (mq (2 ^ (n + 1)))) := R.ofQ_le (ofInt_nonneg _)
  have hbH : R.Le (R.ofQ 0) (R.ofQ (mq (bHD A C0))) := R.ofQ_le (ofInt_nonneg _)
  have hBf : R.Le (R.ofQ 0) (Gf * (R.ofQ (mq (2 ^ (n + 1))) * R.ofQ (mq (bHD A C0)))) := R.mul_nonneg hGf (R.mul_nonneg hc2 hbH)
  have hBn : R.Le (R.ofQ 0) (Ga * (R.ofQ (mq (2 ^ (n + 1))) * nearBd K)) := R.mul_nonneg hGa (R.mul_nonneg hc2 (nearBd_nonneg K))
  -- rational comparisons
  have q1U : Q.Le (mq 1) (mq (U + 1)) := by unfold Q.Le mq ofInt; simp only []; push_cast; omega
  have q11 : Q.Le (mq 1) 1 := by unfold Q.Le mq ofInt; decide
  have qξ1 : Q.Le ξ 1 := Q.le_trans (Q.le_of_lt hξ1) q11
  have qξU : Q.Le ξ (mq (U + 1)) := Q.le_trans (Q.le_of_lt hξ1) q1U
  have hξ0' : R.Le (R.ofQ 0) (R.ofQ ξ) := R.ofQ_le (Q.le_of_lt hξ0)
  have hAx : ∀ x : R, R.Le (R.abs x) (R.ofQ (mq (U + 1))) → R.Le (R.abs x) (R.ofQ (mq A')) := fun x hx =>
    R.le_trans hx (R.ofQ_le (show Q.Le (mq (U + 1)) (mq A') by unfold Q.Le mq ofInt; simp only []; push_cast; omega))
  have hAx' : ∀ x : R, R.Le (R.abs x) (R.ofQ (mq (U + 1))) → R.Le (R.abs x) (R.ofQ (mq A)) := fun x hx =>
    R.le_trans hx (R.ofQ_le (show Q.Le (mq (U + 1)) (mq A) by unfold Q.Le mq ofInt; simp only []; push_cast; omega))
  -- generic facts on `[−(U+1), U+1]`
  have absU : ∀ y : R, R.Le (R.ofQ (-(mq (U + 1)))) y → R.Le y (R.ofQ (mq (U + 1))) → R.Le (R.abs y) (R.ofQ (mq (U + 1))) :=
    fun y a b => R.abs_le_of_both b (neg_ofQ_le a)
  have lowU : ∀ {a : Q}, Q.Le a (mq (U + 1)) → ∀ y : R, R.Le (R.ofQ (-a)) y → R.Le (R.ofQ (-(mq (U + 1)))) y := fun {a} ha y h =>
    R.le_trans (R.ofQ_le (Q.neg_le_neg' ha)) h
  have nmq : ∀ a b : Nat, Q.Le (-(mq a)) (mq b) := fun a b => by
    unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
  have nmq0 : ∀ a : Nat, Q.Le (-(mq a)) 0 := fun a => by
    unfold Q.Le mq ofInt; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  have nξ0 : Q.Le (-ξ) 0 := by
    unfold Q.Lt at hξ0; unfold Q.Le; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl] at hξ0 ⊢; omega
  have nξU : Q.Le (-ξ) (mq (U + 1)) := Q.le_trans nξ0 (ofInt_nonneg _)
  have nUξ : Q.Le (-(mq (U + 1))) ξ := Q.le_trans (nmq0 _) (Q.le_of_lt hξ0)
  have ξi : ∀ i : Nat, Q.Le ξ (mq (1 + 4 * i)) := fun i => Q.le_trans (Q.le_of_lt hξ1)
    (by unfold Q.Le mq ofInt; simp only []; push_cast; omega)
  have negabs : ∀ y : R, R.Le (-y) (R.abs y) := fun y => R.le_trans (R.le_abs_self' (-y)) (R.le_of_eqv (R.abs_neg_eqv y))
  refine split5_bd hW (fR_resp A hy0 hcos E U T0 M hGP ha hb α h n) hUL hUM hξ0 hξ1 hBn hBf ?_ ?_ ?_ ?_ ?_
  · intro y a b
    have hyU1 : R.Le (R.ofQ (-(mq (U + 1)))) y := lowU qξU y a
    have hyU2 : R.Le y (R.ofQ (mq (U + 1))) := R.le_trans b (R.ofQ_le qξU)
    have e := xs_eqv hUM hyU1 hyU2
    have hx := R.le_of_eqv_of_le (R.abs_respects e) (R.abs_le_of_both b (neg_ofQ_le a))
    exact R.le_trans (norm_mul_le _ _) (rmul_le2 (hGall y) (dltE_near A hy0 hcos hK hN hp hξ qξ1 hA1 n hx famN) hGa (norm_nonneg _))
  · intro y a b
    have hyU1 : R.Le (R.ofQ (-(mq (U + 1)))) y := R.le_trans (R.ofQ_le nUξ) a
    have hyU2 : R.Le y (R.ofQ (mq (U + 1))) := R.le_trans b (R.ofQ_le q1U)
    have e := xs_eqv hUM hyU1 hyU2
    have hx0 := R.le_of_le_of_eqv (R.le_trans hξ0' a) (R.eqv_symm e)
    have hxA := hAx' _ (R.le_of_eqv_of_le (R.abs_respects e) (absU y hyU1 hyU2))
    have hG := hGfar y (R.le_trans a (R.le_abs_self' y)) (absU y hyU1 hyU2)
    exact R.le_trans (far_mul hG (dltE_far_pos A hy0 hcos n hx0 hxA fam0) (exp_le_e0 hx0) hGf hc2 hbH) (R.le_of_eqv (mul_e0 _))
  · intro y a b
    have hyU1 : R.Le (R.ofQ (-(mq (U + 1)))) y := lowU q1U y a
    have hyU2 : R.Le y (R.ofQ (mq (U + 1))) := R.le_trans b (R.ofQ_le nξU)
    have e := xs_eqv hUM hyU1 hyU2
    have hx0 := R.le_of_eqv_of_le e (R.le_trans b (R.ofQ_le nξ0))
    have hxA := hAx _ (R.le_of_eqv_of_le (R.abs_respects e) (absU y hyU1 hyU2))
    have hG := hGfar y (R.le_trans (le_neg_ofQ b) (negabs y)) (absU y hyU1 hyU2)
    have hnx0 : R.Le (R.ofQ 0) (-(R.clampQ (-(mq (U + 1))) (mq (U + 1)) (clM M y))) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by simp only [RE.ev]; decide))
        (R.neg_le_neg hx0)
    exact R.le_trans (far_mul hG (dltE_far_neg A hy0 hcos hy hm hA hy1 n hx0 hxA famY) (exp_le_e0 hnx0) hGf hc2 hbH)
      (R.le_of_eqv (mul_e0 _))
  · intro i hi y a b
    have qi : Q.Le (mq (1 + 4 * (i + 1))) (mq (U + 1)) := by unfold Q.Le mq ofInt; simp only []; push_cast; omega
    have hyU1 : R.Le (R.ofQ (-(mq (U + 1)))) y := R.le_trans (R.ofQ_le (nmq _ _)) a
    have hyU2 : R.Le y (R.ofQ (mq (U + 1))) := R.le_trans b (R.ofQ_le qi)
    have e := xs_eqv hUM hyU1 hyU2
    have hx1 := R.le_of_le_of_eqv a (R.eqv_symm e)
    have hx0 := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hx1
    have hxA := hAx' _ (R.le_of_eqv_of_le (R.abs_respects e) (absU y hyU1 hyU2))
    have hG := hGfar y (R.le_trans (R.ofQ_le (ξi i)) (R.le_trans a (R.le_abs_self' y))) (absU y hyU1 hyU2)
    exact far_mul hG (dltE_far_pos A hy0 hcos n hx0 hxA fam0) (exp_block hx1) hGf hc2 hbH
  · intro i hi y a b
    have qi : Q.Le (mq (1 + 4 * (i + 1))) (mq (U + 1)) := by unfold Q.Le mq ofInt; simp only []; push_cast; omega
    have hyU1 : R.Le (R.ofQ (-(mq (U + 1)))) y := lowU qi y a
    have hyU2 : R.Le y (R.ofQ (mq (U + 1))) := R.le_trans b (R.ofQ_le (nmq _ _))
    have e := xs_eqv hUM hyU1 hyU2
    have hnx1 := le_neg_ofQ (R.le_of_eqv_of_le e b)
    have hx0 := R.le_of_eqv_of_le e (R.le_trans b (R.ofQ_le (nmq0 _)))
    have hxA := hAx _ (R.le_of_eqv_of_le (R.abs_respects e) (absU y hyU1 hyU2))
    have hG := hGfar y (R.le_trans (R.ofQ_le (ξi i)) (R.le_trans (le_neg_ofQ b) (negabs y))) (absU y hyU1 hyU2)
    exact far_mul hG (dltE_far_neg A hy0 hcos hy hm hA hy1 n hx0 hxA famY) (exp_block hnx1) hGf hc2 hbH

end TB

end Cx

end TDLean.Constructive
