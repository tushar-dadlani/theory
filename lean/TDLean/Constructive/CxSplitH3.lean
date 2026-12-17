/-
  TDLean.Constructive.CxSplitH3 -- **C3-3, part 3: `∂̄Hs = −π` and the holomorphy of `ζ_H = Hs + πz̄` off `L`**
  (docs/c3_scoping.md §2.1 step 2), choice-free.

  With the split series `Cx.Hs` (`CxSplitH`) and its Wirtinger coefficients `Cx.hsA`, `Cx.hsB` (`CxSplitH2`):
  * **`Cx.hsB_eq`**: `hsB(z) = −π` at every `z` off the lattice. The two-dimensional sums factor
    (`Cx.ls2_prod`, `Cx.cgs_split`): the Gaussian part is `−π·S(x)S(y)` with `S = Cx.tsS`
    (`Σ_n e^{−π(t+n)²}`), and since `conj(1/λ)·λ = 1 − [λ = 0]`, the dual part is `π(D(x)D(y) − 1)` with
    `D = Cx.tsD` (`Σ_k e^{−πk²}e(kt)`). The theta transformation at a real shift (`Cx.theta_shift`,
    `CxThetaShift`) gives `S = D`, so `hsB = −π`.
  * **`Cx.zH`** `:= Hs + π z̄` and **`Cx.zH_rem`**: `‖ζ_H(z+h) − ζ_H(z) − hsA(z)·h‖ ≤ K(k,B)‖h‖²` for `z`,
    `z+h` off `L` with rate `k`, `‖z‖ ≤ B`, `‖h‖ ≤ 1`;
  * **`Cx.zH_hasDeriv`**: `ζ_H` is holomorphic on `{LA k z, ‖z‖ ≤ B}` with derivative `hsA`
    (`HasDerivOnD`, modulus `j ↦ K(k,B)(j+1)`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThetaShift
import TDLean.Constructive.CxBSDTh7
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Factorisation of the Gaussian -/

/-- `e^{−π|w|²} = e^{−π(Re w)²} e^{−π(Im w)²}`. -/
theorem cgs_split (w : Cx) :
    Eqv (cgs w) (ofR (R.exp (-(R.pi * (w.re * w.re)))) * ofR (R.exp (-(R.pi * (w.im * w.im))))) := by
  have e : Eqv (-(ofR R.pi * (w * conj w))) (ofR (-(R.pi * (w.re * w.re))) + ofR (-(R.pi * (w.im * w.im)))) :=
    ⟨cgs_re w, RE.eqv [R.pi, w.re, w.im]
      (e1 := .neg (.add (.mul (.var 0) (.add (.mul (.var 1) (.neg (.var 2))) (.mul (.var 2) (.var 1))))
        (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.neg (.var 2))))))))
      (e2 := .add (.const 0) (.const 0)) fun v => by qrell⟩
  exact eqv_trans (exp_respects e) (eqv_trans (exp_add _ _) (mul_respects (exp_ofR _) (exp_ofR _)))

/-! ## Sums supported at one point; product families -/

/-- **A two-sided sum supported at `0`** is its value there. -/
theorem bzs_single {g : Int → Cx} {K j : Nat} (h : BZD g K j) (hz : ∀ n, n ≠ 0 → Eqv (g n) (ofR (R.ofQ 0))) :
    Eqv (bzs g h) (g 0) := by
  have t0 : ∀ n : Nat, Eqv (bzt g (n + 1)) (ofR (R.ofQ 0)) := fun n =>
    eqv_trans (add_respects (hz _ (by omega)) (hz _ (by omega))) (zero_add' _)
  have hD : DBound (fun n => bzt g (n + 1)) 0 0 := fun n =>
    R.le_trans (R.le_of_eqv (norm_zero_eqv (t0 n))) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _))
  unfold bzs
  refine eqv_trans (dLim_succ (zd_bzt h) hD) (eqv_trans (add_respects (eqv_refl _) (dLim_zero' hD t0)) ?_)
  refine eqv_trans (eqv_symm (add_zero' _)) ?_
  exact eqv_trans (add_respects (eqv_refl _) (hz _ (by omega))) (eqv_symm (add_zero' _))

/-- Product domination of `f(a)g(b)`. -/
theorem lpd_prod {f g : Int → Cx} {K1 K2 : Nat} (hf : BZD f K1 0) (hg : BZD g K2 0) :
    LPD (fun a b => f a * g b) K1 K2 := fun a b =>
  R.le_trans (norm_mul_le _ _) (rmul_le2 (hf a) (hg b) (sh_nn _ _) (norm_nonneg _))

/-- **`Σ_a Σ_b f(a)g(b) = (Σ f)(Σ g)`**. -/
theorem ls2_prod {t : Int → Int → Cx} {KA KB : Nat} (ht : LPD t KA KB) {f g : Int → Cx} {K1 K2 : Nat}
    (hf : BZD f K1 0) (hg : BZD g K2 0) (e : ∀ a b, Eqv (t a b) (f a * g b)) :
    Eqv (LS2 t ht) (bzs f hf * bzs g hg) := by
  unfold LS2
  have hr : ∀ a, Eqv (bzs (t a) (pd_row ht a)) (f a * bzs g hg) := fun a =>
    eqv_trans (bzs_congr _ (zd_cmul (f a) hg) (e a)) (bzs_cmul (f a) hg (zd_cmul (f a) hg))
  exact eqv_trans (bzs_congr _ (zd_mulc (bzs g hg) hf) hr) (bzs_mulc _ hf (zd_mulc (bzs g hg) hf))

/-! ## The Gaussian part of `hsB` -/

theorem sh3_bre (z : Cx) : R.Le (R.abs z.re) (R.ofQ (mq (cxM z))) := R.le_trans (abs_re_le z) (norm_le_cxM z)
theorem sh3_bim (z : Cx) : R.Le (R.abs z.im) (R.ofQ (mq (cxM z))) := R.le_trans (abs_im_le z) (norm_le_cxM z)

theorem gsB_term (k : Nat) (z : Cx) (hz : LA k z) (a b : Int) :
    Eqv (gsB (z + lgm a b) (inv (z + lgm a b) ⟨k, hz a b⟩)) ((-(ofR R.pi) * tsG z.re a) * tsG z.im b) := by
  have h1 := mul_inv (z + lgm a b) ⟨k, hz a b⟩
  refine eqv_trans (mul_respects (cgs_split _) (neg_respects (mul_respects (eqv_refl _) h1))) ?_
  exact CE.eqv [tsG z.re a, tsG z.im b, ofR R.pi] (e1 := .mul (.mul (.var 0) (.var 1)) (.neg (.mul (.var 2) (.const 1))))
    (e2 := .mul (.mul (.neg (.var 2)) (.var 0)) (.var 1)) (fun v => by cering) (fun v => by cering)

/-- **The Gaussian part**: `Σ_γ e^{−π|z+γ|²}·(−π) = −π S(x) S(y)`. -/
theorem gsBs_eq (k : Nat) (z : Cx) (hz : LA k z) :
    Eqv (gsBs k z hz) (-(ofR R.pi * (tsS z.re * tsS z.im))) := by
  have hf := zd_cmul (-(ofR R.pi)) (zd_tsG (sh3_bre z))
  have P := ls2_prod (gsB_dom k (norm_le_cxM z) hz) hf (zd_tsG (sh3_bim z)) (gsB_term k z hz)
  refine eqv_trans P (eqv_trans (mul_respects (eqv_trans (bzs_cmul _ (zd_tsG (sh3_bre z)) hf)
    (mul_respects (eqv_refl _) (tsS_any (sh3_bre z)))) (tsS_any (sh3_bim z))) ?_)
  exact CE.eqv [ofR R.pi, tsS z.re, tsS z.im] (e1 := .mul (.mul (.neg (.var 0)) (.var 1)) (.var 2))
    (e2 := .neg (.mul (.var 0) (.mul (.var 1) (.var 2)))) (fun v => by cering) (fun v => by cering)

/-! ## The dual part of `hsB` -/

/-- The indicator `[λ = 0]`. -/
abbrev lzI (a b : Int) : Cx := ofR (R.ofQ (if a * a + b * b = 0 then 1 else 0))

/-- `conj(wA)·λ = |λ|²/|λ|²` as a rational. -/
theorem sh3_wl (a b : Int) : Eqv (conj (wA a b) * lgm a b) (ofR (R.ofQ (clnq a b * ofInt (a * a + b * b)))) := by
  refine ⟨RE.eqv []
    (e1 := .add (.mul (.add (.mul (.const (clnq a b)) (.add (.const (ofInt a)) (.add (.mul (.const 0) (.const (ofInt b)))
        (.neg (.mul (.const 1) (.const 0)))))) (.neg (.mul (.const 0) (.add (.const 0) (.add (.mul (.const 0) (.const 0))
          (.mul (.const 1) (.const (ofInt b))))))))
        (.const (ofInt a)))
      (.neg (.mul (.neg (.add (.mul (.const (clnq a b)) (.add (.const 0) (.add (.mul (.const 0) (.const 0))
          (.mul (.const 1) (.const (ofInt b)))))) (.mul (.const 0) (.add (.const (ofInt a)) (.add (.mul (.const 0) (.const (ofInt b)))
          (.neg (.mul (.const 1) (.const 0))))))))
        (.const (ofInt b)))))
    (e2 := .const (clnq a b * ofInt (a * a + b * b))) fun v => by qrell, RE.eqv []
    (e1 := .add (.mul (.add (.mul (.const (clnq a b)) (.add (.const (ofInt a)) (.add (.mul (.const 0) (.const (ofInt b)))
        (.neg (.mul (.const 1) (.const 0)))))) (.neg (.mul (.const 0) (.add (.const 0) (.add (.mul (.const 0) (.const 0))
          (.mul (.const 1) (.const (ofInt b))))))))
        (.const (ofInt b)))
      (.mul (.neg (.add (.mul (.const (clnq a b)) (.add (.const 0) (.add (.mul (.const 0) (.const 0))
          (.mul (.const 1) (.const (ofInt b)))))) (.mul (.const 0) (.add (.const (ofInt a)) (.add (.mul (.const 0) (.const (ofInt b)))
          (.neg (.mul (.const 1) (.const 0))))))))
        (.const (ofInt a))))
    (e2 := .const 0) fun v => by qrell⟩

theorem sh3_cq (a b : Int) :
    Eqv (ofR (R.ofQ (clnq a b * ofInt (a * a + b * b)))) (ofR (R.ofQ 1) + -lzI a b) := by
  by_cases hN : a * a + b * b = 0
  · show Eqv _ (ofR (R.ofQ 1) + -ofR (R.ofQ (if a * a + b * b = 0 then 1 else 0)))
    rw [if_pos hN, hN]
    exact ⟨RE.eqv [] (e1 := .const (clnq a b * ofInt 0)) (e2 := .add (.const 1) (.neg (.const 1))) fun v => by qrell,
      RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.neg (.const 0))) fun v => by qrell⟩
  · show Eqv _ (ofR (R.ofQ 1) + -ofR (R.ofQ (if a * a + b * b = 0 then 1 else 0)))
    rw [if_neg hN]
    have h1 : 1 ≤ a * a + b * b := by have := bsq_nn a; have := bsq_nn b; omega
    have hq : Q.Eqv (clnq a b * ofInt (a * a + b * b)) 1 := by
      have e1 : (((a * a + b * b).toNat - 1 + 1 : Nat) : Int) = a * a + b * b := by omega
      unfold Q.Eqv clnq invSucc ofInt
      simp only [mul_num, mul_den, Nat.cast_mul, Nat.cast_one, e1, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]
      iring
    exact ⟨R.eqv_trans (R.ofQ_eqv hq) (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 1) (.neg (.const 0)))
      fun v => by qrell), RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.neg (.const 0))) fun v => by qrell⟩

/-- The dual term, split: `−i·duB = π·E(a)E(b) − π[λ=0]E(a)E(b)`. -/
theorem duB_term (z : Cx) (a b : Int) :
    Eqv (-(cI * duB z a b)) ((ofR R.pi * tsE z.re a) * tsE z.im b + -(ofR R.pi * (lzI a b * (tsE z.re a * tsE z.im b)))) := by
  have e1 : Eqv (-(cI * duB z a b)) (ofR R.pi * ((conj (wA a b) * lgm a b) * (tsE z.re a * tsE z.im b))) := by
    refine eqv_trans (neg_respects (mul_respects (eqv_refl _) (mul_respects (mul_respects (eqv_refl _)
      (eqv_symm (ee_add _ _))) (eqv_refl _)))) ?_
    exact CE.eqv [conj (wA a b), lgm a b, gq (R.ofQ 1) (a * a), gq (R.ofQ 1) (b * b), ee (R.ofQ (ofInt a) * z.re),
        ee (R.ofQ (ofInt b) * z.im), ofR R.pi]
      (e1 := .neg (.mul .ci (.mul (.mul (.mul (.var 0) (.mul (.var 2) (.var 3))) (.mul (.var 4) (.var 5)))
        (.mul (.mul (.var 6) .ci) (.var 1)))))
      (e2 := .mul (.var 6) (.mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5)))))
      (fun v => by cering) (fun v => by cering)
  refine eqv_trans e1 (eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_trans (sh3_wl a b) (sh3_cq a b))
    (eqv_refl _))) ?_)
  exact CE.eqv [ofR R.pi, lzI a b, tsE z.re a, tsE z.im b]
    (e1 := .mul (.var 0) (.mul (.add (.const 1) (.neg (.var 1))) (.mul (.var 2) (.var 3))))
    (e2 := .add (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.neg (.mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))))
    (fun v => by cering) (fun v => by cering)

theorem lzI_mul_le (a b : Int) (X : Cx) : R.Le (norm (lzI a b * X)) (norm X) := by
  show R.Le (norm (ofR (R.ofQ (if a * a + b * b = 0 then 1 else 0)) * X)) _
  by_cases hN : a * a + b * b = 0
  · rw [if_pos hN]; exact R.le_of_eqv (norm_respects (one_mul_eqv' X))
  · rw [if_neg hN]; exact R.le_trans (R.le_of_eqv (norm_zero_eqv (zero_mul_eqv X))) (norm_nonneg X)

theorem lzI_off (a b : Int) (h : a ≠ 0 ∨ b ≠ 0) (X : Cx) : Eqv (lzI a b * X) (ofR (R.ofQ 0)) := by
  show Eqv (ofR (R.ofQ (if a * a + b * b = 0 then 1 else 0)) * X) _
  have hN : ¬ a * a + b * b = 0 := fun hN => by
    obtain ⟨e1, e2⟩ := sq_zero_both hN
    rcases h with h | h
    · exact h e1
    · exact h e2
  rw [if_neg hN]; exact zero_mul_eqv X

theorem tsE_zero (x : R) : Eqv (tsE x 0) (ofR (R.ofQ 1)) :=
  eqv_trans (mul_respects (gq_zero_sq _) (eqv_trans (ee_respects (RE.eqv [x] (e1 := .mul (.const (ofInt 0)) (.var 0))
    (e2 := .const 0) fun v => by qrell)) ee_zero)) (one_mul_eqv' _)

/-- **`Σ_{a,b} [λ=0] E(a)E(b) = 1`**. -/
theorem lz_sum (x y : R) {KA KB : Nat} (h : LPD (fun a b => lzI a b * (tsE x a * tsE y b)) KA KB) :
    Eqv (LS2 _ h) (ofR (R.ofQ 1)) := by
  unfold LS2
  refine eqv_trans (bzs_single _ fun a ha => bzs_zero _ fun m =>
    eqv_trans (add_respects (lzI_off _ _ (Or.inl ha) _) (lzI_off _ _ (Or.inl ha) _)) (zero_add' _)) ?_
  refine eqv_trans (bzs_single _ fun b hb => lzI_off _ _ (Or.inr hb) _) ?_
  show Eqv (ofR (R.ofQ (if (0 : Int) * 0 + 0 * 0 = 0 then 1 else 0)) * (tsE x 0 * tsE y 0)) _
  rw [if_pos (show (0 : Int) * 0 + 0 * 0 = 0 from rfl)]
  exact eqv_trans (one_mul_eqv' _) (eqv_trans (mul_respects (tsE_zero x) (tsE_zero y)) (one_mul_eqv' _))

theorem sh3_cI_le : R.Le (norm cI) (R.ofQ (mq 1)) :=
  R.le_trans norm_cI_le (R.ofQ_le (by unfold Q.Le mq ofInt; decide))

theorem sh3_pi_le : R.Le (norm (ofR R.pi)) (R.ofQ (mq 4)) :=
  R.le_trans sh_norm_pi (R.ofQ_le (by unfold Q.Le mq ofInt; decide))

/-- **The dual part**: `−i Σ_λ duT·πiλ = π(D(x)D(y) − 1)`. -/
theorem duBs_eq (z : Cx) :
    Eqv (-(cI * duBs z)) (ofR R.pi * (tsD z.re * tsD z.im) + -(ofR R.pi)) := by
  have h1 := lpd_cmul (duB_dom z) cI sh3_cI_le
  have h2 := lpd_neg h1
  have N1 : Eqv (LS2 _ h2) (-(cI * duBs z)) :=
    eqv_trans (LS2_neg h1 h2) (neg_respects (LS2_cmul cI (duB_dom z) h1))
  have hE := lpd_prod (zd_cmul (ofR R.pi) (zd_tsE z.re)) (zd_tsE z.im)
  have hT := lpd_prod (zd_tsE z.re) (zd_tsE z.im)
  have hZ : LPD (fun a b => lzI a b * (tsE z.re a * tsE z.im b)) _ _ := fun a b => R.le_trans (lzI_mul_le a b _) (hT a b)
  have hZ1 := lpd_cmul hZ (ofR R.pi) sh3_pi_le
  have hZ2 := lpd_neg hZ1
  have hS := lpd_add hE hZ2
  have C := LS2_congr h2 hS (duB_term z)
  have A := LS2_add hE hZ2 hS
  have P := ls2_prod hE (zd_cmul (ofR R.pi) (zd_tsE z.re)) (zd_tsE z.im) fun a b => eqv_refl _
  have Z := eqv_trans (LS2_neg hZ1 hZ2) (neg_respects (eqv_trans (LS2_cmul _ hZ hZ1) (mul_respects (eqv_refl _)
    (lz_sum z.re z.im hZ))))
  refine eqv_trans (eqv_symm N1) (eqv_trans C (eqv_trans A (eqv_trans (add_respects (eqv_trans P (mul_respects
    (bzs_cmul _ (zd_tsE z.re) _) (eqv_refl _))) Z) ?_)))
  show Eqv (ofR R.pi * tsD z.re * tsD z.im + -(ofR R.pi * ofR (R.ofQ 1))) _
  exact CE.eqv [ofR R.pi, tsD z.re, tsD z.im] (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.var 2))
      (.neg (.mul (.var 0) (.const 1))))
    (e2 := .add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.neg (.var 0))) (fun v => by cering) (fun v => by cering)

/-! ## `hsB = −π` -/

/-- **`∂̄Hs = −π`** off the lattice (the 2-D Gaussian Poisson identity at a real shift). -/
theorem hsB_eq (k : Nat) (z : Cx) (hz : LA k z) : Eqv (hsB k z hz) (-(ofR R.pi)) := by
  refine eqv_trans (add_respects (gsBs_eq k z hz) (duBs_eq z)) ?_
  refine eqv_trans (add_respects (neg_respects (mul_respects (eqv_refl _) (mul_respects (theta_shift _)
    (theta_shift _)))) (eqv_refl _)) ?_
  exact CE.eqv [ofR R.pi, tsD z.re * tsD z.im] (e1 := .add (.neg (.mul (.var 0) (.var 1)))
      (.add (.mul (.var 0) (.var 1)) (.neg (.var 0))))
    (e2 := .neg (.var 0)) (fun v => by cering) (fun v => by cering)

/-! ## `ζ_H = Hs + πz̄` is holomorphic off `L` -/

/-- **`ζ_H(z) = Hs(z) + π z̄`**. -/
def zH (k : Nat) (z : Cx) (hz : LA k z) : Cx := Hs k z hz + ofR R.pi * conj z

theorem sh3_conj_add (z h : Cx) : Eqv (conj (z + h)) (conj z + conj h) :=
  ⟨R.eqv_refl _, RE.eqv [z.im, h.im] (e1 := .neg (.add (.var 0) (.var 1))) (e2 := .add (.neg (.var 0)) (.neg (.var 1)))
    fun v => by qrell⟩

theorem zH_alg (H1 H0 A B h ch cz P : Cx) :
    Eqv (H1 + P * (cz + ch) + -(H0 + P * cz) + -(h * A))
      ((H1 + -H0 + -(h * A) + -(ch * B)) + ch * (B + P)) :=
  CE.eqv [H1, H0, A, B, h, ch, cz, P]
    (e1 := .add (.add (.add (.var 0) (.mul (.var 7) (.add (.var 6) (.var 5)))) (.neg (.add (.var 1) (.mul (.var 7) (.var 6)))))
      (.neg (.mul (.var 4) (.var 2))))
    (e2 := .add (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 4) (.var 2)))) (.neg (.mul (.var 5) (.var 3))))
      (.mul (.var 5) (.add (.var 3) (.var 7)))) (fun v => by cering) (fun v => by cering)

/-- **The holomorphic remainder of `ζ_H`**: `‖ζ_H(z+h) − ζ_H(z) − hsA(z)·h‖ ≤ K(k,B)·‖h‖²`. -/
theorem zH_rem (k : Nat) {B : Nat} {z h : Cx} (hB : R.Le (norm z) (R.ofQ (mq B))) (hz : LA k z) (hzh : LA k (z + h))
    (hh : R.Le (norm h) (R.ofQ 1)) :
    R.Le (norm (zH k (z + h) hzh + -zH k z hz + -(h * hsA k z hz))) ((norm h * norm h) * R.ofQ (mq (hsKR k B))) := by
  have hB0 : Eqv (hsB k z hz + ofR R.pi) (ofR (R.ofQ 0)) :=
    eqv_trans (add_respects (hsB_eq k z hz) (eqv_refl _)) (eqv_trans (add_comm' _ _) (sub_self_zero _))
  have e : Eqv (zH k (z + h) hzh + -zH k z hz + -(h * hsA k z hz))
      (Hs k (z + h) hzh + -Hs k z hz + -(h * hsA k z hz) + -(conj h * hsB k z hz)) := by
    unfold zH
    refine eqv_trans (add_respects (add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (sh3_conj_add z h))) (eqv_refl _)) (eqv_refl _)) (eqv_trans (zH_alg _ _ _ (hsB k z hz) _ _ _ _) ?_)
    exact eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _) hB0) (mul_zero_eqv _)))
      (eqv_symm (add_zero' _))
  exact R.le_of_eqv_of_le (norm_respects e) (Hs_rem k hB hz hzh hh)

/-- The domain `{z off L with rate k, ‖z‖ ≤ B}`. -/
abbrev LAB (k B : Nat) (z : Cx) : Prop := LA k z ∧ R.Le (norm z) (R.ofQ (mq B))

/-- A quadratic remainder gives a derivative (modulus `j ↦ K(j+1)`). -/
theorem hd_of_rem2 {D : Cx → Prop} {F G : (z : Cx) → D z → Cx} {K : Nat}
    (hrem : ∀ (z h : Cx) (hz : D z) (hzh : D (z + h)), R.Le (norm h) (R.ofQ 1) →
      R.Le (norm (F (z + h) hzh + -F z hz + -(h * G z hz))) ((norm h * norm h) * R.ofQ (mq K))) :
    HasDerivOnD D F G (fun j => K * (j + 1)) := by
  intro j z h hz hzh hh
  have hn := norm_nonneg h
  have hh1 : R.Le (norm h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (invSucc_le_one _))
  refine R.le_trans (R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (mul_comm _ _))))
    (hrem z h hz hzh hh1)) ?_
  have hq : R.Le (norm h * R.ofQ (mq K)) (R.ofQ (invSucc j)) :=
    R.le_trans (R.mul_le_mul_nonneg hh (R.ofQ_le (ofInt_nonneg _))) (R.le_trans (R.le_of_eqv
      (RE.eqv [] (e1 := .mul (.const (invSucc (K * (j + 1)))) (.const (mq K)))
        (e2 := .const (ofInt ((K : Nat) : Int) * invSucc (K * (j + 1))))
        fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
            Int.natCast_mul]; push_cast; iring)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))))
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm h] (e1 := .mul (.mul (.var 0) (.var 0)) (.const (mq K)))
    (e2 := .mul (.mul (.var 0) (.const (mq K))) (.var 0)) fun v => by qrell)) ?_
  exact R.mul_le_mul_nonneg hq hn

/-- **`ζ_H` is holomorphic off the lattice**, with derivative `hsA`. -/
theorem zH_hasDeriv (k B : Nat) :
    HasDerivOnD (LAB k B) (fun z hz => zH k z hz.1) (fun z hz => hsA k z hz.1) (fun j => hsKR k B * (j + 1)) :=
  hd_of_rem2 fun _ _ hz hzh hh => zH_rem k hz.2 hz.1 hzh.1 hh

end Cx

end TDLean.Constructive
