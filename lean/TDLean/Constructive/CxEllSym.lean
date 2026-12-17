/-
  TDLean.Constructive.CxEllSym -- **C3-2a: symmetries of the theta functions at complex argument**
  (parity, half-period shifts, quasi-periodicity), by one-series reindexing, choice-free.

  With the theta functions of `CxEllTheta` (`q = e^{−π}`, `τ = i`), `h_R := π/2` (`ofR R.piHalf`),
  `h_I := πτ/2 = iπ/2` (`Cx.ellHI`) and the factor `E(x) := q^{−1/4} e^{−ix}` (`Cx.ellE`):
  * **parity**: `θ₁(−x) = −θ₁(x)`, `θ_k(−x) = θ_k(x)` for `k = 2, 3, 4`, and the same for `θ̃₂, θ̃₃`
    (`Cx.ellTh1_neg`, …; reindex `n ↦ −n` or `n ↦ −n−1`); hence `θ₁(0) = 0` (`Cx.ellTh1_zero`);
  * **real half period** (A6): `θ₃(x+π/2) = θ₄(x)`, `θ₄(x+π/2) = θ₃(x)`, `θ₁(x+π/2) = θ₂(x)`,
    `θ₂(x+π/2) = −θ₁(x)` (`Cx.ellTh3_hR`, …; termwise, `e^{i(2n)π/2} = (−1)ⁿ`, `e^{i(2n+1)π/2} = i(−1)ⁿ`);
  * **real period**: `θ₃, θ₄` are `π`-periodic, `θ₁, θ₂` are `π`-antiperiodic (`Cx.ellTh3_pR`, …);
  * **imaginary half period** (A6): `θ₃(x+πτ/2) = E(x)θ₂(x)`, `θ₂(x+πτ/2) = E(x)θ₃(x)`,
    `θ₁(x+πτ/2) = iE(x)θ₄(x)`, `θ₄(x+πτ/2) = iE(x)θ₁(x)` (`Cx.ellTh3_hI`, …; termwise
    `e^{−πj²/4}e^{ij(x+iπ/2)} = q^{−1/4}e^{−ix} · e^{−π(j+1)²/4}e^{i(j+1)x}`, then `n ↦ n+1` where needed);
  * **quasi-periodicity in `τ`**: `θ_k(x+πτ) = ±q^{−1}e^{−2ix}θ_k(x)` (`+` for `k = 3, 4`, `−` for
    `k = 1, 2`) (`Cx.ellTh3_pI`, …), with `q^{−1}e^{−2ix} = E(x+πτ/2)E(x)` (`Cx.ellE_two`);
  * the mixed shift `θ₃(x + π(1+τ)/2) = iE(x)θ₁(x)` (`Cx.ellTh3_hRI`), so `θ₃(π(1+τ)/2) = 0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllProd

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Reindexing two-sided sums -/

/-- `g n = c · g'(n + s)` termwise gives `Σ g = c Σ g'`. -/
theorem ell_map_sh {g g' : Int → Cx} {K j K' j' : Nat} (hg : BZD g K j) (hg' : BZD g' K' j') (c : Cx) (s : Int)
    (e : ∀ n, Eqv (g n) (c * g' (n + s))) : Eqv (bzs g hg) (c * bzs g' hg') := by
  have hG : BZD (fun n => c * g' n) (cxM c * K') j' := zd_cmul c hg'
  have h1 : BZD (fun n => c * g' (n + s)) K j := zd_of_eqv hg fun n => eqv_symm (e n)
  exact eqv_trans (bzs_congr hg h1 e) (eqv_trans (bzs_shift (g := fun n => c * g' n) hG s h1)
    (bzs_cmul c hg' hG))

/-- `g n = c · g' n` termwise gives `Σ g = c Σ g'`. -/
theorem ell_map_id {g g' : Int → Cx} {K j K' j' : Nat} (hg : BZD g K j) (hg' : BZD g' K' j') (c : Cx)
    (e : ∀ n, Eqv (g n) (c * g' n)) : Eqv (bzs g hg) (c * bzs g' hg') :=
  eqv_trans (bzs_congr hg (zd_cmul c hg') e) (bzs_cmul c hg' (zd_cmul c hg'))

/-- `g n = c · g'(−n−1)` termwise gives `Σ g = c Σ g'`. -/
theorem ell_map_r1 {g g' : Int → Cx} {K j K' j' : Nat} (hg : BZD g K j) (hg' : BZD g' K' j') (c : Cx)
    (e : ∀ n, Eqv (g n) (c * g' (-n - 1))) : Eqv (bzs g hg) (c * bzs g' hg') := by
  have hG : BZD (fun n => c * g' n) (cxM c * K') j' := zd_cmul c hg'
  have h1 : BZD (fun n => c * g' (-n - 1)) K j := zd_of_eqv hg fun n => eqv_symm (e n)
  exact eqv_trans (bzs_congr hg h1 e) (eqv_trans (bzs_refl (g := fun n => c * g' n) hG h1)
    (bzs_cmul c hg' hG))

/-- `g n = c · g'(−n)` termwise gives `Σ g = c Σ g'`. -/
theorem ell_map_r0 {g g' : Int → Cx} {K j K' j' : Nat} (hg : BZD g K j) (hg' : BZD g' K' j') (c : Cx)
    (e : ∀ n, Eqv (g n) (c * g' (-n))) : Eqv (bzs g hg) (c * bzs g' hg') := by
  have hG : BZD (fun n => c * g' n) (cxM c * K') j' := zd_cmul c hg'
  have hR : BZD (fun n => c * g' (-n - 1)) (cxM c * K') j' := zd_refl (g := fun n => c * g' n) hG
  have h1 : BZD (fun n => c * g' (-(n + -1) - 1)) K j :=
    zd_of_eqv hg fun n => eqv_trans (mul_respects (eqv_refl _) (geq g' (by omega))) (eqv_symm (e n))
  have s1 := bzs_shift (g := fun n => c * g' (-n - 1)) hR (-1) h1
  have s0 : Eqv (bzs g hg) (bzs _ h1) :=
    bzs_congr hg h1 fun n => eqv_trans (e n) (mul_respects (eqv_refl _) (geq g' (by omega)))
  exact eqv_trans s0 (eqv_trans s1 (eqv_trans (bzs_refl (g := fun n => c * g' n) hG hR) (bzs_cmul c hg' hG)))

/-! ## Term identities -/

theorem ell_one_mulE (X : Cx) : Eqv X (ofR (R.ofQ 1) * X) := eqv_symm (one_mul_eqv X)

theorem ellPh_add (j : Int) (x y : Cx) : Eqv (ellPh j (x + y)) (ellPh j x * ellPh j y) :=
  eqv_trans (exp_respects (CE.eqv [ofZ j, x, y] (e1 := .mul (.var 0) (.mul .ci (.add (.var 1) (.var 2))))
    (e2 := .add (.mul (.var 0) (.mul .ci (.var 1))) (.mul (.var 0) (.mul .ci (.var 2))))
    (fun v => by cering) (fun v => by cering))) (exp_add _ _)

theorem ellTm_add (w j : Int) (x y : Cx) : Eqv (ellTm w j (x + y)) (ellTm w j x * ellPh j y) :=
  eqv_trans (mul_respects (eqv_refl _) (ellPh_add j x y))
    (CE.eqv [gq (R.ofQ (invSucc 3)) (w * (j * j)), ellPh j x, ellPh j y]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (fun v => by cering) (fun v => by cering))

/-- **Parity of a term**: `e^{−πwj²/4}e^{ij(−x)} = e^{−πw(−j)²/4}e^{i(−j)x}`. -/
theorem ellTm_neg (w j : Int) (x : Cx) : Eqv (ellTm w j (-x)) (ellTm w (-j) x) := by
  refine mul_respects (gq_congr _ (by iring)) (exp_respects ?_)
  refine eqv_trans ?_ (mul_respects (eqv_symm (ofZ_negE j)) (eqv_refl _))
  exact CE.eqv [ofZ j, x] (e1 := .mul (.var 0) (.mul .ci (.neg (.var 1))))
    (e2 := .mul (.neg (.var 0)) (.mul .ci (.var 1))) (fun v => by cering) (fun v => by cering)

theorem ellTm_idx (w : Int) {a b : Int} (x : Cx) (h : a = b) : Eqv (ellTm w a x) (ellTm w b x) := by
  rw [h]; exact eqv_refl _

/-! ## Parity -/

theorem ell_sgn_r1 (n : Int) : bsgn n = -1 * bsgn (-n - 1) := by simp only [bsgn]; omega
theorem ell_sgn_s1 (n : Int) : bsgn n = -1 * bsgn (n + 1) := by simp only [bsgn]; omega
theorem ell_sgn_r0 (n : Int) : bsgn n = bsgn (-n) := by simp only [bsgn]; omega

theorem ell_ofZ_mulE {a b c : Int} (h : a = b * c) : Eqv (ofZ a) (ofZ b * ofZ c) := by
  rw [h]; exact ofZ_mul b c

theorem ell_assoc3 (a b c : Cx) : Eqv (a * (b * c)) ((a * b) * c) :=
  CE.eqv [a, b, c] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (fun v => by cering) (fun v => by cering)

theorem ell3t_neg (w : Int) (x : Cx) (n : Int) : Eqv (ell3t w (-x) n) (ofR (R.ofQ 1) * ell3t w x (-n)) :=
  eqv_trans (ellTm_neg w _ x) (eqv_trans (ellTm_idx w x (by iring)) (ell_one_mulE _))

theorem ell2t_neg (w : Int) (x : Cx) (n : Int) : Eqv (ell2t w (-x) n) (ofR (R.ofQ 1) * ell2t w x (-n - 1)) :=
  eqv_trans (ellTm_neg w _ x) (eqv_trans (ellTm_idx w x (by iring)) (ell_one_mulE _))

theorem ell4t_neg (x : Cx) (n : Int) : Eqv (ell4t (-x) n) (ofR (R.ofQ 1) * ell4t x (-n)) :=
  eqv_trans (mul_respects (by rw [ell_sgn_r0 n]; exact eqv_refl _)
    (eqv_trans (ellTm_neg 1 _ x) (ellTm_idx 1 x (by iring)))) (ell_one_mulE _)

theorem ell1t_neg (x : Cx) (n : Int) : Eqv (ell1t (-x) n) (ofZ (-1) * ell1t x (-n - 1)) :=
  eqv_trans (mul_respects (ell_ofZ_mulE (ell_sgn_r1 n))
    (eqv_trans (ellTm_neg 1 _ x) (ellTm_idx 1 x (show -(2 * n + 1) = 2 * (-n - 1) + 1 by iring))))
    (eqv_symm (ell_assoc3 _ _ _))

/-- **`θ₃` is even.** -/
theorem ellTh3_neg (x : Cx) : Eqv (ellTh3 (-x)) (ellTh3 x) :=
  eqv_trans (ell_map_r0 _ _ _ (ell3t_neg 1 x)) (one_mul_eqv _)
/-- **`θ₂` is even.** -/
theorem ellTh2_neg (x : Cx) : Eqv (ellTh2 (-x)) (ellTh2 x) :=
  eqv_trans (ell_map_r1 _ _ _ (ell2t_neg 1 x)) (one_mul_eqv _)
/-- **`θ₄` is even.** -/
theorem ellTh4_neg (x : Cx) : Eqv (ellTh4 (-x)) (ellTh4 x) :=
  eqv_trans (ell_map_r0 _ _ _ (ell4t_neg x)) (one_mul_eqv _)
/-- **`θ̃₃` is even.** -/
theorem ellTq3_neg (x : Cx) : Eqv (ellTq3 (-x)) (ellTq3 x) :=
  eqv_trans (ell_map_r0 _ _ _ (ell3t_neg 2 x)) (one_mul_eqv _)
/-- **`θ̃₂` is even.** -/
theorem ellTq2_neg (x : Cx) : Eqv (ellTq2 (-x)) (ellTq2 x) :=
  eqv_trans (ell_map_r1 _ _ _ (ell2t_neg 2 x)) (one_mul_eqv _)

theorem ell_negm1_alg (S : Cx) : Eqv (-(cI * (ofZ (-1) * S))) (-(-(cI * S))) :=
  eqv_trans (neg_respects (mul_respects (eqv_refl _) (mul_respects (eqv_trans (ofZ_negE 1)
    (neg_respects ofZ_one)) (eqv_refl _)))) (CE.eqv [S]
      (e1 := .neg (.mul .ci (.mul (.neg (.const 1)) (.var 0)))) (e2 := .neg (.neg (.mul .ci (.var 0))))
      (fun v => by cering) (fun v => by cering))

/-- **`θ₁` is odd.** -/
theorem ellTh1_neg (x : Cx) : Eqv (ellTh1 (-x)) (-ellTh1 x) :=
  eqv_trans (neg_respects (mul_respects (eqv_refl _) (ell_map_r1 _ _ _ (ell1t_neg x)))) (ell_negm1_alg _)

theorem ell_neg_zero : Eqv (-ofR (R.ofQ 0)) (ofR (R.ofQ 0)) := neg_zero_eqv

/-- **`θ₁(0) = 0`.** -/
theorem ellTh1_zero : Eqv (ellTh1 (ofR (R.ofQ 0))) (ofR (R.ofQ 0)) :=
  bz_zero_of_neg (eqv_trans (ellTh1_congr (eqv_symm ell_neg_zero)) (ellTh1_neg _))

/-! ## The real half period `π/2` -/

/-- `π/2`. -/
abbrev ellHR : Cx := ofR R.piHalf

theorem ell_2hR : Eqv (ofZ 2 * (cI * ellHR)) ⟨R.ofQ 0, R.pi⟩ :=
  ⟨RE.eqv [R.piHalf] (e1 := .add (.mul (.const (ofInt 2)) (.add (.mul (.const 0) (.var 0))
      (.neg (.mul (.const 1) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.const 0) (.const 0))
        (.mul (.const 1) (.var 0))))))
    (e2 := .const 0) fun v => by qrell,
   RE.eqv [R.piHalf] (e1 := .add (.mul (.const (ofInt 2)) (.add (.mul (.const 0) (.const 0))
      (.mul (.const 1) (.var 0)))) (.mul (.const 0) (.add (.mul (.const 0) (.var 0))
        (.neg (.mul (.const 1) (.const 0))))))
    (e2 := .add (.var 0) (.var 0)) fun v => by qrell⟩

/-- `e^{iπ} = −1`. -/
theorem ellPh2_hR : Eqv (ellPh 2 ellHR) (ofZ (-1)) := by
  have e := eqv_trans (add_respects (exp_respects ell_2hR) (eqv_refl _)) exp_I_pi_add_one
  refine eqv_trans (CE.eqv [exp (ofZ 2 * (cI * ellHR))] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.const 1)) (.neg (.const 1))) (fun v => by cering) (fun v => by cering))
    (eqv_trans (add_respects e (eqv_refl _)) ?_)
  exact eqv_trans (zero_add' _) (eqv_symm (eqv_trans (ofZ_negE 1) (neg_respects ofZ_one)))

theorem ellPh0 (y : Cx) : Eqv (ellPh 0 y) (ofZ 1) := by
  refine eqv_trans (exp_respects ?_) (eqv_trans exp_zero (eqv_symm ofZ_one))
  exact eqv_trans (mul_respects (show Eqv (ofZ 0) (ofR (R.ofQ 0)) from eqv_refl _) (eqv_refl _))
    (CE.eqv [cI * y] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) (fun v => by cering) (fun v => by cering))

theorem ellPh_addI (a b : Int) (y : Cx) : Eqv (ellPh (a + b) y) (ellPh a y * ellPh b y) :=
  eqv_trans (exp_respects (eqv_trans (mul_respects (eqv_symm (ofZ_add a b)) (eqv_refl _))
    (CE.eqv [ofZ a, ofZ b, cI * y] (e1 := .mul (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering))))
    (exp_add _ _)

theorem ell_ofZm1_mul (b : Int) : Eqv (ofZ b * ofZ (-1)) (ofZ (-1 * b)) :=
  eqv_trans (mul_comm _ _) (eqv_symm (ofZ_mul (-1) b))

theorem ell_cancel_m1 {X Y : Cx} (h : Eqv (X * ofZ (-1)) Y) : Eqv X (ofZ (-1) * Y) := by
  refine eqv_trans ?_ (mul_respects (eqv_refl _) h)
  refine eqv_trans ?_ (mul_respects (eqv_symm (eqv_trans (ofZ_negE 1) (neg_respects ofZ_one)))
    (mul_respects (eqv_refl _) (eqv_symm (eqv_trans (ofZ_negE 1) (neg_respects ofZ_one)))))
  exact CE.eqv [X] (e1 := .var 0) (e2 := .mul (.neg (.const 1)) (.mul (.var 0) (.neg (.const 1))))
    (fun v => by cering) (fun v => by cering)

/-- Integer induction up and down from `0` (Mathlib's `Int.induction_on`). -/
private theorem int_induction_on {p : Int → Prop} (i : Int) (zero : p 0)
    (succ : ∀ i : Nat, p i → p (i + 1)) (pred : ∀ i : Nat, p (-i) → p (-i - 1)) : p i := by
  cases i with
  | ofNat n =>
    induction n with
    | zero => exact zero
    | succ n ih => exact succ n ih
  | negSucc n =>
    induction n with
    | zero => exact pred 0 zero
    | succ n ih => exact pred (n + 1) ih

/-- **`e^{i(2n)π/2} = (−1)ⁿ`.** -/
theorem ellPh_hR_even (n : Int) : Eqv (ellPh (2 * n) ellHR) (ofZ (bsgn n)) := by
  induction n using int_induction_on with
  | zero => exact ellPh0 _
  | succ i ih =>
    refine eqv_trans (eqv_trans (geqP (show 2 * ((i : Int) + 1) = 2 * i + 2 by iring)) (ellPh_addI _ _ _))
      (eqv_trans (mul_respects ih ellPh2_hR) (eqv_trans (ell_ofZm1_mul _) ?_))
    rw [show -1 * bsgn (i : Int) = bsgn ((i : Int) + 1) by simp only [bsgn]; omega]; exact eqv_refl _
  | pred i ih =>
    have e : Eqv (ellPh (2 * (-(i : Int) - 1)) ellHR * ofZ (-1)) (ofZ (bsgn (-(i : Int)))) :=
      eqv_trans (mul_respects (eqv_refl _) (eqv_symm ellPh2_hR)) (eqv_trans (eqv_symm (ellPh_addI _ _ _))
        (eqv_trans (geqP (show 2 * (-(i : Int) - 1) + 2 = 2 * -(i : Int) by iring)) ih))
    refine eqv_trans (ell_cancel_m1 e) (eqv_trans (eqv_symm (ofZ_mul _ _)) ?_)
    rw [show -1 * bsgn (-(i : Int)) = bsgn (-(i : Int) - 1) by simp only [bsgn]; omega]; exact eqv_refl _
where
  geqP {a b : Int} (h : a = b) : Eqv (ellPh a ellHR) (ellPh b ellHR) := by rw [h]; exact eqv_refl _

theorem ell_2i_cI : Eqv (ellPh 1 ellHR) cI := by
  have h : Eqv (ofZ 1 * (cI * ellHR)) ⟨R.ofQ 0, R.piHalf⟩ :=
    ⟨RE.eqv [R.piHalf] (e1 := .add (.mul (.const (ofInt 1)) (.add (.mul (.const 0) (.var 0))
        (.neg (.mul (.const 1) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.const 0) (.const 0))
          (.mul (.const 1) (.var 0))))))
      (e2 := .const 0) fun v => by qrell,
     RE.eqv [R.piHalf] (e1 := .add (.mul (.const (ofInt 1)) (.add (.mul (.const 0) (.const 0))
        (.mul (.const 1) (.var 0)))) (.mul (.const 0) (.add (.mul (.const 0) (.var 0))
          (.neg (.mul (.const 1) (.const 0))))))
      (e2 := .var 0) fun v => by qrell⟩
  exact eqv_trans (exp_respects h) (eqv_trans (exp_I_mul _) ⟨R.cos_piHalf, R.sin_piHalf⟩)

/-- **`e^{i(2n+1)π/2} = i(−1)ⁿ`.** -/
theorem ellPh_hR_odd (n : Int) : Eqv (ellPh (2 * n + 1) ellHR) (ofZ (bsgn n) * cI) :=
  eqv_trans (ellPh_addI _ _ _) (mul_respects (ellPh_hR_even n) ell_2i_cI)

theorem ell_bb (n : Int) : Eqv (ofZ (bsgn n) * ofZ (bsgn n)) (ofR (R.ofQ 1)) :=
  eqv_trans (eqv_symm (ofZ_mul _ _)) (by rw [bsg_sq]; exact ofZ_one)

theorem ell_hR_alg1 (T b : Cx) (hb : Eqv (b * b) (ofR (R.ofQ 1))) : Eqv (b * (T * b)) (ofR (R.ofQ 1) * T) :=
  eqv_trans (CE.eqv [b, T] (e1 := .mul (.var 0) (.mul (.var 1) (.var 0))) (e2 := .mul (.mul (.var 0) (.var 0)) (.var 1))
    (fun v => by cering) (fun v => by cering)) (mul_respects hb (eqv_refl _))

theorem ell_hR_alg2 (T b : Cx) (hb : Eqv (b * b) (ofR (R.ofQ 1))) : Eqv (b * (T * (b * cI))) (cI * T) :=
  eqv_trans (CE.eqv [b, T] (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 0) .ci)))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul .ci (.var 1))) (fun v => by cering) (fun v => by cering))
    (eqv_trans (mul_respects hb (eqv_refl _)) (one_mul_eqv _))

theorem ell_hR_alg3 (T b : Cx) : Eqv (T * (b * cI)) (cI * (b * T)) :=
  CE.eqv [b, T] (e1 := .mul (.var 1) (.mul (.var 0) .ci)) (e2 := .mul .ci (.mul (.var 0) (.var 1)))
    (fun v => by cering) (fun v => by cering)

/-- **`θ₃(x + π/2) = θ₄(x)`.** -/
theorem ellTh3_hR (x : Cx) : Eqv (ellTh3 (x + ellHR)) (ellTh4 x) :=
  bzs_congr _ _ fun n => eqv_trans (ellTm_add 1 _ x _) (eqv_trans (mul_respects (eqv_refl _) (ellPh_hR_even n))
    (mul_comm _ _))

/-- **`θ₄(x + π/2) = θ₃(x)`.** -/
theorem ellTh4_hR (x : Cx) : Eqv (ellTh4 (x + ellHR)) (ellTh3 x) :=
  eqv_trans (ell_map_id _ _ _ fun n => eqv_trans (mul_respects (eqv_refl _) (eqv_trans (ellTm_add 1 _ x _)
    (mul_respects (eqv_refl _) (ellPh_hR_even n)))) (ell_hR_alg1 _ _ (ell_bb n))) (one_mul_eqv _)

/-- **`θ₁(x + π/2) = θ₂(x)`.** -/
theorem ellTh1_hR (x : Cx) : Eqv (ellTh1 (x + ellHR)) (ellTh2 x) := by
  have e := ell_map_id (zd_ell1 (norm_le_cxM (x + ellHR))) (zd_ell2 ell_w1 (norm_le_cxM x)) cI fun n =>
    eqv_trans (mul_respects (eqv_refl _) (eqv_trans (ellTm_add 1 _ x _)
      (mul_respects (eqv_refl _) (ellPh_hR_odd n)))) (ell_hR_alg2 _ _ (ell_bb n))
  refine eqv_trans (neg_respects (mul_respects (eqv_refl _) e)) ?_
  exact CE.eqv [ellTh2 x] (e1 := .neg (.mul .ci (.mul .ci (.var 0)))) (e2 := .var 0)
    (fun v => by cering) (fun v => by cering)

/-- **`θ₂(x + π/2) = −θ₁(x)`.** -/
theorem ellTh2_hR (x : Cx) : Eqv (ellTh2 (x + ellHR)) (-ellTh1 x) := by
  have e := ell_map_id (zd_ell2 ell_w1 (norm_le_cxM (x + ellHR))) (zd_ell1 (norm_le_cxM x)) cI fun n =>
    eqv_trans (ellTm_add 1 _ x _) (eqv_trans (mul_respects (eqv_refl _) (ellPh_hR_odd n)) (ell_hR_alg3 _ _))
  refine eqv_trans e ?_
  exact CE.eqv [bzs (ell1t x) (zd_ell1 (norm_le_cxM x))] (e1 := .mul .ci (.var 0))
    (e2 := .neg (.neg (.mul .ci (.var 0)))) (fun v => by cering) (fun v => by cering)

/-! ## The real period `π` -/

theorem ell_pR (x : Cx) : Eqv (x + ofR R.pi) ((x + ellHR) + ellHR) :=
  eqv_trans (add_respects (eqv_refl _) (ofR_add _ _))
    (CE.eqv [x, ellHR] (e1 := .add (.var 0) (.add (.var 1) (.var 1))) (e2 := .add (.add (.var 0) (.var 1)) (.var 1))
      (fun v => by cering) (fun v => by cering))

/-- **`θ₃(x + π) = θ₃(x)`.** -/
theorem ellTh3_pR (x : Cx) : Eqv (ellTh3 (x + ofR R.pi)) (ellTh3 x) :=
  eqv_trans (ellTh3_congr (ell_pR x)) (eqv_trans (ellTh3_hR _) (ellTh4_hR x))
/-- **`θ₄(x + π) = θ₄(x)`.** -/
theorem ellTh4_pR (x : Cx) : Eqv (ellTh4 (x + ofR R.pi)) (ellTh4 x) :=
  eqv_trans (ellTh4_congr (ell_pR x)) (eqv_trans (ellTh4_hR _) (ellTh3_hR x))
/-- **`θ₁(x + π) = −θ₁(x)`.** -/
theorem ellTh1_pR (x : Cx) : Eqv (ellTh1 (x + ofR R.pi)) (-ellTh1 x) :=
  eqv_trans (ellTh1_congr (ell_pR x)) (eqv_trans (ellTh1_hR _) (ellTh2_hR x))
/-- **`θ₂(x + π) = −θ₂(x)`.** -/
theorem ellTh2_pR (x : Cx) : Eqv (ellTh2 (x + ofR R.pi)) (-ellTh2 x) :=
  eqv_trans (ellTh2_congr (ell_pR x)) (eqv_trans (ellTh2_hR _) (neg_respects (ellTh1_hR x)))

/-! ## The imaginary half period `πτ/2 = iπ/2` -/

/-- `πτ/2 = iπ/2`. -/
abbrev ellHI : Cx := cI * ofR R.piHalf

/-- `q^{−1/4} = e^{π/4}`. -/
abbrev ellQ : Cx := gq (R.ofQ (invSucc 3)) (-1)

/-- The multiplier `E(x) = q^{−1/4} e^{−ix}`. -/
abbrev ellE (x : Cx) : Cx := ellQ * ellPh (-1) x

theorem ell_hI_re (j : Int) :
    Eqv (ofZ j * (cI * ellHI)) (ofR (-(R.pi * R.ofQ (ofInt (2 * j)) * R.ofQ (invSucc 3)))) :=
  ⟨RE.eqv [R.piHalf]
    (e1 := .add (.mul (.const (ofInt j)) (.add (.mul (.const 0) (.add (.mul (.const 0) (.var 0))
        (.neg (.mul (.const 1) (.const 0))))) (.neg (.mul (.const 1) (.add (.mul (.const 0) (.const 0))
          (.mul (.const 1) (.var 0)))))))
      (.neg (.mul (.const 0) (.add (.mul (.const 0) (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))))
        (.mul (.const 1) (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))))))))
    (e2 := .neg (.mul (.mul (.add (.var 0) (.var 0)) (.const (ofInt (2 * j)))) (.const (invSucc 3))))
    fun v => by qrell,
   RE.eqv [R.piHalf]
    (e1 := .add (.mul (.const (ofInt j)) (.add (.mul (.const 0) (.add (.mul (.const 0) (.const 0))
        (.mul (.const 1) (.var 0)))) (.mul (.const 1) (.add (.mul (.const 0) (.var 0))
          (.neg (.mul (.const 1) (.const 0)))))))
      (.mul (.const 0) (.add (.mul (.const 0) (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))))
        (.neg (.mul (.const 1) (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))))))))
    (e2 := .const 0) fun v => by qrell⟩

/-- `e^{ij·iπ/2} = e^{−π(2j)/4}`. -/
theorem ellPh_hI (j : Int) : Eqv (ellPh j ellHI) (gq (R.ofQ (invSucc 3)) (2 * j)) :=
  eqv_trans (exp_respects (ell_hI_re j)) (exp_ofR _)

theorem ell_hI_alg (G1 G2 P1 P2 P3 : Cx) : Eqv ((G1 * P1) * (G2 * P2)) ((G2 * P3) * ((G1 * P2) * (P1 * P3)) +
    -((G2 * P3) * ((G1 * P2) * (P1 * P3))) + (G1 * G2) * (P1 * P2)) :=
  CE.eqv [G1, G2, P1, P2, P3]
    (e1 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
    (e2 := .add (.add (.mul (.mul (.var 1) (.var 4)) (.mul (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 4))))
      (.neg (.mul (.mul (.var 1) (.var 4)) (.mul (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 4))))))
      (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))) (fun v => by cering) (fun v => by cering)

theorem ell_hI_alg2 (G1 G2 Q G3 A P Pm : Cx) (hg : Eqv (G1 * G2) (G3 * Q)) (hp : Eqv A (Pm * P)) :
    Eqv ((G1 * A) * G2) ((Q * Pm) * (G3 * P)) :=
  eqv_trans (CE.eqv [G1, A, G2] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1)) (fun v => by cering) (fun v => by cering))
    (eqv_trans (mul_respects hg hp) (CE.eqv [G3, Q, Pm, P] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3))) (fun v => by cering) (fun v => by cering)))

theorem ellPh_idx {a b : Int} (x : Cx) (h : a = b) : Eqv (ellPh a x) (ellPh b x) := by
  rw [h]; exact eqv_refl _

/-- **The imaginary half shift of a term**: `e^{−πj²/4}e^{ij(x+iπ/2)} = q^{−1/4}e^{−ix}·e^{−π(j+1)²/4}e^{i(j+1)x}`. -/
theorem ellTm_hI (j : Int) (x : Cx) : Eqv (ellTm 1 j (x + ellHI)) (ellE x * ellTm 1 (j + 1) x) := by
  have hg : Eqv (gq (R.ofQ (invSucc 3)) (1 * (j * j)) * gq (R.ofQ (invSucc 3)) (2 * j))
      (gq (R.ofQ (invSucc 3)) (1 * ((j + 1) * (j + 1))) * gq (R.ofQ (invSucc 3)) (-1)) :=
    eqv_trans (gq_mul _ _ _) (eqv_trans (gq_congr _ (by iring)) (eqv_symm (gq_mul _ _ _)))
  have hp : Eqv (ellPh j x) (ellPh (-1) x * ellPh (j + 1) x) :=
    eqv_trans (ellPh_idx x (show j = -1 + (j + 1) by iring)) (ellPh_addI (-1) (j + 1) x)
  have h1 : Eqv (ellTm 1 j (x + ellHI))
      ((gq (R.ofQ (invSucc 3)) (1 * (j * j)) * ellPh j x) * gq (R.ofQ (invSucc 3)) (2 * j)) :=
    eqv_trans (ellTm_add 1 j x ellHI) (mul_respects (eqv_refl _) (ellPh_hI j))
  have h2 := ell_hI_alg2 (gq (R.ofQ (invSucc 3)) (1 * (j * j))) (gq (R.ofQ (invSucc 3)) (2 * j))
    (gq (R.ofQ (invSucc 3)) (-1)) (gq (R.ofQ (invSucc 3)) (1 * ((j + 1) * (j + 1)))) (ellPh j x)
    (ellPh (j + 1) x) (ellPh (-1) x) hg hp
  exact eqv_trans h1 h2

theorem ell_hI_alg3 (E b T : Cx) : Eqv (b * (E * T)) (E * (b * T)) :=
  CE.eqv [E, b, T] (e1 := .mul (.var 1) (.mul (.var 0) (.var 2))) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (fun v => by cering) (fun v => by cering)

theorem ell_hI_alg4 (m E b T : Cx) : Eqv ((m * b) * (E * T)) ((m * E) * (b * T)) :=
  CE.eqv [m, E, b, T] (e1 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (fun v => by cering) (fun v => by cering)

/-- **`θ₃(x + πτ/2) = q^{−1/4}e^{−ix}θ₂(x)`.** -/
theorem ellTh3_hI (x : Cx) : Eqv (ellTh3 (x + ellHI)) (ellE x * ellTh2 x) :=
  ell_map_id _ _ _ fun _ => ellTm_hI _ x

/-- **`θ₂(x + πτ/2) = q^{−1/4}e^{−ix}θ₃(x)`.** -/
theorem ellTh2_hI (x : Cx) : Eqv (ellTh2 (x + ellHI)) (ellE x * ellTh3 x) :=
  ell_map_sh _ _ _ 1 fun n => eqv_trans (ellTm_hI _ x) (mul_respects (eqv_refl _) (ellTm_idx 1 x (by iring)))

/-- **`θ₄(x + πτ/2) = i q^{−1/4}e^{−ix}θ₁(x)`.** -/
theorem ellTh4_hI (x : Cx) : Eqv (ellTh4 (x + ellHI)) (cI * (ellE x * ellTh1 x)) := by
  have e := ell_map_id (zd_ell4 (norm_le_cxM (x + ellHI))) (zd_ell1 (norm_le_cxM x)) (ellE x) fun n =>
    eqv_trans (mul_respects (eqv_refl _) (ellTm_hI _ x)) (ell_hI_alg3 _ _ _)
  refine eqv_trans e ?_
  exact CE.eqv [ellE x, bzs (ell1t x) (zd_ell1 (norm_le_cxM x))] (e1 := .mul (.var 0) (.var 1))
    (e2 := .mul .ci (.mul (.var 0) (.neg (.mul .ci (.var 1))))) (fun v => by cering) (fun v => by cering)

/-- **`θ₁(x + πτ/2) = i q^{−1/4}e^{−ix}θ₄(x)`.** -/
theorem ellTh1_hI (x : Cx) : Eqv (ellTh1 (x + ellHI)) (cI * (ellE x * ellTh4 x)) := by
  have e := ell_map_sh (zd_ell1 (norm_le_cxM (x + ellHI))) (zd_ell4 (norm_le_cxM x)) (ofZ (-1) * ellE x) 1
    fun n => eqv_trans (mul_respects (ell_ofZ_mulE (ell_sgn_s1 n)) (eqv_trans (ellTm_hI _ x)
      (mul_respects (eqv_refl _) (ellTm_idx 1 x (by iring))))) (ell_hI_alg4 _ _ _ _)
  refine eqv_trans (neg_respects (mul_respects (eqv_refl _) (eqv_trans e (mul_respects (mul_respects
    (eqv_trans (ofZ_negE 1) (neg_respects ofZ_one)) (eqv_refl _)) (eqv_refl _))))) ?_
  exact CE.eqv [ellE x, ellTh4 x] (e1 := .neg (.mul .ci (.mul (.mul (.neg (.const 1)) (.var 0)) (.var 1))))
    (e2 := .mul .ci (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering)

/-- **The mixed shift**: `θ₃(x + π/2 + πτ/2) = i q^{−1/4}e^{−ix}θ₁(x)`. -/
theorem ellTh3_hRI (x : Cx) : Eqv (ellTh3 ((x + ellHI) + ellHR)) (cI * (ellE x * ellTh1 x)) :=
  eqv_trans (ellTh3_hR _) (ellTh4_hI x)

/-- **`θ₃(π(1+τ)/2) = 0`.** -/
theorem ellTh3_hRI_zero : Eqv (ellTh3 ((ofR (R.ofQ 0) + ellHI) + ellHR)) (ofR (R.ofQ 0)) := by
  refine eqv_trans (ellTh3_hRI _) (eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) ellTh1_zero)) ?_)
  exact CE.eqv [ellE (ofR (R.ofQ 0))] (e1 := .mul .ci (.mul (.var 0) (.const 0))) (e2 := .const 0)
    (fun v => by cering) (fun v => by cering)

/-! ## Quasi-periodicity in `τ` -/

theorem ell_pI (x : Cx) : Eqv (x + cI * ofR R.pi) ((x + ellHI) + ellHI) :=
  eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (ofR_add _ _)))
    (CE.eqv [x, ofR R.piHalf] (e1 := .add (.var 0) (.mul .ci (.add (.var 1) (.var 1))))
      (e2 := .add (.add (.var 0) (.mul .ci (.var 1))) (.mul .ci (.var 1))) (fun v => by cering) (fun v => by cering))

/-- `E(x + πτ/2) E(x) = q^{−1}e^{−2ix}`. -/
theorem ellE_two (x : Cx) : Eqv (ellE (x + ellHI) * ellE x) (gq (R.ofQ (invSucc 3)) (-4) * ellPh (-2) x) := by
  have h1 := ellPh_add (-1) x ellHI
  have h2 := ellPh_hI (-1)
  have h3 : Eqv (ellPh (-1) x * ellPh (-1) x) (ellPh (-2) x) :=
    eqv_trans (eqv_symm (ellPh_addI _ _ _)) (eqv_refl _)
  have h4 : Eqv (ellQ * ellQ * gq (R.ofQ (invSucc 3)) (2 * -1)) (gq (R.ofQ (invSucc 3)) (-4)) :=
    eqv_trans (mul_respects (gq_mul _ _ _) (eqv_refl _)) (eqv_trans (gq_mul _ _ _) (gq_congr _ (by iring)))
  refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (eqv_trans h1 (mul_respects (eqv_refl _) h2)))
    (eqv_refl _)) ?_
  refine eqv_trans (CE.eqv [ellQ, ellPh (-1) x, gq (R.ofQ (invSucc 3)) (2 * -1)]
    (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 2)) (.mul (.var 1) (.var 1)))
    (fun v => by cering) (fun v => by cering)) (mul_respects h4 h3)

theorem ell_pI_alg (E1 E0 T : Cx) : Eqv (E1 * (E0 * T)) ((E1 * E0) * T) :=
  CE.eqv [E1, E0, T] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (fun v => by cering) (fun v => by cering)

theorem ell_pI_alg' (E1 E0 T : Cx) : Eqv (cI * (E1 * (cI * (E0 * T)))) (-((E1 * E0) * T)) :=
  CE.eqv [E1, E0, T] (e1 := .mul .ci (.mul (.var 0) (.mul .ci (.mul (.var 1) (.var 2)))))
    (e2 := .neg (.mul (.mul (.var 0) (.var 1)) (.var 2))) (fun v => by cering) (fun v => by cering)

/-- **`θ₃(x + πτ) = q^{−1}e^{−2ix}θ₃(x)`.** -/
theorem ellTh3_pI (x : Cx) :
    Eqv (ellTh3 (x + cI * ofR R.pi)) ((gq (R.ofQ (invSucc 3)) (-4) * ellPh (-2) x) * ellTh3 x) :=
  eqv_trans (ellTh3_congr (ell_pI x)) (eqv_trans (ellTh3_hI _) (eqv_trans (mul_respects (eqv_refl _)
    (ellTh2_hI x)) (eqv_trans (ell_pI_alg _ _ _) (mul_respects (ellE_two x) (eqv_refl _)))))

/-- **`θ₂(x + πτ) = q^{−1}e^{−2ix}θ₂(x)`**. -/
theorem ellTh2_pI (x : Cx) :
    Eqv (ellTh2 (x + cI * ofR R.pi)) ((gq (R.ofQ (invSucc 3)) (-4) * ellPh (-2) x) * ellTh2 x) :=
  eqv_trans (ellTh2_congr (ell_pI x)) (eqv_trans (ellTh2_hI _) (eqv_trans (mul_respects (eqv_refl _)
    (ellTh3_hI x)) (eqv_trans (ell_pI_alg _ _ _) (mul_respects (ellE_two x) (eqv_refl _)))))

/-- **`θ₁(x + πτ) = −q^{−1}e^{−2ix}θ₁(x)`.** -/
theorem ellTh1_pI (x : Cx) :
    Eqv (ellTh1 (x + cI * ofR R.pi)) (-((gq (R.ofQ (invSucc 3)) (-4) * ellPh (-2) x) * ellTh1 x)) :=
  eqv_trans (ellTh1_congr (ell_pI x)) (eqv_trans (ellTh1_hI _) (eqv_trans (mul_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (ellTh4_hI x))) (eqv_trans (ell_pI_alg' _ _ _)
      (neg_respects (mul_respects (ellE_two x) (eqv_refl _))))))

/-- **`θ₄(x + πτ) = −q^{−1}e^{−2ix}θ₄(x)`.** -/
theorem ellTh4_pI (x : Cx) :
    Eqv (ellTh4 (x + cI * ofR R.pi)) (-((gq (R.ofQ (invSucc 3)) (-4) * ellPh (-2) x) * ellTh4 x)) :=
  eqv_trans (ellTh4_congr (ell_pI x)) (eqv_trans (ellTh4_hI _) (eqv_trans (mul_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (ellTh1_hI x))) (eqv_trans (ell_pI_alg' _ _ _)
      (neg_respects (mul_respects (ellE_two x) (eqv_refl _))))))

end Cx

end TDLean.Constructive
