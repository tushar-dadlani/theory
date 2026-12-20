/-
  TDLean.Constructive.CxMolBd -- **F8 (Selberg): the mollifier coefficients are bounded by one**.

  `|α(n)| ≤ b(n)/4^{Ω(n)} ≤ 1` since the local majorant `b_p(k) ∈ {1, 2, 4ᵏ}` is at most `4ᵏ` (`Cx.alR_abs_one`);
  the smoothing `P(n) = 1 − (n/(N+1))^η` lies in `[0, 1]` (`Cx.Pmol_nonneg`, `Cx.Pmol_le_one`); hence `|β_k| ≤ 1` and
  **`|c_{ab}| = |β_aβ_b|/√((a+1)(b+1)) ≤ 1`** (`Cx.betaM_abs_le`, `Cx.cMol_abs_le`). The shifts `θ_{ab} = 2log((b+1)/(a+1))`
  satisfy `|θ_{ab}| ≤ 2log(N+1) ≤ 2k` for `a, b ≤ N < 2ᵏ` (`Cx.θab_abs_le`, `Cx.θab_bits`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWire4
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem bLoc_le_c4 (i k : Nat) : -c4 i k ≤ bLoc i k ∧ bLoc i k ≤ c4 i k := by
  unfold bLoc c4
  by_cases h0 : k = 0
  · subst h0; exact ⟨by decide, by decide⟩
  · rw [if_neg h0]
    by_cases h1 : k = 1
    · subst h1; exact ⟨by decide, by decide⟩
    · rw [if_neg h1]
      have hp : (0 : Int) ≤ 4 ^ k := Int.pow_nonneg (by decide)
      generalize (4 : Int) ^ k = p at *
      exact ⟨by omega, Int.le_refl _⟩

theorem bB_le_F4 (n : Nat) : bB n ≤ F4 n :=
  Int.le_trans Int.le_natAbs (mulN_abs_le bLoc_le_c4 n)

/-- **`|α(n)| ≤ 1`.** -/
theorem alR_abs_one (n : Nat) : R.Le (R.abs (alR n)) (R.ofQ 1) := by
  refine R.le_trans (alR_abs_le n) (R.ofQ_le ?_)
  have hF := F4_pos n
  have hB := bB_le_F4 n
  unfold Q.Le ofInt invF4; simp only [mul_num, mul_den]
  show bB n * 1 * ((1 : Nat) : Int) ≤ 1 * ((1 * (F4 n).toNat : Nat) : Int)
  rw [Nat.one_mul, Int.toNat_of_nonneg (Int.le_of_lt hF)]
  omega

theorem rneg_nonpos {x : R} (h : R.Le (R.ofQ 0) x) : R.Le (-x) (R.ofQ 0) :=
  R.le_of_le_of_eqv (R.neg_le_neg h) (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by qfm)

theorem exp_le_one_of {x : R} (h : R.Le (R.ofQ 0) x) : R.Le (R.exp (-x)) (R.ofQ 1) :=
  R.le_trans (R.exp_mono (rneg_nonpos h)) (R.le_of_eqv R.exp_zero)

theorem Pmol_nonneg {η : Q} (hη : Q.Le 0 η) (N n : Nat) : R.Le (R.ofQ 0) (Pmol η N n) := by
  unfold Pmol; split
  · rename_i h
    exact R.sub_nonneg (exp_le_one_of (R.mul_nonneg (R.ofQ_le hη) (R.sub_nonneg (R.lnat_le (by omega)))))
  · exact R.le_refl _

theorem Pmol_le_one (η : Q) (N n : Nat) : R.Le (Pmol η N n) (R.ofQ 1) := by
  unfold Pmol; split
  · exact R.le_of_le_of_eqv (R.add_le_add (R.le_refl (R.ofQ 1)) (R.neg_le_neg (R.exp_nonneg _)))
      (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 0))) (e2 := .const 1) fun _ => by qfm)
  · exact R.ofQ_le (by unfold Q.Le; decide)

theorem abs_mul_one {u v : R} (hu : R.Le (R.abs u) (R.ofQ 1)) (hv : R.Le (R.abs v) (R.ofQ 1)) :
    R.Le (R.abs (u * v)) (R.ofQ 1) :=
  R.le_trans (R.abs_mul_le_of (by unfold Q.Le; decide) hu) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) hv)
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun _ => by qfm)))

/-- **`|β_k| ≤ 1`.** -/
theorem betaM_abs_le {η : Q} (hη : Q.Le 0 η) (N k : Nat) : R.Le (R.abs (betaM η N k)) (R.ofQ 1) :=
  abs_mul_one (alR_abs_one _) (R.le_of_eqv_of_le (R.abs_of_nonneg (Pmol_nonneg hη N _)) (Pmol_le_one η N _))

/-- **`|c_{ab}| ≤ 1`.** -/
theorem cMol_abs_le {β : Nat → R} (hβ : ∀ k, R.Le (R.abs (β k)) (R.ofQ 1)) (a b : Nat) :
    R.Le (R.abs (cMol β a b)) (R.ofQ 1) := by
  have hx : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * (R.lnat a + R.lnat b)) :=
    R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.add_nn (R.lnat_nonneg a) (R.lnat_nonneg b))
  exact abs_mul_one (abs_mul_one (hβ a) (hβ b))
    (R.le_of_eqv_of_le (R.abs_of_nonneg (R.exp_nonneg _)) (exp_le_one_of hx))

/-- `hcB` with `C_b = 1`. -/
theorem cMol_betaM_bd {η : Q} (hη : Q.Le 0 η) (N a b : Nat) :
    R.Le (R.abs (cMol (betaM η N) a b)) (R.ofQ (mq 1)) :=
  R.le_trans (cMol_abs_le (betaM_abs_le hη N) a b) (R.ofQ_le (by unfold Q.Le mq ofInt; decide))

/-- **`|θ_{ab}| ≤ 2log(N+1)`** for `a, b ≤ N`. -/
theorem θab_abs_le {N a b : Nat} (ha : a ≤ N) (hb : b ≤ N) : R.Le (R.abs (θab a b)) (R.lnat N + R.lnat N) := by
  have key : ∀ u v : Nat, u ≤ N → R.Le (R.lnat u + R.lnat u + -(R.lnat v + R.lnat v)) (R.lnat N + R.lnat N) := fun u v hu =>
    R.le_trans (R.add_le_add (R.add_le_add (R.lnat_le hu) (R.lnat_le hu)) (R.neg_le_neg (R.add_nn (R.lnat_nonneg v)
      (R.lnat_nonneg v)))) (R.le_of_eqv (RE.eqv [R.lnat N] (e1 := .add (.add (.var 0) (.var 0)) (.neg (.const 0)))
        (e2 := .add (.var 0) (.var 0)) fun _ => by simp only [RE.ev]; qeqA))
  refine R.abs_le_of_both (key b a hb) (R.le_of_eqv_of_le ?_ (key a b ha))
  exact RE.eqv [R.lnat a, R.lnat b] (e1 := .neg (.add (.add (.var 1) (.var 1)) (.neg (.add (.var 0) (.var 0)))))
    (e2 := .add (.add (.var 0) (.var 0)) (.neg (.add (.var 1) (.var 1)))) fun _ => by simp only [RE.ev]; qeqA

/-- `hθ` with `R_b = 2k` for `N < 2ᵏ`. -/
theorem θab_bits {N k : Nat} (hN : N + 1 ≤ 2 ^ k) (a b : Nat) (ha : a ≤ N) (hb : b ≤ N) :
    R.Le (R.abs (θab a b)) (R.ofQ (mq (2 * k))) := by
  have h1 : R.Le (R.lnat N) (R.ofQ (mq k)) := R.le_trans (R.lnat_le (by omega)) (lnat_bits_le k)
  refine R.le_trans (θab_abs_le ha hb) (R.le_trans (R.add_le_add h1 h1) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const (mq k)) (.const (mq k))) (e2 := .const (mq (2 * k))) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt]; push_cast; iring_nf

/-! ## The pair-of-pairs exponents `ℓ` -/

theorem lnat_le_add_nn (x : Nat) {y : R} (hy : R.Le (R.ofQ 0) y) : R.Le (R.lnat x) (R.lnat x + y) :=
  R.le_of_eqv_of_le (RE.eqv [R.lnat x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun _ => by qfm)
    (R.add_le_add (R.le_refl _) hy)

/-- `log L ≤ 4 log(N+1)`, `L = lcm((a+1)(b′+1), (a′+1)(b+1))`. -/
theorem lnat_LPP_le {N a b a' b' : Nat} (ha : a ≤ N) (hb : b ≤ N) (ha' : a' ≤ N) (hb' : b' ≤ N) :
    R.Le (R.lnat (LPP a b a' b' - 1)) (R.lnat N + R.lnat N + (R.lnat N + R.lnat N)) :=
  R.le_trans (lnat_le_add_nn _ (R.lnat_nonneg _)) (R.le_trans (R.le_of_eqv (lnat_LG a b a' b'))
    (R.add_le_add (R.add_le_add (R.lnat_le ha) (R.lnat_le hb')) (R.add_le_add (R.lnat_le ha') (R.lnat_le hb))))

/-- **`ℓ_{ab,a′b′} ≤ ℓ_c + 8log(N+1)`.** -/
theorem ellPP_le (ℓc : R) {N a b a' b' : Nat} (ha : a ≤ N) (hb : b ≤ N) (ha' : a' ≤ N) (hb' : b' ≤ N) :
    R.Le (ellPP ℓc a b a' b') (ℓc + R.ofQ (mq 8) * R.lnat N) := by
  have h1 := lnat_LPP_le ha hb ha' hb'
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl ℓc) (R.add_le_add h1 h1))
    (R.neg_le_neg (R.add_nn (R.lnat_nonneg ((b + 1) * (b' + 1) - 1)) (R.lnat_nonneg ((b + 1) * (b' + 1) - 1))))) (R.le_of_eqv ?_)
  exact RE.eqv [ℓc, R.lnat N] (e1 := .add (.add (.var 0) (.add (.add (.add (.var 1) (.var 1)) (.add (.var 1) (.var 1)))
    (.add (.add (.var 1) (.var 1)) (.add (.var 1) (.var 1))))) (.neg (.add (.const 0) (.const 0))))
    (e2 := .add (.var 0) (.mul (.const (mq 8)) (.var 1))) fun _ => by qfm

/-- **`ℓ_c − 4log(N+1) ≤ ℓ_{ab,a′b′}`.** -/
theorem ellPP_ge (ℓc : R) {N a b a' b' : Nat} (hb : b ≤ N) (hb' : b' ≤ N) :
    R.Le (ℓc + -(R.ofQ (mq 4) * R.lnat N)) (ellPP ℓc a b a' b') := by
  have hD : R.Le (R.lnat ((b + 1) * (b' + 1) - 1)) (R.lnat N + R.lnat N) :=
    R.le_trans (R.le_of_eqv (lnat_D b b')) (R.add_le_add (R.lnat_le hb) (R.lnat_le hb'))
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.add_le_add (R.le_refl ℓc)
    (R.add_nn (R.lnat_nonneg (LPP a b a' b' - 1)) (R.lnat_nonneg (LPP a b a' b' - 1)))) (R.neg_le_neg (R.add_le_add hD hD)))
  exact RE.eqv [ℓc, R.lnat N] (e1 := .add (.var 0) (.neg (.mul (.const (mq 4)) (.var 1))))
    (e2 := .add (.add (.var 0) (.add (.const 0) (.const 0))) (.neg (.add (.add (.var 1) (.var 1)) (.add (.var 1) (.var 1)))))
    fun _ => by qfm

/-- **`|ℓ_{ab,a′b′}| ≤ |ℓ_c| + 8log(N+1)`.** -/
theorem ellPP_abs (ℓc : R) {N a b a' b' : Nat} (ha : a ≤ N) (hb : b ≤ N) (ha' : a' ≤ N) (hb' : b' ≤ N) :
    R.Le (R.abs (ellPP ℓc a b a' b')) (R.abs ℓc + R.ofQ (mq 8) * R.lnat N) := by
  have hN := R.lnat_nonneg N
  refine R.abs_le_of_both (R.le_trans (ellPP_le ℓc ha hb ha' hb') (R.add_le_add (R.le_abs_self' ℓc) (R.le_refl _))) ?_
  refine R.le_trans (R.neg_le_neg (ellPP_ge ℓc (a := a) (a' := a') hb hb')) (R.le_trans (R.le_of_eqv ?_)
    (R.add_le_add (R.le_trans (R.le_abs_self' (-ℓc)) (R.le_of_eqv (R.abs_neg_eqv ℓc)))
      (R.mul_le_mul_nonneg (R.ofQ_le (show Q.Le (mq 4) (mq 8) by unfold Q.Le mq ofInt; decide)) hN)))
  exact RE.eqv [ℓc, R.lnat N] (e1 := .neg (.add (.var 0) (.neg (.mul (.const (mq 4)) (.var 1)))))
    (e2 := .add (.neg (.var 0)) (.mul (.const (mq 4)) (.var 1))) fun _ => by qfm

/-- **`R′ ≥ 1`** once `N₁ + 1 ≥ (N+1)²`. -/
theorem RpP_pos {N N1 : Nat} (hN1 : (N + 1) * (N + 1) ≤ N1 + 1) {a b a' b' : Nat} (ha : a ≤ N) (hb : b ≤ N) (ha' : a' ≤ N)
    (hb' : b' ≤ N) : 1 ≤ RpP a b a' b' N1 := by
  have hA : ApP a b' ≤ (N + 1) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hB : BpP a' b ≤ (N + 1) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hg : 0 < Nat.gcd (ApP a b') (BpP a' b) := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have hA1 : 0 < A1P a b a' b' := Nat.div_pos (Nat.gcd_le_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))) hg
  have hB1 : 0 < B1P a b a' b' := Nat.div_pos (Nat.gcd_le_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))) hg
  have hA2 : A1P a b a' b' ≤ N1 + 1 := Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans hA hN1)
  have hB2 : B1P a b a' b' ≤ N1 + 1 := Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans hB hN1)
  exact Nat.le_min.mpr ⟨(Nat.le_div_iff_mul_le hA1).mpr (by omega), (Nat.le_div_iff_mul_le hB1).mpr (by omega)⟩

/-! ## The height parameter `y` near `π/2` -/

/-- **`|sin y| ≥ ½`** for `|π/2 − y| ≤ 1`. -/
theorem sin_half_of {y : R} (h : R.Le (R.abs (R.piHalf + -y)) (R.ofQ (mq 1))) :
    R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin y)) := by
  have hq := R.cos_ge_quad (Nat.le_refl 1) h
  have hdd : R.Le ((R.piHalf + -y) * (R.piHalf + -y)) (R.ofQ (mq 1) * R.ofQ (mq 1)) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (rmul_le2 h h (R.ofQ_le (ofInt_nonneg 1)) (R.abs_nonneg _)))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl (R.ofQ 1)) (R.neg_le_neg
    (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hdd))) (R.le_trans hq (R.le_trans (R.le_of_eqv (R.cos_piHalf_sub y))
      (R.le_abs_self' _))))
  exact RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .add (.const 1) (.neg (.mul (.const (invSucc 1))
    (.mul (.const (mq 1)) (.const (mq 1)))))) fun _ => by qfm

/-- **`ℓ_c = log(2cos y)`**: `−log(C₀+1) ≤ ℓ_c ≤ 0` for `cos y ≥ 1/(C₀+1)` and `|π/2 − y| ≤ ½`. -/
theorem ellc_ex {y : R} {C0 : Nat} (hc : R.Le (R.ofQ (invSucc C0)) (R.cos y))
    (hd : R.Le (R.abs (R.piHalf + -y)) (R.ofQ (invSucc 1))) :
    ∃ ℓc : R, R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos y) ∧ R.Le ℓc (R.ofQ 0) ∧ R.Le (-R.lnat C0) ℓc ∧
      R.Le (R.abs ℓc) (R.lnat C0) := by
  have hc0 : R.Le (R.ofQ 0) (R.cos y) := R.le_trans (R.ofQ_le (invSucc_nonneg C0)) hc
  have h2c : R.Le (R.cos y) (R.ofQ (mq 2) * R.cos y) :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.cos y] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun _ => by qfm))
      (R.le_trans (R.add_le_add (R.le_refl _) hc0) (R.le_of_eqv (RE.eqv [R.cos y] (e1 := .add (.var 0) (.var 0))
        (e2 := .mul (.const (mq 2)) (.var 0)) fun _ => by qfm)))
  let pb : R.PosBound (R.ofQ (mq 2) * R.cos y) := R.posBound_of_ge C0 (R.le_trans hc h2c)
  have hd1 : R.Le (R.abs (R.piHalf + -y)) (R.ofQ (mq 1)) :=
    R.le_trans hd (R.ofQ_le (by unfold Q.Le invSucc mq ofInt; decide))
  have hcos : R.Le (R.cos y) (R.ofQ (invSucc 1)) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_symm (R.sin_piHalf_sub y))))
      (R.le_trans (R.abs_sin_le_abs (Nat.le_refl 1) hd1) hd))
  have hle : R.Le (R.log _ pb) (R.ofQ 0) := by
    refine R.le_of_exp_le (R.le_trans (R.le_of_eqv (R.exp_log _ pb)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) hcos)
      (R.le_of_eqv (R.eqv_trans ?_ (R.eqv_symm R.exp_zero)))))
    exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (invSucc 1))) (e2 := .const 1) fun _ => by qfm
  have hge : R.Le (-R.lnat C0) (R.log _ pb) :=
    R.le_of_exp_le (R.le_trans (R.le_of_eqv (exp_neg_lnat C0)) (R.le_trans hc (R.le_trans h2c (R.le_of_eqv (R.eqv_symm (R.exp_log _ pb))))))
  refine ⟨R.log _ pb, R.exp_log _ pb, hle, hge, R.abs_le_of_both (R.le_trans hle (R.lnat_nonneg C0)) ?_⟩
  exact R.le_trans (R.neg_le_neg hge) (R.le_of_eqv (RE.eqv [R.lnat C0] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
    fun _ => by qfm))

end Cx

end TDLean.Constructive
