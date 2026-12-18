/-
  TDLean.Constructive.CxRHTarget -- **The target: the Riemann hypothesis as "every search halts".**

  One decidable test `Cx.rhTest n k : Bool` such that

  * **`Cx.rh_iff_halts : RiemannHypothesis ↔ ∀ n, ∃ k, rhTest n k = true`** (a Π⁰₂ sentence), and
  * **`Cx.rh_of_bound`**: for any function `K`, `(∀ n, rhTest n (K n) = true) → RiemannHypothesis` (the Π⁰₁ collapse:
    a single bound for the searches proves RH; the converse, an explicit `K` from RH, is not claimed).

  `n` is the box `Re s ≥ 1/2 + 1/(n+1)`, `‖s‖ ≤ n` of the right half (the boxes are nested and exhaust it), and `k` a level. The test
  `rhTestMS m S k` evaluates, at every point `c` of a rational mesh of the box with spacing `1/(H+1)`,
  `H = 8(L+1)(k+1) − 1` (`L` the Lipschitz constant `gzL S` of `G = (s−1)ζ(s)` on the strip piece of `Cx.rh_localP`),
  the decidable rational test `Cx.apTest` (`2/(k+1) ≤` the `k`-th approximant of `‖G(c)‖`) of `Cx.apartData`.
  The mesh is fine enough that a pass at level `k` gives `‖(s−1)ζ(s)‖ ≥ 1/(2k+2)` on the whole box (`Cx.tgt_sound`), so
  passes for all boxes give the uniform zero-free half-plane and RH (`Cx.zfhp_rhU`, `Cx.rhU_rh`); conversely RH gives a
  passing level `3k₀ + 2` for every box (`Cx.tgt_complete`, from `Cx.rh_zfhpU`).

  Centre rates alone (the searches of L1, `Cx.rh_localD`) would not do for `⇐`: L1 refutes the zero branch of the local
  dichotomy with RH itself, so passing tests at the grid centres of `Cx.rh_rhUD` do not by themselves exclude zeros
  between the centres. The mesh test replaces that step by a Lipschitz bound.

  This is a formal target, not progress on RH: RH remains open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHUData3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Finite conjunctions -/

/-- `p 0 && … && p N`. -/
def tgt_all (p : Nat → Bool) : Nat → Bool
  | 0 => p 0
  | N + 1 => tgt_all p N && p (N + 1)

theorem tgt_all_spec (p : Nat → Bool) : ∀ N, tgt_all p N = true → ∀ i, i ≤ N → p i = true
  | 0, h, i, hi => by rw [Nat.le_zero.1 hi]; exact h
  | N + 1, h, i, hi => by
    have h' : tgt_all p N = true ∧ p (N + 1) = true := by
      unfold tgt_all at h; revert h
      cases tgt_all p N <;> cases p (N + 1) <;> decide
    rcases Nat.lt_or_eq_of_le hi with hl | he
    · exact tgt_all_spec p N h'.1 i (Nat.le_of_lt_succ hl)
    · rw [he]; exact h'.2

theorem tgt_all_of (p : Nat → Bool) : ∀ N, (∀ i, i ≤ N → p i = true) → tgt_all p N = true
  | 0, h => h 0 (Nat.le_refl 0)
  | N + 1, h => by
    have h1 := tgt_all_of p N (fun i hi => h i (Nat.le_succ_of_le hi))
    have h2 := h (N + 1) (Nat.le_refl _)
    unfold tgt_all; rw [h1, h2]; rfl

/-! ## The mesh -/

/-- The Lipschitz constant of `G` on the strip pieces of radius `S`. -/
def tgt_L (S : Nat) : Nat := gzL S

/-- The mesh denominator: spacing `1/(H+1)` with `H + 1 = 8 (L+1) (k+1)`. -/
def tgt_H (S k : Nat) : Nat := 8 * (tgt_L S + 1) * k + 8 * tgt_L S + 7

/-- The left edge `σ₀ = 1/2 + 1/(m+1)`. -/
def tgt_a (m : Nat) : Q := invSucc 1 + invSucc m

/-- The number of mesh steps in `σ` (length `3`) and in `t` (length `2S`). -/
def tgt_Ni (S k : Nat) : Nat := 3 * (tgt_H S k + 1)
def tgt_Nl (S k : Nat) : Nat := 2 * S * (tgt_H S k + 1)

/-- The mesh point `(σᵢ, tₗ)`. -/
def tgt_σ (m S k i : Nat) : Q := tgt_a m + mq i * invSucc (tgt_H S k)
def tgt_t (S k l : Nat) : Q := -(mq S) + mq l * invSucc (tgt_H S k)

theorem tgt_σ_end (m S k : Nat) : Q.Eqv (tgt_a m + mq (tgt_Ni S k) * invSucc (tgt_H S k)) (tgt_a m + 3) := by
  unfold tgt_Ni; generalize tgt_H S k = H; generalize tgt_a m = a; qeq

theorem tgt_t_end (S k : Nat) : Q.Eqv (-(mq S) + mq (tgt_Nl S k) * invSucc (tgt_H S k)) (mq S) := by
  unfold tgt_Nl; generalize tgt_H S k = H; qeq

theorem tgt_hy {S k l : Nat} (hl : l ≤ tgt_Nl S k) : Q.Le (Q.abs (tgt_t S k l)) (mq S) := by
  unfold tgt_t; exact qabs_le_of (Q.le_add_of_nonneg_right (qms_nonneg _ _)) (Q.le_trans (qadd_l _ (qms_le hl))
    (Q.le_of_le_of_eqv (Q.le_refl _) (tgt_t_end S k)))

/-- The mesh point `(σᵢ, tₗ)`, clamped to the strip piece around `tₗ` (where it already lies). -/
def tgt_w (m S k i l : Nat) : Cx := clR (lσL m) (tgt_t S k l) (ctr (tgt_σ m S k i) (tgt_t S k l))

theorem tgt_hs (m S k i l : Nat) : ZStrip 2 (tgt_w m S k i l) := clR_strip (lσL_j m) _

theorem tgt_hS {m S k i l : Nat} (hl : l ≤ tgt_Nl S k) : R.Le (norm (tgt_w m S k i l)) (R.ofQ (mq (S + 4))) :=
  clR_norm (lσL_0 m) (lσL_3 m) (tgt_hy hl) _

/-- `G = (s−1)ζ(s)` at the mesh point. -/
def tgt_G (m S k i l : Nat) (hl : l ≤ tgt_Nl S k) : Cx := zeta1 2 (S + 4) (tgt_w m S k i l) (tgt_hs m S k i l) (tgt_hS hl)

/-- The test at one mesh point. -/
def tgt_pt (m S k i l : Nat) : Bool :=
  if hl : l ≤ tgt_Nl S k then apTest (norm (tgt_G m S k i l hl)) k else true

/-- **The test for the box `(m, S)` at level `k`.** -/
def rhTestMS (m S k : Nat) : Bool :=
  tgt_all (fun i => tgt_all (fun l => tgt_pt m S k i l) (tgt_Nl S k)) (tgt_Ni S k)

/-- **The test.** `n` is the box `(n, n)`; the boxes are nested, so these cover every box `(m, S)`. -/
def rhTest (n k : Nat) : Bool := rhTestMS n n k

/-! ## Arithmetic -/

theorem tgt_qa (L k : Nat) : Q.Le (mq L * invSucc (8 * (L + 1) * k + 8 * L + 7)) (invSucc (8 * k + 7)) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  have e1 : (L : Int) * 1 * ((8 : Int) * (k : Int) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 8 * ((L : Int) * (k : Int)) + 8 * (L : Int) := by iring
  have e2 : (1 : Int) * (1 * (8 * ((L : Int) + 1) * (k : Int) + 8 * (L : Int) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) =
      8 * ((L : Int) * (k : Int)) + 8 * (k : Int) + 8 * (L : Int) + 8 := by iring
  rw [e1, e2]; omega

theorem tgt_q (L k : Nat) :
    Q.Le (invSucc (2 * k + 1) + mq L * ((invSucc (8 * (L + 1) * k + 8 * L + 7) + invSucc (8 * (L + 1) * k + 8 * L + 7)) +
      (invSucc (8 * (L + 1) * k + 8 * L + 7) + invSucc (8 * (L + 1) * k + 8 * L + 7)))) (invSucc k) := by
  have hA := tgt_qa L k
  generalize invSucc (8 * (L + 1) * k + 8 * L + 7) = e at hA ⊢
  generalize mq L = l at hA ⊢
  have h1 : Q.Le (l * ((e + e) + (e + e))) ((invSucc (8 * k + 7) + invSucc (8 * k + 7)) + (invSucc (8 * k + 7) + invSucc (8 * k + 7))) :=
    Q.le_of_eqv_of_le (by qeq : Q.Eqv ((l * e + l * e) + (l * e + l * e)) (l * ((e + e) + (e + e))))
      (Q.add_le_add (Q.add_le_add hA hA) (Q.add_le_add hA hA))
  refine Q.le_trans (Q.add_le_add (Q.le_refl _) h1) (Q.le_of_le_of_eqv (Q.le_refl _) ?_)
  unfold invSucc; qeq

theorem tgt_qH (S k : Nat) :
    Q.Le (invSucc (2 * k + 1) + mq (gzL S) * ((invSucc (tgt_H S k) + invSucc (tgt_H S k)) +
      (invSucc (tgt_H S k) + invSucc (tgt_H S k)))) (invSucc k) := by
  unfold tgt_H tgt_L; exact tgt_q (gzL S) k

theorem tgt_lower {a b d : R} {q e r : Q} (ha : R.Le (R.ofQ q) a) (hab : R.Le a (b + d)) (hd : R.Le d (R.ofQ e))
    (hq : Q.Le (r + e) q) : R.Le (R.ofQ r) b := by
  have h1 : R.Le (R.ofQ q) (b + R.ofQ e) := R.le_trans ha (R.le_trans hab (R.add_le_add (R.le_refl _) hd))
  have h2 := le_sub_of h1
  have hq' : Q.Le r (q + -e) :=
    Q.le_of_add_le_add_right (Q.le_of_le_of_eqv hq (by qeq : Q.Eqv q (q + -e + e)))
  exact R.le_trans (R.ofQ_le hq') (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (q + -e))
    (e2 := .add (.const q) (.neg (.const e))) fun _ => Q.eqv_refl _)) h2)

/-- From `|x − q| ≤ e`: `q ≤ x + e`. -/
theorem tgt_abs_lo {x : R} {q e : Q} (h : R.Le (R.abs (x + -R.ofQ q)) (R.ofQ e)) : R.Le (R.ofQ q) (x + R.ofQ e) := by
  have h1 : R.Le (-R.ofQ e) (x + -R.ofQ q) := R.le_trans (R.neg_le_neg h) (negabs_le _)
  have h2 : R.Le (R.ofQ q + -R.ofQ e) x := R.le_trans (R.add_le_add (R.le_refl _) h1)
    (R.le_of_eqv (RE.eqv [x] (e1 := .add (.const q) (.add (.var 0) (.neg (.const q)))) (e2 := .var 0) fun v => by qr2))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const q) (e2 := .add (.add (.const q) (.neg (.const e))) (.const e))
    fun v => by qr2)) (R.add_le_add h2 (R.le_refl _))

theorem tgt_abs_self (t : Q) : R.Le (R.abs (R.ofQ t + -R.ofQ t)) (R.ofQ 1) :=
  R.abs_le_of_both (R.le_trans (R.le_of_eqv (R.sub_self_eqv _)) (R.ofQ_le (by decide)))
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.add (.const t) (.neg (.const t)))) (e2 := .const 0) fun v => by qr2))
      (R.ofQ_le (by decide)))

theorem tgt_negsub (a b : Cx) : Eqv (-(a + -b)) (b + -a) :=
  ⟨RE.eqv [a.re, b.re] (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qr2,
   RE.eqv [a.im, b.im] (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qr2⟩

theorem tgt_addsub (a b : Cx) : Eqv a (b + (a + -b)) :=
  ⟨RE.eqv [a.re, b.re] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qr2,
   RE.eqv [a.im, b.im] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qr2⟩

/-- `9/4`. -/
abbrev tgt_94 : Q := ⟨9, 4, by decide⟩

/-! ## Soundness: a pass bounds `(s−1)ζ(s)` on the whole box -/

theorem tgt_lσ_le (m : Nat) : Q.Le (lσL m) (tgt_a m) := by unfold tgt_a; exact qadd_l _ (invSucc_anti (by omega))

theorem tgt_e_le (S k : Nat) : Q.Le (invSucc (tgt_H S k) + invSucc (tgt_H S k)) (invSucc 3) :=
  Q.le_trans (Q.add_le_add (invSucc_anti (show 7 ≤ tgt_H S k by unfold tgt_H; omega))
    (invSucc_anti (show 7 ≤ tgt_H S k by unfold tgt_H; omega))) (by unfold Q.Le invSucc; decide)

/-- **Soundness.** A pass of the box `(m, S)` at level `k` gives `‖(s−1)ζ(s)‖ ≥ 1/(2k+13)` on the box. -/
theorem tgt_sound {m S k : Nat} (hT : rhTestMS m S k = true) :
    ∀ (j S' : Nat) (s : Cx) (hs : ZStrip j s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (norm s) (R.ofQ (mq S)) → R.Le (R.ofQ (invSucc 1) + R.ofQ (invSucc m)) s.re →
        R.Le (R.ofQ (invSucc (2 * k + 1 + 11))) (norm (zeta1 j S' s hs hS')) := by
  intro j S' s hs hS' hSs hre
  by_cases hq : Q.Le (s.re.seq 7) tgt_94
  · have hre' : R.Le (R.ofQ (tgt_a m)) s.re :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (tgt_a m)) (e2 := .add (.const (invSucc 1)) (.const (invSucc m)))
        fun _ => by unfold tgt_a; exact Q.eqv_refl _)) hre
    have hreH : R.Le s.re (R.ofQ (tgt_94 + invSucc 7)) := R.le_trans (seq_hi' _ 7) (R.ofQ_le (Q.add_le_add hq (Q.le_refl _)))
    have ha0 : Q.Le 0 (tgt_a m) := by unfold tgt_a; exact Q.add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)
    have hr2 : R.Le s.re (R.ofQ (tgt_a m + mq (tgt_Ni S k) * invSucc (tgt_H S k))) :=
      R.le_trans hreH (R.ofQ_le (Q.le_of_le_of_eqv (Q.le_trans (by unfold Q.Le invSucc; decide : Q.Le (tgt_94 + invSucc 7) (0 + 3))
        (Q.add_le_add ha0 (Q.le_refl 3))) (Q.eqv_symm (tgt_σ_end m S k))))
    obtain ⟨i, hi, hir⟩ := grid1 hre' hr2
    have him := R.le_trans (abs_im_le s) hSs
    have hi1 : R.Le (R.ofQ (-(mq S))) s.im :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(mq S))) (e2 := .neg (.const (mq S))) fun _ => Q.eqv_refl _))
        (R.le_trans (R.neg_le_neg him) (negabs_le _))
    have hi2 : R.Le s.im (R.ofQ (-(mq S) + mq (tgt_Nl S k) * invSucc (tgt_H S k))) :=
      R.le_trans (R.le_abs_self' _) (R.le_trans him (R.ofQ_le (Q.le_of_le_of_eqv (Q.le_refl _) (Q.eqv_symm (tgt_t_end S k)))))
    obtain ⟨l, hl, hil⟩ := grid1 hi1 hi2
    -- the test at the mesh point
    have hpt : tgt_pt m S k i l = true :=
      tgt_all_spec _ _ (tgt_all_spec _ _ hT i hi) l hl
    have hc : R.Le (R.ofQ (invSucc k)) (norm (tgt_G m S k i l hl)) := by
      unfold tgt_pt at hpt; rw [dif_pos hl] at hpt; exact apTest_sound hpt
    have hcG : R.Le (R.ofQ (invSucc k)) (norm (Gz (lσL_j m) (lσL_0 m) (lσL_3 m) (tgt_hy hl) (ctr (tgt_σ m S k i) (tgt_t S k l)))) :=
      R.le_trans hc (R.le_of_eqv (norm_respects (zeta1_resp _ _ _ _ (eqv_refl _))))
    -- the Lipschitz bound of `G` on the strip piece around `tₗ`
    have hj := lσL_j m
    have h0 := lσL_0 m
    have h3 := lσL_3 m
    have hy := tgt_hy hl
    obtain ⟨ω, hd⟩ := zeta1_hasDerivE 2 (S + 4)
    have hder := Gz_der hj h0 h3 hy hd
    have lip : ∀ w w', Reg (lσL m) (tgt_t S k l) w → Reg (lσL m) (tgt_t S k l) w' →
        R.Le (norm (Gz hj h0 h3 hy w + -Gz hj h0 h3 hy w')) (R.ofQ (mq (gzL S)) * norm (w + -w')) :=
      fun w w' hw hw' => reg_lip h0 (fun h => Gz_resp hj h0 h3 hy h)
        (fun a b ha hb hab => deriv_lip (fun h ha => reg_resp h ha) hder (fun z _ => Gz'_bd hj h0 h3 hy z)
          (fun h => Gz_resp hj h0 h3 hy h) ha hb hab) hw hw'
    have he := tgt_e_le S k
    have hregS : Reg (lσL m) (tgt_t S k l) s :=
      ⟨R.le_trans (R.ofQ_le (tgt_lσ_le m)) hre', R.le_trans hreH (R.ofQ_le (by unfold Q.Le invSucc; decide)),
        R.le_trans hil (R.ofQ_le (Q.le_trans he (by unfold Q.Le invSucc; decide)))⟩
    have hσ3 : R.Le (R.ofQ (tgt_σ m S k i)) (R.ofQ 3) := by
      have hlo := tgt_abs_lo hir
      exact R.le_trans hlo (R.le_trans (R.add_le_add hreH (R.ofQ_le he)) (R.le_of_eqv_of_le (RE.eqv []
        (e1 := .add (.const (tgt_94 + invSucc 7)) (.const (invSucc 3)))
        (e2 := .const (tgt_94 + invSucc 7 + invSucc 3)) fun _ => Q.eqv_refl _) (R.ofQ_le (by unfold Q.Le invSucc; decide))))
    have hregC : Reg (lσL m) (tgt_t S k l) (ctr (tgt_σ m S k i) (tgt_t S k l)) :=
      ⟨R.ofQ_le (by unfold tgt_σ; exact Q.le_trans (tgt_lσ_le m) (Q.le_add_of_nonneg_right (qms_nonneg _ _))), hσ3,
        tgt_abs_self _⟩
    have hdist : R.Le (norm (s + -ctr (tgt_σ m S k i) (tgt_t S k l)))
        (R.ofQ ((invSucc (tgt_H S k) + invSucc (tgt_H S k)) + (invSucc (tgt_H S k) + invSucc (tgt_H S k)))) :=
      R.le_trans (R.add_le_add hir hil) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (invSucc (tgt_H S k) + invSucc (tgt_H S k))) (.const (invSucc (tgt_H S k) + invSucc (tgt_H S k))))
        (e2 := .const ((invSucc (tgt_H S k) + invSucc (tgt_H S k)) + (invSucc (tgt_H S k) + invSucc (tgt_H S k)))) fun _ => Q.eqv_refl _))
    have hL := lip s _ hregS hregC
    have hD : R.Le (norm (Gz hj h0 h3 hy (ctr (tgt_σ m S k i) (tgt_t S k l)) + -Gz hj h0 h3 hy s))
        (R.ofQ (mq (gzL S) * ((invSucc (tgt_H S k) + invSucc (tgt_H S k)) + (invSucc (tgt_H S k) + invSucc (tgt_H S k))))) :=
      R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects (eqv_symm (tgt_negsub _ _))) (norm_neg _)))
        (R.le_trans hL (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hdist) (R.le_of_eqv (ofQ_mulE _ _))))
    have htri : R.Le (norm (Gz hj h0 h3 hy (ctr (tgt_σ m S k i) (tgt_t S k l))))
        (norm (Gz hj h0 h3 hy s) + norm (Gz hj h0 h3 hy (ctr (tgt_σ m S k i) (tgt_t S k l)) + -Gz hj h0 h3 hy s)) :=
      R.le_trans (R.le_of_eqv (norm_respects (tgt_addsub _ _))) (norm_add_le _ _)
    have hGs := tgt_lower hcG htri hD (tgt_qH S k)
    have hEq : Eqv (Gz hj h0 h3 hy s) (zeta1 j S' s hs hS') := Gz_eq hj h0 h3 hy hregS hs hS'
    have hfin : R.Le (R.ofQ (invSucc (2 * k + 1))) (norm (zeta1 j S' s hs hS')) :=
      R.le_trans hGs (R.le_of_eqv (norm_respects hEq))
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right (2 * k + 1) 11))) hfin
  · have h2 : R.Le (R.ofQ 2) s.re := by
      have hlt := Q.le_of_lt (Q.lt_of_not_le hq)
      refine R.le_trans ?_ (seq_lo' _ 7)
      exact R.ofQ_le (Q.le_trans (by unfold Q.Le invSucc; decide) (Q.add_le_add hlt (Q.le_refl _)))
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left 11 _))) (right_low hs hS' h2)

/-! ## Completeness: RH gives a passing level for every box -/

/-- **Completeness.** The uniform zero-free half-plane gives, for each box, a level at which the test passes. -/
theorem tgt_complete (hz : ZeroFreeHalfPlaneU (R.ofQ (invSucc 1))) (m S : Nat) : ∃ k, rhTestMS m S k = true := by
  obtain ⟨k0, hk0⟩ := hz (2 * m + 1) (S + 4)
  refine ⟨3 * k0 + 2, ?_⟩
  refine tgt_all_of _ _ (fun i _ => tgt_all_of _ _ (fun l _ => ?_))
  unfold tgt_pt
  by_cases hl : l ≤ tgt_Nl S (3 * k0 + 2)
  · rw [dif_pos hl]
    have hj := lσL_j m
    have h0 := lσL_0 m
    have h3 := lσL_3 m
    have hy := tgt_hy hl
    have hre : R.Le (R.ofQ (invSucc 1) + R.ofQ (invSucc (2 * m + 1))) (tgt_w m S (3 * k0 + 2) i l).re :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 1)) (.const (invSucc (2 * m + 1))))
        (e2 := .const (lσL m)) fun _ => Q.eqv_refl _)) (R.clampQ_lo _ _ _)
    exact apTest_complete (hk0 2 (S + 4) (tgt_w m S (3 * k0 + 2) i l) (tgt_hs m S (3 * k0 + 2) i l) (tgt_hS hl) (tgt_hS hl) hre)
  · rw [dif_neg hl]

/-! ## The target -/

/-- **The Riemann hypothesis is equivalent to: every search halts.** -/
theorem rh_iff_halts : RiemannHypothesis ↔ ∀ n, ∃ k, rhTest n k = true := by
  constructor
  · intro hRH n
    exact tgt_complete (rh_zfhpU hRH) _ _
  · intro h
    refine rhU_rh (zfhp_rhU (fun m S => ?_))
    obtain ⟨k, hk⟩ := h (m + S)
    refine ⟨2 * k + 1 + 11, fun j S' s hs hS' hSs hre => tgt_sound hk j S' s hs hS' ?_ ?_⟩
    · exact R.le_trans hSs (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr (Nat.le_add_left S m))))
    · exact R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_anti (Nat.le_add_right m S)))) hre

/-- **The Π⁰₁ collapse**: one bound `K` for all the searches proves the Riemann hypothesis. -/
theorem rh_of_bound (K : Nat → Nat) (hK : ∀ n, rhTest n (K n) = true) : RiemannHypothesis :=
  rh_iff_halts.2 (fun n => ⟨K n, hK n⟩)

end Cx

end TDLean.Constructive
