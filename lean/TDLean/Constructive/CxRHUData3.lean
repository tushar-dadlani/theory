/-
  TDLean.Constructive.CxRHUData3 -- **L1: uniform RH with its rate as data (assembly).**

  The grid of `Cx.rh_zfhpU` with the local rates `Cx.rh_localD` and a computable maximum; the left half of the strip
  (`Cx.left_G_low`) and the assembly (`Cx.zfhp_rhU`) with every rate an explicit formula; then
  **`Cx.rh_rhUD : RiemannHypothesis → RiemannHypothesisUD`** and **`Cx.rh_iff_rhUD`**.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHUData2

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Forms with the rate as data -/

/-- **The uniform zero-free half-plane with its rate as data.** -/
def ZeroFreeHalfPlaneUD (σ0 : R) : Type :=
  ∀ m S : Nat, {k : Nat // ∀ (j S' : Nat) (s : Cx) (hs : ZStrip j s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
    R.Le (norm s) (R.ofQ (mq S)) → R.Le (σ0 + R.ofQ (invSucc m)) s.re →
      R.Le (R.ofQ (invSucc k)) (norm (zeta1 j S' s hs hS'))}

/-- **The Riemann hypothesis, uniform form, with its rate as data**: a function `(m, S, j₀) ↦ k`. -/
def RiemannHypothesisUD : Type :=
  ∀ m S j0 : Nat, {k : Nat // ∀ (j S' : Nat) (s : Cx) (hs : ZStrip j s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
    R.Le (norm s) (R.ofQ (mq S)) → R.Le (R.ofQ (invSucc j0)) s.re →
      R.Le (R.ofQ (invSucc m)) (R.abs (s.re + -R.ofQ (invSucc 1))) →
        R.Le (R.ofQ (invSucc k)) (norm (zeta1 j S' s hs hS'))}

theorem rhUD_rhU (h : RiemannHypothesisUD) : RiemannHypothesisU := fun m S j0 => ⟨(h m S j0).1, (h m S j0).2⟩

/-! ## A computable maximum -/

/-- `max (g 0, …, g n)`. -/
def fmax (g : Nat → Nat) : Nat → Nat
  | 0 => g 0
  | n + 1 => max (fmax g n) (g (n + 1))

theorem le_fmax (g : Nat → Nat) : ∀ n i, i ≤ n → g i ≤ fmax g n
  | 0, i, h => by rw [Nat.le_zero.1 h]; exact Nat.le_refl _
  | n + 1, i, h => by
    rcases Nat.lt_or_eq_of_le h with h' | h'
    · exact Nat.le_trans (le_fmax g n i (Nat.le_of_lt_succ h')) (Nat.le_max_left _ _)
    · rw [h']; exact Nat.le_max_right _ _

/-! ## The grid, with data -/

theorem zσ1 (m i : Nat) : Q.Le (invSucc 1 + invSucc m) ((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)) :=
  Q.le_add_of_nonneg_right (qms_nonneg _ _)

theorem zσ2 {m i : Nat} (hi : i ≤ 2560 * m + 1280) : Q.Le ((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)) rq52 :=
  Q.le_trans (qadd_l _ (qms_le hi)) (Q.le_of_le_of_eqv (Q.le_refl _) (sig_end m))

theorem rhzy {m S l : Nat} (hl : l ≤ 2560 * S * (m + 1)) : Q.Le (Q.abs (-(mq S) + mq l * invSucc (rgH m))) (mq S) :=
  qabs_le_of (Q.le_add_of_nonneg_right (qms_nonneg _ _)) (Q.le_trans (qadd_l _ (qms_le hl))
    (Q.le_of_le_of_eqv (Q.le_refl _) (t_end m S)))

/-- The local rate at grid square `(i, l)`, as data. -/
def zgrid (hRH : RiemannHypothesis) (m S i l : Nat) : Nat :=
  if h : i ≤ 2560 * m + 1280 ∧ l ≤ 2560 * S * (m + 1) then (rh_localD hRH m S (zσ1 m i) (zσ2 h.1) (rhzy h.2)).1 else 0

theorem zgrid_spec (hRH : RiemannHypothesis) (m S : Nat) {i l : Nat} (hi : i ≤ 2560 * m + 1280) (hl : l ≤ 2560 * S * (m + 1)) :
    ∀ s : Cx, R.Le (R.abs (s.re + -R.ofQ ((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)))) (R.ofQ (lh m)) →
      R.Le (R.abs (s.im + -R.ofQ (-(mq S) + mq l * invSucc (rgH m)))) (R.ofQ (lh m)) →
      ∀ (j' S' : Nat) (hs : ZStrip j' s) (hS : R.Le (norm s) (R.ofQ (mq S'))),
        R.Le (R.ofQ (invSucc (zgrid hRH m S i l))) (norm (zeta1 j' S' s hs hS)) := by
  unfold zgrid
  rw [dif_pos ⟨hi, hl⟩]
  exact (rh_localD hRH m S (zσ1 m i) (zσ2 hi) (rhzy hl)).2

/-- The uniform rate on the grid: the maximum of the local rates. -/
def rhzK (hRH : RiemannHypothesis) (m S : Nat) : Nat :=
  fmax (fun i => fmax (fun l => zgrid hRH m S i l) (2560 * S * (m + 1))) (2560 * m + 1280)

theorem zgrid_le (hRH : RiemannHypothesis) (m S : Nat) {i l : Nat} (hi : i ≤ 2560 * m + 1280) (hl : l ≤ 2560 * S * (m + 1)) :
    zgrid hRH m S i l ≤ rhzK hRH m S :=
  Nat.le_trans (le_fmax (fun l => zgrid hRH m S i l) _ l hl)
    (le_fmax (fun i => fmax (fun l => zgrid hRH m S i l) (2560 * S * (m + 1))) _ i hi)

/-- **`Cx.rh_zfhpU` with the rate `rhzK + 11`.** -/
theorem rh_zfhpUP (hRH : RiemannHypothesis) (m S : Nat) :
    ∀ (j S' : Nat) (s : Cx) (hs : ZStrip j s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (norm s) (R.ofQ (mq S)) → R.Le (R.ofQ (invSucc 1) + R.ofQ (invSucc m)) s.re →
        R.Le (R.ofQ (invSucc (rhzK hRH m S + 11))) (norm (zeta1 j S' s hs hS')) := by
  intro j S' s hs hS' hSs hre
  by_cases hq : Q.Le (s.re.seq 7) ⟨9, 4, by decide⟩
  · -- the grid
    have hre' : R.Le (R.ofQ (invSucc 1 + invSucc m)) s.re :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1 + invSucc m)) (e2 := .add (.const (invSucc 1)) (.const (invSucc m)))
        fun _ => Q.eqv_refl _)) hre
    have hr2 : R.Le s.re (R.ofQ ((invSucc 1 + invSucc m) + mq (2560 * m + 1280) * invSucc (rgH m))) :=
      R.le_trans (seq_hi' _ 7) (R.ofQ_le (Q.le_trans (Q.add_le_add hq (Q.le_refl _))
        (Q.le_of_le_of_eqv (by unfold rq52 Q.Le invSucc; decide) (Q.eqv_symm (sig_end m)))))
    obtain ⟨i, hi, hir⟩ := grid1 hre' hr2
    have him := R.le_trans (abs_im_le s) hSs
    have hi1 : R.Le (R.ofQ (-(mq S))) s.im :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(mq S))) (e2 := .neg (.const (mq S))) fun _ => Q.eqv_refl _))
        (R.le_trans (R.neg_le_neg him) (negabs_le _))
    have hi2 : R.Le s.im (R.ofQ (-(mq S) + mq (2560 * S * (m + 1)) * invSucc (rgH m))) :=
      R.le_trans (R.le_abs_self' _) (R.le_trans him (R.ofQ_le (Q.le_of_le_of_eqv (Q.le_refl _) (Q.eqv_symm (t_end m S)))))
    obtain ⟨l, hl, hil⟩ := grid1 hi1 hi2
    have hg := R.le_of_eqv (R.ofQ_eqv (two_g m))
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_trans (zgrid_le hRH m S hi hl) (Nat.le_add_right (rhzK hRH m S) 11))))
      (zgrid_spec hRH m S hi hl s (R.le_trans hir hg) (R.le_trans hil hg) j S' hs hS')
  · -- the right half
    have h2 : R.Le (R.ofQ 2) s.re := by
      have hlt := Q.le_of_lt (Q.lt_of_not_le hq)
      refine R.le_trans ?_ (seq_lo' _ 7)
      exact R.ofQ_le (Q.le_trans (by unfold Q.Le invSucc; decide) (Q.add_le_add hlt (Q.le_refl _)))
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left 11 (rhzK hRH m S)))) (right_low hs hS' h2)

/-- **RH ⇒ the uniform half-plane `Re s > 1/2`, with its rate as data.** -/
def rh_zfhpUD (hRH : RiemannHypothesis) : ZeroFreeHalfPlaneUD (R.ofQ (invSucc 1)) :=
  fun m S => ⟨rhzK hRH m S + 11, rh_zfhpUP hRH m S⟩

/-! ## The left half and the assembly, with data -/

/-- **`Cx.left_G_low` with the right-half rate `k1` given.** -/
theorem left_G_lowP {m S j0 k1 : Nat}
    (hk1 : ∀ (j S' : Nat) (s : Cx) (hs : ZStrip j s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (norm s) (R.ofQ (mq (S + 1))) → R.Le (R.ofQ (invSucc 1) + R.ofQ (invSucc m)) s.re →
        R.Le (R.ofQ (invSucc k1)) (norm (zeta1 j S' s hs hS'))) :
    ∀ (j S' : Nat) (s : Cx) (hs : ZStrip j s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (norm s) (R.ofQ (mq S)) → R.Le (R.ofQ (invSucc j0)) s.re →
        R.Le s.re (R.ofQ (invSucc 1 + -invSucc m)) →
          R.Le (R.ofQ (invSucc (CGX S 9 + (2 * RC j0 S ((k1 + 1) * (S + 2)) + 1)))) (norm (zeta1 j S' s hs hS')) := by
  intro j S' s hs hS' hS hj0 hre
  have hh : R.Le s.re (R.ofQ (invSucc 1)) := R.le_trans hre (R.ofQ_le (q_hm m))
  cases (inferInstance : Decidable (Q.Le (Q.abs (s.im.seq 9)) (mq 5))) with
  | isTrue hr =>
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
      (G_low_cert (E := 1) hj0 (R.le_trans hh (R.ofQ_le (by unfold Q.Le invSucc; decide))) (im_hi7 hr) hS hs hS')
  | isFalse hr =>
    have hY := im_lo4 hr
    have ht1 : R.Le (R.ofQ 1) (R.abs s.im) := R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) hY
    have hzC := refl_low (j := j0) (S := S) (c := (k1 + 1) * (S + 2)) hj0 hh hS hY
      (fun {j'} {S''} u hu hsu hSu au => by
        have hnu : R.Le (norm u) (R.ofQ (mq (S + 1))) :=
          R.le_of_eqv_of_le (norm_respects hu) (R.le_trans (norm_add_le _ _) (R.le_trans
            (R.add_le_add (R.le_of_eqv norm_ofR_one) (R.le_of_eqv_of_le (norm_neg _) hS)) (R.le_of_eqv (RE.eqv []
              (e1 := .add (.const 1) (.const (mq S))) (e2 := .const (mq (S + 1))) fun v => by qrpr))))
        have hreu : R.Le (R.ofQ (invSucc 1) + R.ofQ (invSucc m)) u.re := by
          refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm hu.1))
          refine R.le_trans ?_ (R.add_le_add (R.le_refl (R.ofQ 1)) (R.neg_le_neg hre))
          exact R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 1)) (.const (invSucc m)))
            (e2 := .add (.const 1) (.neg (.const (invSucc 1 + -invSucc m)))) fun v => by qrpr)
        have g := hk1 j' S'' u hsu hSu hnu hreu
        have h2 : R.Le (norm (zeta1 j' S'' u hsu hSu)) (R.ofQ (mq (S + 1 + 1)) * norm (zetaC j' S'' u hsu hSu au)) :=
          R.le_of_eqv_of_le (norm_respects (eqv_symm (zeta1_eq hsu hSu au))) (R.le_trans (norm_mul_le _ _)
            (R.mul_le_mul_nonneg (norm_sub1_le hnu) (norm_nonneg _)))
        exact div_out1 (R.le_trans g h2) (q_lc k1 S)) hs hS' (apart1 ht1)
    have hz2 : R.Le (norm (zetaC j S' s hs hS' (apart1 ht1))) (R.ofQ (mq (1 + 1)) * norm (zeta1 j S' s hs hS')) :=
      R.le_of_eqv_of_le (norm_respects (zetaC_inv_G hs hS' (apart1 ht1))) (R.le_trans (norm_mul_le _ _)
        (R.mul_le_mul_nonneg (norm_inv_le _ _) (norm_nonneg _)))
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))) (div_out1 (R.le_trans hzC hz2) (q_l2 _))

/-- **The left half of the strip, with its rate as data.** -/
def left_G_lowD (hz : ZeroFreeHalfPlaneUD (R.ofQ (invSucc 1))) (m S j0 : Nat) :
    {k : Nat // ∀ (j S' : Nat) (s : Cx) (hs : ZStrip j s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (norm s) (R.ofQ (mq S)) → R.Le (R.ofQ (invSucc j0)) s.re →
        R.Le s.re (R.ofQ (invSucc 1 + -invSucc m)) → R.Le (R.ofQ (invSucc k)) (norm (zeta1 j S' s hs hS'))} :=
  ⟨CGX S 9 + (2 * RC j0 S (((hz m (S + 1)).1 + 1) * (S + 2)) + 1), left_G_lowP (hz m (S + 1)).2⟩

/-- **`Cx.zfhp_rhU` with both rates given.** -/
theorem zfhp_rhUP {m S j0 kR kL : Nat}
    (hR : ∀ (j S' : Nat) (s : Cx) (hs : ZStrip j s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (norm s) (R.ofQ (mq S)) → R.Le (R.ofQ (invSucc 1) + R.ofQ (invSucc (2 * m + 1))) s.re →
        R.Le (R.ofQ (invSucc kR)) (norm (zeta1 j S' s hs hS')))
    (hL : ∀ (j S' : Nat) (s : Cx) (hs : ZStrip j s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (norm s) (R.ofQ (mq S)) → R.Le (R.ofQ (invSucc j0)) s.re →
        R.Le s.re (R.ofQ (invSucc 1 + -invSucc (2 * m + 1))) → R.Le (R.ofQ (invSucc kL)) (norm (zeta1 j S' s hs hS'))) :
    ∀ (j S' : Nat) (s : Cx) (hs : ZStrip j s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (norm s) (R.ofQ (mq S)) → R.Le (R.ofQ (invSucc j0)) s.re →
        R.Le (R.ofQ (invSucc m)) (R.abs (s.re + -R.ofQ (invSucc 1))) →
          R.Le (R.ofQ (invSucc (kR + kL))) (norm (zeta1 j S' s hs hS')) := by
  intro j S' s hs hS' hS hj0 hm
  rcases re_split hm with h | h
  · have hre : R.Le (R.ofQ (invSucc 1) + R.ofQ (invSucc (2 * m + 1))) s.re :=
      R.le_trans (R.add_le_add (R.le_refl _) h) (R.le_of_eqv (RE.eqv [s.re]
        (e1 := .add (.const (invSucc 1)) (.add (.var 0) (.neg (.const (invSucc 1))))) (e2 := .var 0) fun v => by qr2))
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (hR j S' s hs hS' hS hre)
  · have hre : R.Le s.re (R.ofQ (invSucc 1 + -invSucc (2 * m + 1))) :=
      R.le_trans (R.le_of_eqv (RE.eqv [s.re] (e1 := .var 0)
        (e2 := .add (.add (.var 0) (.neg (.const (invSucc 1)))) (.const (invSucc 1))) fun v => by qr2))
        (R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (-invSucc (2 * m + 1))) (.const (invSucc 1)))
          (e2 := .const (invSucc 1 + -invSucc (2 * m + 1))) fun v => by qrpr)))
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))) (hL j S' s hs hS' hS hj0 hre)

/-- **The uniform half-plane with data gives uniform RH with data.** -/
def zfhp_rhUD (hz : ZeroFreeHalfPlaneUD (R.ofQ (invSucc 1))) : RiemannHypothesisUD := fun m S j0 =>
  ⟨(hz (2 * m + 1) S).1 + (left_G_lowD hz (2 * m + 1) S j0).1, zfhp_rhUP (hz (2 * m + 1) S).2 (left_G_lowD hz (2 * m + 1) S j0).2⟩

/-! ## L1 -/

/-- **L1: the pointwise Riemann hypothesis gives the uniform rate as data**, a function `(m, S, j₀) ↦ k`. -/
def rh_rhUD (hRH : RiemannHypothesis) : RiemannHypothesisUD := zfhp_rhUD (rh_zfhpUD hRH)

/-- **RH ⇔ the uniform form with its rate as data is inhabited.** -/
theorem rh_iff_rhUD : RiemannHypothesis ↔ Nonempty RiemannHypothesisUD :=
  ⟨fun h => ⟨rh_rhUD h⟩, fun ⟨h⟩ => rhU_rh (rhUD_rhU h)⟩

end Cx

end TDLean.Constructive
