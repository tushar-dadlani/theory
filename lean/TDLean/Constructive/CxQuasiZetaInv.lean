/-
  TDLean.Constructive.CxQuasiZetaInv -- **W835: the `1/ζ` rung of the quasi-RH ladder at every rational
  `σ ∈ [½, 1)`** (move 8 of `docs/rh_status.md`).

  * **`Cx.ZetaInvRung σ`**: for every rational `θ > σ` and every `n`, one constant `C` with
    `|s − 1|² ≤ C·2^{⌊log₂(T+7)⌋/(n+1)}·|(s−1)ζ(s)|²` on `θ ≤ Re s ≤ 2`, `|Im s| ≤ T` (that is
    `1/ζ ≪ T^{ε}`, `ε ≈ 1/(n+1)`, with a constant free of the rates).
  * **`Cx.zfhpU_zetaInv`**: `ZeroFreeHalfPlaneU σ → ZetaInvRung σ` (`Cx.zeta_epsX` at the shifted edge `sLo3`).
  * **`Cx.zetaInv_zfhp`**: `ZetaInvRung σ → ZeroFreeHalfPlane σ` at every rational `σ`: near `s = 1` (`‖s‖ ≤ 7`) the
    unconditional bound `Cx.kb7_low`, for `Re s ≥ 3/2` the Möbius series (`Cx.st_caseA`), elsewhere `|s − 1| ≥ 1`
    and the rung.
  * `Cx.qladder_iff_zetaInv`: `QLadder σ ↔ ZetaInvRung σ`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQuasiLadder
import TDLean.Constructive.CxRHKB
import TDLean.Constructive.CxRHPrefix

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-- **The `1/ζ` rung**: `1/ζ ≪ T^ε` on `θ ≤ Re s ≤ 2` for every rational `θ > σ`, rate-free constants. -/
def ZetaInvRung (σ : Q) : Prop :=
  ∀ θ : Q, Q.Lt σ θ → ∀ n : Nat, ∃ C : Nat, ∀ (T : Nat) (s : Cx) (j' S' : Nat) (hs : ZStrip j' s)
    (hS : R.Le (norm s) (R.ofQ (mq S'))), R.Le (R.ofQ θ) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (normSq (s + -ofR (R.ofQ 1))) (R.ofQ (mq (C * 2 ^ (Nat.log2 (T + 7) / (n + 1)))) * normSq (zeta1 j' S' s hs hS))

/-- **Zero-free ⇒ `1/ζ` small**, at one `θ ∈ (σ, 1)`. -/
theorem zfhpU_zetaInv1 {σ0 θ : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) (hhalf : Q.Le (invSucc 1) σ0)
    (hθ : Q.Lt σ0 θ) (hθ1 : Q.Lt θ 1) (n : Nat) : ∃ C : Nat, ∀ (T : Nat) (s : Cx) (j' S' : Nat) (hs : ZStrip j' s)
    (hS : R.Le (norm s) (R.ofQ (mq S'))), R.Le (R.ofQ θ) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (normSq (s + -ofR (R.ofQ 1))) (R.ofQ (mq (C * 2 ^ (Nat.log2 (T + 7) / (n + 1)))) * normSq (zeta1 j' S' s hs hS)) := by
  have hdp := q_sub_pos hθ
  obtain ⟨M, hM⟩ : ∃ M, M = 18 * (θ + -σ0).den := ⟨_, rfl⟩
  have hsum : Q.Le (σ1 (sLo (sLo3 σ0 M M) M M) M + (invSucc M + invSucc M)) θ := by
    refine Q.le_of_eqv_of_le (Q.eqv_symm (small3_eqv σ0 M)) (Q.le_trans (Q.add_le_add (Q.le_refl σ0)
      (show Q.Le (q4505 * invSucc M) (θ + -σ0) by rw [hM]; exact q_d18 _ hdp)) (Q.le_of_eqv (by qcv)))
  have hσθ : Q.Lt (σ1 (sLo (sLo3 σ0 M M) M M) M) θ :=
    q_lt_of_add M (Q.le_trans (Q.add_le_add (Q.le_refl _) (le_add_of_nonneg_right (invSucc_nonneg M))) hsum)
  have hσ1le1 : Q.Le (σ1 (sLo (sLo3 σ0 M M) M M) M) 1 := Q.le_of_lt (Q.lt_trans hσθ hθ1)
  have hsm : Q.Le (sLo (sLo3 σ0 M M) M M) (σ1 (sLo (sLo3 σ0 M M) M M) M) :=
    le_add_of_nonneg_right (Q.add_nonneg (w4_nonneg _) (invSucc_nonneg _))
  have hLs : Q.Le (sLo3 σ0 M M + invSucc M) (sLo (sLo3 σ0 M M) M M) :=
    Q.le_trans (le_add_of_nonneg_right (w4_nonneg _)) (le_add_of_nonneg_right (q_th_nn _))
  have hσ' := sLo3_ge σ0 M
  have hs1 : Q.Le (sLo3 σ0 M M + invSucc M) 1 := Q.le_trans hLs (Q.le_trans hsm hσ1le1)
  have hσ0M : Q.Le (σ0 + invSucc M) (sLo3 σ0 M M + invSucc M) := Q.add_le_add hσ' (Q.le_refl _)
  have hj : Q.Le (invSucc 1) (σ0 + invSucc M) := Q.le_trans hhalf (le_add_of_nonneg_right (invSucc_nonneg _))
  have h0 : Q.Le 0 (σ0 + invSucc M) := Q.le_trans (invSucc_nonneg 1) hj
  have h1 : Q.Le (σ0 + invSucc M) 1 := Q.le_trans hσ0M hs1
  have hm : Q.Le (mq 4 * rho M) 1 := by
    have hM18 : 18 ≤ M := by have := (θ + -σ0).den_pos; omega
    unfold Q.Le mq ofInt rho invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  have hle : Q.Le (sLo3 σ0 M M) θ :=
    Q.le_trans (le_add_of_nonneg_right (invSucc_nonneg M)) (Q.le_trans hLs (Q.le_trans hsm (Q.le_of_lt hσθ)))
  exact ⟨epsCX 1 M n, fun T s j' S' hs hS hre h2 hT =>
    zeta_epsX hz (j := 1) hj h0 h1 hm n T hs hS (R.le_trans (R.ofQ_le hle) hre) h2 hT⟩

/-- **Zero-free ⇒ the `1/ζ` rung**, at every `½ ≤ σ < 1`. -/
theorem zfhpU_zetaInv {σ : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ)) (hσ : Q.Le (invSucc 1) σ) (hσ1 : Q.Lt σ 1) :
    ZetaInvRung σ :=
  beyond_one (P := fun θ => ∀ n : Nat, ∃ C : Nat, ∀ (T : Nat) (s : Cx) (j' S' : Nat) (hs : ZStrip j' s)
    (hS : R.Le (norm s) (R.ofQ (mq S'))), R.Le (R.ofQ θ) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (normSq (s + -ofR (R.ofQ 1))) (R.ofQ (mq (C * 2 ^ (Nat.log2 (T + 7) / (n + 1)))) * normSq (zeta1 j' S' s hs hS)))
    hσ1 (fun a b h hab n => by
      obtain ⟨C, hC⟩ := h n
      exact ⟨C, fun T s j' S' hs hS hre => hC T s j' S' hs hS (R.le_trans (R.ofQ_le hab) hre)⟩)
    (fun _ hθ hθ1 n => zfhpU_zetaInv1 hz hσ hθ hθ1 n)

/-- `‖s‖ ≥ 47/8` gives `‖s − 1‖ ≥ 1`. -/
theorem zi_far {s : Cx} (h : R.Le (R.ofQ ⟨47, 8, by decide⟩) (norm s)) : R.Le (R.ofQ (invSucc 0)) (norm (s + -ofR (R.ofQ 1))) := by
  have hn : R.Le (norm s) (norm (s + -ofR (R.ofQ 1)) + R.ofQ 1) :=
    R.le_of_eqv_of_le (norm_respects (bk3 s _)) (R.le_trans (norm_add_le _ _)
      (R.add_le_add (R.le_refl _) (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (by decide)))))))
  have t := R.add_le_add (R.le_trans h hn) (R.le_refl (-R.ofQ 1))
  refine R.le_trans ?_ (R.le_trans t (R.le_of_eqv (RE.eqv [norm (s + -ofR (R.ofQ 1))]
    (e1 := .add (.add (.var 0) (.const 1)) (.neg (.const 1))) (e2 := .var 0) fun v => by qr2)))
  exact R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide : Q.Le (invSucc 0) ⟨39, 8, by decide⟩))
    (R.le_of_eqv (RE.eqv [] (e1 := .const ⟨39, 8, by decide⟩) (e2 := .add (.const ⟨47, 8, by decide⟩) (.neg (.const 1)))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; rfl))

/-- **The `1/ζ` rung ⇒ the pointwise zero-free half-plane**, at every rational `σ`. -/
theorem zetaInv_zfhp {σ : Q} (h : ZetaInvRung σ) : ZeroFreeHalfPlane (R.ofQ σ) := by
  intro j S s hs hS m hre
  obtain ⟨C, hC⟩ := h _ (q_half_lt_rat (σ := σ) m) 0
  have hθ : R.Le (R.ofQ (σ + invSucc (2 * m + 1))) s.re :=
    R.le_trans (R.le_trans (R.ofQ_le (Q.add_le_add (Q.le_refl σ) (invSucc_anti (by omega : m ≤ 2 * m + 1))))
      (R.le_of_eqv (R.eqv_symm R.ofQ_add))) hre
  by_cases hq : Q.Le (s.re.seq 7) ⟨15, 8, by decide⟩
  · have h2 : R.Le s.re (R.ofQ 2) :=
      R.le_trans (seq_hi' _ 7) (R.ofQ_le (Q.le_trans (Q.add_le_add hq (Q.le_refl _)) (by unfold Q.Le invSucc; decide)))
    by_cases hn : Q.Le ((norm s).seq 7) 6
    · have h7 : R.Le (norm s) (R.ofQ (mq 7)) :=
        R.le_trans (seq_hi' _ 7) (R.ofQ_le (Q.le_trans (Q.add_le_add hn (Q.le_refl _)) (by unfold Q.Le mq ofInt invSucc; decide)))
      exact ⟨_, kb7_low hs hS h7⟩
    · have hge : R.Le (R.ofQ ⟨47, 8, by decide⟩) (norm s) := by
        have hlt := Q.le_of_lt (Q.lt_of_not_le hn)
        refine R.le_trans ?_ (seq_lo' _ 7)
        exact R.ofQ_le (Q.le_trans (by unfold Q.Le invSucc; decide) (Q.add_le_add hlt (Q.le_refl _)))
      have hb := hC (R.bound (R.abs s.im)) s j S hs hS hθ h2 (le_bound_mq _)
      generalize C * 2 ^ (Nat.log2 (R.bound (R.abs s.im) + 7) / (0 + 1)) = D at hb
      have h1 := one_le_nsq (zi_far hge)
      generalize 2 * (0 + 1) * (0 + 1) + 1 = A at h1
      have hAD : R.Le (R.ofQ 1) (R.ofQ (mq (A * D + 1)) * normSq (zeta1 j S s hs hS)) := by
        refine R.le_trans h1 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hb) ?_)
        refine R.le_trans (R.le_of_eqv (RE.eqv [normSq (zeta1 j S s hs hS)]
          (e1 := .mul (.const (mq A)) (.mul (.const (mq D)) (.var 0))) (e2 := .mul (.const (mq A * mq D)) (.var 0))
          fun v => by qr2)) (R.mul_le_mul_nonneg (R.ofQ_le ?_) (normSq_nonneg _))
        unfold Q.Le mq ofInt; simp only [mul_num, mul_den]; push_cast; omega
      exact ⟨_, pfx_inv_norm (by omega) hAD⟩
  · have h32 : R.Le (R.ofQ 1 + R.ofQ (invSucc 1)) s.re := by
      have hlt := Q.le_of_lt (Q.lt_of_not_le hq)
      refine R.le_trans (R.le_of_eqv R.ofQ_add) (R.le_trans ?_ (seq_lo' _ 7))
      exact R.ofQ_le (Q.le_trans (by unfold Q.Le invSucc; decide) (Q.add_le_add hlt (Q.le_refl _)))
    exact ⟨_, st_caseA hs hS h32⟩

/-- **The ladder from the `1/ζ` rung.** -/
theorem qladder_of_zetaInv {σ : Q} (hσ : Q.Le (invSucc 1) σ) (hσ1 : Q.Lt σ 1) (h : ZetaInvRung σ) : QLadder σ :=
  qladder_of_zfhp hσ hσ1 (zetaInv_zfhp h)

theorem qladder_iff_zetaInv {σ : Q} (hσ : Q.Le (invSucc 1) σ) (hσ1 : Q.Lt σ 1) :
    QLadder σ ↔ ZetaInvRung σ :=
  ⟨fun h => zfhpU_zetaInv h.zfhU hσ hσ1, qladder_of_zetaInv hσ hσ1⟩

end Cx

end TDLean.Constructive
