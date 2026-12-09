import TDLean.Millennium.BSDRVZ4
import TDLean.Millennium.BSDRVZK4
import TDLean.Constructive.CxDirPoly

/-!
# Route T, M1, piece (b3), part 1: `∫_ℝ Σ_j = Σ_j ∫_ℝ` for dominated series of functions, choice-free

The generic interchange behind the `Σ_n Σ_{k≠0} ∫` step of the class Mellin integral (`docs/rvz_scoping.md`
§4.1, T1a). For a family of terms `F N j : ℝ → ℂ` (the index `N` is the box `[−N, N]`; in the applications the
terms are clamped to the box, as in `BSDRVZ4.rvS1`) assume

* **uniform domination on the box**: `‖F N j t‖ ≤ K_D(N) (j+1)^{−2}` for all `t` (`DBound … 0`);
* **uniform continuity** of every term on `[−N, N]`, with explicit moduli `ω N j`;
* **truncations dominated uniformly in `N`**: `‖∫_{−N}^{N} F N j‖ ≤ K_B (j+1)^{−2}` for `N ≥ 1`;
* **each term converges**: `∫_{−N}^{N} F N j → I_j` as `N → ∞` (with `‖I_j‖ ≤ K_B (j+1)^{−2}`).

Then the sum function `G_N(t) = Σ_j F N j t` (`sdG`, a `dLim`) is uniformly continuous on `[−N, N]` (`sdG_uci`) and

    **`∫_{−N}^{N} G_N → Σ_j I_j`** (`sdc_lim`): for every `k` there is `N₀` with
    `‖∫_{−N}^{N} G_N − Σ_j I_j‖ ≤ 1/(k+1)` for all `N ≥ N₀`.

Proof: cut the `j`-sum at `J = dμ(K_B, 0, 5k+4)` (tail of `Σ I_j` and of `Σ_j ∫ F N j`, uniformly in `N`, by the
domination of truncations), take `N` past the finitely many per-term moduli (`sdc_fin`), and replace `G_N` on the
box by a partial sum `Σ_{j ≤ J'}` (uniform convergence, `intI_close`), whose integral is the finite sum of the
integrals (`intI_dsum`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-- `(j+1)^{−2}` in the `DBound` normalisation. -/
abbrev sdR (j : Nat) : R := R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) j

/-- **Finitely many limits at once**: if `A N j → I j` for every `j`, then `‖Σ_{j ≤ J} (A N j − I j)‖ ≤ (J+1)/(k+1)`
for all large `N`. -/
theorem sdc_fin {A : Nat → Nat → Cx} {I : Nat → Cx}
    (h : ∀ j k, ∃ N0, ∀ N, N0 ≤ N → R.Le (norm (A N j + -I j)) (R.ofQ (invSucc k))) (k : Nat) :
    ∀ J, ∃ N0, ∀ N, N0 ≤ N → R.Le (norm (dsum (fun j => A N j) J + -dsum I J)) (R.ofQ (mq (J + 1) * invSucc k))
  | 0 => by
    obtain ⟨N0, hN0⟩ := h 0 k
    exact ⟨N0, fun N hN => R.le_trans (hN0 N hN) (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc k))
      (e2 := .const (mq (0 + 1) * invSucc k)) fun v => by rkq))⟩
  | J + 1 => by
    obtain ⟨N1, h1⟩ := sdc_fin h k J
    obtain ⟨N2, h2⟩ := h (J + 1) k
    refine ⟨N1 + N2, fun N hN => ?_⟩
    have a1 := h1 N (by omega)
    have a2 := h2 N (by omega)
    change R.Le (norm (dsum (fun j => A N j) J + A N (J + 1) + -(dsum I J + I (J + 1)))) _
    have e : Eqv (dsum (fun j => A N j) J + A N (J + 1) + -(dsum I J + I (J + 1)))
        ((dsum (fun j => A N j) J + -dsum I J) + (A N (J + 1) + -I (J + 1))) :=
      CE.eqv [dsum (fun j => A N j) J, A N (J + 1), dsum I J, I (J + 1)]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
        (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) (fun v => by cering) (fun v => by cering)
    refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add a1 a2) (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.const (mq (J + 1) * invSucc k)) (.const (invSucc k)))
      (e2 := .const (mq (J + 1 + 1) * invSucc k)) fun v => by rkq

/-- The five-piece error budget: `1/(2k₁+2) + 4/(k₁+1) ≤ 1/(k+1)` at `k₁ = 5k + 4`. -/
theorem sdc_budget (k : Nat) :
    R.Le (R.ofQ (invSucc (2 * (5 * k + 4) + 1)) + (R.ofQ (invSucc (5 * k + 4)) + (R.ofQ (invSucc (5 * k + 4)) +
      R.ofQ (invSucc (5 * k + 4) + invSucc (5 * k + 4))))) (R.ofQ (invSucc k)) := by
  refine R.le_trans (R.add_le_add (R.ofQ_le (invSucc_anti (show 5 * k + 4 ≤ 2 * (5 * k + 4) + 1 by omega))) (R.le_refl _))
    (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.const (invSucc (5 * k + 4))) (.add (.const (invSucc (5 * k + 4)))
      (.add (.const (invSucc (5 * k + 4))) (.const (invSucc (5 * k + 4) + invSucc (5 * k + 4))))))
    (e2 := .const (invSucc k)) fun v => by rkq

theorem sdc_alg (G S D' D T L : Cx) (e : Eqv S D') :
    Eqv (G + -L) ((G + -S) + ((D' + -D) + ((D + -T) + (T + -L)))) :=
  eqv_trans (CE.eqv [G, S, D', D, T, L] (e1 := .add (.var 0) (.neg (.var 5)))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.add (.var 1) (.neg (.var 3))) (.add (.add (.var 3) (.neg (.var 4))) (.add (.var 4) (.neg (.var 5))))))
    (fun v => by cering) (fun v => by cering))
    (add_respects (eqv_refl _) (add_respects (add_respects e (eqv_refl _)) (eqv_refl _)))

section
variable {F : Nat → Nat → R → Cx} {KD : Nat → Nat} (hD : ∀ N t, DBound (fun j => F N j t) (KD N) 0)
  {ω : Nat → Nat → Nat → Nat} (hU : ∀ N j, UCI (F N j) N (ω N j))

/-- **The sum function** `G_N(t) = Σ_j F N j t`. -/
def sdG (N : Nat) (t : R) : Cx := dLim (fun j => F N j t) (hD N t)

include hU in
/-- `G_N` is uniformly continuous on `[−N, N]`. -/
theorem sdG_uci (N : Nat) : UCI (sdG hD N) N (fun k => ωDS (ω N) (dμ (KD N) 0 (6 * k + 5)) (3 * k + 2)) :=
  uci_dLim (hD N) (uci_dsum (hU N))

/-- **`∫_ℝ Σ_j F_j = Σ_j ∫_ℝ F_j`** for dominated series (see the module docstring). -/
theorem sdc_lim {I : Nat → Cx} {KB : Nat} (hIb : DBound I KB 0)
    (hB : ∀ N j, 1 ≤ N → R.Le (norm (intI (F N j) (hU N j) (negmq_abs_le N) (mq_abs_le N))) (R.ofQ (mq KB) * sdR j))
    (hI : ∀ j k, ∃ N0, ∀ N, N0 ≤ N →
      R.Le (norm (intI (F N j) (hU N j) (negmq_abs_le N) (mq_abs_le N) + -I j)) (R.ofQ (invSucc k)))
    (k : Nat) : ∃ N0, ∀ N, N0 ≤ N →
      R.Le (norm (intI (sdG hD N) (sdG_uci hD hU N) (negmq_abs_le N) (mq_abs_le N) + -dLim I hIb)) (R.ofQ (invSucc k)) := by
  obtain ⟨N1, hN1⟩ := sdc_fin (A := fun N j => intI (F N j) (hU N j) (negmq_abs_le N) (mq_abs_le N)) hI
    ((dμ KB 0 (5 * k + 4) + 1) * (5 * k + 4 + 1)) (dμ KB 0 (5 * k + 4))
  refine ⟨N1 + 1, fun N hN => ?_⟩
  have hN1' : 1 ≤ N := by omega
  -- (i) the series against a partial sum on the box
  have hS := uci_dsum (hU N) (dμ KB 0 (5 * k + 4) + dμ (KD N) 0 (8 * N * (2 * (5 * k + 4) + 2)))
  have c1 := intI_close (sdG_uci hD hU N) hS (negmq_abs_le N) (mq_abs_le N)
    (c := invSucc (8 * N * (2 * (5 * k + 4) + 2)) + invSucc (8 * N * (2 * (5 * k + 4) + 2)))
    (Q.add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) (fun y _ => by
      have s := dLim_spec (hD N y) (8 * N * (2 * (5 * k + 4) + 2))
        (dμ KB 0 (5 * k + 4) + dμ (KD N) 0 (8 * N * (2 * (5 * k + 4) + 2))) (Nat.le_add_left _ _)
      exact R.le_of_eqv_of_le (norm_sub_comm _ _) s)
  have c1' := R.le_trans c1 (rv_len_err N (5 * k + 4))
  have c2 := intI_dsum (hU N) (negmq_abs_le N) (mq_abs_le N) (dμ KB 0 (5 * k + 4) + dμ (KD N) 0 (8 * N * (2 * (5 * k + 4) + 2)))
  -- (ii) the tail of `Σ_j ∫ F N j`
  have hBN : DBound (fun j => intI (F N j) (hU N j) (negmq_abs_le N) (mq_abs_le N)) KB 0 := fun j => hB N j hN1'
  have c3 := R.le_trans (dclose hBN (Nat.le_add_right (dμ KB 0 (5 * k + 4)) (dμ (KD N) 0 (8 * N * (2 * (5 * k + 4) + 2)))))
    (derr (Nat.le_refl (dμ KB 0 (5 * k + 4))))
  -- (iii) the finitely many terms
  have c4 := R.le_trans (hN1 N (by omega)) (R.ofQ_le (ofInt_mul_invSucc_le (S := dμ KB 0 (5 * k + 4) + 1)
    (p := (dμ KB 0 (5 * k + 4) + 1) * (5 * k + 4 + 1)) (m := 5 * k + 4) (Nat.le_succ _)))
  -- (iv) the tail of `Σ I_j`
  have c5 := dLim_spec hIb (5 * k + 4) (dμ KB 0 (5 * k + 4)) (Nat.le_refl _)
  refine R.le_of_eqv_of_le (norm_respects (sdc_alg _ _ _ _ _ _ c2)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add c1' (R.le_trans (norm_add_le _ _) (R.add_le_add c3 (R.le_trans (norm_add_le _ _)
      (R.add_le_add c4 c5))))) (sdc_budget k)))

end

end TDLean.Millennium.BSD.RVZ

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.sdc_fin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sdc_fin

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.sdc_budget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sdc_budget

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.sdc_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sdc_alg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.sdG_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sdG_uci

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.sdc_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sdc_lim
