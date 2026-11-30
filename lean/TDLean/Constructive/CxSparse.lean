/-
  TDLean.Constructive.CxSparse -- **sparse series**: a dominated series supported on the values of a strictly
  increasing `σ : ℕ → ℕ` is the series of its values along `σ`.

  * `Cx.sig_mono`, `Cx.sig_ge`: `σ` is monotone and `σ m ≥ m`;
  * `Cx.dbound_sparse`: `m ↦ f(σ m)` is dominated with the constants of `f`;
  * `Cx.esum_sparse`: `Σ_{m ≤ M} f(σ m) = Σ_{n ≤ σ M} f n` when `f` vanishes off the range of `σ`;
  * **`Cx.dLim_sparse`**: `Σ_m g m = Σ_n f n` for `g m = f(σ m)`, `f = 0` off the range of `σ`.

  Used to read one-dimensional theta series `Σ_m w(m) q^{σ(m)}` as power series in `q`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxCauchyMul
import TDLean.Constructive.CxLine

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section
variable {σ : Nat → Nat} (hσ : ∀ m, σ m < σ (m + 1))
include hσ

theorem sig_mono : ∀ {a b : Nat}, a ≤ b → σ a ≤ σ b := by
  intro a b h
  obtain ⟨t, rfl⟩ : ∃ t, b = a + t := ⟨b - a, by omega⟩
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => exact Nat.le_trans (ih (Nat.le_add_right _ _)) (Nat.le_of_lt (hσ (a + t)))

theorem sig_ge : ∀ m, m ≤ σ m
  | 0 => Nat.zero_le _
  | m + 1 => Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (sig_ge m) (hσ m))

/-- Values strictly between `σ M` and `σ (M+1)` are not hit. -/
theorem sig_gap {M i : Nat} (h1 : σ M < i) (h2 : i < σ (M + 1)) : ∀ m, σ m ≠ i := by
  intro m hm
  rcases Nat.lt_or_ge M m with h | h
  · have := sig_mono hσ (show M + 1 ≤ m by omega); omega
  · have := sig_mono hσ h; omega

theorem sig_below {i : Nat} (h : i < σ 0) : ∀ m, σ m ≠ i := by
  intro m hm
  have := sig_mono hσ (Nat.zero_le m); omega

/-- **The partial sums agree** along `σ`. -/
theorem esum_sparse {f g : Nat → Cx} (hgf : ∀ m, Eqv (g m) (f (σ m)))
    (hz : ∀ n, (∀ m, σ m ≠ n) → Eqv (f n) (ofR (R.ofQ 0))) :
    ∀ M, Eqv (esum g (M + 1)) (esum f (σ M + 1))
  | 0 => by
    refine eqv_trans (eqv_trans (zero_add' _) (hgf 0)) (eqv_symm ?_)
    exact esum_single (σ 0 + 1) (Nat.lt_succ_self _) fun i hi hne =>
      hz i (sig_below hσ (by omega))
  | M + 1 => by
    have hlt := hσ M
    have e1 : esum f (σ (M + 1) + 1) = esum f ((σ M + 1) + (σ (M + 1) - σ M)) := by
      rw [show (σ M + 1) + (σ (M + 1) - σ M) = σ (M + 1) + 1 by omega]
    rw [e1]
    refine eqv_trans (add_respects (esum_sparse hgf hz M) (hgf (M + 1)))
      (eqv_symm (eqv_trans (esum_add f _ _) (add_respects (eqv_refl _) ?_)))
    have hs := esum_single (f := fun t => f (σ M + 1 + t)) (q := σ (M + 1) - σ M - 1)
      (σ (M + 1) - σ M) (by omega) (fun i hi hne => hz _ (sig_gap hσ (M := M) (by omega) (by omega)))
    refine eqv_trans hs ?_
    show Eqv (f (σ M + 1 + (σ (M + 1) - σ M - 1))) (f (σ (M + 1)))
    rw [show σ M + 1 + (σ (M + 1) - σ M - 1) = σ (M + 1) by omega]; exact eqv_refl _

/-- `m ↦ f(σ m)` inherits the domination of `f`. -/
theorem dbound_sparse {f g : Nat → Cx} {K j : Nat} (hf : DBound f K j)
    (hgf : ∀ m, Eqv (g m) (f (σ m))) : DBound g K j := fun m =>
  R.le_of_eqv_of_le (norm_respects (hgf m)) (R.le_trans (hf (σ m))
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.rpow_mono_n (R.one_add_inv_nonneg j) (sig_ge hσ m))))

/-- **Sparse series**: `Σ_m f(σ m) = Σ_n f n` when `f` vanishes off the range of `σ`. -/
theorem dLim_sparse {f g : Nat → Cx} {K j K' j' : Nat} (hf : DBound f K j) (hg : DBound g K' j')
    (hgf : ∀ m, Eqv (g m) (f (σ m))) (hz : ∀ n, (∀ m, σ m ≠ n) → Eqv (f n) (ofR (R.ofQ 0))) :
    Eqv (dLim g hg) (dLim f hf) :=
  dLim_eqv_of hg (C := 2) (fun k => dμ K j k) fun k N hN => by
    have e : Eqv (dsum g N) (dsum f (σ N)) :=
      eqv_trans (dsum_esum g N) (eqv_trans (esum_sparse hσ hgf hz N) (eqv_symm (dsum_esum f _)))
    exact R.le_of_eqv_of_le (norm_respects (add_respects e (eqv_refl _)))
      (R.le_trans (dLim_spec hf k (σ N) (Nat.le_trans hN (sig_ge hσ N))) (R.le_of_eqv (two_k_eqv k)))

end

end Cx

end TDLean.Constructive
