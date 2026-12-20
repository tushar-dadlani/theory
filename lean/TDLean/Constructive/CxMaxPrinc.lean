/-
  TDLean.Constructive.CxMaxPrinc -- **a maximum principle for polynomials by coefficient extraction**.

  For `|p| ≤ M = 2^m` and samples `w_j = R ω_m^j`: `Σ_j p(w_j) ω^{j(M−k)} = M c_k R^k` (`Cx.coef_extract`),
  so `|c_k R^k|² ≤ max_j |p(w_j)|²` (`Cx.coef_bd`), and for every `|u| ≤ R`:
  **`|p(u)|² ≤ M² max_j |p(w_j)|²`** (`Cx.max_princ`).  The factor `M²` is harmless (`M` is a power of two
  above the degree), and there is no condition on the roots.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPolyLow

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section
variable {m : Nat}

/-- **Coefficient extraction**: `Σ_j p(Rω^j) ω^{j(M−k)} = M c_k R^k`. -/
theorem coef_extract (p : List Cx) (hp : p.length ≤ 2 ^ m) (r : R) {k : Nat} (hk : k < 2 ^ m) :
    Eqv (esum (fun j => peval p (ofR r * pow (ωm m) j) * pow (ωm m) ((2 ^ m - k) * j)) (2 ^ m))
      (ofR (R.ofQ (mq (2 ^ m))) * bcc (pcoef p) r k) := by
  obtain ⟨K, hK⟩ : ∃ K, 2 ^ m = K + 1 := ⟨2 ^ m - 1, by have := @Nat.one_le_two_pow m; omega⟩
  have e1 : ∀ j, j < 2 ^ m → Eqv (peval p (ofR r * pow (ωm m) j) * pow (ωm m) ((2 ^ m - k) * j))
      (esum (fun l => bcc (pcoef p) r l * pow (ωm m) ((l + (2 ^ m - k)) * j)) (K + 1)) := fun j _ => by
    refine eqv_trans (mul_respects (eqv_trans (peval_dsum p _ K (by omega)) (eqv_trans (dsum_esum _ K)
      (esum_respects' (fun l _ => bc_term _ m r j l)))) (eqv_refl _)) (eqv_trans (eqv_symm (esum_mul_right _ _ _))
      (esum_respects' (fun l _ => ?_)))
    refine eqv_trans (bc_assoc2 _ _ _) (mul_respects (eqv_refl _) (eqv_trans (eqv_symm (pow_addN _ _ _)) ?_))
    rw [Nat.add_mul]; exact eqv_refl _
  refine eqv_trans (esum_respects' e1) (eqv_trans (bc_sum_swap (K := K)
    (fun l j => pow (ωm m) ((l + (2 ^ m - k)) * j)) (bcc (pcoef p) r) _) ?_)
  refine eqv_trans (esum_single1 (F := fun l => bcc (pcoef p) r l * esum (fun j => pow (ωm m) ((l + (2 ^ m - k)) * j)) (2 ^ m))
    (l := k) (by omega) (fun l hl hlk => eqv_trans (mul_respects (eqv_refl _)
      (dft_zero m _ (nd_lemma (by omega) (by omega) (by omega)))) (mul_zero_eqv _))) ?_
  have e2 : k + (2 ^ m - k) = 2 ^ m := by omega
  show Eqv (bcc (pcoef p) r k * esum (fun j => pow (ωm m) ((k + (2 ^ m - k)) * j)) (2 ^ m)) _
  rw [e2]
  exact eqv_trans (mul_respects (eqv_refl _) (dft_full (Nat.dvd_refl _))) (mul_comm _ _)

theorem normSq_ωpow (t : Nat) : R.Eqv (normSq (pow (ωm m) t)) (R.ofQ 1) :=
  R.eqv_trans (normSq_respects (pow_ee _ t)) (normSq_ee _)

theorem normSq_mqM (M : Nat) (z : Cx) :
    R.Eqv (normSq (ofR (R.ofQ (mq M)) * z)) (R.ofQ (mq M) * R.ofQ (mq M) * normSq z) :=
  R.eqv_trans (normSq_mul _ _) (R.mul_respects (jc_nsofR _) (R.eqv_refl _))

/-- **Coefficient bound**: `|c_k R^k|² ≤ Y` when `|p(Rω^j)|² ≤ Y` on all samples. -/
theorem coef_bd (p : List Cx) (hp : p.length ≤ 2 ^ m) (r : R) {Y : R} (hY0 : R.Le (R.ofQ 0) Y)
    (hY : ∀ j, j < 2 ^ m → R.Le (normSq (peval p (ofR r * pow (ωm m) j))) Y) {k : Nat} (hk : k < 2 ^ m) :
    R.Le (normSq (bcc (pcoef p) r k)) Y := by
  have hs := ns_sum_le (z := fun j => peval p (ofR r * pow (ωm m) j) * pow (ωm m) ((2 ^ m - k) * j)) hY0 (2 ^ m) (fun j hj => R.le_of_eqv_of_le (R.eqv_trans (normSq_mul _ _)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) (normSq_ωpow (m := m) _)) (RE.eqv [normSq (peval p (ofR r * pow (ωm m) j))]
      (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qringc))) (hY j hj))
  have h1 := R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (normSq_respects (coef_extract p hp r hk)) (normSq_mqM _ _))) hs
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ m = N + 1 := ⟨2 ^ m - 1, by have := @Nat.one_le_two_pow m; omega⟩
  rw [hN] at h1
  refine R.le_of_sub_nonneg (nonneg_of_mq_mul (N := N) (nonneg_of_mq_mul (N := N) (R.le_of_le_of_eqv (R.sub_nonneg h1) ?_)))
  exact RE.eqv [normSq (bcc (pcoef p) r k), Y]
    (e1 := .add (.mul (.mul (.const (mq (N + 1))) (.const (mq (N + 1)))) (.var 1))
      (.neg (.mul (.mul (.const (mq (N + 1))) (.const (mq (N + 1)))) (.var 0))))
    (e2 := .mul (.const (mq (N + 1))) (.mul (.const (mq (N + 1))) (.add (.var 1) (.neg (.var 0))))) fun v => by qringc

/-- **The maximum principle**: `|p(u)|² ≤ M² max_j |p(Rω^j)|²` for `|u| ≤ R`. -/
theorem max_princ (p : List Cx) (hp : p.length ≤ 2 ^ m) (r : R) {Y : R} (hY0 : R.Le (R.ofQ 0) Y)
    (hY : ∀ j, j < 2 ^ m → R.Le (normSq (peval p (ofR r * pow (ωm m) j))) Y) {u : Cx}
    (hu : R.Le (normSq u) (r * r)) :
    R.Le (normSq (peval p u)) (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * Y) := by
  obtain ⟨K, hK⟩ : ∃ K, 2 ^ m = K + 1 := ⟨2 ^ m - 1, by have := @Nat.one_le_two_pow m; omega⟩
  have e := eqv_trans (peval_dsum p u K (by omega)) (dsum_esum _ K)
  refine R.le_of_eqv_of_le (normSq_respects e) ?_
  rw [hK]
  refine ns_sum_le hY0 (K + 1) (fun k hk => ?_)
  have hc := coef_bd p hp r hY0 hY (k := k) (by omega)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (normSq_pow _ _)))) ?_
  refine R.le_trans (R.mul_le_mul_left' (normSq_nn _) (R.pw_mono (normSq_nn _) hu k)) (R.le_of_eqv_of_le ?_ hc)
  exact R.eqv_symm (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (normSq_pow _ _)
    (R.pw_respects (jc_nsofR _) k))))

end

end Cx

end TDLean.Constructive
