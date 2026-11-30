import TDLean.Millennium.BSD800ThetaQ2
import TDLean.Constructive.CxBSD800Pc
import TDLean.Constructive.CxBSD800Chi20

/-!
# BSD-800: the one-dimensional factors of `P800` as power series in `q`, choice-free

At `x = u − (5/2) log 2` (`xU u`) and `λ = e^{lB} eᵘ` (`lamU u`), `q = e^{−λ}`:

* `fA1`: `θ_A(x + log 8) = 1 + 2Σ_n q8A 1 n qⁿ`;  `fAd`: `θ_A(x + log 200) = δ(0) + 2Σ_n q8A δ n qⁿ`;
* `fAc`: the lattice series `Σ_{n∈ℤ} χ₅(n)(−1)ⁿ q^{4n²}` (`bzs (latAw w5c)`) is `χ₅(0) + 2Σ_n q8A χ₅ n qⁿ`;
* `fB1`: `Ψ₁(x + log 2) = Σ_n q8B 1 n qⁿ`;  `fBd`: `5Ψ₁(x + log 50) = Σ_n q8B δ n qⁿ`;
  `fBc`: `Ψ₂₀(x + log 2) = Σ_n q8B χ₅ n qⁿ`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

theorem bsgn_cast8 (m : Nat) : bsgn ((m + 1 : Nat) : Int) = (-1) ^ (m + 1) := by
  rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by push_cast; ring]; exact bsgn_pow m

theorem w5c_w8c (m : Nat) : w5c ((m + 1 : Nat) : Int) = CF.w8c (m + 1) := by
  unfold w5c res5 CF.w8c; congr 1

theorem vN20 (m : Nat) : vN 19 chi20v (m + 1) = CF.w8c (m + 1) * CF.chi4N (m + 1) := by
  show chi20v ((m + 1) % 20) = _
  unfold chi20v CF.w8c CF.chi4N chi4v
  rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 20), Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 20), Int.mul_comm]

section

variable (u : R)

theorem fA1 {K j : Nat} (hA : DBound (g8S (CF.q8A CF.w8one) (lamU u)) K j) :
    Eqv (thAt (xU u + R.lnat 7)) (ofZ (CF.w8one 0) + ofZ 2 * dLim _ hA) := by
  unfold thAt
  refine add_respects (eqv_symm ofZ_one) (mul_respects (eqv_symm ofZ_two) ?_)
  refine g8S_sparse (σ := fun m => 4 * (m + 1) ^ 2) (sig8 4 (by decide)) _ hA (fun m => ?_)
    (fun n hn => CF.q8A_off4 _ hn)
  show Eqv (ofZ (bsgn ((m : Int) + 1)) * qt (xU u + R.lnat 7) m)
    (ofZ (CF.q8A CF.w8one (4 * (m + 1) ^ 2)) * CF.qe (lamU u) (4 * (m + 1) ^ 2))
  rw [CF.q8A_one_at, bsgn_pow]
  exact mul_respects (eqv_refl _) (qtL u 7 m _ (by ring))

theorem fAd {K j : Nat} (hA : DBound (g8S (CF.q8A CF.w8d) (lamU u)) K j) :
    Eqv (thAt (xU u + R.lnat 199)) (ofZ (CF.w8d 0) + ofZ 2 * dLim _ hA) := by
  unfold thAt
  refine add_respects (eqv_symm ofZ_one) (mul_respects (eqv_symm ofZ_two) ?_)
  refine g8S_sparse (σ := fun m => 100 * (m + 1) ^ 2) (sig8 100 (by decide)) _ hA (fun m => ?_)
    (fun n hn => CF.q8A_d_off hn)
  show Eqv (ofZ (bsgn ((m : Int) + 1)) * qt (xU u + R.lnat 199) m)
    (ofZ (CF.q8A CF.w8d (100 * (m + 1) ^ 2)) * CF.qe (lamU u) (100 * (m + 1) ^ 2))
  rw [CF.q8A_d_at, bsgn_pow]
  exact mul_respects (eqv_refl _) (qtL u 199 m _ (by ring))

theorem fAc {K j K' j' : Nat} (h : BZD (latAw w5c (R.exp (xU u))) K j)
    (hA : DBound (g8S (CF.q8A CF.w8c) (lamU u)) K' j') :
    Eqv (bzs _ h) (ofZ (CF.w8c 0) + ofZ 2 * dLim _ hA) := by
  have h1 : DBound (fun m : Nat => latAw w5c (R.exp (xU u)) ((m + 1 : Nat) : Int)) _ 0 :=
    dbound_ofZ_mul (z := fun m : Nat => w5c ((m + 1 : Nat) : Int)) (fun m => w5c_bd _) (zd_latA1 (mel_hy _))
  refine eqv_trans (fold_Aw w5c w5c_neg h h1) (add_respects ?_ (mul_respects (eqv_symm ofZ_two) ?_))
  · show Eqv (ofZ (w5c ((0 : Nat) : Int)) * latA _ _) _
    rw [show w5c ((0 : Nat) : Int) = 0 by decide]
    exact eqv_trans (CF.ofZ_zero_mul _) ofZ_zero
  refine g8S_sparse (σ := fun m => 4 * (m + 1) ^ 2) (sig8 4 (by decide)) h1 hA (fun m => ?_)
    (fun n hn => CF.q8A_off4 _ hn)
  show Eqv (ofZ (w5c ((m + 1 : Nat) : Int)) * (ofZ (bsgn ((m + 1 : Nat) : Int)) *
      gq (R.exp (xU u)) (8 * (((m + 1 : Nat) : Int) * ((m + 1 : Nat) : Int)))))
    (ofZ (CF.q8A CF.w8c (4 * (m + 1) ^ 2)) * CF.qe (lamU u) (4 * (m + 1) ^ 2))
  rw [CF.q8A_c_at, w5c_w8c, bsgn_cast8]
  refine eqv_trans (eqv_symm (Cx.mul_assoc _ _ _)) (mul_respects (eqv_symm (ofZ_mul _ _)) ?_)
  exact eqv_trans (gq_pts _ 8 m (by push_cast; ring)) (eqv_trans (eqv_symm (qt_scale (xU u) 7 m))
    (qtL u 7 m _ (by ring)))

theorem fB1 {K j : Nat} (hB : DBound (g8S (CF.q8B CF.w8one) (lamU u)) K j) :
    Eqv (psiC4 (xU u + R.lnat 1)) (dLim _ hB) := by
  unfold psiC4 PsiO
  refine g8S_sparse (σ := fun m => (m + 1) ^ 2) CF.sigB_lt _ hB (fun m => ?_) (fun n hn => CF.q8B_off1 _ hn)
  show Eqv (ofZ (vN 3 chi4v (m + 1)) * qto (xU u + R.lnat 1) m)
    (ofZ (CF.q8B CF.w8one ((m + 1) ^ 2)) * CF.qe (lamU u) ((m + 1) ^ 2))
  rw [vN_chi4, CF.q8B_one_at]
  exact eqv_trans (eqv_symm (Cx.mul_assoc _ _ _)) (mul_respects (eqv_symm (ofZ_mul _ _)) (qtL u 1 m _ (by ring)))

theorem fBc {K j : Nat} (hB : DBound (g8S (CF.q8B CF.w8c) (lamU u)) K j) :
    Eqv (psiC20 (xU u + R.lnat 1)) (dLim _ hB) := by
  unfold psiC20 PsiO
  refine g8S_sparse (σ := fun m => (m + 1) ^ 2) CF.sigB_lt _ hB (fun m => ?_) (fun n hn => CF.q8B_off1 _ hn)
  show Eqv (ofZ (vN 19 chi20v (m + 1)) * qto (xU u + R.lnat 1) m)
    (ofZ (CF.q8B CF.w8c ((m + 1) ^ 2)) * CF.qe (lamU u) ((m + 1) ^ 2))
  rw [vN20, CF.q8B_c_at, ← Int.mul_assoc]
  exact eqv_trans (eqv_symm (Cx.mul_assoc _ _ _)) (mul_respects (eqv_symm (ofZ_mul _ _)) (qtL u 1 m _ (by ring)))

theorem fBd {K j : Nat} (hB : DBound (g8S (CF.q8B CF.w8d) (lamU u)) K j) :
    Eqv (ofZ 5 * psiC4 (xU u + R.lnat 49)) (dLim _ hB) := by
  have hP : DBound (fun m => ofZ (vN 3 chi4v (m + 1)) * qto (xU u + R.lnat 49) m) _ _ :=
    dbound_ofZ_mul (z := fun i => vN 3 chi4v (i + 1)) (fun i => vN_bd' 3 chi4v chi4_bd (i + 1))
      (qto_dbound (R.abs_le_bound1 (xU u + R.lnat 49)))
  unfold psiC4 PsiO
  refine eqv_trans (eqv_symm (dLim_cmul (ofZ 5) hP (DBound_cmul (ofZ 5) hP))) ?_
  refine g8S_sparse (σ := fun m => 25 * (m + 1) ^ 2) (sig8 25 (by decide)) _ hB (fun m => ?_)
    (fun n hn => CF.q8B_d_off hn)
  show Eqv (ofZ 5 * (ofZ (vN 3 chi4v (m + 1)) * qto (xU u + R.lnat 49) m))
    (ofZ (CF.q8B CF.w8d (25 * (m + 1) ^ 2)) * CF.qe (lamU u) (25 * (m + 1) ^ 2))
  rw [vN_chi4, CF.q8B_d_at]
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_symm (Cx.mul_assoc _ _ _))) ?_
  refine eqv_trans (eqv_symm (Cx.mul_assoc _ _ _)) (mul_respects ?_ (qtL u 49 m _ (by ring)))
  exact eqv_symm (eqv_trans (ofZ_mul _ _) (mul_respects (eqv_refl _) (ofZ_mul _ _)))

end

end TDLean.Millennium.BSD.MCx
