/-
  TDLean.Constructive.CxBSD41Cls5 -- **BSD rank 2, `y² = x³ − 1681x`: the finite Fourier transform of the
  residue-class sums** (`Cx.Ecl41`, `Cx.Ocl41` in the Mellin variable).

  UNCONDITIONAL. For a modulus `N = P + 1`, a class `c < N` and every real `t`:
  * `Cx.esum_cls41`, `Cx.esum_clsn41`: `Σ_{l<N} e(lc/N) [n ≡ l] = e(nc/N)` and
    `Σ_{l<N} e(lc/N) [n ≡ −l] = e(−nc/N)`;
  * `Cx.ecl_omega41`, `Cx.ocl_omega41`: `Ecl41 P c t = [c = 0] + Ψ_{ωE}(eᵗ)`, `Ocl41 P c t = Ψ₁_{ωO}(eᵗ)`;
  * **`Cx.esumE41`**: `Σ_{l<N} e(lc/N) Ecl41 P l t = 1 + Ψ_{ωE'}(eᵗ) = Σ_{m∈ℤ} e(mc/N) e^{−πm²eᵗ}`;
  * **`Cx.esumO41`**: `Σ_{l<N} e(lc/N) Ocl41 P l t = Ψ₁_{ωO'}(eᵗ) = Σ_{m∈ℤ} e(mc/N) m e^{−πm²eᵗ}`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD41Cls4

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem eQ_zero41 (P : Nat) : Eqv (eQ P 0) (ofR (R.ofQ 1)) :=
  eqv_trans (ee_respects (RE.eqv [] (e1 := .const (mq 0 * invSucc P)) (e2 := .const 0) fun v => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
    simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring)) ee_zero

theorem cng41_zero (P : Nat) : cng41 P 0 = 0 := by
  show (P + 1 - 0) % (P + 1) = 0
  rw [Nat.sub_zero, Nat.mod_self]

theorem cng41_pos (P l : Nat) (h0 : 0 < l) (hl : l < P + 1) : cng41 P l = P + 1 - l := by
  show (P + 1 - l) % (P + 1) = P + 1 - l
  exact Nat.mod_eq_of_lt (by omega)

theorem cng41_lt (P l : Nat) : cng41 P l < P + 1 := Nat.mod_lt _ (Nat.succ_pos P)

/-- `a = −l ⇒ l = −a` in `ℤ/N`. -/
theorem cng41_inv (P a l : Nat) (hl : l < P + 1) (h : a = cng41 P l) : l = cng41 P a := by
  rcases Nat.eq_zero_or_pos l with h0 | h0
  · subst h0; rw [cng41_zero] at h; subst h; rw [cng41_zero]
  · rw [cng41_pos P l h0 hl] at h
    rw [cng41_pos P a (by omega) (by omega)]; omega

/-- Cancel `+ c` modulo `n` (Mathlib's `Nat.ModEq.add_right_cancel'`), through `Int`. -/
private theorem modEq_add_right_cancel' {n a b : Nat} (c : Nat) (h : (a + c) % n = (b + c) % n) :
    a % n = b % n := by
  have h' : ((a + c : Nat) : Int) % (n : Int) = ((b + c : Nat) : Int) % (n : Int) := by
    rw [← Int.natCast_emod, ← Int.natCast_emod, h]
  have h3 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h'
  have h4 : (a : Int) % (n : Int) = (b : Int) % (n : Int) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    have e : ((a + c : Nat) : Int) - ((b + c : Nat) : Int) = (a : Int) - (b : Int) := by
      rw [Int.natCast_add, Int.natCast_add]; exact Int.add_sub_add_right _ _ _
    rwa [e] at h3
  rw [← Int.natCast_emod, ← Int.natCast_emod] at h4
  exact Int.ofNat.inj h4

/-- `e(−(n mod N) c/N) = e(P n c/N)`. -/
theorem eQ_cng41 (P c n : Nat) : Eqv (eQ P (cng41 P (n % (P + 1)) * c)) (eQ P (P * (n * c))) := by
  refine eqv_trans (eQ_mod P _) (eqv_trans ?_ (eqv_symm (eQ_mod P _)))
  suffices hs : (cng41 P (n % (P + 1)) * c) % (P + 1) = (P * (n * c)) % (P + 1) by rw [hs]; exact eqv_refl _
  refine modEq_add_right_cancel' (n * c) ?_
  have hR : (P * (n * c) + n * c) % (P + 1) = 0 := by
    rw [show P * (n * c) + n * c = (P + 1) * (n * c) by iring]; exact Nat.mul_mod_right _ _
  show (cng41 P (n % (P + 1)) * c + n * c) % (P + 1) = (P * (n * c) + n * c) % (P + 1)
  rw [hR]
  have hn := Nat.div_add_mod n (P + 1)
  generalize n / (P + 1) = k at hn
  have ha : n % (P + 1) < P + 1 := Nat.mod_lt _ (Nat.succ_pos P)
  generalize n % (P + 1) = a at hn ha
  subst hn
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0; rw [cng41_zero, show 0 * c + ((P + 1) * k + 0) * c = (P + 1) * (k * c) by iring]
    exact Nat.mul_mod_right _ _
  · rw [cng41_pos P a h0 ha]
    obtain ⟨d, hd⟩ : ∃ d, P + 1 = a + d := ⟨P + 1 - a, by omega⟩
    rw [hd, show a + d - a = d by omega, show d * c + ((a + d) * k + a) * c = (a + d) * (c + k * c) by iring]
    exact Nat.mul_mod_right _ _

theorem eQ_mul_zero41 (X : Cx) : Eqv (X * ofZ 0) (ofR (R.ofQ 0)) :=
  eqv_trans (mul_respects (eqv_refl _) (eqv_symm ofZ_zero)) (mul_zero_eqv _)

theorem mul_ofZ_one41 (X : Cx) : Eqv (X * ofZ 1) X :=
  eqv_trans (mul_comm _ _) (ofZ_one_mul41 _)

/-- **`Σ_{l<N} e(lc/N) [n ≡ l] = e(nc/N)`.** -/
theorem esum_cls41 (P c n : Nat) :
    Eqv (esum (fun l => eQ P (l * c) * ofZ (wcl41 P l n)) (P + 1)) (eQ P (n * c)) := by
  refine eqv_trans (esum_single (P + 1) (Nat.mod_lt n (Nat.succ_pos P)) fun l hl hne => ?_) ?_
  · show Eqv (eQ P (l * c) * ofZ (if n % (P + 1) = l then 1 else 0)) _
    rw [if_neg (Ne.symm hne)]; exact eQ_mul_zero41 _
  · show Eqv (eQ P (n % (P + 1) * c) * ofZ (if n % (P + 1) = n % (P + 1) then 1 else 0)) _
    rw [if_pos rfl]
    refine eqv_trans (mul_ofZ_one41 _) (eqv_trans (eQ_mod P _) (eqv_trans ?_ (eqv_symm (eQ_mod P _))))
    rw [Nat.mod_mul_mod]; exact eqv_refl _

/-- **`Σ_{l<N} e(lc/N) [n ≡ −l] = e(−nc/N)`.** -/
theorem esum_clsn41 (P c n : Nat) :
    Eqv (esum (fun l => eQ P (l * c) * ofZ (wcl41 P (cng41 P l) n)) (P + 1)) (eQ P (P * (n * c))) := by
  refine eqv_trans (esum_single (P + 1) (cng41_lt P (n % (P + 1))) fun l hl hne => ?_) ?_
  · show Eqv (eQ P (l * c) * ofZ (if n % (P + 1) = cng41 P l then 1 else 0)) _
    rw [if_neg (fun h => hne (cng41_inv P _ l hl h))]; exact eQ_mul_zero41 _
  · show Eqv (eQ P (cng41 P (n % (P + 1)) * c) *
      ofZ (if n % (P + 1) = cng41 P (cng41 P (n % (P + 1))) then 1 else 0)) _
    rw [if_pos (cng41_inv P _ _ (Nat.mod_lt n (Nat.succ_pos P)) rfl)]
    exact eqv_trans (mul_ofZ_one41 _) (eQ_cng41 P c n)

/-! ## Exchanging the finite Fourier sum with the class series -/

theorem wq_bd41 (P c l : Nat) (z : Int) (h1 : -1 ≤ z) (h2 : z ≤ 1) :
    R.Le (norm (eQ P (l * c) * ofZ z)) (R.ofQ (mq 2)) :=
  R.le_trans (norm_mul_le_of (norm_ee_le _)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (ofZ_le1 h1 h2))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (mq 1))) (e2 := .const (mq 2)) fun v => by qrv)))

/-- `Σ_l e(lc/N) Σ_m [m+1 ≡ σ(l)] b(m) = Σ_m E(m+1) b(m)` when `Σ_l e(lc/N)[n ≡ σ(l)] = E(n)`. -/
theorem esum_wsum41 (P c : Nat) (σ : Nat → Nat) (E : Nat → Cx)
    (hσ : ∀ n, Eqv (esum (fun l => eQ P (l * c) * ofZ (wcl41 P (σ l) n)) (P + 1)) (E n))
    {b : Nat → Cx} {K j K'' j'' : Nat} (hb : DBound b K j) (hE : DBound (fun m => E (m + 1) * b m) K'' j'') :
    Eqv (esum (fun l => eQ P (l * c) * dLim (fun m => ofZ (wcl41 P (σ l) (m + 1)) * b m)
      (dbound_ofZ_mul (z := fun i => wcl41 P (σ l) (i + 1)) (fun i => wcl41_bd P (σ l) (i + 1)) hb)) (P + 1))
      (dLim _ hE) := by
  have hf : ∀ l, DBound (fun m => (eQ P (l * c) * ofZ (wcl41 P (σ l) (m + 1))) * b m) (2 * K) j := fun l =>
    dbound_wmul41 (fun i => wq_bd41 P c l _ (wcl41_bd P _ _).1 (wcl41_bd P _ _).2) hb
  refine eqv_trans (esum_respects' fun l _ => eqv_trans (eqv_symm (dLim_cmul _ _
    (DBound_cmul (eQ P (l * c)) (dbound_ofZ_mul (z := fun i => wcl41 P (σ l) (i + 1))
      (fun i => wcl41_bd P (σ l) (i + 1)) hb)))) (dLim_congr _ (hf l) fun m => eqv_symm (mul_assoc _ _ _)))
    (eqv_trans (esum_dLim hf (P + 1)) (dLim_congr _ hE fun i => eqv_trans (esum_mul_right _ _ _)
      (mul_respects (hσ (i + 1)) (eqv_refl _))))

theorem esum_cz41 (P c : Nat) :
    Eqv (esum (fun l => eQ P (l * c) * (if l = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0))) (P + 1))
      (ofR (R.ofQ 1)) := by
  refine eqv_trans (esum_single (P + 1) (Nat.succ_pos P) fun l hl hne => ?_) ?_
  · show Eqv (eQ P (l * c) * (if l = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0))) _
    rw [if_neg hne]; exact mul_zero_eqv _
  · show Eqv (eQ P (0 * c) * (if 0 = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0))) _
    rw [if_pos rfl, Nat.zero_mul]
    exact eqv_trans (mul_comm _ _) (eqv_trans (one_mul_eqv' _) (eQ_zero41 P))

theorem esum3_alg41 (f g h e : Nat → Cx) (n : Nat) :
    Eqv (esum (fun l => e l * (f l + (g l + h l))) n)
      (esum (fun l => e l * f l) n + (esum (fun l => e l * g l) n + esum (fun l => e l * h l) n)) :=
  eqv_trans (esum_respects' fun l _ => eqv_trans (dist_alg _ _ _) (add_respects (eqv_refl _) (dist_alg _ _ _)))
    (eqv_trans (esum_add2 _ _ _) (add_respects (eqv_refl _) (esum_add2 _ _ _)))

/-- **`Σ_{l<N} e(lc/N) Ecl41 P l t = 1 + Ψ_{ωE'}(eᵗ)`.** -/
theorem esumE41 (P c : Nat) (t : R) {K j : Nat} (h : DBound (fun m => ωE'41 P c m * qt t m) K j) :
    Eqv (esum (fun l => eQ P (l * c) * Ecl41 P l t) (P + 1)) (ofR (R.ofQ 1) + dLim _ h) := by
  have hb := qt_dbound (R.abs_le_bound1 t)
  have hA := dbound_wmul41 (fun i => norm_ee_le _) (W := 2) (ω := fun m => eQ P ((m + 1) * c)) hb
  have hB := dbound_wmul41 (fun i => norm_ee_le _) (W := 2) (ω := fun m => eQ P (P * ((m + 1) * c))) hb
  have hAB := DBound_add hA hB
  refine eqv_trans (esum3_alg41 _ _ _ _ _) (add_respects (esum_cz41 P c) ?_)
  refine eqv_trans (add_respects (esum_wsum41 P c (fun l => l) _ (esum_cls41 P c) hb hA)
    (esum_wsum41 P c (cng41 P) _ (esum_clsn41 P c) hb hB)) ?_
  exact eqv_trans (eqv_symm (dLim_add hA hB hAB)) (dLim_congr _ _ fun m => eqv_symm (rdist41 _ _ _))

/-- **`Σ_{l<N} e(lc/N) Ocl41 P l t = Ψ₁_{ωO'}(eᵗ)`.** -/
theorem esumO41 (P c : Nat) (t : R) {K j : Nat} (h : DBound (fun m => ωO'41 P c m * qto t m) K j) :
    Eqv (esum (fun l => eQ P (l * c) * Ocl41 P l t) (P + 1)) (dLim _ h) := by
  have hb := qto_dbound (R.abs_le_bound1 t)
  have hA := dbound_wmul41 (fun i => norm_ee_le _) (W := 2) (ω := fun m => eQ P ((m + 1) * c)) hb
  have hB := dbound_wmul41 (fun i => norm_ee_le _) (W := 2) (ω := fun m => eQ P (P * ((m + 1) * c))) hb
  have hB' := DBound_neg hB
  have hAB := DBound_add hA hB'
  refine eqv_trans (esum_respects' fun l _ => eqv_trans (dist_alg _ _ _) (add_respects (eqv_refl _)
    (CE.eqv [eQ P (l * c), Pso41 (wcl41 P (cng41 P l)) (wcl41_bd P _) t] (e1 := .mul (.var 0) (.neg (.var 1)))
      (e2 := .neg (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering))))
    (eqv_trans (esum_sub' _ _ _) ?_)
  refine eqv_trans (add_respects (esum_wsum41 P c (fun l => l) _ (esum_cls41 P c) hb hA)
    (neg_respects (esum_wsum41 P c (cng41 P) _ (esum_clsn41 P c) hb hB))) ?_
  refine eqv_trans (add_respects (eqv_refl _) (eqv_symm (dLim_neg hB hB'))) ?_
  exact eqv_trans (eqv_symm (dLim_add hA hB' hAB)) (dLim_congr _ _ fun m =>
    CE.eqv [eQ P ((m + 1) * c), eQ P (P * ((m + 1) * c)), qto t m]
      (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2))))
      (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2)) (fun v => by cering) (fun v => by cering))

/-! ## The class sums as weighted series -/

/-- `Ecl41 P c t = [c = 0] + Ψ_{ωE}(eᵗ)`. -/
theorem ecl_omega41 (P c : Nat) (t : R) {K j : Nat} (h : DBound (fun m => ωE41 P c m * qt t m) K j) :
    Eqv (Ecl41 P c t) ((if c = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)) + dLim _ h) := by
  have hb := qt_dbound (R.abs_le_bound1 t)
  have hA := dbound_ofZ_mul (z := fun i => wcl41 P c (i + 1)) (fun i => wcl41_bd P c (i + 1)) hb
  have hB := dbound_ofZ_mul (z := fun i => wcl41 P (cng41 P c) (i + 1)) (fun i => wcl41_bd P _ (i + 1)) hb
  have hAB := DBound_add hA hB
  unfold Ecl41 Psw41
  exact add_respects (eqv_refl _) (eqv_trans (eqv_symm (dLim_add hA hB hAB))
    (dLim_congr _ _ fun m => eqv_symm (rdist41 _ _ _)))

/-- `Ocl41 P c t = Ψ₁_{ωO}(eᵗ)`. -/
theorem ocl_omega41 (P c : Nat) (t : R) {K j : Nat} (h : DBound (fun m => ωO41 P c m * qto t m) K j) :
    Eqv (Ocl41 P c t) (dLim _ h) := by
  have hb := qto_dbound (R.abs_le_bound1 t)
  have hA := dbound_ofZ_mul (z := fun i => wcl41 P c (i + 1)) (fun i => wcl41_bd P c (i + 1)) hb
  have hB := dbound_ofZ_mul (z := fun i => wcl41 P (cng41 P c) (i + 1)) (fun i => wcl41_bd P _ (i + 1)) hb
  have hB' := DBound_neg hB
  have hAB := DBound_add hA hB'
  unfold Ocl41 Pso41
  refine eqv_trans (add_respects (eqv_refl _) (eqv_symm (dLim_neg hB hB'))) ?_
  exact eqv_trans (eqv_symm (dLim_add hA hB' hAB)) (dLim_congr _ _ fun m =>
    CE.eqv [ofZ (wcl41 P c (m + 1)), ofZ (wcl41 P (cng41 P c) (m + 1)), qto t m]
      (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2))))
      (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2)) (fun v => by cering) (fun v => by cering))

end Cx

end TDLean.Constructive
