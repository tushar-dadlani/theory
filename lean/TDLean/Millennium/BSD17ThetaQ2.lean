import TDLean.Millennium.BSD17ThetaQ1

/-!
# BSD rank 2, `y² = x³ − 17x`: the rotated dual lattice sum and the Mellin-side theta function, choice-free

* **`LatRot17`**: `Lat17 Tq17 t = 4·Lat17 T17 (t + log 2)` (at `t = tU17 v`): the dual lattice sum is a power series in
  `q²` (`rot17_odd`, `rot17_even`, sparse reindexing `n = 2(m+1)`);
* **`Phi_lat17`**: for any `hc : CBd c17 B`, `Phi c17 hc v = Lat17 T17 (tU17 v)` — the Mellin-side theta function
  `Σ c17(n) e^{−βn eᵛ}` is the lattice sum `Σ_{(a,b)} T17(a, b) a e^{−π(a²+b²)eᵗ}`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

theorem cU17_bd6 (U : Nat → Nat → Int) (hU : ∀ r, r < 68 → ∀ s, s < 68 → (U r s).natAbs ≤ 1) (n : Nat) :
    (cU17 U n).natAbs ≤ 9 * (n + 1) ^ 6 := by
  refine Nat.le_trans (cU17_bd U hU n) ?_
  have h1 : (2 * n + 1) * ((2 * n + 1) * n) ≤ 9 * ((n + 1) * (n + 1) * (n + 1)) := by
    have e : 9 * ((n + 1) * (n + 1) * (n + 1)) = (2 * n + 1) * ((2 * n + 1) * n) +
        (5 * n * n * n + 23 * n * n + 26 * n + 9) := by ring
    omega
  refine Nat.le_trans h1 (Nat.mul_le_mul_left _ ?_)
  have e : (n + 1) ^ 6 = (n + 1) * (n + 1) * (n + 1) * (n + 1) ^ 3 := by ring
  rw [e]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))

theorem cU17_zero (U : Nat → Nat → Int) : cU17 U 0 = 0 := by
  unfold cU17
  exact zb17_zero fun a h1 h2 => zb17_zero fun b h3 h4 => by
    have ea : a = 0 := by omega
    subst ea
    by_cases h : (0 : Int) * 0 + b * b = ((0 : Nat) : Int)
    · rw [if_pos h, Int.mul_zero]
    · rw [if_neg h]

/-- The canonical domination of `Σ cU17 U n qⁿ`. -/
theorem dU17 (U : Nat → Nat → Int) (hU : ∀ r, r < 68 → ∀ s, s < 68 → (U r s).natAbs ≤ 1) (v : R) :
    DBound (g17 (cU17 U) (lamU v)) (9 * (10321920 * (Lv17 v + 1) ^ 8)) 0 :=
  CF.qe_dbound (Lv17 v) (lamU_ge v) (cU17_bd6 U hU) (cU17_zero U)

theorem lamU_two17 (v : R) : R.Eqv (lamU (v + R.lnat 1)) (R.ofQ (mq 2) * lamU v) :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.eqv_refl _) (R.exp_lnat 1)))) (RE.eqv [R.exp lB, R.exp v]
      (e1 := .mul (.var 0) (.mul (.var 1) (.const (mq 2))))
      (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1))) fun v => by qring)

theorem qe_two17 (v : R) (m : Nat) : Eqv (CF.qe (lamU v) (2 * (m + 1))) (CF.qe (lamU (v + R.lnat 1)) (m + 1)) :=
  ofR_respects' (R.exp_respects (R.neg_respects (R.eqv_trans (RE.eqv [lamU v]
    (e1 := .mul (.const (mq (2 * (m + 1)))) (.var 0))
    (e2 := .mul (.const (mq (m + 1))) (.mul (.const (mq 2)) (.var 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; ring)
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm (lamU_two17 v))))))

/-- **The rotation**: `Lat17 Tq17 t = 4·Lat17 T17 (t + log 2)`. -/
theorem LatRot17 (v : R) :
    Eqv (Lat17 Tq17 (tU17 v)) (ofZ 4 * Lat17 T17 (tU17 (v + R.lnat 1))) := by
  refine eqv_trans (Lat_q17 Tq17 Tq17_bd v (dU17 Tq17 Tq17_bd v)) ?_
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (eqv_symm (Lat_q17 T17 T17_bd (v + R.lnat 1)
    (dU17 T17 T17_bd (v + R.lnat 1)))))
  have hT := dU17 T17 T17_bd (v + R.lnat 1)
  have hT1 : DBound (fun m => g17 (cU17 T17) (lamU (v + R.lnat 1)) (m + 1)) _ 0 := dbound_succ hT
  have e1 : Eqv (dLim _ hT) (dLim _ hT1) := by
    refine eqv_trans (dLim_succ hT hT1) (eqv_trans (add_respects ?_ (eqv_refl _)) (zero_add' _))
    show Eqv (ofZ (cU17 T17 0) * _) _
    rw [cU17_zero]; exact CF.ofZ_zero_mul _
  have h4 := DBound_cmul (ofZ 4) hT1
  have hg : DBound (fun m => ofZ (4 * cU17 T17 (m + 1)) * CF.qe (lamU v) (2 * (m + 1))) _ 0 :=
    dbound_of_eqv h4 fun m => eqv_trans (mul_respects (ofZ_mul _ _) (qe_two17 v m)) (Cx.mul_assoc _ _ _)
  have hσ : ∀ m, 2 * (m + 1) < 2 * (m + 1 + 1) := fun m => by omega
  have sp := dLim_sparse (σ := fun m => 2 * (m + 1)) hσ (dU17 Tq17 Tq17_bd v) hg (fun m => by
      show Eqv _ (ofZ (cU17 Tq17 (2 * (m + 1))) * _)
      rw [rot17_even]; exact eqv_refl _) (fun n hn => by
      show Eqv (ofZ (cU17 Tq17 n) * _) _
      have : cU17 Tq17 n = 0 := by
        rcases Nat.mod_two_eq_zero_or_one n with h | h
        · have hk : n = 2 * (n / 2) := by omega
          generalize n / 2 = k at hk
          rcases k with _ | k
          · rw [hk]; exact cU17_zero _
          · exact absurd hk.symm (hn k)
        · have hk : n = 2 * (n / 2) + 1 := by omega
          rw [hk]; exact rot17_odd _
      rw [this]; exact CF.ofZ_zero_mul _)
  refine eqv_trans (eqv_symm sp) ?_
  refine eqv_trans (dLim_congr hg h4 fun m => eqv_trans (mul_respects (ofZ_mul _ _) (qe_two17 v m))
    (Cx.mul_assoc _ _ _)) ?_
  exact eqv_trans (dLim_cmul _ hT1 h4) (mul_respects (eqv_refl _) (eqv_symm e1))

/-- **The Mellin-side theta function is the lattice sum**: `Phi c17 hc v = Lat17 T17 (v − (3/2) log 2)`. -/
theorem Phi_lat17 {B : Nat} (hc : CBd c17 B) (v : R) : Eqv (Phi c17 hc v) (Lat17 T17 (tU17 v)) := by
  have hT := dU17 T17 T17_bd v
  have hT1 : DBound (fun m => g17 (cU17 T17) (lamU v) (m + 1)) _ 0 := dbound_succ hT
  refine eqv_trans ?_ (eqv_symm (Lat_q17 T17 T17_bd v hT))
  refine eqv_trans (dLim_congr _ hT1 fun m => ?_) ?_
  · show Eqv (ofZ (c17 (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp v)))
      (ofZ (cU17 T17 (m + 1)) * ofR (R.exp (-(R.ofQ (mq (m + 1)) * lamU v))))
    rw [c17_eq]
    refine mul_respects (eqv_refl _) (eqv_trans (exp_respects (neg_ofR_eqv _)) (eqv_trans (exp_ofR _)
      (ofR_respects' (R.exp_respects (R.neg_respects ?_)))))
    refine R.eqv_trans (R.mul_respects (expLb m) (R.eqv_refl _)) ?_
    exact RE.eqv [R.exp lB, R.exp v] (e1 := .mul (.mul (.var 0) (.const (mq (m + 1)))) (.var 1))
      (e2 := .mul (.const (mq (m + 1))) (.mul (.var 0) (.var 1))) fun v => by qring
  · refine eqv_symm (eqv_trans (dLim_succ hT hT1) (eqv_trans (add_respects ?_ (eqv_refl _)) (zero_add' _)))
    show Eqv (ofZ (cU17 T17 0) * _) _
    rw [cU17_zero]; exact CF.ofZ_zero_mul _

end TDLean.Millennium.BSD.MCx
