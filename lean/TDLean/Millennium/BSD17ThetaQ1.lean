import TDLean.Constructive.CxBSD17Q3
import TDLean.Millennium.BSDThetaGlue

/-!
# BSD rank 2, `y² = x³ − 17x`: the lattice sums as `q`-series, choice-free

At `t = xU v + log 2 = v − (3/2) log 2` (`tU17 v`) one has `π eᵗ = λ = e^{lB} e^v` (`lamU v`), so the class sums
of `CxBSD17Defs` are power series in `q = e^{−λ}`:

* `Ecl_q17`, `Ocl_q17`: `Ecl17 67 s t = Σ_n eS17 s n qⁿ`, `Ocl17 67 r t = Σ_n oS17 r n qⁿ` (sparse reindexing of
  `Σ_{m≥1} w(m) q^{m²}` with the one-sided coefficients `pw17`, and `eS17_split`, `oS17_split`);
* `OE_q17`: the products `Ocl·Ecl` are the Cauchy products;
* **`Lat_q17`**: for every table `|U| ≤ 1` on `(ℤ/68)²`, `Lat17 U t = Σ_n cU17 U n qⁿ`, with the lattice coefficient
  `cU17 U n = Σ_{a² + b² = n} U(a, b) a` (`CU17_eq`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-- `c(n) qⁿ`. -/
abbrev g17 (c : Nat → Int) (lam : R) (n : Nat) : Cx := ofZ (c n) * CF.qe lam n

/-- The Mellin shift `t = v − (3/2) log 2`. -/
abbrev tU17 (v : R) : R := xU v + R.lnat 1

theorem qt_qe17 (v : R) (m : Nat) : Eqv (qt (tU17 v) m) (CF.qe (lamU v) ((m + 1) ^ 2)) :=
  ofR_respects' (R.exp_respects (R.neg_respects (core_exp v m)))

theorem pow6_ge17 (n : Nat) : n * n ≤ (n + 1) ^ 6 := by
  have h1 : n * n ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h3 : (n + 1) ^ 6 = (n + 1) * (n + 1) * (n + 1) ^ 4 := by ring
  rw [h3]
  calc n * n ≤ (n + 1) * (n + 1) * 1 := by rw [Nat.mul_one]; exact h1
    _ ≤ (n + 1) * (n + 1) * (n + 1) ^ 4 := Nat.mul_le_mul_left _ h2

theorem le_pow6_17 (n : Nat) : n ≤ (n + 1) ^ 6 :=
  Nat.le_trans (by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h]
    · calc n = n * 1 := (Nat.mul_one n).symm
        _ ≤ n * n := Nat.mul_le_mul_left _ h) (pow6_ge17 n)

/-! ## Sparse series -/

/-- **`Σ_{m ≥ 1} w(m) e^{−πm²eᵗ} = Σ_n pw17 w n qⁿ`**. -/
theorem ser17 (w : Nat → Int) (v : R) {K j K' j' : Nat}
    (h : DBound (fun m => ofZ (w (m + 1)) * qt (tU17 v) m) K j) (h' : DBound (g17 (pw17 w) (lamU v)) K' j') :
    Eqv (dLim _ h) (dLim _ h') := by
  have hσ : ∀ m, (m + 1) ^ 2 < (m + 1 + 1) ^ 2 := fun m => by
    have : (m + 1) * (m + 1) < (m + 2) * (m + 2) := Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
    rw [Nat.pow_two, Nat.pow_two]; exact this
  refine dLim_sparse (σ := fun m => (m + 1) ^ 2) hσ h' h (fun m => ?_) (fun n hn => ?_)
  · show Eqv (ofZ (w (m + 1)) * qt (tU17 v) m) (ofZ (pw17 w ((m + 1) ^ 2)) * CF.qe (lamU v) ((m + 1) ^ 2))
    rw [pw17_sq]; exact mul_respects (eqv_refl _) (qt_qe17 v m)
  · show Eqv (ofZ (pw17 w n) * _) _
    rw [pw17_off w n hn]; exact CF.ofZ_zero_mul _

theorem pw17_wcl_bd (P c n : Nat) : (pw17 (wcl17 P c) n).natAbs ≤ 1 * (n + 1) ^ 6 := by
  have h := pw17_abs (w := wcl17 P c) (B := 1) (fun m => by
    unfold wcl17; by_cases h : m % (P + 1) = c
    · rw [if_pos h]; decide
    · rw [if_neg h]; decide) n
  rw [Nat.one_mul]; exact Nat.le_trans (by rw [Nat.mul_one] at h; exact h) (le_pow6_17 n)

theorem pw17_wm_bd (P c n : Nat) : (pw17 (wm17 (wcl17 P c)) n).natAbs ≤ 1 * (n + 1) ^ 6 := by
  have h : (pw17 (wm17 (wcl17 P c)) n).natAbs ≤ n * n := cs17_abs fun i hi => by
    by_cases h : (i + 1) ^ 2 = n
    · rw [if_pos h]
      unfold wm17 wcl17
      by_cases h2 : (i + 1) % (P + 1) = c
      · rw [if_pos h2, Int.one_mul]; omega
      · rw [if_neg h2, Int.zero_mul]; exact Nat.zero_le _
    · rw [if_neg h]; exact Nat.zero_le _
  rw [Nat.one_mul]; exact Nat.le_trans h (pow6_ge17 n)

theorem Psw_q17 (P c : Nat) (v : R) {K j : Nat} (h : DBound (g17 (pw17 (wcl17 P c)) (lamU v)) K j) :
    Eqv (Psw17 (wcl17 P c) (wcl17_bd P c) (tU17 v)) (dLim _ h) := by
  unfold Psw17; exact ser17 _ v _ h

theorem Pso_q17 (P c : Nat) (v : R) {K j : Nat} (h : DBound (g17 (pw17 (wm17 (wcl17 P c))) (lamU v)) K j) :
    Eqv (Pso17 (wcl17 P c) (wcl17_bd P c) (tU17 v)) (dLim _ h) := by
  unfold Pso17
  have e : ∀ m, Eqv (ofZ (wcl17 P c (m + 1)) * qto (tU17 v) m) (ofZ (wm17 (wcl17 P c) (m + 1)) * qt (tU17 v) m) :=
    fun m => by
      unfold wm17
      refine eqv_trans (eqv_symm (Cx.mul_assoc _ _ _)) (mul_respects ?_ (eqv_refl _))
      refine eqv_trans (mul_respects (eqv_refl _) ?_) (eqv_symm (ofZ_mul _ _))
      show Eqv (ofR (R.ofQ (mq (m + 1)))) (ofZ (((m + 1 : Nat) : Int)))
      exact eqv_refl _
  have h0 := dbound_ofZ_mul (z := fun i => wcl17 P c (i + 1)) (fun i => wcl17_bd P c (i + 1))
    (qto_dbound (R.abs_le_bound1 (tU17 v)))
  have h1 : DBound (fun m => ofZ (wm17 (wcl17 P c) (m + 1)) * qt (tU17 v) m) _ _ := dbound_of_eqv h0 fun m => eqv_symm (e m)
  exact eqv_trans (dLim_congr _ h1 e) (ser17 _ v h1 h)

/-! ## Linear combinations of power series -/

theorem g17_add (a b : Nat → Int) (lam : R) (n : Nat) :
    Eqv (g17 (fun n => a n + b n) lam n) (g17 a lam n + g17 b lam n) :=
  eqv_trans (mul_respects (eqv_symm (ofZ_add _ _)) (eqv_refl _)) (rd_alg _ _ _)

theorem g17_dadd {a b : Nat → Int} {lam : R} {K1 K2 K j : Nat} (ha : DBound (g17 a lam) K1 0)
    (hb : DBound (g17 b lam) K2 0) (h : DBound (g17 (fun n => a n + b n) lam) K j) :
    Eqv (dLim _ h) (dLim _ ha + dLim _ hb) :=
  eqv_trans (dLim_congr h (DBound_add ha hb) (g17_add a b lam)) (dLim_add ha hb (DBound_add ha hb))


theorem g17_sub (a b : Nat → Int) (lam : R) (n : Nat) :
    Eqv (g17 (fun n => a n - b n) lam n) (g17 a lam n + -g17 b lam n) := by
  show Eqv (ofZ (a n - b n) * CF.qe lam n) (ofZ (a n) * CF.qe lam n + -(ofZ (b n) * CF.qe lam n))
  rw [Int.sub_eq_add_neg]
  refine eqv_trans (mul_respects (eqv_trans (eqv_symm (ofZ_add _ _)) (add_respects (eqv_refl _) (ofZ_negE _)))
    (eqv_refl _)) ?_
  exact CE.eqv [ofZ (a n), ofZ (b n), CF.qe lam n] (e1 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2)))) (fun v => by cering) (fun v => by cering)

theorem g17_dsub {a b : Nat → Int} {lam : R} {K1 K2 K j : Nat} (ha : DBound (g17 a lam) K1 0)
    (hb : DBound (g17 b lam) K2 0) (h : DBound (g17 (fun n => a n - b n) lam) K j) :
    Eqv (dLim _ h) (dLim _ ha + -dLim _ hb) :=
  eqv_trans (dLim_congr h (DBound_add ha (DBound_neg hb)) (g17_sub a b lam))
    (eqv_trans (dLim_add ha (DBound_neg hb) (DBound_add ha (DBound_neg hb))) (add_respects (eqv_refl _)
      (dLim_neg hb (DBound_neg hb))))

/-! ## The class sums as power series -/

/-- The coefficients of the class sum without its constant. -/
abbrev eSp17 (s n : Nat) : Int := pw17 (wcl17 67 s) n + pw17 (wcl17 67 (cng17 67 s)) n

/-- The parameter `L` with `λ ≥ 1/(L+1)`. -/
abbrev Lv17 (v : R) : Nat := eB (R.bound v + 1)

theorem eSp17_bd (s n : Nat) : (eSp17 s n).natAbs ≤ 2 * (n + 1) ^ 6 := by
  unfold eSp17
  have h1 := pw17_wcl_bd 67 s n
  have h2 := pw17_wcl_bd 67 (cng17 67 s) n
  have h3 := Int.natAbs_add_le (pw17 (wcl17 67 s) n) (pw17 (wcl17 67 (cng17 67 s)) n)
  omega

theorem oS17_bd (r n : Nat) (hr : r < 68) : (oS17 r n).natAbs ≤ 2 * (n + 1) ^ 6 := by
  rw [oS17_split r hr, Int.sub_eq_add_neg]
  have h1 := pw17_wm_bd 67 r n
  have h2 := pw17_wm_bd 67 (cng17 67 r) n
  have h3 := Int.natAbs_add_le (pw17 (wm17 (wcl17 67 r)) n) (-pw17 (wm17 (wcl17 67 (cng17 67 r))) n)
  rw [Int.natAbs_neg] at h3
  omega

theorem eSp17_zero (s : Nat) : eSp17 s 0 = 0 := rfl

theorem oS17_zero (r : Nat) (hr : r < 68) : oS17 r 0 = 0 := by
  rw [oS17_split r hr]; rfl

theorem dEp17 (s : Nat) (v : R) : DBound (g17 (eSp17 s) (lamU v)) (2 * (10321920 * (Lv17 v + 1) ^ 8)) 0 :=
  CF.qe_dbound (Lv17 v) (lamU_ge v) (eSp17_bd s) (eSp17_zero s)

theorem dO17 (r : Nat) (hr : r < 68) (v : R) : DBound (g17 (oS17 r) (lamU v)) (2 * (10321920 * (Lv17 v + 1) ^ 8)) 0 :=
  CF.qe_dbound (Lv17 v) (lamU_ge v) (oS17_bd r · hr) (oS17_zero r hr)

theorem Ep_q17 (s : Nat) (v : R) :
    Eqv (Psw17 (wcl17 67 s) (wcl17_bd 67 s) (tU17 v) + Psw17 (wcl17 67 (cng17 67 s)) (wcl17_bd 67 _) (tU17 v))
      (dLim _ (dEp17 s v)) := by
  have h1 := CF.qe_dbound (Lv17 v) (lamU_ge v) (pw17_wcl_bd 67 s) (pw17_zero _)
  have h2 := CF.qe_dbound (Lv17 v) (lamU_ge v) (pw17_wcl_bd 67 (cng17 67 s)) (pw17_zero _)
  exact eqv_trans (add_respects (Psw_q17 67 s v h1) (Psw_q17 67 _ v h2)) (eqv_symm (g17_dadd h1 h2 _))

theorem Ocl_q17 (r : Nat) (hr : r < 68) (v : R) : Eqv (Ocl17 67 r (tU17 v)) (dLim _ (dO17 r hr v)) := by
  have h1 := CF.qe_dbound (Lv17 v) (lamU_ge v) (pw17_wm_bd 67 r) (pw17_zero _)
  have h2 := CF.qe_dbound (Lv17 v) (lamU_ge v) (pw17_wm_bd 67 (cng17 67 r)) (pw17_zero _)
  have hs : DBound (g17 (fun n => pw17 (wm17 (wcl17 67 r)) n - pw17 (wm17 (wcl17 67 (cng17 67 r))) n) (lamU v)) _ 0 :=
    dbound_of_eqv (dO17 r hr v) fun n => by
      show Eqv (ofZ (pw17 (wm17 (wcl17 67 r)) n - pw17 (wm17 (wcl17 67 (cng17 67 r))) n) * _) (ofZ (oS17 r n) * _)
      rw [oS17_split r hr]; exact eqv_refl _
  unfold Ocl17
  refine eqv_trans (add_respects (Pso_q17 67 r v h1) (neg_respects (Pso_q17 67 _ v h2))) ?_
  refine eqv_trans (eqv_symm (g17_dsub h1 h2 hs)) (dLim_congr _ _ fun n => ?_)
  show Eqv (ofZ (pw17 (wm17 (wcl17 67 r)) n - pw17 (wm17 (wcl17 67 (cng17 67 r))) n) * _) (ofZ (oS17 r n) * _)
  rw [oS17_split r hr]; exact eqv_refl _

/-! ## Cauchy products -/

/-- The convolution `Σ_{d ≤ n} a(d) b(n − d)`. -/
def cv17 (a b : Nat → Int) (n : Nat) : Int := chIsum (fun d => a d * b (n - d)) (n + 1)

theorem esum_ofZC17 (z : Nat → Int) (C : Cx) (M : Nat) :
    Eqv (esum (fun i => ofZ (z i) * C) M) (ofZ (chIsum z M) * C) :=
  eqv_trans (esum_mul_right _ _ _) (mul_respects (Cx.esum_ofZ z M) (eqv_refl _))

theorem aconv17 (a b : Nat → Int) (lam : R) (n : Nat) :
    Eqv (aconv (g17 a lam) (g17 b lam) n) (g17 (cv17 a b) lam n) := by
  have hT : ∀ d e, Eqv (cond (decide (d + e = n)) (g17 a lam d * g17 b lam e) (ofR (R.ofQ 0)))
      (ofZ (if d + e = n then a d * b e else 0) * CF.qe lam n) := by
    intro d e
    by_cases h : d + e = n
    · rw [decide_eq_true h, if_pos h]
      show Eqv (g17 a lam d * g17 b lam e) _
      subst h
      exact eqv_trans (CF.mm_alg _ _ _ _) (mul_respects (eqv_symm (ofZ_mul _ _)) (CF.qe_mul lam d e))
    · rw [decide_eq_false h, if_neg h]
      exact eqv_symm (CF.ofZ_zero_mul _)
  unfold aconv
  refine eqv_trans (esum_congr (fun d _ => esum_congr (fun e _ => hT d e) _ (Nat.le_refl _)) _
    (Nat.le_refl _)) ?_
  refine eqv_trans (esum_congr (fun d _ => esum_ofZC17 _ _ _) _ (Nat.le_refl _)) ?_
  refine eqv_trans (esum_ofZC17 _ _ _) (mul_respects ?_ (eqv_refl _))
  unfold cv17
  rw [cs17_congr (g := fun d => a d * b (n - d)) fun d hd => by
    beta_reduce
    rw [cs17_congr (g := fun e => if e = n - d then a d * b e else 0) fun e _ => by
      beta_reduce
      by_cases h : e = n - d
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]]
    exact cs17_pick (fun e => a d * b e) (by omega)]
  exact eqv_refl _

theorem cv17_bd {a b : Nat → Int} {A B : Nat} (ha : ∀ n, (a n).natAbs ≤ A * (n + 1) ^ 6)
    (hb : ∀ n, (b n).natAbs ≤ B * (n + 1) ^ 6) (n : Nat) :
    (cv17 a b n).natAbs ≤ (A * B) * (n + 1) ^ 6 * (n + 1) ^ 6 * (n + 1) := by
  unfold cv17
  have h := cs17_abs (f := fun d => a d * b (n - d)) (N := n + 1) (B := (A * B) * (n + 1) ^ 6 * (n + 1) ^ 6)
    fun d hd => by
      rw [Int.natAbs_mul]
      have h1 : (a d).natAbs ≤ A * (n + 1) ^ 6 :=
        Nat.le_trans (ha d) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 6))
      have h2 : (b (n - d)).natAbs ≤ B * (n + 1) ^ 6 :=
        Nat.le_trans (hb _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 6))
      calc (a d).natAbs * (b (n - d)).natAbs ≤ (A * (n + 1) ^ 6) * (B * (n + 1) ^ 6) := Nat.mul_le_mul h1 h2
        _ = (A * B) * (n + 1) ^ 6 * (n + 1) ^ 6 := by ring
  rw [Nat.mul_comm (n + 1)] at h; exact h

/-! ## The lattice sum -/

theorem oS17_bd2 (r n : Nat) (hr : r < 68) : (oS17 r n).natAbs ≤ 2 * ((n + 1) * (n + 1)) := by
  rw [oS17_split r hr, Int.sub_eq_add_neg]
  have hw : ∀ c, (pw17 (wm17 (wcl17 67 c)) n).natAbs ≤ n * n := fun c => cs17_abs fun i hi => by
    by_cases h : (i + 1) ^ 2 = n
    · rw [if_pos h]
      unfold wm17 wcl17
      by_cases h2 : (i + 1) % (67 + 1) = c
      · rw [if_pos h2, Int.one_mul]; omega
      · rw [if_neg h2, Int.zero_mul]; exact Nat.zero_le _
    · rw [if_neg h]; exact Nat.zero_le _
  have h1 := hw r
  have h2 := hw (cng17 67 r)
  have h3 := Int.natAbs_add_le (pw17 (wm17 (wcl17 67 r)) n) (-pw17 (wm17 (wcl17 67 (cng17 67 r))) n)
  rw [Int.natAbs_neg] at h3
  have h4 : n * n ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem eSp17_bd2 (s n : Nat) : (eSp17 s n).natAbs ≤ 2 * (n + 1) := by
  unfold eSp17
  have hw : ∀ c, (pw17 (wcl17 67 c) n).natAbs ≤ n * 1 := fun c => pw17_abs (fun m => by
    unfold wcl17; by_cases h : m % (67 + 1) = c
    · rw [if_pos h]; decide
    · rw [if_neg h]; decide) n
  have h1 := hw s
  have h2 := hw (cng17 67 s)
  have h3 := Int.natAbs_add_le (pw17 (wcl17 67 s) n) (pw17 (wcl17 67 (cng17 67 s)) n)
  omega

theorem cvOE17_bd (r s n : Nat) (hr : r < 68) :
    (cv17 (oS17 r) (eSp17 s) n).natAbs ≤ 4 * (n + 1) ^ 6 := by
  unfold cv17
  have h := cs17_abs (f := fun d => oS17 r d * eSp17 s (n - d)) (N := n + 1)
    (B := 4 * ((n + 1) * (n + 1) * (n + 1))) fun d hd => by
      rw [Int.natAbs_mul]
      have h1 := oS17_bd2 r d hr
      have h2 := eSp17_bd2 s (n - d)
      have h1' : (oS17 r d).natAbs ≤ 2 * ((n + 1) * (n + 1)) :=
        Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
      have h2' : (eSp17 s (n - d)).natAbs ≤ 2 * (n + 1) := Nat.le_trans h2 (by omega)
      calc (oS17 r d).natAbs * (eSp17 s (n - d)).natAbs ≤ (2 * ((n + 1) * (n + 1))) * (2 * (n + 1)) :=
            Nat.mul_le_mul h1' h2'
        _ = 4 * ((n + 1) * (n + 1) * (n + 1)) := by ring
  refine Nat.le_trans h ?_
  have e : (n + 1) * (4 * ((n + 1) * (n + 1) * (n + 1))) = 4 * ((n + 1) ^ 4) := by ring
  rw [e]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

/-- The constant part of the class sums contributes `Σ_r U(r,0) O_r`. -/
theorem CU17_alt (U : Nat → Nat → Int) (n : Nat) :
    CU17 U n = chIsum (fun r => chIsum (fun s => U r s * cv17 (oS17 r) (eSp17 s) n) 68 + U r 0 * oS17 r n) 68 := by
  unfold CU17
  refine cs17_congr fun r _ => ?_
  have hin : ∀ s, s < 68 → U r s * chIsum (fun d => oS17 r d * eS17 s (n - d)) (n + 1) =
      U r s * cv17 (oS17 r) (eSp17 s) n + (if s = 0 then U r s * oS17 r n else 0) := by
    intro s hs
    have e1 : chIsum (fun d => oS17 r d * eS17 s (n - d)) (n + 1) =
        cv17 (oS17 r) (eSp17 s) n + chIsum (fun d => if d = n then (if s = 0 then oS17 r d else 0) else 0) (n + 1) := by
      unfold cv17
      rw [← cs17_add]
      refine cs17_congr fun d hd => ?_
      rw [eS17_split s hs]
      by_cases h1 : d = n
      · rw [if_pos h1]
        by_cases h2 : s = 0
        · rw [if_pos ⟨h2, by omega⟩, if_pos h2]; unfold eSp17; ring
        · rw [if_neg (fun h => h2 h.1), if_neg h2]; unfold eSp17; ring
      · rw [if_neg h1, if_neg (fun h => h1 (by omega))]; unfold eSp17; ring
    rw [e1, cs17_pick (fun d => if s = 0 then oS17 r d else 0) (by omega)]
    by_cases h2 : s = 0
    · rw [if_pos h2, if_pos h2]; ring
    · rw [if_neg h2, if_neg h2]; ring
  rw [cs17_congr hin, cs17_add, cs17_pick (fun s => U r s * oS17 r n) (show 0 < 68 by decide)]

theorem oS17_bd3 (r n : Nat) : (oS17 r n).natAbs ≤ 2 * ((n + 1) * (n + 1)) := by
  unfold oS17
  have h := zb17_abs (f := fun a => if a * a = (n : Int) ∧ md68 a = r then a else 0) (B := n) (n := n)
    fun a h1 h2 => by
      beta_reduce
      by_cases hc : a * a = (n : Int) ∧ md68 a = r
      · rw [if_pos hc]; omega
      · rw [if_neg hc]; exact Nat.zero_le _
  refine Nat.le_trans h ?_
  have : (2 * n + 1) * n ≤ 2 * ((n + 1) * (n + 1)) := by
    have e : 2 * ((n + 1) * (n + 1)) = (2 * n + 1) * n + (3 * n + 2) := by ring
    omega
  exact this

theorem cvOE17_bd' (r s n : Nat) : (cv17 (oS17 r) (eSp17 s) n).natAbs ≤ 4 * (n + 1) ^ 6 := by
  unfold cv17
  have h := cs17_abs (f := fun d => oS17 r d * eSp17 s (n - d)) (N := n + 1)
    (B := 4 * ((n + 1) * (n + 1) * (n + 1))) fun d hd => by
      rw [Int.natAbs_mul]
      have h1 := oS17_bd3 r d
      have h2 := eSp17_bd2 s (n - d)
      have h1' : (oS17 r d).natAbs ≤ 2 * ((n + 1) * (n + 1)) :=
        Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
      have h2' : (eSp17 s (n - d)).natAbs ≤ 2 * (n + 1) := Nat.le_trans h2 (by omega)
      calc (oS17 r d).natAbs * (eSp17 s (n - d)).natAbs ≤ (2 * ((n + 1) * (n + 1))) * (2 * (n + 1)) :=
            Nat.mul_le_mul h1' h2'
        _ = 4 * ((n + 1) * (n + 1) * (n + 1)) := by ring
  refine Nat.le_trans h ?_
  have e : (n + 1) * (4 * ((n + 1) * (n + 1) * (n + 1))) = 4 * ((n + 1) ^ 4) := by ring
  rw [e]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem oS17_zero' (r : Nat) : oS17 r 0 = 0 := by
  unfold oS17
  exact zb17_zero fun a h1 h2 => by
    have e : a = 0 := by omega
    subst e; exact ite_self _

theorem ofZcx17 (a b : Int) (X : Cx) : Eqv (ofZ a * (ofZ b * X)) (ofZ (a * b) * X) :=
  eqv_trans (eqv_symm (Cx.mul_assoc _ _ _)) (mul_respects (eqv_symm (ofZ_mul _ _)) (eqv_refl _))

/-- The truncated table. -/
abbrev Ut17 (U : Nat → Nat → Int) (r s : Nat) : Int := if r < 68 ∧ s < 68 then U r s else 0

/-- **The lattice sum is the `q`-series of the lattice coefficients.** -/
theorem Lat_q17 (U : Nat → Nat → Int) (hU : ∀ r, r < 68 → ∀ s, s < 68 → (U r s).natAbs ≤ 1) (v : R)
    {K j : Nat} (h : DBound (g17 (cU17 U) (lamU v)) K j) : Eqv (Lat17 U (tU17 v)) (dLim _ h) := by
  have hU' : ∀ r s, (Ut17 U r s).natAbs ≤ 1 := fun r s => by
    unfold Ut17
    by_cases h : r < 68 ∧ s < 68
    · rw [if_pos h]; exact hU r h.1 s h.2
    · rw [if_neg h]; decide
  have hUr : ∀ r s n, (Ut17 U r s * cv17 (oS17 r) (eSp17 s) n).natAbs ≤ 4 * (n + 1) ^ 6 := fun r s n => by
    rw [Int.natAbs_mul]
    calc (Ut17 U r s).natAbs * _ ≤ 1 * (4 * (n + 1) ^ 6) := Nat.mul_le_mul (hU' r s) (cvOE17_bd' r s n)
      _ = 4 * (n + 1) ^ 6 := Nat.one_mul _
  have hYr : ∀ r n, (Ut17 U r 0 * oS17 r n).natAbs ≤ 2 * (n + 1) ^ 6 := fun r n => by
    rw [Int.natAbs_mul]
    have h1 := oS17_bd3 r n
    have h2 : (n + 1) * (n + 1) ≤ (n + 1) ^ 6 := by
      have := pow6_ge17 (n + 1)
      have h3 : (n + 1) * (n + 1) ≤ (n + 1 + 1) ^ 6 := Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) this
      have h4 : (n + 1) ^ 6 = (n + 1) * (n + 1) * (n + 1) ^ 4 := by ring
      rw [h4]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
    calc (Ut17 U r 0).natAbs * (oS17 r n).natAbs ≤ 1 * (2 * (n + 1) ^ 6) :=
          Nat.mul_le_mul (hU' r 0) (Nat.le_trans h1 (Nat.mul_le_mul_left _ h2))
      _ = 2 * (n + 1) ^ 6 := Nat.one_mul _
  have hcv0 : ∀ r s, Ut17 U r s * cv17 (oS17 r) (eSp17 s) 0 = 0 := fun r s => by
    show Ut17 U r s * (0 + oS17 r 0 * eSp17 s (0 - 0)) = 0
    rw [Nat.sub_self, eSp17_zero]; ring
  have hX : ∀ r s, DBound (g17 (fun n => Ut17 U r s * cv17 (oS17 r) (eSp17 s) n) (lamU v))
      (4 * (10321920 * (Lv17 v + 1) ^ 8)) 0 := fun r s =>
    CF.qe_dbound (Lv17 v) (lamU_ge v) (hUr r s) (hcv0 r s)
  have hY : ∀ r, DBound (g17 (fun n => Ut17 U r 0 * oS17 r n) (lamU v)) (2 * (10321920 * (Lv17 v + 1) ^ 8)) 0 :=
    fun r => CF.qe_dbound (Lv17 v) (lamU_ge v) (hYr r) (by
      show Ut17 U r 0 * oS17 r 0 = 0
      rw [oS17_zero', Int.mul_zero])
  have cv0 : ∀ r s, cv17 (oS17 r) (eSp17 s) 0 = 0 := fun r s => by
    show 0 + oS17 r 0 * eSp17 s (0 - 0) = 0
    rw [Nat.sub_self, eSp17_zero]; ring
  -- one product
  have hOE : ∀ r s, r < 68 → s < 68 →
      Eqv (ofZ (Ut17 U r s) * (Ocl17 67 r (tU17 v) * Ecl17 67 s (tU17 v)))
        (dLim _ (hX r s) + ofZ (Ut17 U r s) * (Ocl17 67 r (tU17 v) *
          (if s = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)))) := by
    intro r s hr hs
    have hcv := CF.qe_dbound (Lv17 v) (lamU_ge v) (cvOE17_bd' r s) (cv0 r s)
    have hc : DBound (aconv (g17 (oS17 r) (lamU v)) (g17 (eSp17 s) (lamU v))) _ 0 :=
      dbound_of_eqv hcv (aconv17 _ _ _)
    have eP : Eqv (Ocl17 67 r (tU17 v) * (Psw17 (wcl17 67 s) (wcl17_bd 67 s) (tU17 v) +
        Psw17 (wcl17 67 (cng17 67 s)) (wcl17_bd 67 _) (tU17 v))) (dLim _ hcv) :=
      eqv_trans (mul_respects (Ocl_q17 r hr v) (Ep_q17 s v)) (eqv_trans (cmul_lim (dO17 r hr v) (dEp17 s v) hc)
        (dLim_congr _ _ (aconv17 _ _ _)))
    have eU : Eqv (ofZ (Ut17 U r s) * dLim _ hcv) (dLim _ (hX r s)) :=
      eqv_trans (eqv_symm (dLim_cmul _ hcv (DBound_cmul _ hcv))) (dLim_congr _ _ fun n => ofZcx17 _ _ _)
    unfold Ecl17
    generalize Psw17 (wcl17 67 s) (wcl17_bd 67 s) (tU17 v) + Psw17 (wcl17 67 (cng17 67 s)) (wcl17_bd 67 _) (tU17 v) = E at eP
    generalize (if s = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)) = C
    refine eqv_trans ?_ (add_respects (eqv_trans (mul_respects (eqv_refl _) eP) eU) (eqv_refl _))
    exact CE.eqv [ofZ (Ut17 U r s), Ocl17 67 r (tU17 v), C, E]
      (e1 := .mul (.var 0) (.mul (.var 1) (.add (.var 2) (.var 3))))
      (e2 := .add (.mul (.var 0) (.mul (.var 1) (.var 3))) (.mul (.var 0) (.mul (.var 1) (.var 2))))
      (fun v => by cering) (fun v => by cering)
  -- the constant column
  have hC : ∀ r, r < 68 → Eqv (esum (fun s => ofZ (Ut17 U r s) * (Ocl17 67 r (tU17 v) *
      (if s = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)))) 68) (dLim _ (hY r)) := by
    intro r hr
    refine eqv_trans (esum_single1 (l := 0) (by decide) fun k _ hk => ?_) ?_
    · show Eqv (ofZ (Ut17 U r k) * (Ocl17 67 r (tU17 v) * (if k = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)))) _
      rw [if_neg hk]
      exact eqv_trans (mul_respects (eqv_refl _) (mul_zero_eqv _)) (mul_zero_eqv _)
    · show Eqv (ofZ (Ut17 U r 0) * (Ocl17 67 r (tU17 v) * (if (0 : Nat) = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)))) _
      rw [if_pos rfl]
      refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (CE.eqv [Ocl17 67 r (tU17 v)]
        (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (fun v => by cering) (fun v => by cering))
        (Ocl_q17 r hr v))) ?_
      exact eqv_trans (eqv_symm (dLim_cmul _ (dO17 r hr v) (DBound_cmul _ (dO17 r hr v))))
        (dLim_congr _ _ fun n => ofZcx17 _ _ _)
  -- the rows
  have hrow : ∀ r, DBound (fun i => esum (fun s => g17 (fun n => Ut17 U r s * cv17 (oS17 r) (eSp17 s) n)
      (lamU v) i) 68 + g17 (fun n => Ut17 U r 0 * oS17 r n) (lamU v) i) _ 0 :=
    fun r => DBound_add (dbound_esum (fun s => hX r s) 68) (hY r)
  have hR : ∀ r, r < 68 → Eqv (esum (fun s => ofZ (Ut17 U r s) * (Ocl17 67 r (tU17 v) * Ecl17 67 s (tU17 v))) 68)
      (dLim _ (hrow r)) := by
    intro r hr
    refine eqv_trans (esum_respects' fun s hs => hOE r s hr hs) (eqv_trans (esum_add2 _ _ _) ?_)
    refine eqv_trans (add_respects (esum_dLim (fun s => hX r s) 68) (hC r hr)) ?_
    exact eqv_symm (dLim_add _ _ _)
  have hU1 : Eqv (Lat17 U (tU17 v)) (Lat17 (Ut17 U) (tU17 v)) :=
    esum_respects' fun r hr => esum_respects' fun s hs => by
      show Eqv (ofZ (U r s) * _) (ofZ (Ut17 U r s) * _)
      unfold Ut17; rw [if_pos ⟨hr, hs⟩]; exact eqv_refl _
  have hcU : ∀ n, cU17 (Ut17 U) n = cU17 U n := fun n => by
    unfold cU17
    exact zb17_congr fun a _ _ => zb17_congr fun b _ _ => by
      unfold Ut17; rw [if_pos (show md68 a < 68 ∧ md68 b < 68 from ⟨md68_lt a, md68_lt b⟩)]
  refine eqv_trans hU1 ?_
  unfold Lat17
  refine eqv_trans (esum_respects' fun r hr => hR r hr) (eqv_trans (esum_dLim hrow 68) (dLim_congr _ _ fun n => ?_))
  refine eqv_trans (esum_respects' fun r _ => add_respects (esum_ofZC17 _ _ _) (eqv_refl _)) ?_
  refine eqv_trans (esum_respects' fun r _ => eqv_symm (rd_alg _ _ _)) ?_
  refine eqv_trans (esum_respects' fun r _ => mul_respects (ofZ_add _ _) (eqv_refl _)) ?_
  refine eqv_trans (esum_ofZC17 _ _ _) ?_
  show Cx.Eqv (ofZ _ * _) (ofZ (cU17 U n) * _)
  rw [← CU17_alt, CU17_eq, hcU]
  exact eqv_refl _

end TDLean.Millennium.BSD.MCx
