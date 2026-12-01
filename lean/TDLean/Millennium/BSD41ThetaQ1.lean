import TDLean.Constructive.CxBSD41Q3
import TDLean.Millennium.BSDThetaGlue

/-!
# BSD rank 2, `y² = x³ − 1681x`: the lattice sums as `q`-series, choice-free

At `t = xU v + log 2 = v − (3/2) log 2` (`tU41 v`) one has `π eᵗ = λ = e^{lB} e^v` (`lamU v`), so the class sums
of `CxBSD41Defs` are power series in `q = e^{−λ}`:

* `Ecl_q41`, `Ocl_q41`: `Ecl41 163 s t = Σ_n eS41 s n qⁿ`, `Ocl41 163 r t = Σ_n oS41 r n qⁿ` (sparse reindexing of
  `Σ_{m≥1} w(m) q^{m²}` with the one-sided coefficients `pw41`, and `eS41_split`, `oS41_split`);
* `OE_q41`: the products `Ocl·Ecl` are the Cauchy products;
* **`Lat_q41`**: for every table `|U| ≤ 1` on `(ℤ/164)²`, `Lat41 U t = Σ_n cU41 U n qⁿ`, with the lattice coefficient
  `cU41 U n = Σ_{a² + b² = n} U(a, b) a` (`CU41_eq`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-- `c(n) qⁿ`. -/
abbrev g41 (c : Nat → Int) (lam : R) (n : Nat) : Cx := ofZ (c n) * CF.qe lam n

/-- The Mellin shift `t = v − (3/2) log 2`. -/
abbrev tU41 (v : R) : R := xU v + R.lnat 1

theorem qt_qe41 (v : R) (m : Nat) : Eqv (qt (tU41 v) m) (CF.qe (lamU v) ((m + 1) ^ 2)) :=
  ofR_respects' (R.exp_respects (R.neg_respects (core_exp v m)))

theorem pow6_ge41 (n : Nat) : n * n ≤ (n + 1) ^ 6 := by
  have h1 : n * n ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h3 : (n + 1) ^ 6 = (n + 1) * (n + 1) * (n + 1) ^ 4 := by ring
  rw [h3]
  calc n * n ≤ (n + 1) * (n + 1) * 1 := by rw [Nat.mul_one]; exact h1
    _ ≤ (n + 1) * (n + 1) * (n + 1) ^ 4 := Nat.mul_le_mul_left _ h2

theorem le_pow6_41 (n : Nat) : n ≤ (n + 1) ^ 6 :=
  Nat.le_trans (by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h]
    · calc n = n * 1 := (Nat.mul_one n).symm
        _ ≤ n * n := Nat.mul_le_mul_left _ h) (pow6_ge41 n)

/-! ## Sparse series -/

/-- **`Σ_{m ≥ 1} w(m) e^{−πm²eᵗ} = Σ_n pw41 w n qⁿ`**. -/
theorem ser41 (w : Nat → Int) (v : R) {K j K' j' : Nat}
    (h : DBound (fun m => ofZ (w (m + 1)) * qt (tU41 v) m) K j) (h' : DBound (g41 (pw41 w) (lamU v)) K' j') :
    Eqv (dLim _ h) (dLim _ h') := by
  have hσ : ∀ m, (m + 1) ^ 2 < (m + 1 + 1) ^ 2 := fun m => by
    have : (m + 1) * (m + 1) < (m + 2) * (m + 2) := Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
    rw [Nat.pow_two, Nat.pow_two]; exact this
  refine dLim_sparse (σ := fun m => (m + 1) ^ 2) hσ h' h (fun m => ?_) (fun n hn => ?_)
  · show Eqv (ofZ (w (m + 1)) * qt (tU41 v) m) (ofZ (pw41 w ((m + 1) ^ 2)) * CF.qe (lamU v) ((m + 1) ^ 2))
    rw [pw41_sq]; exact mul_respects (eqv_refl _) (qt_qe41 v m)
  · show Eqv (ofZ (pw41 w n) * _) _
    rw [pw41_off w n hn]; exact CF.ofZ_zero_mul _

theorem pw41_wcl_bd (P c n : Nat) : (pw41 (wcl41 P c) n).natAbs ≤ 1 * (n + 1) ^ 6 := by
  have h := pw41_abs (w := wcl41 P c) (B := 1) (fun m => by
    unfold wcl41; by_cases h : m % (P + 1) = c
    · rw [if_pos h]; decide
    · rw [if_neg h]; decide) n
  rw [Nat.one_mul]; exact Nat.le_trans (by rw [Nat.mul_one] at h; exact h) (le_pow6_41 n)

theorem pw41_wm_bd (P c n : Nat) : (pw41 (wm41 (wcl41 P c)) n).natAbs ≤ 1 * (n + 1) ^ 6 := by
  have h : (pw41 (wm41 (wcl41 P c)) n).natAbs ≤ n * n := cs41_abs fun i hi => by
    by_cases h : (i + 1) ^ 2 = n
    · rw [if_pos h]
      unfold wm41 wcl41
      by_cases h2 : (i + 1) % (P + 1) = c
      · rw [if_pos h2, Int.one_mul]; omega
      · rw [if_neg h2, Int.zero_mul]; exact Nat.zero_le _
    · rw [if_neg h]; exact Nat.zero_le _
  rw [Nat.one_mul]; exact Nat.le_trans h (pow6_ge41 n)

theorem Psw_q41 (P c : Nat) (v : R) {K j : Nat} (h : DBound (g41 (pw41 (wcl41 P c)) (lamU v)) K j) :
    Eqv (Psw41 (wcl41 P c) (wcl41_bd P c) (tU41 v)) (dLim _ h) := by
  unfold Psw41; exact ser41 _ v _ h

theorem Pso_q41 (P c : Nat) (v : R) {K j : Nat} (h : DBound (g41 (pw41 (wm41 (wcl41 P c))) (lamU v)) K j) :
    Eqv (Pso41 (wcl41 P c) (wcl41_bd P c) (tU41 v)) (dLim _ h) := by
  unfold Pso41
  have e : ∀ m, Eqv (ofZ (wcl41 P c (m + 1)) * qto (tU41 v) m) (ofZ (wm41 (wcl41 P c) (m + 1)) * qt (tU41 v) m) :=
    fun m => by
      unfold wm41
      refine eqv_trans (eqv_symm (Cx.mul_assoc _ _ _)) (mul_respects ?_ (eqv_refl _))
      refine eqv_trans (mul_respects (eqv_refl _) ?_) (eqv_symm (ofZ_mul _ _))
      show Eqv (ofR (R.ofQ (mq (m + 1)))) (ofZ (((m + 1 : Nat) : Int)))
      exact eqv_refl _
  have h0 := dbound_ofZ_mul (z := fun i => wcl41 P c (i + 1)) (fun i => wcl41_bd P c (i + 1))
    (qto_dbound (R.abs_le_bound1 (tU41 v)))
  have h1 : DBound (fun m => ofZ (wm41 (wcl41 P c) (m + 1)) * qt (tU41 v) m) _ _ := dbound_of_eqv h0 fun m => eqv_symm (e m)
  exact eqv_trans (dLim_congr _ h1 e) (ser41 _ v h1 h)

/-! ## Linear combinations of power series -/

theorem g41_add (a b : Nat → Int) (lam : R) (n : Nat) :
    Eqv (g41 (fun n => a n + b n) lam n) (g41 a lam n + g41 b lam n) :=
  eqv_trans (mul_respects (eqv_symm (ofZ_add _ _)) (eqv_refl _)) (rd_alg _ _ _)

theorem g41_dadd {a b : Nat → Int} {lam : R} {K1 K2 K j : Nat} (ha : DBound (g41 a lam) K1 0)
    (hb : DBound (g41 b lam) K2 0) (h : DBound (g41 (fun n => a n + b n) lam) K j) :
    Eqv (dLim _ h) (dLim _ ha + dLim _ hb) :=
  eqv_trans (dLim_congr h (DBound_add ha hb) (g41_add a b lam)) (dLim_add ha hb (DBound_add ha hb))


theorem g41_sub (a b : Nat → Int) (lam : R) (n : Nat) :
    Eqv (g41 (fun n => a n - b n) lam n) (g41 a lam n + -g41 b lam n) := by
  show Eqv (ofZ (a n - b n) * CF.qe lam n) (ofZ (a n) * CF.qe lam n + -(ofZ (b n) * CF.qe lam n))
  rw [Int.sub_eq_add_neg]
  refine eqv_trans (mul_respects (eqv_trans (eqv_symm (ofZ_add _ _)) (add_respects (eqv_refl _) (ofZ_negE _)))
    (eqv_refl _)) ?_
  exact CE.eqv [ofZ (a n), ofZ (b n), CF.qe lam n] (e1 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2)))) (fun v => by cering) (fun v => by cering)

theorem g41_dsub {a b : Nat → Int} {lam : R} {K1 K2 K j : Nat} (ha : DBound (g41 a lam) K1 0)
    (hb : DBound (g41 b lam) K2 0) (h : DBound (g41 (fun n => a n - b n) lam) K j) :
    Eqv (dLim _ h) (dLim _ ha + -dLim _ hb) :=
  eqv_trans (dLim_congr h (DBound_add ha (DBound_neg hb)) (g41_sub a b lam))
    (eqv_trans (dLim_add ha (DBound_neg hb) (DBound_add ha (DBound_neg hb))) (add_respects (eqv_refl _)
      (dLim_neg hb (DBound_neg hb))))

/-! ## The class sums as power series -/

/-- The coefficients of the class sum without its constant. -/
abbrev eSp41 (s n : Nat) : Int := pw41 (wcl41 163 s) n + pw41 (wcl41 163 (cng41 163 s)) n

/-- The parameter `L` with `λ ≥ 1/(L+1)`. -/
abbrev Lv41 (v : R) : Nat := eB (R.bound v + 1)

theorem eSp41_bd (s n : Nat) : (eSp41 s n).natAbs ≤ 2 * (n + 1) ^ 6 := by
  unfold eSp41
  have h1 := pw41_wcl_bd 163 s n
  have h2 := pw41_wcl_bd 163 (cng41 163 s) n
  have h3 := Int.natAbs_add_le (pw41 (wcl41 163 s) n) (pw41 (wcl41 163 (cng41 163 s)) n)
  omega

theorem oS41_bd (r n : Nat) (hr : r < 164) : (oS41 r n).natAbs ≤ 2 * (n + 1) ^ 6 := by
  rw [oS41_split r hr, Int.sub_eq_add_neg]
  have h1 := pw41_wm_bd 163 r n
  have h2 := pw41_wm_bd 163 (cng41 163 r) n
  have h3 := Int.natAbs_add_le (pw41 (wm41 (wcl41 163 r)) n) (-pw41 (wm41 (wcl41 163 (cng41 163 r))) n)
  rw [Int.natAbs_neg] at h3
  omega

theorem eSp41_zero (s : Nat) : eSp41 s 0 = 0 := rfl

theorem oS41_zero (r : Nat) (hr : r < 164) : oS41 r 0 = 0 := by
  rw [oS41_split r hr]; rfl

theorem dEp41 (s : Nat) (v : R) : DBound (g41 (eSp41 s) (lamU v)) (2 * (10321920 * (Lv41 v + 1) ^ 8)) 0 :=
  CF.qe_dbound (Lv41 v) (lamU_ge v) (eSp41_bd s) (eSp41_zero s)

theorem dO41 (r : Nat) (hr : r < 164) (v : R) : DBound (g41 (oS41 r) (lamU v)) (2 * (10321920 * (Lv41 v + 1) ^ 8)) 0 :=
  CF.qe_dbound (Lv41 v) (lamU_ge v) (oS41_bd r · hr) (oS41_zero r hr)

theorem Ep_q41 (s : Nat) (v : R) :
    Eqv (Psw41 (wcl41 163 s) (wcl41_bd 163 s) (tU41 v) + Psw41 (wcl41 163 (cng41 163 s)) (wcl41_bd 163 _) (tU41 v))
      (dLim _ (dEp41 s v)) := by
  have h1 := CF.qe_dbound (Lv41 v) (lamU_ge v) (pw41_wcl_bd 163 s) (pw41_zero _)
  have h2 := CF.qe_dbound (Lv41 v) (lamU_ge v) (pw41_wcl_bd 163 (cng41 163 s)) (pw41_zero _)
  exact eqv_trans (add_respects (Psw_q41 163 s v h1) (Psw_q41 163 _ v h2)) (eqv_symm (g41_dadd h1 h2 _))

theorem Ocl_q41 (r : Nat) (hr : r < 164) (v : R) : Eqv (Ocl41 163 r (tU41 v)) (dLim _ (dO41 r hr v)) := by
  have h1 := CF.qe_dbound (Lv41 v) (lamU_ge v) (pw41_wm_bd 163 r) (pw41_zero _)
  have h2 := CF.qe_dbound (Lv41 v) (lamU_ge v) (pw41_wm_bd 163 (cng41 163 r)) (pw41_zero _)
  have hs : DBound (g41 (fun n => pw41 (wm41 (wcl41 163 r)) n - pw41 (wm41 (wcl41 163 (cng41 163 r))) n) (lamU v)) _ 0 :=
    dbound_of_eqv (dO41 r hr v) fun n => by
      show Eqv (ofZ (pw41 (wm41 (wcl41 163 r)) n - pw41 (wm41 (wcl41 163 (cng41 163 r))) n) * _) (ofZ (oS41 r n) * _)
      rw [oS41_split r hr]; exact eqv_refl _
  unfold Ocl41
  refine eqv_trans (add_respects (Pso_q41 163 r v h1) (neg_respects (Pso_q41 163 _ v h2))) ?_
  refine eqv_trans (eqv_symm (g41_dsub h1 h2 hs)) (dLim_congr _ _ fun n => ?_)
  show Eqv (ofZ (pw41 (wm41 (wcl41 163 r)) n - pw41 (wm41 (wcl41 163 (cng41 163 r))) n) * _) (ofZ (oS41 r n) * _)
  rw [oS41_split r hr]; exact eqv_refl _

/-! ## Cauchy products -/

/-- The convolution `Σ_{d ≤ n} a(d) b(n − d)`. -/
def cv41 (a b : Nat → Int) (n : Nat) : Int := chIsum (fun d => a d * b (n - d)) (n + 1)

theorem esum_ofZC41 (z : Nat → Int) (C : Cx) (M : Nat) :
    Eqv (esum (fun i => ofZ (z i) * C) M) (ofZ (chIsum z M) * C) :=
  eqv_trans (esum_mul_right _ _ _) (mul_respects (Cx.esum_ofZ z M) (eqv_refl _))

theorem aconv41 (a b : Nat → Int) (lam : R) (n : Nat) :
    Eqv (aconv (g41 a lam) (g41 b lam) n) (g41 (cv41 a b) lam n) := by
  have hT : ∀ d e, Eqv (cond (decide (d + e = n)) (g41 a lam d * g41 b lam e) (ofR (R.ofQ 0)))
      (ofZ (if d + e = n then a d * b e else 0) * CF.qe lam n) := by
    intro d e
    by_cases h : d + e = n
    · rw [decide_eq_true h, if_pos h]
      show Eqv (g41 a lam d * g41 b lam e) _
      subst h
      exact eqv_trans (CF.mm_alg _ _ _ _) (mul_respects (eqv_symm (ofZ_mul _ _)) (CF.qe_mul lam d e))
    · rw [decide_eq_false h, if_neg h]
      exact eqv_symm (CF.ofZ_zero_mul _)
  unfold aconv
  refine eqv_trans (esum_congr (fun d _ => esum_congr (fun e _ => hT d e) _ (Nat.le_refl _)) _
    (Nat.le_refl _)) ?_
  refine eqv_trans (esum_congr (fun d _ => esum_ofZC41 _ _ _) _ (Nat.le_refl _)) ?_
  refine eqv_trans (esum_ofZC41 _ _ _) (mul_respects ?_ (eqv_refl _))
  unfold cv41
  rw [cs41_congr (g := fun d => a d * b (n - d)) fun d hd => by
    beta_reduce
    rw [cs41_congr (g := fun e => if e = n - d then a d * b e else 0) fun e _ => by
      beta_reduce
      by_cases h : e = n - d
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]]
    exact cs41_pick (fun e => a d * b e) (by omega)]
  exact eqv_refl _

theorem cv41_bd {a b : Nat → Int} {A B : Nat} (ha : ∀ n, (a n).natAbs ≤ A * (n + 1) ^ 6)
    (hb : ∀ n, (b n).natAbs ≤ B * (n + 1) ^ 6) (n : Nat) :
    (cv41 a b n).natAbs ≤ (A * B) * (n + 1) ^ 6 * (n + 1) ^ 6 * (n + 1) := by
  unfold cv41
  have h := cs41_abs (f := fun d => a d * b (n - d)) (N := n + 1) (B := (A * B) * (n + 1) ^ 6 * (n + 1) ^ 6)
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

theorem oS41_bd2 (r n : Nat) (hr : r < 164) : (oS41 r n).natAbs ≤ 2 * ((n + 1) * (n + 1)) := by
  rw [oS41_split r hr, Int.sub_eq_add_neg]
  have hw : ∀ c, (pw41 (wm41 (wcl41 163 c)) n).natAbs ≤ n * n := fun c => cs41_abs fun i hi => by
    by_cases h : (i + 1) ^ 2 = n
    · rw [if_pos h]
      unfold wm41 wcl41
      by_cases h2 : (i + 1) % (163 + 1) = c
      · rw [if_pos h2, Int.one_mul]; omega
      · rw [if_neg h2, Int.zero_mul]; exact Nat.zero_le _
    · rw [if_neg h]; exact Nat.zero_le _
  have h1 := hw r
  have h2 := hw (cng41 163 r)
  have h3 := Int.natAbs_add_le (pw41 (wm41 (wcl41 163 r)) n) (-pw41 (wm41 (wcl41 163 (cng41 163 r))) n)
  rw [Int.natAbs_neg] at h3
  have h4 : n * n ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem eSp41_bd2 (s n : Nat) : (eSp41 s n).natAbs ≤ 2 * (n + 1) := by
  unfold eSp41
  have hw : ∀ c, (pw41 (wcl41 163 c) n).natAbs ≤ n * 1 := fun c => pw41_abs (fun m => by
    unfold wcl41; by_cases h : m % (163 + 1) = c
    · rw [if_pos h]; decide
    · rw [if_neg h]; decide) n
  have h1 := hw s
  have h2 := hw (cng41 163 s)
  have h3 := Int.natAbs_add_le (pw41 (wcl41 163 s) n) (pw41 (wcl41 163 (cng41 163 s)) n)
  omega

theorem cvOE41_bd (r s n : Nat) (hr : r < 164) :
    (cv41 (oS41 r) (eSp41 s) n).natAbs ≤ 4 * (n + 1) ^ 6 := by
  unfold cv41
  have h := cs41_abs (f := fun d => oS41 r d * eSp41 s (n - d)) (N := n + 1)
    (B := 4 * ((n + 1) * (n + 1) * (n + 1))) fun d hd => by
      rw [Int.natAbs_mul]
      have h1 := oS41_bd2 r d hr
      have h2 := eSp41_bd2 s (n - d)
      have h1' : (oS41 r d).natAbs ≤ 2 * ((n + 1) * (n + 1)) :=
        Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
      have h2' : (eSp41 s (n - d)).natAbs ≤ 2 * (n + 1) := Nat.le_trans h2 (by omega)
      calc (oS41 r d).natAbs * (eSp41 s (n - d)).natAbs ≤ (2 * ((n + 1) * (n + 1))) * (2 * (n + 1)) :=
            Nat.mul_le_mul h1' h2'
        _ = 4 * ((n + 1) * (n + 1) * (n + 1)) := by ring
  refine Nat.le_trans h ?_
  have e : (n + 1) * (4 * ((n + 1) * (n + 1) * (n + 1))) = 4 * ((n + 1) ^ 4) := by ring
  rw [e]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

/-- The constant part of the class sums contributes `Σ_r U(r,0) O_r`. -/
theorem CU41_alt (U : Nat → Nat → Int) (n : Nat) :
    CU41 U n = chIsum (fun r => chIsum (fun s => U r s * cv41 (oS41 r) (eSp41 s) n) 164 + U r 0 * oS41 r n) 164 := by
  unfold CU41
  refine cs41_congr fun r _ => ?_
  have hin : ∀ s, s < 164 → U r s * chIsum (fun d => oS41 r d * eS41 s (n - d)) (n + 1) =
      U r s * cv41 (oS41 r) (eSp41 s) n + (if s = 0 then U r s * oS41 r n else 0) := by
    intro s hs
    have e1 : chIsum (fun d => oS41 r d * eS41 s (n - d)) (n + 1) =
        cv41 (oS41 r) (eSp41 s) n + chIsum (fun d => if d = n then (if s = 0 then oS41 r d else 0) else 0) (n + 1) := by
      unfold cv41
      rw [← cs41_add]
      refine cs41_congr fun d hd => ?_
      rw [eS41_split s hs]
      by_cases h1 : d = n
      · rw [if_pos h1]
        by_cases h2 : s = 0
        · rw [if_pos ⟨h2, by omega⟩, if_pos h2]; unfold eSp41; ring
        · rw [if_neg (fun h => h2 h.1), if_neg h2]; unfold eSp41; ring
      · rw [if_neg h1, if_neg (fun h => h1 (by omega))]; unfold eSp41; ring
    rw [e1, cs41_pick (fun d => if s = 0 then oS41 r d else 0) (by omega)]
    by_cases h2 : s = 0
    · rw [if_pos h2, if_pos h2]; ring
    · rw [if_neg h2, if_neg h2]; ring
  rw [cs41_congr hin, cs41_add, cs41_pick (fun s => U r s * oS41 r n) (show 0 < 164 by decide)]

theorem oS41_bd3 (r n : Nat) : (oS41 r n).natAbs ≤ 2 * ((n + 1) * (n + 1)) := by
  unfold oS41
  have h := zbx41_abs (f := fun a => if a * a = (n : Int) ∧ md164 a = r then a else 0) (B := n) (n := n)
    fun a h1 h2 => by
      beta_reduce
      by_cases hc : a * a = (n : Int) ∧ md164 a = r
      · rw [if_pos hc]; omega
      · rw [if_neg hc]; exact Nat.zero_le _
  refine Nat.le_trans h ?_
  have : (2 * n + 1) * n ≤ 2 * ((n + 1) * (n + 1)) := by
    have e : 2 * ((n + 1) * (n + 1)) = (2 * n + 1) * n + (3 * n + 2) := by ring
    omega
  exact this

theorem cvOE41_bd' (r s n : Nat) : (cv41 (oS41 r) (eSp41 s) n).natAbs ≤ 4 * (n + 1) ^ 6 := by
  unfold cv41
  have h := cs41_abs (f := fun d => oS41 r d * eSp41 s (n - d)) (N := n + 1)
    (B := 4 * ((n + 1) * (n + 1) * (n + 1))) fun d hd => by
      rw [Int.natAbs_mul]
      have h1 := oS41_bd3 r d
      have h2 := eSp41_bd2 s (n - d)
      have h1' : (oS41 r d).natAbs ≤ 2 * ((n + 1) * (n + 1)) :=
        Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
      have h2' : (eSp41 s (n - d)).natAbs ≤ 2 * (n + 1) := Nat.le_trans h2 (by omega)
      calc (oS41 r d).natAbs * (eSp41 s (n - d)).natAbs ≤ (2 * ((n + 1) * (n + 1))) * (2 * (n + 1)) :=
            Nat.mul_le_mul h1' h2'
        _ = 4 * ((n + 1) * (n + 1) * (n + 1)) := by ring
  refine Nat.le_trans h ?_
  have e : (n + 1) * (4 * ((n + 1) * (n + 1) * (n + 1))) = 4 * ((n + 1) ^ 4) := by ring
  rw [e]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem oS41_zero' (r : Nat) : oS41 r 0 = 0 := by
  unfold oS41
  exact zbx41_zero fun a h1 h2 => by
    have e : a = 0 := by omega
    subst e; exact ite_self _

theorem ofZcx41 (a b : Int) (X : Cx) : Eqv (ofZ a * (ofZ b * X)) (ofZ (a * b) * X) :=
  eqv_trans (eqv_symm (Cx.mul_assoc _ _ _)) (mul_respects (eqv_symm (ofZ_mul _ _)) (eqv_refl _))

/-- The truncated table. -/
abbrev Ut41 (U : Nat → Nat → Int) (r s : Nat) : Int := if r < 164 ∧ s < 164 then U r s else 0

/-- **The lattice sum is the `q`-series of the lattice coefficients.** -/
theorem Lat_q41 (U : Nat → Nat → Int) (hU : ∀ r, r < 164 → ∀ s, s < 164 → (U r s).natAbs ≤ 1) (v : R)
    {K j : Nat} (h : DBound (g41 (cU41 U) (lamU v)) K j) : Eqv (Lat41 U (tU41 v)) (dLim _ h) := by
  have hU' : ∀ r s, (Ut41 U r s).natAbs ≤ 1 := fun r s => by
    unfold Ut41
    by_cases h : r < 164 ∧ s < 164
    · rw [if_pos h]; exact hU r h.1 s h.2
    · rw [if_neg h]; decide
  have hUr : ∀ r s n, (Ut41 U r s * cv41 (oS41 r) (eSp41 s) n).natAbs ≤ 4 * (n + 1) ^ 6 := fun r s n => by
    rw [Int.natAbs_mul]
    calc (Ut41 U r s).natAbs * _ ≤ 1 * (4 * (n + 1) ^ 6) := Nat.mul_le_mul (hU' r s) (cvOE41_bd' r s n)
      _ = 4 * (n + 1) ^ 6 := Nat.one_mul _
  have hYr : ∀ r n, (Ut41 U r 0 * oS41 r n).natAbs ≤ 2 * (n + 1) ^ 6 := fun r n => by
    rw [Int.natAbs_mul]
    have h1 := oS41_bd3 r n
    have h2 : (n + 1) * (n + 1) ≤ (n + 1) ^ 6 := by
      have := pow6_ge41 (n + 1)
      have h3 : (n + 1) * (n + 1) ≤ (n + 1 + 1) ^ 6 := Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) this
      have h4 : (n + 1) ^ 6 = (n + 1) * (n + 1) * (n + 1) ^ 4 := by ring
      rw [h4]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
    calc (Ut41 U r 0).natAbs * (oS41 r n).natAbs ≤ 1 * (2 * (n + 1) ^ 6) :=
          Nat.mul_le_mul (hU' r 0) (Nat.le_trans h1 (Nat.mul_le_mul_left _ h2))
      _ = 2 * (n + 1) ^ 6 := Nat.one_mul _
  have hcv0 : ∀ r s, Ut41 U r s * cv41 (oS41 r) (eSp41 s) 0 = 0 := fun r s => by
    show Ut41 U r s * (0 + oS41 r 0 * eSp41 s (0 - 0)) = 0
    rw [Nat.sub_self, eSp41_zero]; ring
  have hX : ∀ r s, DBound (g41 (fun n => Ut41 U r s * cv41 (oS41 r) (eSp41 s) n) (lamU v))
      (4 * (10321920 * (Lv41 v + 1) ^ 8)) 0 := fun r s =>
    CF.qe_dbound (Lv41 v) (lamU_ge v) (hUr r s) (hcv0 r s)
  have hY : ∀ r, DBound (g41 (fun n => Ut41 U r 0 * oS41 r n) (lamU v)) (2 * (10321920 * (Lv41 v + 1) ^ 8)) 0 :=
    fun r => CF.qe_dbound (Lv41 v) (lamU_ge v) (hYr r) (by
      show Ut41 U r 0 * oS41 r 0 = 0
      rw [oS41_zero', Int.mul_zero])
  have cv0 : ∀ r s, cv41 (oS41 r) (eSp41 s) 0 = 0 := fun r s => by
    show 0 + oS41 r 0 * eSp41 s (0 - 0) = 0
    rw [Nat.sub_self, eSp41_zero]; ring
  -- one product
  have hOE : ∀ r s, r < 164 → s < 164 →
      Eqv (ofZ (Ut41 U r s) * (Ocl41 163 r (tU41 v) * Ecl41 163 s (tU41 v)))
        (dLim _ (hX r s) + ofZ (Ut41 U r s) * (Ocl41 163 r (tU41 v) *
          (if s = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)))) := by
    intro r s hr hs
    have hcv := CF.qe_dbound (Lv41 v) (lamU_ge v) (cvOE41_bd' r s) (cv0 r s)
    have hc : DBound (aconv (g41 (oS41 r) (lamU v)) (g41 (eSp41 s) (lamU v))) _ 0 :=
      dbound_of_eqv hcv (aconv41 _ _ _)
    have eP : Eqv (Ocl41 163 r (tU41 v) * (Psw41 (wcl41 163 s) (wcl41_bd 163 s) (tU41 v) +
        Psw41 (wcl41 163 (cng41 163 s)) (wcl41_bd 163 _) (tU41 v))) (dLim _ hcv) :=
      eqv_trans (mul_respects (Ocl_q41 r hr v) (Ep_q41 s v)) (eqv_trans (cmul_lim (dO41 r hr v) (dEp41 s v) hc)
        (dLim_congr _ _ (aconv41 _ _ _)))
    have eU : Eqv (ofZ (Ut41 U r s) * dLim _ hcv) (dLim _ (hX r s)) :=
      eqv_trans (eqv_symm (dLim_cmul _ hcv (DBound_cmul _ hcv))) (dLim_congr _ _ fun n => ofZcx41 _ _ _)
    unfold Ecl41
    generalize Psw41 (wcl41 163 s) (wcl41_bd 163 s) (tU41 v) + Psw41 (wcl41 163 (cng41 163 s)) (wcl41_bd 163 _) (tU41 v) = E at eP
    generalize (if s = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)) = C
    refine eqv_trans ?_ (add_respects (eqv_trans (mul_respects (eqv_refl _) eP) eU) (eqv_refl _))
    exact CE.eqv [ofZ (Ut41 U r s), Ocl41 163 r (tU41 v), C, E]
      (e1 := .mul (.var 0) (.mul (.var 1) (.add (.var 2) (.var 3))))
      (e2 := .add (.mul (.var 0) (.mul (.var 1) (.var 3))) (.mul (.var 0) (.mul (.var 1) (.var 2))))
      (fun v => by cering) (fun v => by cering)
  -- the constant column
  have hC : ∀ r, r < 164 → Eqv (esum (fun s => ofZ (Ut41 U r s) * (Ocl41 163 r (tU41 v) *
      (if s = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)))) 164) (dLim _ (hY r)) := by
    intro r hr
    refine eqv_trans (esum_single1 (l := 0) (by decide) fun k _ hk => ?_) ?_
    · show Eqv (ofZ (Ut41 U r k) * (Ocl41 163 r (tU41 v) * (if k = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)))) _
      rw [if_neg hk]
      exact eqv_trans (mul_respects (eqv_refl _) (mul_zero_eqv _)) (mul_zero_eqv _)
    · show Eqv (ofZ (Ut41 U r 0) * (Ocl41 163 r (tU41 v) * (if (0 : Nat) = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)))) _
      rw [if_pos rfl]
      refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (CE.eqv [Ocl41 163 r (tU41 v)]
        (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (fun v => by cering) (fun v => by cering))
        (Ocl_q41 r hr v))) ?_
      exact eqv_trans (eqv_symm (dLim_cmul _ (dO41 r hr v) (DBound_cmul _ (dO41 r hr v))))
        (dLim_congr _ _ fun n => ofZcx41 _ _ _)
  -- the rows
  have hrow : ∀ r, DBound (fun i => esum (fun s => g41 (fun n => Ut41 U r s * cv41 (oS41 r) (eSp41 s) n)
      (lamU v) i) 164 + g41 (fun n => Ut41 U r 0 * oS41 r n) (lamU v) i) _ 0 :=
    fun r => DBound_add (dbound_esum (fun s => hX r s) 164) (hY r)
  have hR : ∀ r, r < 164 → Eqv (esum (fun s => ofZ (Ut41 U r s) * (Ocl41 163 r (tU41 v) * Ecl41 163 s (tU41 v))) 164)
      (dLim _ (hrow r)) := by
    intro r hr
    refine eqv_trans (esum_respects' fun s hs => hOE r s hr hs) (eqv_trans (esum_add2 _ _ _) ?_)
    refine eqv_trans (add_respects (esum_dLim (fun s => hX r s) 164) (hC r hr)) ?_
    exact eqv_symm (dLim_add _ _ _)
  have hU1 : Eqv (Lat41 U (tU41 v)) (Lat41 (Ut41 U) (tU41 v)) :=
    esum_respects' fun r hr => esum_respects' fun s hs => by
      show Eqv (ofZ (U r s) * _) (ofZ (Ut41 U r s) * _)
      unfold Ut41; rw [if_pos ⟨hr, hs⟩]; exact eqv_refl _
  have hcU : ∀ n, cU41 (Ut41 U) n = cU41 U n := fun n => by
    unfold cU41
    exact zbx41_congr fun a _ _ => zbx41_congr fun b _ _ => by
      unfold Ut41; rw [if_pos (show md164 a < 164 ∧ md164 b < 164 from ⟨md164_lt a, md164_lt b⟩)]
  refine eqv_trans hU1 ?_
  unfold Lat41
  refine eqv_trans (esum_respects' fun r hr => hR r hr) (eqv_trans (esum_dLim hrow 164) (dLim_congr _ _ fun n => ?_))
  refine eqv_trans (esum_respects' fun r _ => add_respects (esum_ofZC41 _ _ _) (eqv_refl _)) ?_
  refine eqv_trans (esum_respects' fun r _ => eqv_symm (rd_alg _ _ _)) ?_
  refine eqv_trans (esum_respects' fun r _ => mul_respects (ofZ_add _ _) (eqv_refl _)) ?_
  refine eqv_trans (esum_ofZC41 _ _ _) ?_
  show Cx.Eqv (ofZ _ * _) (ofZ (cU41 U n) * _)
  rw [← CU41_alt, CU41_eq, hcU]
  exact eqv_refl _

end TDLean.Millennium.BSD.MCx
