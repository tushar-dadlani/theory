/-
  TDLean.Constructive.CxClassLimit2 -- **C2, part 2: the residue-class sums as two-sided series over `ℤ`, the
  class sums `Σ_{α≡β} e^{−π|α|²y}/ᾱ` as lattice series, and the theta integrand as a lattice series**,
  choice-free.

  For `M = P + 1`, `Cx.imod P n = n mod M` (`n ∈ ℤ`) and the class indicator `Cx.icl P c n` (`= [n ≡ c (M)]`).
  With `q = e^{−πy}`, `y ≥ 1/(L+1)` (all dominations come from the Jacobi series at `y/16`):
  * the one-dimensional class sums **`Cx.Eb P c hy = Σ_{n ≡ c} e^{−πn²y}`**, **`Cx.Ob P c hy = Σ_{n ≡ c} n e^{−πn²y}`**
    (`bzs` over `ℤ`), and at `y = eᵗ` the bridges **`Cx.Eb_Ecl : Eb = Ecl41 P c t`**, **`Cx.Ob_Ocl : Ob = Ocl41 P c t`**
    to the sparse class sums of `CxBSD41Defs` (whose Poisson transforms `CxClassLimit` uses);
  * **the class sum** **`Cx.Cls1 P r s hy = Σ_{a ≡ r} Σ_{b ≡ s} (a + bi)/(a² + b²) e^{−π(a²+b²)y}`**
    `= Σ_{α ≡ r + si (M)} e^{−π|α|²y}/ᾱ` (the summand `Cx.cgT`, weight `α/Nα` with the rational `1/Nα`,
    `0` at `α = 0`), an iterated two-sided series with product domination (`Cx.pd_row`, `Cx.pd_R`);
  * **the theta integrand as a lattice series** `Cx.Th1 P r s hy = Σ_a Σ_b [a≡r][b≡s] (a+bi) e^{−π(a²+b²)y}`, and
    **`Cx.Th1_eq`**: `Th1 = Ob_r·Eb_s + i·Eb_r·Ob_s`, so at `y = eᵗ` (**`Cx.Th1_cgTh`**) it is the class integrand
    `Θ_{r,s}(t) = Ocl_r Ecl_s + i Ecl_r Ocl_s` of `CxClassLimit` (`Cx.cgTh_pt`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxClassLimit
import TDLean.Constructive.CxBSDTh6
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Residues of integers -/

/-- `n mod M` for `n ∈ ℤ`, `M = P + 1`. -/
def imod (P : Nat) : Int → Nat
  | Int.ofNat m => m % (P + 1)
  | Int.negSucc m => cng41 P ((m + 1) % (P + 1))

/-- The class indicator `[n ≡ c (M)]`. -/
def icl (P c : Nat) (n : Int) : Cx := if imod P n = c then ofR (R.ofQ 1) else ofR (R.ofQ 0)

theorem cng_cng {P x : Nat} (hx : x < P + 1) : cng41 P (cng41 P x) = x := by
  unfold cng41
  rcases Nat.eq_zero_or_pos x with h0 | h0
  · subst h0; rw [Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (show P + 1 - x < P + 1 by omega), show P + 1 - (P + 1 - x) = x by omega,
      Nat.mod_eq_of_lt hx]

theorem cng_lt (P x : Nat) : cng41 P x < P + 1 := Nat.mod_lt _ (Nat.succ_pos P)

theorem cng_eq_iff {P x c : Nat} (hx : x < P + 1) (hc : c < P + 1) : cng41 P x = c ↔ x = cng41 P c :=
  ⟨fun h => by rw [← h, cng_cng hx], fun h => by rw [h, cng_cng hc]⟩

theorem icl_mul_le (P c : Nat) (n : Int) (X : Cx) : R.Le (norm (icl P c n * X)) (norm X) := by
  unfold icl
  by_cases h : imod P n = c
  · rw [if_pos h]; exact R.le_of_eqv (norm_respects (one_mul_eqv' X))
  · rw [if_neg h]; exact R.le_trans (R.le_of_eqv (norm_zero_eqv (zero_mul_eqv X))) (norm_nonneg X)

theorem zd_icl (P c : Nat) {g : Int → Cx} {K j : Nat} (h : BZD g K j) :
    BZD (fun n => icl P c n * g n) K j := fun n => R.le_trans (icl_mul_le P c n _) (h n)

/-! ## The one-dimensional Gaussian terms -/

theorem bRp_zero (j : Nat) : R.Eqv (bRp j 0) (R.ofQ 1) := rpow_zero_eqv _

theorem gq_zero_sq (y : R) : Eqv (gq y ((0 : Int) * 0)) (ofR (R.ofQ 1)) :=
  eqv_trans (gq_congr y (show (0 : Int) * 0 = 0 by rfl)) (gq_zero y)

theorem zsq16' {n : Int} (hn : n ≠ 0) :
    (((zi n : Nat) : Int) + 1) * (((zi n : Nat) : Int) + 1) ≤ 16 * (n * n) := by
  have h4 := zi_sq_le4 hn
  have h0 := bsq_nn n
  generalize (((zi n : Nat) : Int) + 1) * (((zi n : Nat) : Int) + 1) = X at *
  generalize n * n = Y at *
  omega

theorem zi_abs_le (n : Int) : n.natAbs ≤ 1 * (zi n + 1) := by
  rcases zi_spec n with ⟨h0, hz⟩ | ⟨h0, hz⟩ <;> omega

theorem norm_one_cl : R.Eqv (norm (ofR (R.ofQ 1))) (R.ofQ 1) :=
  R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (by unfold Q.Le; decide)))

theorem one_le_K1 (K j : Nat) : R.Le (norm (ofR (R.ofQ 1))) (R.ofQ (mq (K + 1)) * bRp j (zi 0)) :=
  R.le_trans (R.le_of_eqv norm_one_cl) (R.le_of_le_of_eqv (R.ofQ_le (show Q.Le 1 (mq (K + 1)) by
    unfold Q.Le mq ofInt; show (1 : Int) * 1 ≤ ((K + 1 : Nat) : Int) * 1; omega))
    (R.eqv_trans (RE.eqv [] (e1 := .const (mq (K + 1))) (e2 := .mul (.const (mq (K + 1))) (.const 1))
      fun v => by qringc) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (bRp_zero j)))))

section Gauss

variable {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y)

include hy in
/-- `e^{−πn²y}` is dominated (`n = 0` separately). -/
theorem zd_gE : BZD (fun n => gq y (n * n)) (latKP L + 1) 0 := fun n => by
  by_cases hn : n = 0
  · subst hn
    exact R.le_trans (R.le_of_eqv (norm_respects (gq_zero_sq y))) (one_le_K1 _ 0)
  · refine R.le_trans (gq_le_pt (lat_y0 hy) (zsq16' hn)) (R.le_trans (lat_dP hy (zi n))
      (R.mul_le_mul_nonneg (R.ofQ_le (show Q.Le (mq (latKP L)) (mq (latKP L + 1)) from
        ofInt_le (Int.ofNat_le.2 (Nat.le_succ _)))) (R.rpow_nonneg _ _)))

include hy in
/-- `n e^{−πn²y}` is dominated. -/
theorem zd_gO : BZD (fun n => ofZ n * gq y (n * n)) (1 * latKO L) 0 := fun n => by
  by_cases hn : n = 0
  · subst hn
    exact R.le_trans (R.le_of_eqv (norm_zero_eqv (ofZ_zero_mul _)))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _))
  · refine R.le_trans (cg_le_pto (lat_y0 hy) (zi_abs_le n) (zsq16' hn)) ?_
    exact R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (lat_dO hy (zi n))) (R.le_of_eqv
      (RE.eqv [bRp 0 (zi n)] (e1 := .mul (.const (mq 1)) (.mul (.const (mq (latKO L))) (.var 0)))
        (e2 := .mul (.const (mq (1 * latKO L))) (.var 0)) fun v => by
          simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
          simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring))

/-- **`Σ_{n ≡ c (M)} e^{−πn²y}`**. -/
def Eb (P c : Nat) : Cx := bzs (fun n => icl P c n * gq y (n * n)) (zd_icl P c (zd_gE hy))

/-- **`Σ_{n ≡ c (M)} n e^{−πn²y}`**. -/
def Ob (P c : Nat) : Cx := bzs (fun n => icl P c n * (ofZ n * gq y (n * n))) (zd_icl P c (zd_gO hy))

end Gauss

/-! ## The bridge to the sparse class sums -/

theorem cl3_alg (A B C : Cx) : Eqv ((A + B) + C) (A + (B + C)) :=
  CE.eqv [A, B, C] (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.var 0) (.add (.var 1) (.var 2)))
    (fun v => by cering) (fun v => by cering)

/-- `Σ_{n∈ℤ} g(n) = (g(0) + Σ_{m≥0} g(m+1)) + Σ_{m≥0} g(−m−1)`. -/
theorem bzs_split3 {g : Int → Cx} {K j K1 j1 K2 j2 : Nat} (h : BZD g K j)
    (h1 : DBound (fun m : Nat => g ((m + 1 : Nat) : Int)) K1 j1) (h2 : DBound (fun m : Nat => g (Int.negSucc m)) K2 j2) :
    Eqv (bzs g h) ((g ((0 : Nat) : Int) + dLim _ h1) + dLim _ h2) := by
  have hp : DBound (fun m : Nat => g (m : Int)) K j := fun m => h (m : Int)
  have hn : DBound (fun m : Nat => g (Int.negSucc m)) K j := fun m => h (Int.negSucc m)
  have a := dLim_add hp hn (zd_bzt h)
  have s := dLim_succ hp h1
  unfold bzs
  exact eqv_trans a (add_respects s (dLim_congr _ _ fun _ => eqv_refl _))

theorem gq_pt (s : R) (m : Nat) : Eqv (gq s (((m + 1 : Nat) : Int) * ((m + 1 : Nat) : Int))) (pt s m) :=
  ofR_respects' (R.exp_respects (R.neg_respects (R.mul_respects (R.mul_respects (R.eqv_refl _)
    (RE.eqv [] (e1 := .const (ofInt (((m + 1 : Nat) : Int) * ((m + 1 : Nat) : Int))))
      (e2 := .mul (.const (mq (m + 1))) (.const (mq (m + 1)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]))
    (R.eqv_refl _))))

theorem negSucc_sq (m : Nat) : Int.negSucc m * Int.negSucc m = ((m + 1 : Nat) : Int) * ((m + 1 : Nat) : Int) := by
  rw [Int.negSucc_mul_negSucc]

theorem gq_qt (t : R) (m : Nat) :
    Eqv (gq (R.exp t) (((m + 1 : Nat) : Int) * ((m + 1 : Nat) : Int))) (qt t m) :=
  eqv_trans (gq_pt _ m) (eqv_symm (qt_pt t m))

theorem gq_qt' (t : R) (m : Nat) : Eqv (gq (R.exp t) (Int.negSucc m * Int.negSucc m)) (qt t m) :=
  eqv_trans (gq_congr _ (negSucc_sq m)) (gq_qt t m)

theorem one_ofZ : Eqv (ofR (R.ofQ 1)) (ofZ 1) := ofR_respects' (R.ofQ_eqv (by unfold Q.Eqv ofInt; decide))

/-- The indicator against the sparse weight, positive side. -/
theorem icl_pos (P c m : Nat) (X : Cx) :
    Eqv (icl P c ((m + 1 : Nat) : Int) * X) (ofZ (wcl41 P c (m + 1)) * X) := by
  have e : imod P ((m + 1 : Nat) : Int) = (m + 1) % (P + 1) := rfl
  unfold icl wcl41; rw [e]
  by_cases h : (m + 1) % (P + 1) = c
  · rw [if_pos h, if_pos h]; exact mul_respects one_ofZ (eqv_refl _)
  · rw [if_neg h, if_neg h]; exact mul_respects ofZ_zero (eqv_refl _)

/-- The indicator against the sparse weight, negative side. -/
theorem icl_neg (P c m : Nat) (hc : c < P + 1) (X : Cx) :
    Eqv (icl P c (Int.negSucc m) * X) (ofZ (wcl41 P (cng41 P c) (m + 1)) * X) := by
  have e : imod P (Int.negSucc m) = cng41 P ((m + 1) % (P + 1)) := rfl
  have hx : (m + 1) % (P + 1) < P + 1 := Nat.mod_lt _ (Nat.succ_pos P)
  unfold icl wcl41; rw [e]
  by_cases h : (m + 1) % (P + 1) = cng41 P c
  · rw [if_pos ((cng_eq_iff hx hc).2 h), if_pos h]; exact mul_respects one_ofZ (eqv_refl _)
  · rw [if_neg (fun h' => h ((cng_eq_iff hx hc).1 h')), if_neg h]; exact mul_respects ofZ_zero (eqv_refl _)

theorem icl_zero (P c : Nat) (X : Cx) :
    Eqv (icl P c ((0 : Nat) : Int) * X) ((if c = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)) * X) := by
  have e : imod P ((0 : Nat) : Int) = 0 := Nat.zero_mod _
  unfold icl; rw [e]
  by_cases h : c = 0
  · subst h; rw [if_pos rfl]; exact eqv_refl _
  · rw [if_neg (fun h' => h h'.symm), if_neg h]; exact eqv_refl _

/-- **`Σ_{n ≡ c} e^{−πn²eᵗ}` is `Ecl41 P c t`.** -/
theorem Eb_Ecl (P c : Nat) (hc : c < P + 1) (t : R) {L : Nat} (hy : R.Le (R.ofQ (invSucc L)) (R.exp t)) :
    Eqv (Eb hy P c) (Ecl41 P c t) := by
  have hb := qt_dbound (R.abs_le_bound1 t)
  have d1 := dbound_ofZ_mul (z := fun i => wcl41 P c (i + 1)) (fun i => wcl41_bd P c (i + 1)) hb
  have d2 := dbound_ofZ_mul (z := fun i => wcl41 P (cng41 P c) (i + 1)) (fun i => wcl41_bd P _ (i + 1)) hb
  have t1 : ∀ m : Nat, Eqv (icl P c ((m + 1 : Nat) : Int) * gq (R.exp t) (((m + 1 : Nat) : Int) * ((m + 1 : Nat) : Int)))
      (ofZ (wcl41 P c (m + 1)) * qt t m) := fun m =>
    eqv_trans (icl_pos P c m _) (mul_respects (eqv_refl _) (gq_qt t m))
  have t2 : ∀ m : Nat, Eqv (icl P c (Int.negSucc m) * gq (R.exp t) (Int.negSucc m * Int.negSucc m))
      (ofZ (wcl41 P (cng41 P c) (m + 1)) * qt t m) := fun m =>
    eqv_trans (icl_neg P c m hc _) (mul_respects (eqv_refl _) (gq_qt' t m))
  have h1 := dbound_of_eqv d1 t1
  have h2 := dbound_of_eqv d2 t2
  have sp := bzs_split3 (zd_icl P c (zd_gE hy)) h1 h2
  refine eqv_trans sp ?_
  unfold Ecl41 Psw41
  refine eqv_trans (cl3_alg _ _ _) (add_respects ?_ (add_respects (dLim_congr h1 d1 t1) (dLim_congr h2 d2 t2)))
  exact eqv_trans (icl_zero P c _) (eqv_trans (mul_respects (eqv_refl _) (gq_zero_sq _))
    (CE.eqv [if c = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
      (fun v => by cering) (fun v => by cering)))

theorem ofZ_pos (m : Nat) : Eqv (ofZ ((m + 1 : Nat) : Int)) (ofR (R.ofQ (mq (m + 1)))) := eqv_refl _

theorem ofZ_negSucc (m : Nat) : Eqv (ofZ (Int.negSucc m)) (-ofR (R.ofQ (mq (m + 1)))) := by
  rw [show Int.negSucc m = -(((m + 1 : Nat) : Int)) from rfl]; exact ofZ_negE _

theorem obneg_alg (w N q : Cx) : Eqv (w * (-N * q)) (-(w * (N * q))) :=
  CE.eqv [w, N, q] (e1 := .mul (.var 0) (.mul (.neg (.var 1)) (.var 2)))
    (e2 := .neg (.mul (.var 0) (.mul (.var 1) (.var 2)))) (fun v => by cering) (fun v => by cering)

/-- **`Σ_{n ≡ c} n e^{−πn²eᵗ}` is `Ocl41 P c t`.** -/
theorem Ob_Ocl (P c : Nat) (hc : c < P + 1) (t : R) {L : Nat} (hy : R.Le (R.ofQ (invSucc L)) (R.exp t)) :
    Eqv (Ob hy P c) (Ocl41 P c t) := by
  have hb := qto_dbound (R.abs_le_bound1 t)
  have d1 := dbound_ofZ_mul (z := fun i => wcl41 P c (i + 1)) (fun i => wcl41_bd P c (i + 1)) hb
  have d2 := dbound_ofZ_mul (z := fun i => wcl41 P (cng41 P c) (i + 1)) (fun i => wcl41_bd P _ (i + 1)) hb
  have t1 : ∀ m : Nat, Eqv (icl P c ((m + 1 : Nat) : Int) * (ofZ ((m + 1 : Nat) : Int) *
      gq (R.exp t) (((m + 1 : Nat) : Int) * ((m + 1 : Nat) : Int))))
      (ofZ (wcl41 P c (m + 1)) * qto t m) := fun m =>
    eqv_trans (icl_pos P c m _) (mul_respects (eqv_refl _) (mul_respects (ofZ_pos m) (gq_qt t m)))
  have t2 : ∀ m : Nat, Eqv (icl P c (Int.negSucc m) * (ofZ (Int.negSucc m) * gq (R.exp t) (Int.negSucc m * Int.negSucc m)))
      (-(ofZ (wcl41 P (cng41 P c) (m + 1)) * qto t m)) := fun m =>
    eqv_trans (icl_neg P c m hc _) (eqv_trans (mul_respects (eqv_refl _) (mul_respects (ofZ_negSucc m)
      (gq_qt' t m))) (obneg_alg _ _ _))
  have h1 := dbound_of_eqv d1 t1
  have h2 := dbound_of_eqv (DBound_neg d2) t2
  have z0 : Eqv (icl P c ((0 : Nat) : Int) * (ofZ ((0 : Nat) : Int) * gq (R.exp t) (((0 : Nat) : Int) * ((0 : Nat) : Int))))
      (ofR (R.ofQ 0)) :=
    eqv_trans (mul_respects (eqv_refl _) (ofZ_zero_mul _)) (mul_zero_eqv _)
  have sp := bzs_split3 (zd_icl P c (zd_gO hy)) h1 h2
  refine eqv_trans sp ?_
  unfold Ocl41 Pso41
  refine eqv_trans (add_respects (eqv_trans (add_respects z0 (eqv_refl _)) (zero_add' _)) (eqv_refl _))
    (add_respects (dLim_congr h1 d1 t1) (eqv_trans (dLim_congr h2 (DBound_neg d2) t2) (dLim_neg d2 _)))

/-! ## The class sums as lattice series -/

theorem cl_mul_le {a b c d : R} (hab : R.Le a b) (hcd : R.Le c d) (ha : R.Le (R.ofQ 0) a)
    (hc : R.Le (R.ofQ 0) c) : R.Le (a * c) (b * d) :=
  R.le_trans (R.mul_le_mul_nonneg hab hc) (R.mul_le_mul_left' (R.le_trans ha hab) hcd)

/-- The rational `1/Nα`, `Nα = a² + b²` (`1` at `α = 0`, where the weight vanishes anyway). -/
abbrev clnq (a b : Int) : Q := invSucc ((a * a + b * b).toNat - 1)

/-- The weight `α/Nα = 1/ᾱ` (the rational `1/Nα` times `α = a + bi`). -/
def wA (a b : Int) : Cx := ofR (R.ofQ (clnq a b)) * (ofZ a + I * ofZ b)

theorem nat_le_sq (a : Int) : (a.natAbs : Int) ≤ a * a := by
  have h := Nat.le_mul_self a.natAbs
  have e : ((a.natAbs * a.natAbs : Nat) : Int) = a * a := by rw [Int.natCast_mul, Int.natAbs_mul_self' a]
  omega

/-- `‖a + bi‖ ≤ |a| + |b|`. -/
theorem alpha_le (a b : Int) : R.Le (norm (ofZ a + I * ofZ b)) (R.ofQ (mq (a.natAbs + b.natAbs))) := by
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (ofZ_nat_le (Nat.le_refl _))
    (R.le_trans (norm_mul_le_of norm_I) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (ofZ_nat_le (Nat.le_refl _))))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const (mq a.natAbs)) (.mul (.const (mq 1)) (.const (mq b.natAbs))))
    (e2 := .const (mq (a.natAbs + b.natAbs))) fun v => by
      simp only [RE.ev]; generalize a.natAbs = A; generalize b.natAbs = B; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem wq_le (a b : Int) : Q.Le (clnq a b * mq (a.natAbs + b.natAbs)) (mq 2) := by
  unfold Q.Le clnq invSucc mq ofInt
  simp only [mul_num, mul_den]
  have h1 := nat_le_sq a
  have h2 := nat_le_sq b
  show 1 * ((a.natAbs + b.natAbs : Nat) : Int) * 1 ≤ 2 * ((((a * a + b * b).toNat - 1 + 1) * 1 : Nat) : Int)
  have h3 := bsq_nn a
  have h4 := bsq_nn b
  have hT : (((a * a + b * b).toNat : Nat) : Int) = a * a + b * b := Int.toNat_of_nonneg (by omega)
  rw [Int.natCast_mul, Int.natCast_add]
  generalize (a * a + b * b).toNat = T at *
  generalize a.natAbs = A at *
  generalize b.natAbs = B at *
  generalize a * a = X at *
  generalize b * b = Y at *
  omega

theorem cl_norm_ofQ {q : Q} (hq : Q.Le 0 q) : R.Le (norm (ofR (R.ofQ q))) (R.ofQ q) :=
  R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le hq)))

theorem clnq_nonneg (a b : Int) : Q.Le 0 (clnq a b) := invSucc_nonneg _

theorem rq_mul (p q : Q) : R.Eqv (R.ofQ p * R.ofQ q) (R.ofQ (p * q)) :=
  RE.eqv [] (e1 := .mul (.const p) (.const q)) (e2 := .const (p * q)) fun _ => Q.eqv_refl _

/-- **`‖1/ᾱ‖ ≤ 2`** (L¹ norm). -/
theorem wA_le (a b : Int) : R.Le (norm (wA a b)) (R.ofQ (mq 2)) :=
  R.le_trans (norm_mul_le_of (cl_norm_ofQ (clnq_nonneg a b))) (R.le_trans (R.mul_le_mul_left'
    (R.ofQ_le (clnq_nonneg a b)) (alpha_le a b)) (R.le_trans (R.le_of_eqv (rq_mul _ _))
      (R.ofQ_le (wq_le a b))))

/-- **The class-sum summand** `(a + bi)/(a² + b²) e^{−π(a²+b²)y}`. -/
def cgT (y : R) (a b : Int) : Cx := wA a b * (gq y (a * a) * gq y (b * b))

theorem cgT_dom {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y) (a b : Int) :
    R.Le (norm (cgT y a b))
      ((R.ofQ (mq (2 * (latKP L + 1))) * bRp 0 (zi a)) * (R.ofQ (mq (latKP L + 1)) * bRp 0 (zi b))) := by
  have ea := zd_gE hy a
  have eb := zd_gE hy b
  refine R.le_trans (norm_mul_le_of (wA_le a b)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (norm_mul_le _ _) (cl_mul_le ea eb (norm_nonneg _) (norm_nonneg _)))) (R.le_of_eqv ?_))
  · exact RE.eqv [bRp 0 (zi a), bRp 0 (zi b)]
      (e1 := .mul (.const (mq 2)) (.mul (.mul (.const (mq (latKP L + 1))) (.var 0)) (.mul (.const (mq (latKP L + 1))) (.var 1))))
      (e2 := .mul (.mul (.const (mq (2 * (latKP L + 1)))) (.var 0)) (.mul (.const (mq (latKP L + 1))) (.var 1)))
      fun v => by
        simp only [RE.ev]; generalize v 0 = x; generalize v 1 = z; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- The summand of the class `(r, s) mod M`. -/
abbrev cgS (P r s : Nat) (y : R) (a b : Int) : Cx := icl P r a * (icl P s b * cgT y a b)

theorem cgS_dom {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y) (P r s : Nat) (a b : Int) :
    R.Le (norm (cgS P r s y a b))
      ((R.ofQ (mq (2 * (latKP L + 1))) * bRp 0 (zi a)) * (R.ofQ (mq (latKP L + 1)) * bRp 0 (zi b))) :=
  R.le_trans (icl_mul_le P r a _) (R.le_trans (icl_mul_le P s b _) (cgT_dom hy a b))

/-- **The class sum** `Σ_{α ≡ r + si (M)} e^{−π|α|²y}/ᾱ`, an iterated two-sided series. -/
def Cls1 (P r s : Nat) {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y) : Cx :=
  bzs (fun a => bzs (fun b => cgS P r s y a b) (pd_row (cgS_dom hy P r s) a)) (pd_R (cgS_dom hy P r s))

/-! ## The theta integrand as a lattice series -/

/-- `[a≡r][b≡s] (a + bi) e^{−π(a²+b²)y}` in product form. -/
abbrev clThS (P r s : Nat) (y : R) (a b : Int) : Cx :=
  (icl P r a * (ofZ a * gq y (a * a))) * (icl P s b * gq y (b * b)) +
    I * ((icl P r a * gq y (a * a)) * (icl P s b * (ofZ b * gq y (b * b))))

abbrev clKT (L : Nat) : Nat := latKO L + latKP L + 1

theorem KT_le1 (L : Nat) : Q.Le (mq (1 * latKO L)) (mq (clKT L)) :=
  ofInt_le (Int.ofNat_le.2 (by unfold clKT; omega))

theorem KT_le2 (L : Nat) : Q.Le (mq (latKP L + 1)) (mq (clKT L)) :=
  ofInt_le (Int.ofNat_le.2 (by unfold clKT; omega))

theorem thS_alg (A B : R) : R.Eqv (A * B + R.ofQ (mq 1) * (A * B)) ((R.ofQ (mq 2) * A) * B) :=
  RE.eqv [A, B] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.const (mq 1)) (.mul (.var 0) (.var 1))))
    (e2 := .mul (.mul (.const (mq 2)) (.var 0)) (.var 1)) fun v => by qringc

theorem clThS_dom {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y) (P r s : Nat) (a b : Int) :
    R.Le (norm (clThS P r s y a b))
      ((R.ofQ (mq (2 * clKT L)) * bRp 0 (zi a)) * (R.ofQ (mq (clKT L)) * bRp 0 (zi b))) := by
  have bO : ∀ n, R.Le (norm (ofZ n * gq y (n * n))) (R.ofQ (mq (clKT L)) * bRp 0 (zi n)) := fun n =>
    R.le_trans (zd_gO hy n) (R.mul_le_mul_nonneg (R.ofQ_le (KT_le1 L)) (R.rpow_nonneg _ _))
  have bE : ∀ n, R.Le (norm (gq y (n * n))) (R.ofQ (mq (clKT L)) * bRp 0 (zi n)) := fun n =>
    R.le_trans (zd_gE hy n) (R.mul_le_mul_nonneg (R.ofQ_le (KT_le2 L)) (R.rpow_nonneg _ _))
  have hA := R.mul_nonneg (R.ofQ_le (ofInt_nonneg (clKT L))) (R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) (zi a))
  have hB := R.mul_nonneg (R.ofQ_le (ofInt_nonneg (clKT L))) (R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) (zi b))
  have t1 := R.le_trans (norm_mul_le _ _) (cl_mul_le (R.le_trans (icl_mul_le P r a _) (bO a))
    (R.le_trans (icl_mul_le P s b _) (bE b)) (norm_nonneg _) (norm_nonneg _))
  have t2 := R.le_trans (norm_mul_le _ _) (cl_mul_le (R.le_trans (icl_mul_le P r a _) (bE a))
    (R.le_trans (icl_mul_le P s b _) (bO b)) (norm_nonneg _) (norm_nonneg _))
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add t1 (R.le_trans (norm_mul_le_of norm_I)
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 1)) t2))) (R.le_of_eqv ?_))
  refine R.eqv_trans (thS_alg _ _) ?_
  exact RE.eqv [bRp 0 (zi a), bRp 0 (zi b)]
    (e1 := .mul (.mul (.const (mq 2)) (.mul (.const (mq (clKT L))) (.var 0))) (.mul (.const (mq (clKT L))) (.var 1)))
    (e2 := .mul (.mul (.const (mq (2 * clKT L))) (.var 0)) (.mul (.const (mq (clKT L))) (.var 1))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize v 1 = z; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- **The theta integrand** `Σ_{α ≡ r + si (M)} α e^{−π|α|²y}` as an iterated two-sided series. -/
def Th1 (P r s : Nat) {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y) : Cx :=
  bzs (fun a => bzs (fun b => clThS P r s y a b) (pd_row (clThS_dom hy P r s) a)) (pd_R (clThS_dom hy P r s))

theorem th_in_alg (X F Y G : Cx) : Eqv (X * F + I * (Y * G)) (X * F + (I * Y) * G) :=
  add_respects (eqv_refl _) (CE.eqv [I, Y, G] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (fun v => by cering) (fun v => by cering))

theorem th_out_alg (X E Y O : Cx) : Eqv (X * E + (I * Y) * O) (X * E + I * (Y * O)) :=
  add_respects (eqv_refl _) (CE.eqv [I, Y, O] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering))

/-- **The lattice theta integrand is the product form**: `Th1 = Ob_r Eb_s + i Eb_r Ob_s`. -/
theorem Th1_eq (P r s : Nat) {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y) :
    Eqv (Th1 P r s hy) (Ob hy P r * Eb hy P s + I * (Eb hy P r * Ob hy P s)) := by
  have zE := zd_icl P s (zd_gE hy)
  have zO := zd_icl P s (zd_gO hy)
  have zEr := zd_icl P r (zd_gE hy)
  have zOr := zd_icl P r (zd_gO hy)
  -- the inner sums
  have inner : ∀ a, Eqv (bzs (fun b => clThS P r s y a b) (pd_row (clThS_dom hy P r s) a))
      ((icl P r a * (ofZ a * gq y (a * a))) * Eb hy P s + I * ((icl P r a * gq y (a * a)) * Ob hy P s)) := by
    intro a
    have c1 := zd_cmul (icl P r a * (ofZ a * gq y (a * a))) zE
    have c2 := zd_cmul (I * (icl P r a * gq y (a * a))) zO
    have s1 := bzs_cmul (icl P r a * (ofZ a * gq y (a * a))) zE c1
    have s2 := bzs_cmul (I * (icl P r a * gq y (a * a))) zO c2
    have hadd := bzs_add c1 c2 (zd_add c1 c2)
    refine eqv_trans (bzs_congr _ (zd_add c1 c2) fun b => th_in_alg _ _ _ _) (eqv_trans hadd ?_)
    exact eqv_trans (add_respects s1 s2) (th_out_alg _ _ _ _)
  have d1 := zd_mulc (Eb hy P s) zOr
  have d2 := zd_cmul I (zd_mulc (Ob hy P s) zEr)
  have hadd := bzs_add d1 d2 (zd_add d1 d2)
  have o1 := bzs_mulc (Eb hy P s) zOr d1
  have o2 := bzs_mulc (Ob hy P s) zEr (zd_mulc (Ob hy P s) zEr)
  have o2' := bzs_cmul I (zd_mulc (Ob hy P s) zEr) d2
  unfold Th1
  refine eqv_trans (bzs_congr _ (zd_add d1 d2) inner) (eqv_trans hadd ?_)
  exact add_respects o1 (eqv_trans o2' (mul_respects (eqv_refl _) o2))

/-- **At `y = eᵗ` the lattice theta integrand is the class integrand of `CxClassLimit`**:
`Σ_{α ≡ r + si} α e^{−π|α|²eᵗ} = Ocl_r(t) Ecl_s(t) + i Ecl_r(t) Ocl_s(t)`. -/
theorem Th1_cgTh (P r s : Nat) (hr : r < P + 1) (hs : s < P + 1) (t : R) {L : Nat}
    (hy : R.Le (R.ofQ (invSucc L)) (R.exp t)) :
    Eqv (Th1 P r s hy) (cgTh P (cgPt r s) t) :=
  eqv_trans (Th1_eq P r s hy) (eqv_trans (add_respects (mul_respects (Ob_Ocl P r hr t hy) (Eb_Ecl P s hs t hy))
    (mul_respects (eqv_refl _) (mul_respects (Eb_Ecl P r hr t hy) (Ob_Ocl P s hs t hy)))) (eqv_symm (cgTh_pt hr hs t)))

end Cx

end TDLean.Constructive

/-! ## Axiom audit -/

/-- info: 'TDLean.Constructive.Cx.Eb_Ecl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.Eb_Ecl

/-- info: 'TDLean.Constructive.Cx.Ob_Ocl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.Ob_Ocl

/-- info: 'TDLean.Constructive.Cx.Th1_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.Th1_eq

/-- info: 'TDLean.Constructive.Cx.Th1_cgTh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.Th1_cgTh

/-- info: 'TDLean.Constructive.Cx.cgT_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.cgT_dom

/-- info: 'TDLean.Constructive.Cx.Cls1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.Cls1
