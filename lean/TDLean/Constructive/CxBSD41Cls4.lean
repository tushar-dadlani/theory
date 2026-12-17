/-
  TDLean.Constructive.CxBSD41Cls4 -- **BSD rank 2, `y² = x³ − 1681x`: the theta transformation of an odd
  residue-class sum at rational points**.

  UNCONDITIONAL. For a modulus `N = P + 1` and a class `c = r + 1` (`r < P`):
  * `Cx.ωO41 P c m = [m+1 ≡ c] − [m+1 ≡ −c]` and `Cx.ωO'41 P c m = e((m+1)c/N) − e(−(m+1)c/N)`;
  * `Cx.lhsO41`: `Ψ₁_{ωO}(x/N²) = O^R_r − O^L_r` (the class sum `Σ_{n ≡ c} n e^{−πxn²/N²}`);
  * `Cx.twD1_cls41`: `W'_{c/N} = 2πi Ψ₁_{ωO'}(1/x)`;
  * **`Cx.ratO41`**: `r³ Ψ₁_{ωO}(r²/N²) = N(−i) Ψ₁_{ωO'}(1/r²)` for `r = (S+1)/(T+1)` (odd twisted Poisson
    summation for the shift `c/N`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD41Cls3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The odd class weights `[m+1 ≡ c] − [m+1 ≡ −c]`. -/
abbrev ωO41 (P c : Nat) (m : Nat) : Cx := ofZ (wcl41 P c (m + 1)) + -ofZ (wcl41 P (cng41 P c) (m + 1))

/-- The dual weights `e((m+1)c/N) − e(−(m+1)c/N)`. -/
abbrev ωO'41 (P c : Nat) (m : Nat) : Cx := eQ P ((m + 1) * c) + -eQ P (P * ((m + 1) * c))

theorem ωO41_bd (P c : Nat) (m : Nat) : R.Le (norm (ωO41 P c m)) (R.ofQ (mq 2)) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (ofZ_le1 (wcl41_bd P c _).1 (wcl41_bd P c _).2)
    (R.le_of_eqv_of_le (norm_neg _) (ofZ_le1 (wcl41_bd P _ _).1 (wcl41_bd P _ _).2))) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq 1)) (.const (mq 1))) (e2 := .const (mq 2)) fun v => by qrv)))

theorem ωO'41_bd (P c : Nat) (m : Nat) : R.Le (norm (ωO'41 P c m)) (R.ofQ (mq 4)) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (norm_ee_le _) (R.le_of_eqv_of_le (norm_neg _)
    (norm_ee_le _))) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 2)) (.const (mq 2))) (e2 := .const (mq 4))
      fun v => by qrv)))

theorem rdistn41 (a b X Y : Cx) (h : Eqv X Y) : Eqv ((a + -b) * X) (a * Y + -(b * Y)) :=
  eqv_trans (mul_respects (eqv_refl _) h) (CE.eqv [a, b, Y] (e1 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2)))) (fun v => by cering) (fun v => by cering))

/-- `Ψ₁_{ωO}(x/N²) = O^R_r − O^L_r`. -/
theorem lhsO41 (p' q P r : Nat) (hr : r < P) {K j : Nat}
    (h : DBound (fun m => ωO41 P (r + 1) m * pto (R.ofQ (gx p' (qSq q P))) m) K j) :
    Eqv (dLim _ h) (ORr p' q P r + -OLr p' q P r) := by
  have hg : ∀ m, Eqv (pto (R.ofQ (gx p' (qSq q P))) m) (oT2 p' q P (m + 1)) := fun m =>
    eqv_symm (oT_pto p' (qSq q P) m)
  have hA := dbound_ofZ_mul (z := fun m => wcl41 P (r + 1) (m + 1)) (fun m => wcl41_bd P _ _)
    (dbound_succ (oT2_dbound p' q P))
  have hB := dbound_ofZ_mul (z := fun m => wcl41 P (cng41 P (r + 1)) (m + 1)) (fun m => wcl41_bd P _ _)
    (dbound_succ (oT2_dbound p' q P))
  have hB' := DBound_neg hB
  have hAB := DBound_add hA hB'
  refine eqv_trans (dLim_congr h hAB fun m => rdistn41 _ _ _ _ (hg m)) (eqv_trans
      (dLim_add hA hB' hAB) (add_respects ?_ (eqv_trans (dLim_neg hB hB') (neg_respects ?_))))
  · exact cls_regroup41 P (r + 1) (by omega) (by omega) (oT2_dbound p' q P) hA
  · have e := cls_regroup41 P (cng41 P (r + 1)) (by rw [cng41_succ P r hr]; omega)
      (by rw [cng41_succ P r hr]; omega) (oT2_dbound p' q P) hB
    refine eqv_trans e ?_
    unfold OLr
    refine dLim_congr _ _ fun k => ?_
    rw [cng41_succ P r hr]; exact eqv_refl _

theorem twd1_alg41 (M c E1 E2 G : Cx) : Eqv ((M * c) * ((E1 + -E2) * G)) (c * ((E1 + -E2) * (M * G))) :=
  CE.eqv [M, c, E1, E2, G]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.add (.var 2) (.neg (.var 3))) (.var 4)))
    (e2 := .mul (.var 1) (.mul (.add (.var 2) (.neg (.var 3))) (.mul (.var 0) (.var 4))))
    (fun v => by cering) (fun v => by cering)

/-- `d'_i(c/N) = 2πi ωO'(i)(i+1) e^{−π(i+1)²/x}`. -/
theorem twd1_cls41 (p' q P r i : Nat) :
    Eqv (twd1 p' q (R.ofQ (aR P r)) i) (c2pi * (ωO'41 P (r + 1) i * pto (R.ofQ (qr (q + 1) p')) i)) := by
  unfold twd1
  refine eqv_trans (twd1_alg41 _ _ _ _ _) (mul_respects (eqv_refl _) (mul_respects (add_respects
    (eQ_phase P (i + 1) (r + 1)) (neg_respects (eqv_trans (ee_respects (R.neg_respects (RE.eqv []
      (e1 := .mul (.const (mq (i + 1))) (.const (mq (r + 1) * invSucc P)))
      (e2 := .const (mq ((i + 1) * (r + 1)) * invSucc P)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Int.natCast_mul]
        push_cast; iring))) (eQ_neg P _)))) (mul_respects (eqv_refl _) (gC_pt p' q i))))

/-- `W'_{c/N} = 2πi Ψ₁_{ωO'}(1/x)`. -/
theorem twD1_cls41 (p' q P r : Nat) {K j : Nat}
    (h : DBound (fun m => ωO'41 P (r + 1) m * pto (R.ofQ (qr (q + 1) p')) m) K j) :
    Eqv (twD1 p' q (R.ofQ (aR P r))) (c2pi * dLim _ h) :=
  eqv_trans (dLim_congr _ (DBound_cmul c2pi h) fun i => twd1_cls41 p' q P r i) (dLim_cmul _ h _)

theorem odd_cls_alg41 (c N A B : Cx) : Eqv (c * (N * A + -(-(N * B)))) (N * (c * (A + B))) :=
  CE.eqv [c, N, A, B] (e1 := .mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.neg (.neg (.mul (.var 1) (.var 3))))))
    (e2 := .mul (.var 1) (.mul (.var 0) (.add (.var 2) (.var 3)))) (fun v => by cering) (fun v => by cering)

/-- `−2πx Ψ₁_{ωO}(x/N²) = N A(x) 2πi Ψ₁_{ωO'}(1/x)`. -/
theorem ratO_x41 (p' q P r : Nat) (hr : r < P) {K j K' j' : Nat}
    (h1 : DBound (fun m => ωO41 P (r + 1) m * pto (R.ofQ (gx p' (qSq q P))) m) K j)
    (h2 : DBound (fun m => ωO'41 P (r + 1) m * pto (R.ofQ (qr (q + 1) p')) m) K' j') :
    Eqv (ofR (-(ga p' q + ga p' q)) * dLim _ h1)
      (ofR (R.ofQ (mq (P + 1))) * (gA p' q * (c2pi * dLim _ h2))) := by
  have hp := poissonOdd p' q (aR P r) (aR_pos P r) (aR_lt P r hr)
  have cA := dLim_cmul (ofR (-(ga p' q + ga p' q))) (oA_dbound p' q (aR_nonneg P r))
    (oDA_dbound p' q (Q.le_of_lt (aR_pos P r)))
  have cB := dLim_cmul (ofR (-(ga p' q + ga p' q))) (oB_dbound p' q (aR_le1 P r hr))
    (oDB_dbound p' q (Q.le_of_lt (aR_lt P r hr)))
  have hS : Eqv (ofR (-(ga p' q + ga p' q)) * (dLim _ (oA_dbound p' q (aR_nonneg P r)) +
      dLim _ (oB_dbound p' q (aR_le1 P r hr)))) (gA p' q * twD1 p' q (R.ofQ (aR P r))) :=
    eqv_trans (dist_alg _ _ _) (eqv_trans (add_respects (eqv_symm cA) (eqv_symm cB)) hp)
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (lhsO41 p' q P r hr h1) (add_respects
    (ORr_eq p' q P r) (neg_respects (OLr_eq p' q P r hr))))) (eqv_trans (odd_cls_alg41 _ _ _ _)
      (mul_respects (eqv_refl _) (eqv_trans hS (mul_respects (eqv_refl _) (twD1_cls41 p' q P r h2)))))

/-- **The odd class identity at rational points**: `r³ Ψ₁_{ωO}(r²/N²) = N(−i) Ψ₁_{ωO'}(1/r²)`. -/
theorem ratO41 (P r S T : Nat) (hr : r < P) {K j K' j' : Nat}
    (h1 : DBound (fun m => ωO41 P (r + 1) m *
      pto (R.ofQ (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P))) m) K j)
    (h2 : DBound (fun m => ωO'41 P (r + 1) m * pto (R.ofQ (qr (T + 1) S * qr (T + 1) S)) m) K' j') :
    Eqv (ofR (R.ofQ (qr (S + 1) T) * (R.ofQ (qr (S + 1) T) * R.ofQ (qr (S + 1) T))) * dLim _ h1)
      ((ofR (R.ofQ (mq (P + 1))) * -I) * dLim _ h2) := by
  have c1 : ∀ n, Eqv (ωO41 P (r + 1) n * pto (R.ofQ (gx (S * S + 2 * S) (qSq (T * T + 2 * T) P))) n)
      (ωO41 P (r + 1) n * pto (R.ofQ (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P))) n) := fun n =>
    mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (pt_respects (R.ofQ_eqv (gx_chi S T P)) n))
  have c2 : ∀ n, Eqv (ωO'41 P (r + 1) n * pto (R.ofQ (qr (T * T + 2 * T + 1) (S * S + 2 * S))) n)
      (ωO'41 P (r + 1) n * pto (R.ofQ (qr (T + 1) S * qr (T + 1) S)) n) := fun n =>
    mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (pt_respects (R.ofQ_eqv (gx_sq T S)) n))
  have h1' : DBound (fun n => ωO41 P (r + 1) n * pto (R.ofQ (gx (S * S + 2 * S) (qSq (T * T + 2 * T) P))) n) K j :=
    fun n => R.le_of_eqv_of_le (norm_respects (c1 n)) (h1 n)
  have h2' : DBound (fun n => ωO'41 P (r + 1) n * pto (R.ofQ (qr (T * T + 2 * T + 1) (S * S + 2 * S))) n) K' j' :=
    fun n => R.le_of_eqv_of_le (norm_respects (c2 n)) (h2 n)
  have eC : Eqv (dLim _ h1') (dLim _ h1) := dLim_congr _ _ c1
  have eD : Eqv (dLim _ h2') (dLim _ h2) := dLim_congr _ _ c2
  have th := ratO_x41 (S * S + 2 * S) (T * T + 2 * T) P r hr h1' h2'
  have gi := gA_inv S T
  have th2 := eqv_trans (eqv_symm (mul_respects (ga2_eq S T) eC)) (eqv_trans th
    (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects c2pi_eq eD))))
  refine eqv_trans (ofR_cube _ _) (cancel_ap twoPi_ap ?_)
  generalize gA (S * S + 2 * S) (T * T + 2 * T) = A at gi th2
  generalize ofR (R.ofQ 2 * R.pi) = a at th2 ⊢
  generalize ofR (R.ofQ (qr (S + 1) T)) = rr at gi th2 ⊢
  generalize ofR (R.ofQ (mq (P + 1))) = Nn at th2 ⊢
  generalize dLim _ h1 = D1 at th2 ⊢
  generalize dLim _ h2 = D2 at th2 ⊢
  generalize I = i at th2 ⊢
  have s1 : Eqv (a * (rr * (rr * (rr * D1)))) (-(rr * ((-(a * (rr * rr))) * D1))) :=
    CE.eqv [a, rr, D1] (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.var 2)))))
      (e2 := .neg (.mul (.var 1) (.mul (.neg (.mul (.var 0) (.mul (.var 1) (.var 1)))) (.var 2))))
      (fun v => by cering) (fun v => by cering)
  have s3 : Eqv (-(rr * (Nn * (A * ((a * i) * D2))))) (a * ((Nn * -i) * ((rr * A) * D2))) :=
    CE.eqv [a, rr, Nn, i, A, D2]
      (e1 := .neg (.mul (.var 1) (.mul (.var 2) (.mul (.var 4) (.mul (.mul (.var 0) (.var 3)) (.var 5))))))
      (e2 := .mul (.var 0) (.mul (.mul (.var 2) (.neg (.var 3))) (.mul (.mul (.var 1) (.var 4)) (.var 5))))
      (fun v => by cering) (fun v => by cering)
  refine eqv_trans s1 (eqv_trans (neg_respects (mul_respects (eqv_refl _) th2)) (eqv_trans s3 ?_))
  exact mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans (mul_respects gi (eqv_refl _))
    (one_mul_eqv' _)))

end Cx

end TDLean.Constructive
