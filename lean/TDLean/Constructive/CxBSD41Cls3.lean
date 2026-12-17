/-
  TDLean.Constructive.CxBSD41Cls3 -- **BSD rank 2, `y² = x³ − 1681x`: the theta transformation of an even
  residue-class sum at rational points**.

  UNCONDITIONAL. For a modulus `N = P + 1` and a class `c = r + 1` (`r < P`):
  * `Cx.ωE41 P c m = [m+1 ≡ c] + [m+1 ≡ −c]` and `Cx.ωE'41 P c m = e((m+1)c/N) + e(−(m+1)c/N)`;
  * `Cx.cls_regroup41`: `Σ_{m≥0} [m+1 ≡ c] f(m+1) = Σ_k f(Nk + c)` (`0 < c < N`);
  * `Cx.lhsE41`: `Ψ_{ωE}(x/N²) = GR_r + GL_r` (the two halves of the class sum `Σ_{n ≡ c} e^{−πxn²/N²}`);
  * `Cx.twW_cls41`: `W_{c/N} = 1 + Ψ_{ωE'}(1/x)`;
  * **`Cx.ratE41`**: `r Ψ_{ωE}(r²/N²) = 1 + Ψ_{ωE'}(1/r²)` for `r = (S+1)/(T+1)`, i.e. twisted Poisson summation
    `Σ_{n ≡ c} e^{−πr²n²/N²} = r^{−1} Σ_{m ∈ ℤ} e(mc/N) e^{−πm²/r²}`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD41Cls2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The even class weights `[m+1 ≡ c] + [m+1 ≡ −c]`. -/
abbrev ωE41 (P c : Nat) (m : Nat) : Cx := ofZ (wcl41 P c (m + 1)) + ofZ (wcl41 P (cng41 P c) (m + 1))

/-- The dual weights `e((m+1)c/N) + e(−(m+1)c/N)`. -/
abbrev ωE'41 (P c : Nat) (m : Nat) : Cx := eQ P ((m + 1) * c) + eQ P (P * ((m + 1) * c))

theorem ωE41_bd (P c : Nat) (m : Nat) : R.Le (norm (ωE41 P c m)) (R.ofQ (mq 2)) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (ofZ_le1 (wcl41_bd P c _).1 (wcl41_bd P c _).2)
    (ofZ_le1 (wcl41_bd P _ _).1 (wcl41_bd P _ _).2)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq 1)) (.const (mq 1))) (e2 := .const (mq 2)) fun v => by qrv)))

theorem ωE'41_bd (P c : Nat) (m : Nat) : R.Le (norm (ωE'41 P c m)) (R.ofQ (mq 4)) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (norm_ee_le _) (norm_ee_le _))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 2)) (.const (mq 2))) (e2 := .const (mq 4)) fun v => by qrv)))

/-! ## Regrouping a class -/

theorem wcl41_res (P c ρ k : Nat) (hρ : ρ < P + 1) :
    wcl41 P c ((P + 1) * k + ρ) = if ρ = c then 1 else 0 := by
  unfold wcl41; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hρ]

theorem ofZ_one_mul41 (X : Cx) : Eqv (ofZ 1 * X) X :=
  eqv_trans (mul_respects ofZ_one (eqv_refl _)) (one_mul_eqv' _)

/-- **`Σ_{n≥0} [n ≡ c] f(n) = Σ_k f(Nk + c)`.** -/
theorem cls_regroup0_41 (P c : Nat) (hc : c < P + 1) {f : Nat → Cx} {K j K' j' : Nat} (hf : DBound f K j)
    (h : DBound (fun n => ofZ (wcl41 P c n) * f n) K' j') :
    Eqv (dLim _ h) (dLim (fun k => f ((P + 1) * k + c)) (dbound_res hf P c)) := by
  have hF := dbound_ofZ_mul (z := wcl41 P c) (wcl41_bd P c) hf
  refine eqv_trans (dLim_congr h hF fun _ => eqv_refl _) (eqv_trans (dLim_regroup hF P) ?_)
  refine eqv_trans (esum_single (P + 1) hc fun ρ hρ hne => ?_) ?_
  · have z0 : DBound (fun k => ofZ 0 * f ((P + 1) * k + ρ)) K j :=
      dbound_ofZ_mul (z := fun _ => 0) (fun _ => (⟨by decide, by decide⟩ : (-1 : Int) ≤ 0 ∧ (0 : Int) ≤ 1))
        (dbound_res hf P ρ)
    refine eqv_trans (dLim_congr _ z0 fun k => ?_) (eqv_trans (dLim_cmul (ofZ 0) (dbound_res hf P ρ) _)
      (ofZ_zero_mul _))
    show Eqv (ofZ (wcl41 P c ((P + 1) * k + ρ)) * _) _
    rw [wcl41_res P c ρ k hρ, if_neg hne]; exact eqv_refl _
  · refine dLim_congr _ _ fun k => ?_
    show Eqv (ofZ (wcl41 P c ((P + 1) * k + c)) * _) _
    rw [wcl41_res P c c k hc, if_pos rfl]; exact ofZ_one_mul41 _

/-- **`Σ_{m≥0} [m+1 ≡ c] f(m+1) = Σ_k f(Nk + c)`** for `0 < c < N`. -/
theorem cls_regroup41 (P c : Nat) (hc : c < P + 1) (hc0 : c ≠ 0) {f : Nat → Cx} {K j K' j' : Nat}
    (hf : DBound f K j) (h : DBound (fun m => ofZ (wcl41 P c (m + 1)) * f (m + 1)) K' j') :
    Eqv (dLim _ h) (dLim (fun k => f ((P + 1) * k + c)) (dbound_res hf P c)) := by
  have hF := dbound_ofZ_mul (z := wcl41 P c) (wcl41_bd P c) hf
  refine eqv_trans (eqv_symm (dLim_drop0 hF h ?_ fun n => eqv_refl _)) (cls_regroup0_41 P c hc hf hF)
  show Eqv (ofZ (wcl41 P c 0) * f 0) _
  have : wcl41 P c 0 = 0 := by unfold wcl41; rw [Nat.zero_mod, if_neg (Ne.symm hc0)]
  rw [this]; exact ofZ_zero_mul _

/-! ## The two sides at a rational point -/

theorem cng41_succ (P r : Nat) (hr : r < P) : cng41 P (r + 1) = P - r := by
  show (P + 1 - (r + 1)) % (P + 1) = P - r
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem rdist41 (a b X : Cx) : Eqv ((a + b) * X) (a * X + b * X) := rdist_alg _ _ _

/-- `Ψ_{ωE}(x/N²) = GR_r + GL_r`. -/
theorem lhsE41 (p' q P r : Nat) (hr : r < P) {K j : Nat}
    (h : DBound (fun m => ωE41 P (r + 1) m * pt (R.ofQ (gx p' (qSq q P))) m) K j) :
    Eqv (dLim _ h) (GR p' q P r + GL p' q P r) := by
  have hg : ∀ m, Eqv (pt (R.ofQ (gx p' (qSq q P))) m) (g2 p' q P (m + 1)) := fun m =>
    eqv_symm (gG_pt p' (qSq q P) m)
  have hA := dbound_ofZ_mul (z := fun m => wcl41 P (r + 1) (m + 1)) (fun m => wcl41_bd P _ _)
    (dbound_succ (dbA p' (qSq q P)))
  have hB := dbound_ofZ_mul (z := fun m => wcl41 P (cng41 P (r + 1)) (m + 1)) (fun m => wcl41_bd P _ _)
    (dbound_succ (dbA p' (qSq q P)))
  have hAB := DBound_add hA hB
  refine eqv_trans (dLim_congr h hAB fun m => eqv_trans (rdist41 _ _ _) (add_respects
    (mul_respects (eqv_refl _) (hg m)) (mul_respects (eqv_refl _) (hg m)))) (eqv_trans
      (dLim_add hA hB hAB) (add_respects ?_ ?_))
  · exact cls_regroup41 P (r + 1) (by omega) (by omega) (dbA p' (qSq q P)) hA
  · have e := cls_regroup41 P (cng41 P (r + 1)) (by rw [cng41_succ P r hr]; omega)
      (by rw [cng41_succ P r hr]; omega) (dbA p' (qSq q P)) hB
    refine eqv_trans e ?_
    unfold GL
    refine dLim_congr _ _ fun k => ?_
    rw [cng41_succ P r hr]; exact eqv_refl _

/-- `d_i(c/N) = ωE'(i) e^{−π(i+1)²/x}`. -/
theorem twd_cls41 (p' q P r i : Nat) :
    Eqv (twd p' q (R.ofQ (aR P r)) i) (ωE'41 P (r + 1) i * pt (R.ofQ (qr (q + 1) p')) i) := by
  unfold twd
  refine mul_respects (add_respects (eQ_phase P (i + 1) (r + 1))
    (eqv_trans (ee_respects (R.neg_respects (RE.eqv []
      (e1 := .mul (.const (mq (i + 1))) (.const (mq (r + 1) * invSucc P)))
      (e2 := .const (mq ((i + 1) * (r + 1)) * invSucc P)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Int.natCast_mul]
        push_cast; iring))) (eQ_neg P _))) (gC_pt p' q i)

/-- `W_{c/N} = 1 + Ψ_{ωE'}(1/x)`. -/
theorem twW_cls41 (p' q P r : Nat) {K j : Nat}
    (h : DBound (fun m => ωE'41 P (r + 1) m * pt (R.ofQ (qr (q + 1) p')) m) K j) :
    Eqv (twW p' q (R.ofQ (aR P r))) (ofR (R.ofQ 1) + dLim _ h) :=
  add_respects (eqv_refl _) (dLim_congr _ _ fun i => twd_cls41 p' q P r i)

/-- `Ψ_{ωE}(x/N²) = A(x)(1 + Ψ_{ωE'}(1/x))`. -/
theorem ratE_x41 (p' q P r : Nat) (hr : r < P) {K j K' j' : Nat}
    (h1 : DBound (fun m => ωE41 P (r + 1) m * pt (R.ofQ (gx p' (qSq q P))) m) K j)
    (h2 : DBound (fun m => ωE'41 P (r + 1) m * pt (R.ofQ (qr (q + 1) p')) m) K' j') :
    Eqv (dLim _ h1) (gA p' q * (ofR (R.ofQ 1) + dLim _ h2)) :=
  eqv_trans (lhsE41 p' q P r hr h1) (eqv_trans (pois_r p' q P r hr)
    (mul_respects (eqv_refl _) (twW_cls41 p' q P r h2)))

/-- **The even class identity at rational points**: `r Ψ_{ωE}(r²/N²) = 1 + Ψ_{ωE'}(1/r²)`. -/
theorem ratE41 (P r S T : Nat) (hr : r < P) {K j K' j' : Nat}
    (h1 : DBound (fun m => ωE41 P (r + 1) m *
      pt (R.ofQ (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P))) m) K j)
    (h2 : DBound (fun m => ωE'41 P (r + 1) m * pt (R.ofQ (qr (T + 1) S * qr (T + 1) S)) m) K' j') :
    Eqv (ofR (R.ofQ (qr (S + 1) T)) * dLim _ h1) (ofR (R.ofQ 1) + dLim _ h2) := by
  have c1 : ∀ n, Eqv (ωE41 P (r + 1) n * pt (R.ofQ (gx (S * S + 2 * S) (qSq (T * T + 2 * T) P))) n)
      (ωE41 P (r + 1) n * pt (R.ofQ (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P))) n) := fun n =>
    mul_respects (eqv_refl _) (pt_respects (R.ofQ_eqv (gx_chi S T P)) n)
  have c2 : ∀ n, Eqv (ωE'41 P (r + 1) n * pt (R.ofQ (qr (T * T + 2 * T + 1) (S * S + 2 * S))) n)
      (ωE'41 P (r + 1) n * pt (R.ofQ (qr (T + 1) S * qr (T + 1) S)) n) := fun n =>
    mul_respects (eqv_refl _) (pt_respects (R.ofQ_eqv (gx_sq T S)) n)
  have h1' : DBound (fun n => ωE41 P (r + 1) n * pt (R.ofQ (gx (S * S + 2 * S) (qSq (T * T + 2 * T) P))) n) K j :=
    fun n => R.le_of_eqv_of_le (norm_respects (c1 n)) (h1 n)
  have h2' : DBound (fun n => ωE'41 P (r + 1) n * pt (R.ofQ (qr (T * T + 2 * T + 1) (S * S + 2 * S))) n) K' j' :=
    fun n => R.le_of_eqv_of_le (norm_respects (c2 n)) (h2 n)
  have th := ratE_x41 (S * S + 2 * S) (T * T + 2 * T) P r hr h1' h2'
  have k1 : Eqv (dLim _ h1') (dLim _ h1) := dLim_congr _ _ c1
  have k2 : Eqv (dLim _ h2') (dLim _ h2) := dLim_congr _ _ c2
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (eqv_symm k1) th)) (eqv_trans
    (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (gA_inv S T) (add_respects (eqv_refl _) k2))
      (one_mul_eqv' _)))

end Cx

end TDLean.Constructive
