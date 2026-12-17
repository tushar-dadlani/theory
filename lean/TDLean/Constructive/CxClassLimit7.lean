/-
  TDLean.Constructive.CxClassLimit7 -- **C2, part 7: the exact fixed-`t` identity and the class limit
  (closed form)**, choice-free.

  For a class `(r, s) mod M` (`M = P + 1`, `ℓ = log M`), the dual weight `ẑ = cgFt P (cgPt r s)`
  (`ẑ(k,l) = e(kr/M) e(ls/M)`) and `y = eᵗ`, `Y = e^{−t−2ℓ} = 1/(M² y)`, put

    `Cx.DualS P r s (Y) = Σ_{k,l<M} ẑ(k,l) Cls1 P k l (Y)`,   `Cx.LgC P r s = Cls1 P r s (1) + (−i/M) DualS(1/M²)`.

  UNCONDITIONAL:
  * **`Cx.lint_split`**: `∫_ℝ fT(u + t) du = Cls1 P r s (eᵗ) + (−i/M) DualS(e^{−t−2ℓ})` for every real `t`
    (right half: `Cx.Cls1_fT`; left half: `Cx.fT_poisson`, `Cx.fT_lin`, `Cx.HInt_esum`, `Cx.Cls1_fT` on the
    dual classes);
  * **`Cx.cls_exact`** (the exact fixed-`t` identity, scoping doc §3.1 step 3): for every `t ≤ 0`,

      `Cls1 P r s (eᵗ) + (−i/M) Σ_{k,l} ẑ(k,l) Cls1 P k l (e^{−t}/M²) = LgC P r s`,

    by real-translation invariance of `∫_ℝ` (`Cx.LInt_shiftNeg`) and the continuity/decay of `fT`
    (`Cx.fT_locuc`, `Cx.fT_tdecay`). `LgC` is given in closed form by two absolutely convergent lattice sums:
    this is the Riemann-split formula `H(z)` of the scoping doc at the class `β = r + si mod M`.

  The tail bound and the limit `Cls1 → LgC` as `y → 0` are in `CxClassLimit8`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxClassLimit6
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The dual class sums -/

/-- **The dual class sums** `Σ_{k,l<M} ẑ(k,l) Cls1 P k l (Y)`, `ẑ = cgFt P (cgPt r s)`. -/
def DualS (P r s : Nat) {L : Nat} {Y : R} (hY : R.Le (R.ofQ (invSucc L)) Y) : Cx :=
  esum (fun k => esum (fun l => cgFt P (cgPt r s) k l * Cls1 P k l hY) (P + 1)) (P + 1)

theorem shift_locuc {F : R → Cx} (h : ∃ ω, LocUC F ω) (c : R) : ∃ ω, LocUC (fun u => F (u + c)) ω := by
  obtain ⟨ω, hω⟩ := h
  exact ⟨_, locuc_shift hω (R.abs_le_bound c)⟩

theorem rdecay_ex {F : R → Cx} (h : ∃ K, TDecay F K) : ∃ K, RDecay F K := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, rdecay_of hK⟩

theorem cmul_rdecay (c : Cx) {F : R → Cx} (h : ∃ K, RDecay F K) : ∃ K, RDecay (fun u => c * F u) K := by
  obtain ⟨K, hK⟩ := h
  exact ⟨_, rdecay_cmul' c hK⟩

/-- `∫_0^∞ ẑ(k,l) fT_{k,l}(σ + t′) dσ = ẑ(k,l) Cls1 P k l (e^{t′})`. -/
theorem dual_term (P k l : Nat) (hk : k < P + 1) (hl : l < P + 1) (c : Cx) (t' : R) {L' : Nat}
    (hY : R.Le (R.ofQ (invSucc L')) (R.exp t')) {ω : Nat → Nat → Nat} {K : Nat}
    (hU : LocUC (fun σ => c * fT P (cgPt k l) (σ + t')) ω) (hD : RDecay (fun σ => c * fT P (cgPt k l) (σ + t')) K) :
    Eqv (HInt _ hU hD) (c * Cls1 P k l hY) := by
  obtain ⟨ω1, h1⟩ := shift_locuc (fT_locuc P k l hk hl) t'
  obtain ⟨K1, d1⟩ := rdecay_ex (shift_tdecay (fT_tdecay P k l hk hl) t')
  exact eqv_trans (HInt_cmul c h1 d1 hU hD) (mul_respects (eqv_refl _) (eqv_symm (Cls1_fT P k l hk hl t' hY h1 d1)))

theorem dual_arg (σ t l : R) : R.Eqv (-(-σ + t) + -(l + l)) (σ + (-t + -(l + l))) :=
  RE.eqv [σ, t, l] (e1 := .add (.neg (.add (.neg (.var 0)) (.var 1))) (.neg (.add (.var 2) (.var 2))))
    (e2 := .add (.var 0) (.add (.neg (.var 1)) (.neg (.add (.var 2) (.var 2))))) fun v => by qring

/-- **The integral over the line splits into the class sum and the dual class sums.** -/
theorem lint_split (P r s : Nat) (hr : r < P + 1) (hs : s < P + 1) (t : R) {L L' : Nat}
    (hy : R.Le (R.ofQ (invSucc L)) (R.exp t))
    (hY : R.Le (R.ofQ (invSucc L')) (R.exp (-t + -(R.lnat P + R.lnat P)))) {ω : Nat → Nat → Nat} {K : Nat}
    (hU : LocUC (fun u => fT P (cgPt r s) (u + t)) ω) (hD : TDecay (fun u => fT P (cgPt r s) (u + t)) K) :
    Eqv (LInt (fun u => fT P (cgPt r s) (u + t)) hU hD) (Cls1 P r s hy + cDM P * DualS P r s hY) := by
  unfold LInt
  refine add_respects (eqv_symm (Cls1_fT P r s hr hs t hy hU (rdecay_of hD))) ?_
  -- the left half
  have hloc : ∀ k, k < P + 1 → ∀ l, l < P + 1 →
      ∃ ω, LocUC (fun σ => cgFt P (cgPt r s) k l * fT P (cgPt k l) (σ + (-t + -(R.lnat P + R.lnat P)))) ω :=
    fun k hk l hl => cmul_locuc _ (shift_locuc (fT_locuc P k l hk hl) _)
  have hdec : ∀ k, k < P + 1 → ∀ l, l < P + 1 →
      ∃ K, RDecay (fun σ => cgFt P (cgPt r s) k l * fT P (cgPt k l) (σ + (-t + -(R.lnat P + R.lnat P)))) K :=
    fun k hk l hl => cmul_rdecay _ (rdecay_ex (shift_tdecay (fT_tdecay P k l hk hl) _))
  have hlocI : ∀ k, k < P + 1 → ∃ ω, LocUC (fun σ => esum (fun l => cgFt P (cgPt r s) k l *
      fT P (cgPt k l) (σ + (-t + -(R.lnat P + R.lnat P)))) (P + 1)) ω :=
    fun k hk => locuc_esum _ (P + 1) (hloc k hk)
  have hdecI : ∀ k, k < P + 1 → ∃ K, RDecay (fun σ => esum (fun l => cgFt P (cgPt r s) k l *
      fT P (cgPt k l) (σ + (-t + -(R.lnat P + R.lnat P)))) (P + 1)) K :=
    fun k hk => rdecay_esum _ (P + 1) (hdec k hk)
  obtain ⟨ωS, hS⟩ := locuc_esum _ (P + 1) hlocI
  obtain ⟨KS, dS⟩ := rdecay_esum _ (P + 1) hdecI
  have hpt : ∀ σ, Eqv (fT P (cgPt r s) (-σ + t)) (cDM P * esum (fun k => esum (fun l => cgFt P (cgPt r s) k l *
      fT P (cgPt k l) (σ + (-t + -(R.lnat P + R.lnat P)))) (P + 1)) (P + 1)) := fun σ =>
    eqv_trans (fT_poisson P _ _) (mul_respects (eqv_refl _) (eqv_trans (fT_lin P _ _)
      (esum_respects' fun k _ => esum_respects' fun l _ => mul_respects (eqv_refl _)
        (fT_resp _ _ (dual_arg σ t _)))))
  refine eqv_trans (HInt_congr _ _ (locuc_cmul (cDM P) hS) (rdecay_cmul' (cDM P) dS) hpt)
    (eqv_trans (HInt_cmul (cDM P) hS dS _ _) (mul_respects (eqv_refl _) ?_))
  unfold DualS
  refine HInt_esum _ _ (P + 1) hlocI hdecI (fun k hk _ _ hU1 hD1 => ?_) hS dS
  obtain ⟨ω2, h2⟩ := hlocI k hk
  exact HInt_esum _ _ (P + 1) (hloc k hk) (hdec k hk)
    (fun l hl _ _ hU2 hD2 => dual_term P k l hk hl _ _ hY hU2 hD2) hU1 hD1

/-! ## The exact identity -/

theorem le_two_pow : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => Nat.zero_le _
  | n + 1 => by have h := le_two_pow n; have h1 := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega

/-- `e^{−t−2ℓ} ≥ 1/M²` for `t ≤ 0`. -/
theorem hYt (P : Nat) {t : R} (ht : R.Le t (R.ofQ 0)) :
    R.Le (R.ofQ (invSucc (P * P + 2 * P))) (R.exp (-t + -(R.lnat P + R.lnat P))) := by
  have e : R.Eqv (R.exp (-(R.lnat P + R.lnat P))) (R.ofQ (invSucc (P * P + 2 * P))) := by
    refine R.eqv_trans (R.exp_respects (RE.eqv [R.lnat P] (e1 := .neg (.add (.var 0) (.var 0)))
      (e2 := .add (.neg (.var 0)) (.neg (.var 0))) fun v => by qring)) ?_
    refine R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_neg_lnat P) (R.exp_neg_lnat P)) ?_)
    exact RE.eqv [] (e1 := .mul (.const (invSucc P)) (.const (invSucc P))) (e2 := .const (invSucc (P * P + 2 * P)))
      fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring
  refine R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.exp_mono ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.lnat P] (e1 := .neg (.add (.var 0) (.var 0)))
    (e2 := .add (.const 0) (.neg (.add (.var 0) (.var 0)))) fun v => by qringc)) (R.add_le_add ?_ (R.le_refl _))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qr2))
    (R.neg_le_neg ht)

theorem hy0 : R.Le (R.ofQ (invSucc 0)) (R.exp (R.ofQ 0)) :=
  R.le_of_eqv (R.eqv_symm (R.eqv_trans R.exp_zero (R.ofQ_eqv (by unfold Q.Eqv invSucc; decide))))

theorem zero_le_zero : R.Le (R.ofQ 0) (R.ofQ 0) := R.le_refl _

/-- **The class limit, in closed form**: `Lg = Cls1 P r s (1) + (−i/M) Σ_{k,l} ẑ(k,l) Cls1 P k l (1/M²)`. -/
def LgC (P r s : Nat) : Cx := Cls1 P r s hy0 + cDM P * DualS P r s (hYt P zero_le_zero)

/-- **The exact fixed-`t` identity**: for `t ≤ 0` (`y = eᵗ ≤ 1`),
`Cls1 P r s (eᵗ) + (−i/M) Σ_{k,l<M} ẑ(k,l) Cls1 P k l (e^{−t}/M²) = LgC P r s`. -/
theorem cls_exact (P r s : Nat) (hr : r < P + 1) (hs : s < P + 1) {t : R} (ht : R.Le t (R.ofQ 0)) {L : Nat}
    (hy : R.Le (R.ofQ (invSucc L)) (R.exp t)) :
    Eqv (Cls1 P r s hy + cDM P * DualS P r s (hYt P ht)) (LgC P r s) := by
  obtain ⟨ω, hU⟩ := fT_locuc P r s hr hs
  obtain ⟨K, hD⟩ := fT_tdecay P r s hr hs
  have l0 := lint_split P r s hr hs (R.ofQ 0) hy0 (hYt P zero_le_zero)
    (locuc_shift hU (R.abs_le_bound (R.ofQ 0))) (decay_shiftC hD (R.abs_le_bound (R.ofQ 0)))
  have lt := lint_split P r s hr hs t hy (hYt P ht)
    (locuc_shift hU (R.abs_le_bound t)) (decay_shiftC hD (R.abs_le_bound t))
  have hL0 : R.Le (R.ofQ 0) (-t) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qr2)) (R.neg_le_neg ht)
  have hL1 : R.Le (-t) (R.ofQ (mq (2 ^ R.bound (-t)))) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans (R.abs_le_bound _)
      (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (le_two_pow _)))))
  have sh := LInt_shiftNeg hU hD hL0 hL1 (locuc_shift hU (R.abs_le_bound (-(-t))))
    (decay_shiftC hD (R.abs_le_bound (-(-t))))
  have c1 := LInt_congr (locuc_shift hU (R.abs_le_bound t)) (decay_shiftC hD (R.abs_le_bound t))
    (locuc_shift hU (R.abs_le_bound (-(-t)))) (decay_shiftC hD (R.abs_le_bound (-(-t))))
    (fun u => fT_resp P (cgPt r s) (RE.eqv [u, t] (e1 := .add (.var 0) (.var 1))
      (e2 := .add (.var 0) (.neg (.neg (.var 1)))) fun v => by qring))
  have c0 := LInt_congr hU hD (locuc_shift hU (R.abs_le_bound (R.ofQ 0))) (decay_shiftC hD (R.abs_le_bound (R.ofQ 0)))
    (fun u => fT_resp P (cgPt r s) (RE.eqv [u] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc))
  unfold LgC
  exact eqv_trans (eqv_symm lt) (eqv_trans c1 (eqv_trans sh (eqv_trans c0 l0)))

end Cx

end TDLean.Constructive

/-! ## Axiom audit -/

/-- info: 'TDLean.Constructive.Cx.lint_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lint_split

/-- info: 'TDLean.Constructive.Cx.cls_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cls_exact

/-- info: 'TDLean.Constructive.Cx.LgC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LgC
