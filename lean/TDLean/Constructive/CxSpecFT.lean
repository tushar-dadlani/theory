/-
  TDLean.Constructive.CxSpecFT -- **W910: the inverse transform of a spectral weight** (move 10, family certificates).

  For a spectral weight `H` (`Cx.Spec`, W908) with `z⁴H(z) = c₀ + Σ_j c_j (e^{iλ_j z} + e^{−iλ_j z})`, on the line
  `Im z = 1`:
  * **`Cx.sl_point`**: `H(z)e^{iuz} = c₀ φ_u + Σ_j c_j (φ_{u+λ_j} + φ_{u−λ_j})`, `φ_m = e^{imz}z^{−4}` (`Cx.lineK4`);
  * `Cx.slComb`, its line data `Cx.slComb_loc`, `Cx.slComb_dec` (by recursion on the frequency list);
  * **`Cx.slComb_int`**: the integral of the combination, `c₀·2π spCub(u⁻) + Σ_j c_j (2π spCub((u+λ_j)⁻) +
    2π spCub((u−λ_j)⁻))` (`Cx.slGs`), given a known sign of `u` and of every `u ± λ_j` (`Cx.SgnL`);
  * **`Cx.spline_ft_gen`**: `∫ H(x+i) e^{iu(x+i)} dx = c₀·2π spCub(u⁻) + slGs L u` — the general form of `Cx.spline_ft`
    (the cubic spline `g` with knots at `0, ±λ_j`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSplineFT
import TDLean.Constructive.CxSpecDecay

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The integrand on the line -/

/-- The line function `w ↦ H(w + i) e^{iu(w + i)}`. -/
abbrev spLine (L : List (Q × Q)) (u : R) (w : R) : Cx := spH L ⟨w, R.ofQ (mq 1)⟩ * eIm u ⟨w, R.ofQ (mq 1)⟩

/-- The combination `c₀ φ_u + Σ_j c_j (φ_{u+λ_j} + φ_{u−λ_j})` on `Im z = 1`. -/
def slComb (c0 : Cx) : List (Q × Q) → R → R → Cx
  | [], u, w => c0 * lineK4 1 u (mq 1) w
  | p :: L, u, w => ofR (R.ofQ p.2) * (lineK4 1 (u + R.ofQ p.1) (mq 1) w + lineK4 1 (u + R.ofQ (-p.1)) (mq 1) w) +
      slComb c0 L u w

theorem sl_zk_alg (z K H E : Cx) : Eqv ((z * z * z * z * H) * (K * K * K * K) * E) ((z * K) * (z * K) * (z * K) * (z * K) * (H * E)) :=
  (CE.eqv [z, K, H, E] (e1 := .mul (.mul (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 2)) (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1))) (.var 3))
      (e2 := .mul (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.var 0) (.var 1))) (.mul (.var 0) (.var 1))) (.mul (.var 2) (.var 3)))
      (fun v => by cering) (fun v => by cering))
theorem sl_one_alg (X : Cx) : Eqv (ofR (R.ofQ 1) * ofR (R.ofQ 1) * ofR (R.ofQ 1) * ofR (R.ofQ 1) * X) X := (CE.eqv [X] (e1 := .mul (.mul (.mul (.mul (.const (1)) (.const (1))) (.const (1))) (.const (1))) (.var 0))
      (e2 := .var 0)
      (fun v => by cering) (fun v => by cering))
theorem sl_nil_alg (c0 K4 E : Cx) : Eqv ((ofR (R.ofQ 0) + c0) * K4 * E) (c0 * (E * K4)) := (CE.eqv [c0, K4, E] (e1 := .mul (.mul (.add (.const (0)) (.var 0)) (.var 1)) (.var 2))
      (e2 := .mul (.var 0) (.mul (.var 2) (.var 1)))
      (fun v => by cering) (fun v => by cering))
theorem sl_cons_alg (X Xs c0 K4 E : Cx) : Eqv (((X + Xs) + c0) * K4 * E) (X * K4 * E + (Xs + c0) * K4 * E) := (CE.eqv [X, Xs, c0, K4, E] (e1 := .mul (.mul (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4))
      (e2 := .add (.mul (.mul (.var 0) (.var 3)) (.var 4)) (.mul (.mul (.add (.var 1) (.var 2)) (.var 3)) (.var 4)))
      (fun v => by cering) (fun v => by cering))
theorem sl_piece_alg (C A B K4 E : Cx) : Eqv (C * (A + B) * K4 * E) (C * (A * E * K4 + B * E * K4)) := (CE.eqv [C, A, B, K4, E] (e1 := .mul (.mul (.mul (.var 0) (.add (.var 1) (.var 2))) (.var 3)) (.var 4))
      (e2 := .mul (.var 0) (.add (.mul (.mul (.var 1) (.var 4)) (.var 3)) (.mul (.mul (.var 2) (.var 4)) (.var 3))))
      (fun v => by cering) (fun v => by cering))

theorem sl_neg (l : Q) (z : Cx) : Eqv (-spFr l * z) (cIm (R.ofQ (-l)) * z) :=
  CE.eqv [z] (e1 := .mul (.neg (.mul .ci (.const l))) (.var 0)) (e2 := .mul (.mul .ci (.const (-l))) (.var 0))
    (fun v => by cering) (fun v => by cering)

/-- One frequency on the line. -/
theorem sl_piece (l c : Q) (u : R) (z : Cx) (K4 : Cx) :
    Eqv (spX l c z * K4 * eIm u z)
      (ofR (R.ofQ c) * (eIm (u + R.ofQ l) z * K4 + eIm (u + R.ofQ (-l)) z * K4)) := by
  refine eqv_trans (sl_piece_alg _ _ _ _ _) (mul_respects (eqv_refl _) (add_respects
    (mul_respects (sp_shift u (R.ofQ l) z) (eqv_refl _)) (mul_respects ?_ (eqv_refl _))))
  exact eqv_trans (mul_respects (exp_respects (sl_neg l z)) (eqv_refl _)) (sp_shift u (R.ofQ (-l)) z)

theorem sl_comb_pt (c0 : Cx) (u w : R) :
    ∀ L : List (Q × Q), Eqv ((spXs L ⟨w, R.ofQ (mq 1)⟩ + c0) * (rxKK 1 ⟨w, R.ofQ (mq 1)⟩ * rxKK 1 ⟨w, R.ofQ (mq 1)⟩ *
      rxKK 1 ⟨w, R.ofQ (mq 1)⟩ * rxKK 1 ⟨w, R.ofQ (mq 1)⟩) * eIm u ⟨w, R.ofQ (mq 1)⟩) (slComb c0 L u w)
  | [] => sl_nil_alg _ _ _
  | p :: L => eqv_trans (sl_cons_alg _ _ _ _ _) (add_respects (sl_piece p.1 p.2 u _ _) (sl_comb_pt c0 u w L))

/-- **`H(z)e^{iuz} = c₀ φ_u + Σ_j c_j (φ_{u+λ_j} + φ_{u−λ_j})`** on `Im z = 1`. -/
theorem sl_point (S : Spec) (u w : R) : Eqv (spLine S.L u w) (slComb S.c0 S.L u w) := by
  have hzK := kmul_far (sp_line_far w)
  have h1 := sl_zk_alg ⟨w, R.ofQ (mq 1)⟩ (rxKK 1 ⟨w, R.ofQ (mq 1)⟩) (spH S.L ⟨w, R.ofQ (mq 1)⟩) (eIm u ⟨w, R.ofQ (mq 1)⟩)
  have h2 : Eqv (spLine S.L u w) ((⟨w, R.ofQ (mq 1)⟩ * ⟨w, R.ofQ (mq 1)⟩ * ⟨w, R.ofQ (mq 1)⟩ * ⟨w, R.ofQ (mq 1)⟩ *
      spH S.L ⟨w, R.ofQ (mq 1)⟩) * (rxKK 1 ⟨w, R.ofQ (mq 1)⟩ * rxKK 1 ⟨w, R.ofQ (mq 1)⟩ * rxKK 1 ⟨w, R.ofQ (mq 1)⟩ *
      rxKK 1 ⟨w, R.ofQ (mq 1)⟩) * eIm u ⟨w, R.ofQ (mq 1)⟩) :=
    eqv_symm (eqv_trans h1 (eqv_trans (mul_respects (mul_respects (mul_respects (mul_respects hzK hzK) hzK) hzK)
      (eqv_refl _)) (sl_one_alg _)))
  exact eqv_trans h2 (eqv_trans (mul_respects (mul_respects (spec_closed S _) (eqv_refl _)) (eqv_refl _))
    (sl_comb_pt S.c0 u w S.L))

/-! ## Line data -/

theorem sl_abs {u : R} {Bu : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq Bu))) (q : Q) :
    R.Le (R.abs (u + R.ofQ q)) (R.ofQ (mq (Bu + q.num.natAbs))) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hu (R.le_of_eqv_of_le (R.eqv_symm (norm_ofR _)) (spq_bd q)))
    (R.le_of_eqv (mq_add _ _)))

/-- `LocUC` data of the combination. -/
def slComb_loc (c0 : Cx) {u : R} {Bu : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq Bu))) :
    (L : List (Q × Q)) → (ω : Nat → Nat → Nat) ×' LocUC (slComb c0 L u) ω
  | [] => ⟨_, locuc_cmul c0 (lineK4_loc 1 hu hY1).2⟩
  | p :: L => ⟨_, locuc_add (locuc_cmul (ofR (R.ofQ p.2)) (locuc_add (lineK4_loc 1 (sl_abs hu p.1) hY1).2
      (lineK4_loc 1 (sl_abs hu (-p.1)) hY1).2)) (slComb_loc c0 hu L).2⟩

/-- `TDecay` data of the combination. -/
def slComb_dec (c0 : Cx) {u : R} {Bu : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq Bu))) :
    (L : List (Q × Q)) → (K : Nat) ×' TDecay (slComb c0 L u) K
  | [] => ⟨_, decay_cmul c0 (lineK4_tdecay hu hF1 hY1)⟩
  | p :: L => ⟨_, tdecay_add' (decay_cmul (ofR (R.ofQ p.2)) (tdecay_add' (lineK4_tdecay (sl_abs hu p.1) hF1 hY1)
      (lineK4_tdecay (sl_abs hu (-p.1)) hF1 hY1))) (slComb_dec c0 hu L).2⟩

/-! ## The integral -/

/-- A known sign. -/
abbrev Sgn (x : R) : Prop := R.Le (R.ofQ 0) x ∨ R.Le x (R.ofQ 0)

/-- Known signs of `u ± λ_j`. -/
def SgnL (u : R) : List (Q × Q) → Prop
  | [] => True
  | p :: L => Sgn (u + R.ofQ p.1) ∧ Sgn (u + R.ofQ (-p.1)) ∧ SgnL u L

/-- `2π·spCub(m⁻)`. -/
abbrev slJ (m : R) : Cx := ofR (R.ofQ (mq 2) * R.pi * (-(mneg m * mneg m * mneg m) * R.ofQ (invSucc 5)))

/-- `Σ_j c_j (2π spCub((u+λ_j)⁻) + 2π spCub((u−λ_j)⁻))`. -/
def slGs : List (Q × Q) → R → Cx
  | [], _ => ofR (R.ofQ 0)
  | p :: L, u => ofR (R.ofQ p.2) * (slJ (u + R.ofQ p.1) + slJ (u + R.ofQ (-p.1))) + slGs L u

theorem sl_J {m : R} {Bm : Nat} (hm : R.Le (R.abs m) (R.ofQ (mq Bm))) (hs : Sgn m)
    {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (lineK4 1 m (mq 1)) ω) (hD : TDecay (lineK4 1 m (mq 1)) K) :
    Eqv (LInt (lineK4 1 m (mq 1)) hU hD) (slJ m) :=
  eqv_trans (J_val hm hs hU hD) (k4V_real _)

theorem sl_tail_alg (X : Cx) : Eqv (X + ofR (R.ofQ 0)) X :=
  CE.eqv [X] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

theorem sl_add_alg (P G X : Cx) : Eqv (P + (X + G)) (X + (P + G)) :=
  CE.eqv [P, G, X] (e1 := .add (.var 0) (.add (.var 2) (.var 1))) (e2 := .add (.var 2) (.add (.var 0) (.var 1)))
    (fun v => by cering) (fun v => by cering)

/-- **The integral of the combination.** -/
theorem slComb_int (c0 : Cx) {u : R} {Bu : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq Bu))) (s0 : Sgn u) :
    ∀ (L : List (Q × Q)), SgnL u L →
      Eqv (LInt (slComb c0 L u) (slComb_loc c0 hu L).2 (slComb_dec c0 hu L).2) (c0 * slJ u + slGs L u)
  | [], _ => by
    have U := (lineK4_loc 1 hu hY1).2
    have D := lineK4_tdecay hu hF1 hY1
    exact eqv_trans (LInt_cmul c0 U D (slComb_loc c0 hu []).2 (slComb_dec c0 hu []).2)
      (eqv_trans (mul_respects (eqv_refl _) (sl_J hu s0 U D)) (eqv_symm (sl_tail_alg _)))
  | p :: L, ⟨s1, s2, sL⟩ => by
    have U1 := (lineK4_loc 1 (sl_abs hu p.1) hY1).2
    have U2 := (lineK4_loc 1 (sl_abs hu (-p.1)) hY1).2
    have D1 := lineK4_tdecay (sl_abs hu p.1) hF1 hY1
    have D2 := lineK4_tdecay (sl_abs hu (-p.1)) hF1 hY1
    have U12 := locuc_add U1 U2
    have D12 := tdecay_add' D1 D2
    have UP := locuc_cmul (ofR (R.ofQ p.2)) U12
    have DP := decay_cmul (ofR (R.ofQ p.2)) D12
    have a1 := LInt_add' UP DP (slComb_loc c0 hu L).2 (slComb_dec c0 hu L).2 (slComb_loc c0 hu (p :: L)).2
      (slComb_dec c0 hu (p :: L)).2
    have k1 := LInt_cmul (ofR (R.ofQ p.2)) U12 D12 UP DP
    have a2 := LInt_add' U1 D1 U2 D2 U12 D12
    refine eqv_trans a1 (eqv_trans (add_respects (eqv_trans k1 (mul_respects (eqv_refl _) (eqv_trans a2
      (add_respects (sl_J (sl_abs hu p.1) s1 U1 D1) (sl_J (sl_abs hu (-p.1)) s2 U2 D2))))) (slComb_int c0 hu s0 L sL)) ?_)
    exact sl_add_alg _ _ _

/-- **The inverse transform of a spectral weight**: `∫ H(x+i) e^{iu(x+i)} dx = c₀·2π spCub(u⁻) + slGs L u`. -/
theorem spline_ft_gen (S : Spec) {u : R} {Bu : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq Bu))) (s0 : Sgn u) (sL : SgnL u S.L)
    {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (spLine S.L u) ω) (hD : TDecay (spLine S.L u) K) :
    Eqv (LInt (spLine S.L u) hU hD) (S.c0 * slJ u + slGs S.L u) :=
  eqv_trans (LInt_congr hU hD (slComb_loc S.c0 hu S.L).2 (slComb_dec S.c0 hu S.L).2 (sl_point S u))
    (slComb_int S.c0 hu s0 S.L sL)

end Cx

end TDLean.Constructive
