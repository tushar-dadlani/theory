/-
  TDLean.Constructive.CxXiSide -- **a whole horizontal side of the right half, piece by piece**.

  The pieces `[(xᵢ − d)/2, (xᵢ + d)/2]`, `i ≤ m`, tile `[1/4, x₂]` (`Cx.tp`, `Cx.tp_succ`). With `L` taken along the
  side clamped to `[1/4, x₂]` (`Cx.Lc`, defined at every point), each piece gives
  `|Im(∫ ξ'/ξ − ΔL)| ≤ (L₀ + 2)π` (`Cx.piece_step`, from `Cx.xi_piece` and `Cx.zW_im`), and by induction
  **`|Im(∫_{1/4}^{x₂} ξ'/ξ − (L(x₂) − L(1/4)))| ≤ (m + 1)(L₀ + 2)π`** (`Cx.side_sum`, `Cx.side_im`): along each
  horizontal side the change of argument of `ξ` is that of `L` (Stirling, `π^{−s/2}`, `s(s−1)`) up to
  `O(log T)` per piece.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiPiece
import TDLean.Core.Ring

namespace TDLean.Constructive

-- (core `push_cast` on the piece centres needs a deeper recursion limit than with Mathlib)
set_option maxRecDepth 8192

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem pc_alg (Z A B : Cx) : Eqv ((Z + (A + -B)) + -(A + -B)) Z :=
  ⟨RE.eqv [Z.re, Z.im, A.re, A.im, B.re, B.im]
    (e1 := (.add (.add (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.add (.var 2) (.neg (.var 4))))))
    (e2 := (.var 0)) fun v => by qringc,
  RE.eqv [Z.re, Z.im, A.re, A.im, B.re, B.im]
    (e1 := (.add (.add (.var 1) (.add (.var 3) (.neg (.var 5)))) (.neg (.add (.var 3) (.neg (.var 5))))))
    (e2 := (.var 1)) fun v => by qringc⟩

theorem ss_alg (A B L0 L1 L2 : Cx) : Eqv ((A + B) + -(L2 + -L0)) ((A + -(L1 + -L0)) + (B + -(L2 + -L1))) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, L2.re, L2.im, L0.re, L0.im, L1.re, L1.im]
    (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 4) (.neg (.var 6))))))
    (e2 := (.add (.add (.var 0) (.neg (.add (.var 8) (.neg (.var 6))))) (.add (.var 2) (.neg (.add (.var 4) (.neg (.var 8))))))) fun v => by qringc,
  RE.eqv [A.re, A.im, B.re, B.im, L2.re, L2.im, L0.re, L0.im, L1.re, L1.im]
    (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.add (.var 5) (.neg (.var 7))))))
    (e2 := (.add (.add (.var 1) (.neg (.add (.var 9) (.neg (.var 7))))) (.add (.var 3) (.neg (.add (.var 5) (.neg (.var 9))))))) fun v => by qringc⟩

theorem LD_respects {e S : Nat} {z z' : Cx} (h : Eqv z z') (hz : LD e S z) : LD e S z' :=
  ⟨R.le_trans hz.1 (R.le_of_eqv h.1), R.le_of_eqv_of_le (norm_respects (eqv_symm h)) hz.2⟩

theorem xi_ok {i m ST : Nat} (hi : i ≤ m) (h : 2 * m + 1 + 128 ≤ 256 * ST) : 2 * i + 1 + 128 ≤ 256 * ST := by omega

/-- The piece starts `tᵢ = (xᵢ − d)/2 = 1/4 + i/256`. -/
abbrev tp (i : Nat) : Q := pa (xc i)

theorem tp_succ (i : Nat) : Q.Eqv (pb (xc i)) (tp (i + 1)) := by
  unfold tp pa pb xc pd Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; first | iring | (push_cast; iring)

theorem tp_zero : Q.Eqv (tp 0) (invSucc 3) := by
  unfold tp pa xc pd Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; decide

theorem tp_lt (i : Nat) : Q.Lt (tp i) (tp (i + 1)) := by
  unfold tp pa xc pd Q.Lt mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; omega

theorem tp_ge (i : Nat) : Q.Le (invSucc 3) (tp i) := by
  unfold tp pa xc pd Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; omega

theorem tp_le {i j : Nat} (h : i ≤ j) : Q.Le (tp i) (tp j) := by
  unfold tp pa xc pd Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]
  have : (i : Int) ≤ j := Int.ofNat_le.mpr h
  omega

section Side
variable {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {cξ E' : Nat} (hE : 2 * (2 * cξ + 1) + 1 ≤ E')
  {y : Q} (hy1 : Q.Le r.y1 y) (hy2 : Q.Le y r.y2)
  (hlow : ∀ t, R.Le (R.ofQ (invSucc cξ)) (norm (Xi (hp y r.x1 r.x2 t))))
  (h14 : Q.Le r.x1 (invSucc 3))
  {j S k e' S' : Nat} {u ub : Cx} (hu : Eqv (ub * u) (ofR (R.ofQ 1))) (hU : R.Le (norm u) (R.ofQ (mq 1)))
  (hS1 : 1 ≤ S) (hS1' : 1 ≤ S')
  (hFDc : ∀ t : R, FD (2 * j + 1) S k (hp y (invSucc 3) r.x2 t))
  (hLDc : ∀ t : R, LD e' S' (u * (hp y (invSucc 3) r.x2 t + -hf)))
  (hZc : ∀ t : R, R.Le (R.ofQ (mq Z0)) (norm (hp y (invSucc 3) r.x2 t)))
  {ST : Nat} (hT : Q.Le (mq 2) (y + y) ∨ Q.Le (mq 2) (-(y + y))) (hTS : Q.Le (Q.abs (y + y)) (mq ST))
  {m : Nat} (hmST : 2 * m + 1 + 128 ≤ 256 * ST) (hend : Q.Eqv (tp (m + 1)) r.x2)
  {c : Nat} (hlowZ : ∀ (i : Nat) (hi : i ≤ m) (t : R), R.Le (R.ofQ (invSucc c))
    (norm (pzT hT hTS (xc_ok2 (xi_ok hi hmST)).1 (xc_ok2 (xi_ok hi hmST)).2 (hp (y + y) (xc i + -pd 15) (xc i + pd 15) t))))

/-- **`L` along the side, clamped to `[1/4, x₂]`.** -/
abbrev Lc (t : R) : Cx := Lxi u (hp y (invSucc 3) r.x2 t) ⟨(hFDc t).1, (hFDc t).2.1⟩ (hLDc t) (hZc t)

include hM hend in
theorem tp_abs {i : Nat} (hi : i ≤ m + 1) : Q.Le (Q.abs (tp i)) (mq M) :=
  abs_le_of_01 (Q.le_trans (invSucc_nonneg 3) (tp_ge i))
    (Q.le_trans (Q.le_trans (tp_le hi) (le_of_eqv'' hend)) (Q.le_trans (Q.le_abs_self _) hM.x2))

include h14 in
theorem pt_eqv {s : Q} (h1 : Q.Le (invSucc 3) s) (h2 : Q.Le s r.x2) :
    Eqv (hp y (invSucc 3) r.x2 (R.ofQ s)) (hp y r.x1 r.x2 (R.ofQ s)) :=
  ⟨R.eqv_trans (clamp_self h1 h2) (R.eqv_symm (clamp_self (Q.le_trans h14 h1) h2)), R.eqv_refl _⟩

include hM1 hE hlow h14 hu hU hS1 hS1' hT hTS hmST hend hlowZ in
/-- **One piece of the side**: `|Im(∫ ξ'/ξ − ΔL)| ≤ (L₀ + 2)π`. -/
theorem piece_step {i : Nat} (hi : i ≤ m) :
    R.Le (R.abs (intI (fun t => wF Xi Xid (E' + 1) (hp y r.x1 r.x2 t)) (hp_uci ((xiHolo hM).ucs (E' + 1)).2 hy1 hy2 M)
      (tp_abs hM hend (Nat.le_succ_of_le hi)) (tp_abs hM hend (Nat.succ_le_succ hi)) +
      -(Lc hFDc hLDc hZc (R.ofQ (tp (i + 1))) + -Lc hFDc hLDc hZc (R.ofQ (tp i)))).im)
      (R.ofQ (mq (zLg 15 (zN02 ST) c + 2)) * (R.piHalf + R.piHalf)) := by
  have hx1i := (xc_ok2 (xi_ok hi hmST)).1
  have hx2i := (xc_ok2 (xi_ok hi hmST)).2
  have ha : Q.Le (Q.abs (pa (xc i))) (mq M) := tp_abs hM hend (Nat.le_succ_of_le hi)
  have hb : Q.Le (Q.abs (pb (xc i))) (mq M) :=
    Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm (tp_succ i))) (tp_abs hM hend (Nat.succ_le_succ hi))
  have hxa : Q.Le r.x1 (pa (xc i)) := Q.le_trans h14 (tp_ge i)
  have hxb : Q.Le (pb (xc i)) r.x2 :=
    Q.le_trans (le_of_eqv'' (tp_succ i)) (Q.le_trans (tp_le (Nat.succ_le_succ hi)) (le_of_eqv'' hend))
  have hpb4 : Q.Le (invSucc 3) (pb (xc i)) := Q.le_trans (tp_ge (i + 1)) (le_of_eqv' (tp_succ i))
  have hpa2 : Q.Le (pa (xc i)) r.x2 := Q.le_trans (Q.le_of_lt (pa_lt_pb (xc i))) hxb
  have P := xi_piece hT hTS hx1i hx2i (hlowZ i hi) hM hM1 hE hy1 hy2 hlow hxa hxb ha hb hu hU hS1 hS1'
    (fun s h1 h2 => FD_respects (pt_eqv h14 (Q.le_trans (tp_ge i) h1) (Q.le_trans h2 hxb)) (hFDc _))
    (fun s h1 h2 => LD_respects (mul_respects (eqv_refl _) (add_respects (pt_eqv h14 (Q.le_trans (tp_ge i) h1)
      (Q.le_trans h2 hxb)) (eqv_refl _))) (hLDc _))
    (fun s h1 h2 => R.le_trans (hZc _) (R.le_of_eqv (norm_respects (pt_eqv h14 (Q.le_trans (tp_ge i) h1) (Q.le_trans h2 hxb)))))
  have I := zW_im hT hTS hx1i hx2i (hlowZ i hi) ha hb
  have hge : ∀ x y', R.Eqv x y' → Eqv (wF Xi Xid (E' + 1) (hp y r.x1 r.x2 x)) (wF Xi Xid (E' + 1) (hp y r.x1 r.x2 y')) :=
    fun _ _ e => wXi_respects _ (hp_resp _ _ _ e)
  have E1 := intI_endpoints (hp_uci ((xiHolo hM).ucs (E' + 1)).2 hy1 hy2 M) (hp_uci ((xiHolo hM).ucs (E' + 1)).2 hy1 hy2 M)
    hge (Q.eqv_refl (tp i)) (Q.eqv_symm (tp_succ i)) (tp_abs hM hend (Nat.le_succ_of_le hi))
    (tp_abs hM hend (Nat.succ_le_succ hi)) ha hb
  have FB := FD_respects (pt_eqv h14 hpb4 hxb) (hFDc (R.ofQ (pb (xc i))))
  have FA := FD_respects (pt_eqv h14 (tp_ge i) hpa2) (hFDc (R.ofQ (pa (xc i))))
  have LB := Lxi_respects (u := u) (eqv_trans (eqv_symm (pt_eqv h14 hpb4 hxb)) (hp_respects _ _ _ (R.ofQ_eqv (tp_succ i))))
    ⟨FB.1, FB.2.1⟩ ⟨(hFDc (R.ofQ (tp (i + 1)))).1, (hFDc (R.ofQ (tp (i + 1)))).2.1⟩
    (LD_respects (mul_respects (eqv_refl _) (add_respects (pt_eqv h14 hpb4 hxb) (eqv_refl _))) (hLDc _)) (hLDc _)
    (R.le_trans (hZc _) (R.le_of_eqv (norm_respects (pt_eqv h14 hpb4 hxb)))) (hZc _)
  have LA := Lxi_respects (u := u) (eqv_symm (pt_eqv h14 (tp_ge i) hpa2))
    ⟨FA.1, FA.2.1⟩ ⟨(hFDc (R.ofQ (tp i))).1, (hFDc (R.ofQ (tp i))).2.1⟩
    (LD_respects (mul_respects (eqv_refl _) (add_respects (pt_eqv h14 (tp_ge i) hpa2) (eqv_refl _))) (hLDc _)) (hLDc _)
    (R.le_trans (hZc _) (R.le_of_eqv (norm_respects (pt_eqv h14 (tp_ge i) hpa2)))) (hZc _)
  refine R.le_of_eqv_of_le (R.abs_respects (eqv_trans (add_respects (eqv_trans E1 P)
    (neg_respects (add_respects (eqv_symm LB) (neg_respects (eqv_symm LA))))) (pc_alg _ _ _)).2) I

include hM1 hE hlow h14 hu hU hS1 hS1' hT hTS hmST hend hlowZ in
/-- **The pieces summed**: `|Im(∫_{t₀}^{t_{K+1}} ξ'/ξ − ΔL)| ≤ (K+1)(L₀ + 2)π`. -/
theorem side_sum : ∀ (K : Nat) (hK : K ≤ m),
    R.Le (R.abs (intI (fun t => wF Xi Xid (E' + 1) (hp y r.x1 r.x2 t)) (hp_uci ((xiHolo hM).ucs (E' + 1)).2 hy1 hy2 M)
      (tp_abs hM hend (Nat.zero_le _)) (tp_abs hM hend (Nat.succ_le_succ hK)) +
      -(Lc hFDc hLDc hZc (R.ofQ (tp (K + 1))) + -Lc hFDc hLDc hZc (R.ofQ (tp 0)))).im)
      (R.ofQ (mq ((K + 1) * (zLg 15 (zN02 ST) c + 2))) * (R.piHalf + R.piHalf))
  | 0, hK => R.le_trans (piece_step hM hM1 hE hy1 hy2 hlow h14 hu hU hS1 hS1' hFDc hLDc hZc hT hTS hmST hend hlowZ hK)
      (R.le_of_eqv (RE.eqv [R.piHalf + R.piHalf] (e1 := .mul (.const (mq (zLg 15 (zN02 ST) c + 2))) (.var 0))
        (e2 := .mul (.const (mq ((0 + 1) * (zLg 15 (zN02 ST) c + 2)))) (.var 0)) fun v => by
          generalize zLg 15 (zN02 ST) c = B; qringc))
  | K + 1, hK => by
    have ih := side_sum K (Nat.le_of_succ_le hK)
    have st := piece_step hM hM1 hE hy1 hy2 hlow h14 hu hU hS1 hS1' hFDc hLDc hZc hT hTS hmST hend hlowZ hK
    have sp := intI_split (hp_uci ((xiHolo hM).ucs (E' + 1)).2 hy1 hy2 M) (fun _ _ e => wXi_respects _ (hp_resp _ _ _ e))
      (tp_abs hM hend (Nat.zero_le _)) (tp_abs hM hend (Nat.succ_le_succ (Nat.le_of_succ_le hK)))
      (tp_abs hM hend (Nat.succ_le_succ hK)) (Q.lt_of_le_of_lt (tp_le (Nat.zero_le K)) (tp_lt K)) (tp_lt (K + 1))
    refine R.le_trans (R.le_of_eqv (R.abs_respects (eqv_trans (add_respects sp (eqv_refl _)) (ss_alg _ _ _ _ _)).2))
      (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add ih st) (R.le_of_eqv ?_)))
    exact RE.eqv [R.piHalf + R.piHalf] (e1 := .add (.mul (.const (mq ((K + 1) * (zLg 15 (zN02 ST) c + 2)))) (.var 0))
      (.mul (.const (mq (zLg 15 (zN02 ST) c + 2))) (.var 0)))
      (e2 := .mul (.const (mq ((K + 1 + 1) * (zLg 15 (zN02 ST) c + 2)))) (.var 0)) fun v => by
        generalize zLg 15 (zN02 ST) c = B; qringc

include hM1 hE hlow h14 hu hU hS1 hS1' hT hTS hmST hend hlowZ in
/-- **A whole horizontal side**: `|Im(∫_{1/4}^{x₂} ξ'/ξ − (L(x₂) − L(1/4)))| ≤ (m+1)(L₀ + 2)π`. -/
theorem side_im (hc : Q.Le (Q.abs (invSucc 3)) (mq M)) :
    R.Le (R.abs (intI (fun t => wF Xi Xid (E' + 1) (hp y r.x1 r.x2 t)) (hp_uci ((xiHolo hM).ucs (E' + 1)).2 hy1 hy2 M)
      hc hM.x2 + -(Lc hFDc hLDc hZc (R.ofQ r.x2) + -Lc hFDc hLDc hZc (R.ofQ (invSucc 3)))).im)
      (R.ofQ (mq ((m + 1) * (zLg 15 (zN02 ST) c + 2))) * (R.piHalf + R.piHalf)) := by
  have E := intI_endpoints (hp_uci ((xiHolo hM).ucs (E' + 1)).2 hy1 hy2 M) (hp_uci ((xiHolo hM).ucs (E' + 1)).2 hy1 hy2 M)
    (fun _ _ e => wXi_respects _ (hp_resp _ _ _ e)) (Q.eqv_symm tp_zero) (Q.eqv_symm hend) hc hM.x2
    (tp_abs hM hend (Nat.zero_le _)) (tp_abs hM hend (Nat.le_refl _))
  have L1 := Lxi_respects (hp_respects y (invSucc 3) r.x2 (R.ofQ_eqv (Q.eqv_symm hend)))
    ⟨(hFDc (R.ofQ r.x2)).1, (hFDc (R.ofQ r.x2)).2.1⟩ ⟨(hFDc (R.ofQ (tp (m + 1)))).1, (hFDc (R.ofQ (tp (m + 1)))).2.1⟩
    (hLDc _) (hLDc _) (hZc _) (hZc _)
  have L0 := Lxi_respects (hp_respects y (invSucc 3) r.x2 (R.ofQ_eqv (Q.eqv_symm tp_zero)))
    ⟨(hFDc (R.ofQ (invSucc 3))).1, (hFDc (R.ofQ (invSucc 3))).2.1⟩ ⟨(hFDc (R.ofQ (tp 0))).1, (hFDc (R.ofQ (tp 0))).2.1⟩
    (hLDc _) (hLDc _) (hZc _) (hZc _)
  exact R.le_of_eqv_of_le (R.abs_respects (add_respects E (neg_respects (add_respects L1 (neg_respects L0)))).2)
    (side_sum hM hM1 hE hy1 hy2 hlow h14 hu hU hS1 hS1' hFDc hLDc hZc hT hTS hmST hend hlowZ m (Nat.le_refl _))

end Side

/-! ## The clamped side points -/

theorem hpc_norm {r : Rct} {M : Nat} (hM : r.Bd M) {y : Q} (hyM : Q.Le (Q.abs y) (mq M))
    (hc : Q.Le (Q.abs (invSucc 3)) (mq M)) (h4x : Q.Le (invSucc 3) r.x2) (t : R) :
    R.Le (norm (hp y (invSucc 3) r.x2 t)) (R.ofQ (mq (M + M))) := by
  change R.Le (R.abs (R.clampQ (invSucc 3) r.x2 t) + R.abs (R.ofQ y)) _
  exact R.le_trans (R.add_le_add (clamp_abs_le hc hM.x2 h4x t) (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv y)) (R.ofQ_le hyM)))
    (R.le_of_eqv (mq_addR _ _))

theorem hpc_FD {r : Rct} {M : Nat} (hM : r.Bd M) {y : Q} (hyM : Q.Le (Q.abs y) (mq M)) {k : Nat}
    (hk : Q.Le (invSucc k) (Q.abs y)) (hc : Q.Le (Q.abs (invSucc 3)) (mq M)) (h4x : Q.Le (invSucc 3) r.x2) (t : R) :
    FD (2 * 1 + 1) (M + M) k (hp y (invSucc 3) r.x2 t) :=
  ⟨R.clampQ_lo _ _ t, hpc_norm hM hyM hc h4x t, pt_im_le_norm (ptq_half_im (hp_im_eqv y _ _ t)) hk⟩

theorem hpc_LDi {r : Rct} {M : Nat} (hM : r.Bd M) {y : Q} (hyM : Q.Le (Q.abs y) (mq M)) {e : Nat}
    (he : Q.Le (invSucc e) (-y)) (hc : Q.Le (Q.abs (invSucc 3)) (mq M)) (h4x : Q.Le (invSucc 3) r.x2) (t : R) :
    LD e (M + M + 1) (cI * (hp y (invSucc 3) r.x2 t + -hf)) :=
  ⟨R.le_trans (R.ofQ_le he) (R.le_of_eqv (R.eqv_symm (rot_i_re (hp_im_eqv y _ _ t)))),
   rot_norm norm_cI_le1 (hpc_norm hM hyM hc h4x t)⟩

theorem hpc_LDmi {r : Rct} {M : Nat} (hM : r.Bd M) {y : Q} (hyM : Q.Le (Q.abs y) (mq M)) {e : Nat}
    (he : Q.Le (invSucc e) y) (hc : Q.Le (Q.abs (invSucc 3)) (mq M)) (h4x : Q.Le (invSucc 3) r.x2) (t : R) :
    LD e (M + M + 1) (-cI * (hp y (invSucc 3) r.x2 t + -hf)) :=
  ⟨R.le_trans (R.ofQ_le he) (R.le_of_eqv (R.eqv_symm (rot_mi_re (hp_im_eqv y _ _ t)))),
   rot_norm norm_mcI_le1 (hpc_norm hM hyM hc h4x t)⟩

theorem hpc_Z {y a b : Q} (hZ : Q.Le (mq Z0) (Q.abs y)) (t : R) : R.Le (R.ofQ (mq Z0)) (norm (hp y a b t)) :=
  pt_im_le_norm (hp_im_eqv y _ _ t) hZ

end Cx

end TDLean.Constructive
