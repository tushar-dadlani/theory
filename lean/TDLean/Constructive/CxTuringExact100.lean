/-
  TDLean.Constructive.CxTuringExact100 -- **the exact zero count at height `100` by Turing's method, and the Riemann
  hypothesis on Turing's whole rectangle** (W699).

  `turing_100` (W698) bounds the zero count of `ξ` on `rW₁₀₀ = [−95/2, 48] × [−50, 50]` (`w = s/2`) by `58`. The
  twenty-nine zeros of `ζ(½ + iγ)` below `100` and their conjugates (W583, `zs100`) are `ZPt` data on the narrow strip
  `[−1/2, 1] × [−50, 50]`; a `ZPt` moves to any larger rectangle (`ZPt.widen`), so on `rW₁₀₀` they are fifty-eight
  pairwise apart zeros and the winding number is `≥ 58` (`Cx.wind_ge`). Hence **the count is exactly `58`**
  (`count_exact_W100`), without the direct winding computation `count_100` of W583. A further zero of `ξ` in `rW₁₀₀`
  off the line would give `≥ 59`, so **every zero of `ξ` in `rW₁₀₀` has `Re w = 1/4`** (`rh_upto_100T`: every zero
  of `ζ` with `|Im s| ≤ 100` and `−95 ≤ Re s ≤ 96` is on the critical line), by the argument of W583 with Turing's
  count in place of `count_100`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTuring100
import TDLean.Constructive.CxRH100

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option linter.style.longLine false
set_option maxRecDepth 20000

/-- **A located zero of a rectangle is a located zero of any larger rectangle.** -/
def ZPt.widen {r r' : Rct} {M M' : Nat} (p : ZPt r M) (hM : M ≤ M') (h1 : Q.Le r'.x1 r.x1) (h2 : Q.Le r.x2 r'.x2)
    (h3 : Q.Le r'.y1 r.y1) (h4 : Q.Le r.y2 r'.y2) : ZPt r' M' :=
  { z := p.z,
    hz := ⟨⟨R.le_trans (R.ofQ_le h1) p.hz.1.1, R.le_trans p.hz.1.2 (R.ofQ_le h2)⟩,
      ⟨R.le_trans (R.ofQ_le h3) p.hz.2.1, R.le_trans p.hz.2.2 (R.ofQ_le h4)⟩⟩,
    px := p.px, py := p.py, E0 := p.E0, δ := p.δ, c' := p.c',
    hpx := Q.le_trans p.hpx (mqw_mono hM), hpy := Q.le_trans p.hpy (mqw_mono hM),
    hx1 := Q.lt_of_le_of_lt h1 p.hx1, hx2 := Q.lt_of_lt_of_le p.hx2 h2,
    hy1 := Q.lt_of_le_of_lt h3 p.hy1, hy2 := Q.lt_of_lt_of_le p.hy2 h4, hδ := p.hδ, hdc := p.hdc }

/-- Turing's whole rectangle `[−95/2, 48] × [−50, 50]` (the box below `rT100`). -/
abbrev rW100 : Rct := rLow rT100 (by decide : Q.Lt 0 rT100.y1)

theorem rW100_bd : rW100.Bd 100 := rLow_bd rT100_bd _

local notation "cT" => cXW 0 (4 ^ 48 - 1) (GLA (100 + 100)) 3

/-- The boundary lower bound of `ξ` on `rW₁₀₀` (`xi_low_wide`, as in `turing_100`). -/
theorem lowW100 : BdLowF rW100 Xi cT :=
  (xi_low_wide rT100_bd (by decide) (by decide) (by decide) (N := 48) (by decide) (by decide)
    (k := 0) (by decide) (by decide) (e := 3) (Nat.le_refl _) zre50 zre100).2.1

/-- `rW₁₀₀` lies in the disc `‖z − 1/4‖ ≤ 391/4`. -/
theorem hinW : ∀ z, rW100.In z → R.Le (norm (z + -ctr (invSucc 3) 0)) (R.ofQ (mq (390 + 1) * invSucc 3)) := fun z hz =>
  R.le_trans (R.add_le_add (abs_le_half_width (c := invSucc 3) (e := ⟨191, 4, by decide⟩)
    (R.le_trans (R.ofQ_le (by decide)) hz.1.1) (R.le_trans hz.1.2 (R.ofQ_le (by decide))))
    (abs_le_half_width (c := 0) (e := 50) (R.le_trans (R.ofQ_le (by decide)) hz.2.1) (R.le_trans hz.2.2 (R.ofQ_le (by decide)))))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide))))

/-- The fifty-eight zeros of W583 as located zeros of `rW₁₀₀`. -/
def zsW (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) (L11 : LZ t52 t535) (L12 : LZ t555 t57) (L13 : LZ t585 t60) (L14 : LZ t605 t615) (L15 : LZ t645 t66) (L16 : LZ t665 t68) (L17 : LZ t69 t705) (L18 : LZ t715 t73) (L19 : LZ t75 t765) (L20 : LZ t77 t78) (L21 : LZ t785 t80) (L22 : LZ t825 t84) (L23 : LZ t845 t855) (L24 : LZ t87 t88) (L25 : LZ t885 t895) (L26 : LZ t92 t935) (L27 : LZ t94 t95) (L28 : LZ t955 t965) (L29 : LZ t98 t995) (i : Nat) : ZPt rW100 100 :=
  (zs100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 i).widen (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **The exact count at height `100` by Turing's method**: the zero count of `ξ` on `[−95/2, 48] × [−50, 50]` is
  `2πi·58` — `≤ 58` by `turing_100`, `≥ 58` by the zeros of W583 (`wind_ge`). -/
theorem count_exact_W100 : Eqv (xiCount rW100_bd cT) (c2pi * ofR (R.ofQ (ofInt 58))) := by
  obtain ⟨N, hN, hle⟩ := turing_100
  obtain ⟨⟨γ1, h11, h12, h10⟩, ⟨γ2, h21, h22, h20⟩, ⟨γ3, h31, h32, h30⟩, ⟨γ4, h41, h42, h40⟩, ⟨γ5, h51, h52, h50⟩,
    ⟨γ6, h61, h62, h60⟩, ⟨γ7, h71, h72, h70⟩, ⟨γ8, h81, h82, h80⟩, ⟨γ9, h91, h92, h90⟩, ⟨γ10, h101, h102, h100⟩⟩ := ten_zeros_50
  obtain ⟨⟨γ11, h111, h112, h110⟩, ⟨γ12, h121, h122, h120⟩, ⟨γ13, h131, h132, h130⟩, ⟨γ14, h141, h142, h140⟩, ⟨γ15, h151, h152, h150⟩, ⟨γ16, h161, h162, h160⟩, ⟨γ17, h171, h172, h170⟩, ⟨γ18, h181, h182, h180⟩, ⟨γ19, h191, h192, h190⟩, ⟨γ20, h201, h202, h200⟩, ⟨γ21, h211, h212, h210⟩, ⟨γ22, h221, h222, h220⟩, ⟨γ23, h231, h232, h230⟩, ⟨γ24, h241, h242, h240⟩, ⟨γ25, h251, h252, h250⟩, ⟨γ26, h261, h262, h260⟩, ⟨γ27, h271, h272, h270⟩, ⟨γ28, h281, h282, h280⟩, ⟨γ29, h291, h292, h290⟩⟩ := zeros_new_100
  obtain ⟨m, hm, hw⟩ := wind_ge rW100_bd (by decide) hinW 58 (xiHolo rW100_bd)
    (xiHolo (bigSq_bd (B0 := 1) (by decide) (by decide) _)) (zsW ⟨γ1, h11, h12, h10⟩ ⟨γ2, h21, h22, h20⟩ ⟨γ3, h31, h32, h30⟩ ⟨γ4, h41, h42, h40⟩ ⟨γ5, h51, h52, h50⟩ ⟨γ6, h61, h62, h60⟩ ⟨γ7, h71, h72, h70⟩ ⟨γ8, h81, h82, h80⟩ ⟨γ9, h91, h92, h90⟩ ⟨γ10, h101, h102, h100⟩ ⟨γ11, h111, h112, h110⟩ ⟨γ12, h121, h122, h120⟩ ⟨γ13, h131, h132, h130⟩ ⟨γ14, h141, h142, h140⟩ ⟨γ15, h151, h152, h150⟩ ⟨γ16, h161, h162, h160⟩ ⟨γ17, h171, h172, h170⟩ ⟨γ18, h181, h182, h180⟩ ⟨γ19, h191, h192, h190⟩ ⟨γ20, h201, h202, h200⟩ ⟨γ21, h211, h212, h210⟩ ⟨γ22, h221, h222, h220⟩ ⟨γ23, h231, h232, h230⟩ ⟨γ24, h241, h242, h240⟩ ⟨γ25, h251, h252, h250⟩ ⟨γ26, h261, h262, h260⟩ ⟨γ27, h271, h272, h270⟩ ⟨γ28, h281, h282, h280⟩ ⟨γ29, h291, h292, h290⟩)
    (h0s100 ⟨γ1, h11, h12, h10⟩ ⟨γ2, h21, h22, h20⟩ ⟨γ3, h31, h32, h30⟩ ⟨γ4, h41, h42, h40⟩ ⟨γ5, h51, h52, h50⟩ ⟨γ6, h61, h62, h60⟩ ⟨γ7, h71, h72, h70⟩ ⟨γ8, h81, h82, h80⟩ ⟨γ9, h91, h92, h90⟩ ⟨γ10, h101, h102, h100⟩ ⟨γ11, h111, h112, h110⟩ ⟨γ12, h121, h122, h120⟩ ⟨γ13, h131, h132, h130⟩ ⟨γ14, h141, h142, h140⟩ ⟨γ15, h151, h152, h150⟩ ⟨γ16, h161, h162, h160⟩ ⟨γ17, h171, h172, h170⟩ ⟨γ18, h181, h182, h180⟩ ⟨γ19, h191, h192, h190⟩ ⟨γ20, h201, h202, h200⟩ ⟨γ21, h211, h212, h210⟩ ⟨γ22, h221, h222, h220⟩ ⟨γ23, h231, h232, h230⟩ ⟨γ24, h241, h242, h240⟩ ⟨γ25, h251, h252, h250⟩ ⟨γ26, h261, h262, h260⟩ ⟨γ27, h271, h272, h270⟩ ⟨γ28, h281, h282, h280⟩ ⟨γ29, h291, h292, h290⟩) (hap100 ⟨γ1, h11, h12, h10⟩ ⟨γ2, h21, h22, h20⟩ ⟨γ3, h31, h32, h30⟩ ⟨γ4, h41, h42, h40⟩ ⟨γ5, h51, h52, h50⟩ ⟨γ6, h61, h62, h60⟩ ⟨γ7, h71, h72, h70⟩ ⟨γ8, h81, h82, h80⟩ ⟨γ9, h91, h92, h90⟩ ⟨γ10, h101, h102, h100⟩ ⟨γ11, h111, h112, h110⟩ ⟨γ12, h121, h122, h120⟩ ⟨γ13, h131, h132, h130⟩ ⟨γ14, h141, h142, h140⟩ ⟨γ15, h151, h152, h150⟩ ⟨γ16, h161, h162, h160⟩ ⟨γ17, h171, h172, h170⟩ ⟨γ18, h181, h182, h180⟩ ⟨γ19, h191, h192, h190⟩ ⟨γ20, h201, h202, h200⟩ ⟨γ21, h211, h212, h210⟩ ⟨γ22, h221, h222, h220⟩ ⟨γ23, h231, h232, h230⟩ ⟨γ24, h241, h242, h240⟩ ⟨γ25, h251, h252, h250⟩ ⟨γ26, h261, h262, h260⟩ ⟨γ27, h271, h272, h270⟩ ⟨γ28, h281, h282, h280⟩ ⟨γ29, h291, h292, h290⟩) lowW100
  have e : Eqv (c2pi * ofR (R.ofQ (ofInt (m : Int)))) (c2pi * ofR (R.ofQ (ofInt N))) := eqv_trans (eqv_symm hw) hN
  have := int_close (R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects e (eqv_refl _)) (sub_self_zero _))))
    (R.ofQ_le (by decide)))
  have hN58 : N = 58 := by omega
  subst hN58
  exact hN

def zsW59 (zs : Nat → ZPt rW100 100) (p : ZPt rW100 100) (i : Nat) : ZPt rW100 100 := if i = 58 then p else zs i

theorem zsW59_last (zs : Nat → ZPt rW100 100) (p : ZPt rW100 100) : zsW59 zs p 58 = p := by simp [zsW59]
theorem zsW59_lt (zs : Nat → ZPt rW100 100) (p : ZPt rW100 100) {i : Nat} (h : i < 58) : zsW59 zs p i = zs i := by
  simp [zsW59, Nat.ne_of_lt h]

theorem no_extra_zeroW (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) (L11 : LZ t52 t535) (L12 : LZ t555 t57) (L13 : LZ t585 t60) (L14 : LZ t605 t615) (L15 : LZ t645 t66) (L16 : LZ t665 t68) (L17 : LZ t69 t705) (L18 : LZ t715 t73) (L19 : LZ t75 t765) (L20 : LZ t77 t78) (L21 : LZ t785 t80) (L22 : LZ t825 t84) (L23 : LZ t845 t855) (L24 : LZ t87 t88) (L25 : LZ t885 t895) (L26 : LZ t92 t935) (L27 : LZ t94 t95) (L28 : LZ t955 t965) (L29 : LZ t98 t995) {w : Cx} (hw : rW100.In w) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) {A' : Nat}
    (hre : R.Le (R.ofQ (invSucc A')) (R.abs (w.re + -R.ofQ (invSucc 3)))) : False := by
  have hmar := margin_sides (xiHolo rW100_bd) lowW100 hw h0
  have h0s : ∀ i, i < 59 → Eqv (Xi (zsW59 (zsW L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29) (ZPt.ofMargin rW100_bd hw hmar) i).z) (ofR (R.ofQ 0)) := by
    intro i hi
    by_cases h : i = 58
    · subst h; rw [zsW59_last]; exact h0
    · rw [zsW59_lt _ _ (by omega)]; exact h0s100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 i (by omega)
  have hre' : ∀ j, j < 58 → R.Le (R.ofQ (invSucc (A' + 3))) (norm (w + -(zsW L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 j).z)) := fun j hj => by
    have e : (zsW L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 j).z.re = R.ofQ (invSucc 3) := re100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 j hj
    refine R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (R.le_trans hre
      (R.le_trans ?_ (abs_re_le (w + -(zsW L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 j).z))))
    show R.Le (R.abs (w.re + -R.ofQ (invSucc 3))) (R.abs (w.re + -(zsW L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 j).z.re))
    rw [e]; exact R.le_refl _
  have hap : ∀ i j, i < 59 → j < 59 → i ≠ j →
      R.Le (R.ofQ (invSucc (A' + 3))) (norm ((zsW59 (zsW L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29) (ZPt.ofMargin rW100_bd hw hmar) i).z +
        -(zsW59 (zsW L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29) (ZPt.ofMargin rW100_bd hw hmar) j).z)) := by
    intro i j hi hj hij
    by_cases h1 : i = 58
    · subst h1; rw [zsW59_last, zsW59_lt _ _ (by omega)]; exact hre' j (by omega)
    · by_cases h2 : j = 58
      · subst h2; rw [zsW59_last, zsW59_lt _ _ (by omega)]
        exact R.le_of_le_of_eqv (hre' i (by omega)) (norm_sub_comm _ _)
      · rw [zsW59_lt _ _ (by omega), zsW59_lt _ _ (by omega)]
        exact R.le_trans (R.ofQ_le (invSucc_anti (by omega))) (hap100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 i j (by omega) (by omega) hij)
  have hB : HoloR (bigSq (invSucc 3) 0 (4 * pw32 59 390 - 1)) Xi Xid := xiHolo (bigSq_bd (B0 := 1) (by decide) (by decide) _)
  obtain ⟨m, hm, hwind⟩ := wind_ge rW100_bd (by decide) hinW 59 (xiHolo rW100_bd) hB _ h0s hap lowW100
  have e : Eqv (c2pi * ofR (R.ofQ (ofInt (m : Int)))) (c2pi * ofR (R.ofQ (ofInt 58))) := eqv_trans (eqv_symm hwind) count_exact_W100
  have := int_close (R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects e (eqv_refl _)) (sub_self_zero _))))
    (R.ofQ_le (by decide)))
  omega


/-! ## The theorem -/

/-- **The Riemann hypothesis on Turing's rectangle**: every zero `w` of `ξ` in `[−95/2, 48] × [−50, 50]`
  (`s = 2w`: `−95 ≤ Re s ≤ 96`, `|Im s| ≤ 100`) has `Re w = 1/4`, by Turing's count (`count_exact_W100`). -/
theorem rh_upto_100T {w : Cx} (hw : rW100.In w) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) : R.Eqv w.re (R.ofQ (invSucc 3)) := by
  obtain ⟨⟨γ1, h11, h12, h10⟩, ⟨γ2, h21, h22, h20⟩, ⟨γ3, h31, h32, h30⟩, ⟨γ4, h41, h42, h40⟩, ⟨γ5, h51, h52, h50⟩,
    ⟨γ6, h61, h62, h60⟩, ⟨γ7, h71, h72, h70⟩, ⟨γ8, h81, h82, h80⟩, ⟨γ9, h91, h92, h90⟩, ⟨γ10, h101, h102, h100⟩⟩ := ten_zeros_50
  obtain ⟨⟨γ11, h111, h112, h110⟩, ⟨γ12, h121, h122, h120⟩, ⟨γ13, h131, h132, h130⟩, ⟨γ14, h141, h142, h140⟩, ⟨γ15, h151, h152, h150⟩, ⟨γ16, h161, h162, h160⟩, ⟨γ17, h171, h172, h170⟩, ⟨γ18, h181, h182, h180⟩, ⟨γ19, h191, h192, h190⟩, ⟨γ20, h201, h202, h200⟩, ⟨γ21, h211, h212, h210⟩, ⟨γ22, h221, h222, h220⟩, ⟨γ23, h231, h232, h230⟩, ⟨γ24, h241, h242, h240⟩, ⟨γ25, h251, h252, h250⟩, ⟨γ26, h261, h262, h260⟩, ⟨γ27, h271, h272, h270⟩, ⟨γ28, h281, h282, h280⟩, ⟨γ29, h291, h292, h290⟩⟩ := zeros_new_100
  refine R.eqv_of_abs_sub_le_zero (R.le_of_le_add_small (c := 1) (Y := R.ofQ 0) fun k => ?_)
  have hq := abs_seq_le w.re (4 * k + 3)
  have eq1 : R.Eqv (R.abs (R.ofQ (w.re.seq (4 * k + 3)) + -R.ofQ (invSucc 3))) (R.ofQ (Q.abs (w.re.seq (4 * k + 3) + -invSucc 3))) :=
    R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq _)) R.ofQ_add)) (R.abs_ofQ_eqv _)
  cases (inferInstance : Decidable (Q.Le (Q.abs (w.re.seq (4 * k + 3) + -invSucc 3)) (invSucc (2 * k + 1)))) with
  | isTrue h =>
    refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [w.re, R.ofQ (w.re.seq (4 * k + 3)), R.ofQ (invSucc 3)]
      (e1 := .add (.var 0) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) fun v => by qringc)))
      (R.le_trans (R.abs_add_le _ _) ?_)
    refine R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) hq) (R.le_of_eqv_of_le eq1 (R.ofQ_le h))) ?_
    exact R.le_of_le_of_eqv (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (q_rou k))) (R.eqv_trans (R.ofQ_eqv (q_small_one k)) (R.eqv_symm R.ofQ_add))
  | isFalse h =>
    exfalso
    have hlt := Q.lt_of_not_le h
    have T : R.Le (R.ofQ (Q.abs (w.re.seq (4 * k + 3) + -invSucc 3)))
        (R.abs (R.ofQ (w.re.seq (4 * k + 3)) + -w.re) + R.abs (w.re + -R.ofQ (invSucc 3))) :=
      R.le_trans (R.le_of_eqv (R.eqv_symm eq1)) (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [w.re, R.ofQ (w.re.seq (4 * k + 3)), R.ofQ (invSucc 3)]
        (e1 := .add (.var 1) (.neg (.var 2))) (e2 := .add (.add (.var 1) (.neg (.var 0))) (.add (.var 0) (.neg (.var 2)))) fun v => by qringc)))
        (R.abs_add_le _ _))
    refine no_extra_zeroW ⟨γ1, h11, h12, h10⟩ ⟨γ2, h21, h22, h20⟩ ⟨γ3, h31, h32, h30⟩ ⟨γ4, h41, h42, h40⟩ ⟨γ5, h51, h52, h50⟩ ⟨γ6, h61, h62, h60⟩ ⟨γ7, h71, h72, h70⟩ ⟨γ8, h81, h82, h80⟩ ⟨γ9, h91, h92, h90⟩ ⟨γ10, h101, h102, h100⟩ ⟨γ11, h111, h112, h110⟩ ⟨γ12, h121, h122, h120⟩ ⟨γ13, h131, h132, h130⟩ ⟨γ14, h141, h142, h140⟩ ⟨γ15, h151, h152, h150⟩ ⟨γ16, h161, h162, h160⟩ ⟨γ17, h171, h172, h170⟩ ⟨γ18, h181, h182, h180⟩ ⟨γ19, h191, h192, h190⟩ ⟨γ20, h201, h202, h200⟩ ⟨γ21, h211, h212, h210⟩ ⟨γ22, h221, h222, h220⟩ ⟨γ23, h231, h232, h230⟩ ⟨γ24, h241, h242, h240⟩ ⟨γ25, h251, h252, h250⟩ ⟨γ26, h261, h262, h260⟩ ⟨γ27, h271, h272, h270⟩ ⟨γ28, h281, h282, h280⟩ ⟨γ29, h291, h292, h290⟩ hw h0 (A' := 4 * k + 3) ?_
    refine R.le_of_add_le_add_r (Y := R.ofQ (invSucc (4 * k + 3))) ?_
    refine R.le_trans (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (q_two_quarter k)))) ?_
    refine R.le_trans (R.ofQ_le (Q.le_of_lt hlt)) (R.le_trans T ?_)
    exact R.le_of_le_of_eqv (R.add_le_add hq (R.le_refl _)) (R.add_commW _ _)

end Cx

end TDLean.Constructive
