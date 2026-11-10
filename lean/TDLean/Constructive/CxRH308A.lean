/-
  TDLean.Constructive.CxRH308A -- **the first part of the RH-to-308 assembly** (W739, split so that no Lean process
  passes 5 GB resident): `turing_344`, the 143 zero intervals `azW`/`bzW`/`eW`, the points `zsW3` and their properties, and
  the row test `keyRowW` of the pairwise `1/8` separation, checked in the chunks `CxRH308K0`–`K12`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTuring235
import TDLean.Constructive.CxTheta344
import TDLean.Constructive.CxZeroT344
import TDLean.Constructive.CxFar308
import TDLean.Constructive.CxFar344

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option linter.style.longLine false
set_option maxRecDepth 20000

/-- `rT344` lies in the disc `‖z − (¼ + 163i)‖ ≤ 454/8`. -/
theorem hinT3 : ∀ z, rT344.In z → R.Le (norm (z + -ctr (invSucc 3) (163 : Q))) (R.ofQ (mq (453 + 1) * invSucc 7)) := fun z hz =>
  R.le_trans (R.add_le_add (abs_le_half_width (c := invSucc 3) (e := ⟨191, 4, by decide⟩)
    (R.le_trans (R.ofQ_le (by decide)) hz.1.1) (R.le_trans hz.1.2 (R.ofQ_le (by decide))))
    (abs_le_half_width (c := (163 : Q)) (e := (9 : Q)) (R.le_trans (R.ofQ_le (by decide)) hz.2.1) (R.le_trans hz.2.2 (R.ofQ_le (by decide)))))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide))))

theorem hcT3 : R.Le (norm (ctr (invSucc 3) rT344.y2)) (R.ofQ (mq 173)) :=
  R.le_trans (R.add_le_add (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.le_of_eqv (R.abs_ofQ_eqv _)))
    (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (by decide)))

/-- **Turing's method at heights `308` and `344`**: the zero count of `ξ` on `[−95/2, 48] × [−154, 154]` is at most
  `286`. -/
theorem turing_344 : ∃ N : Int, Eqv (xiCount (rLow_bd rT344_bd (by decide : Q.Lt 0 rT344.y1))
    (cXW 0 (4 ^ 48 - 1) (GLA (173 + 173)) 3)) (c2pi * ofR (R.ofQ (ofInt N))) ∧ N ≤ 286 := by
  obtain ⟨Ls⟩ := lzsT3
  have hlow := (xi_low_wide rT344_bd (by decide) (by decide) (by decide) (N := 48) (by decide) (by decide)
    (k := 0) (by decide) (by decide) (e := 3) (Nat.le_refl _) zre154 zre172).1
  obtain ⟨nt, hnz⟩ := hnz_of rT344_bd (by decide) hlow (B0 := 163) (by decide) (by decide) hinT3
  refine turing_certify_wideF hh1_308 hhH_308 (zseg_low_of hh1_308 hhH_308 zseg308) side308
    hh1_344 hhH_344 (zseg_low_of hh1_344 hhH_344 zseg344) side344
    rT344_bd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (k := 0) (by decide) (by decide) (Nx := 48) (e := 3) (by decide) (by decide) (by decide) (Nat.le_refl _) zre154 zre172
    (by decide) (by decide) (by decide) (n := 94) (by decide) (by decide) (Ba := 1) (Bb := 173) (by decide) (by decide) hcT3
    (K := 48) (by decide) (by decide) (kG := 0) (eG := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Bb2 := 96) (by decide) (by decide) (far308 (by decide) (by decide)) (far344 (by decide) (by decide))
    (by decide) (by decide) (B0 := 163) (by decide) (by decide) hinT3 22 (bigSq_bd (B0 := 163) (by decide) (by decide) _)
    (zsT3 Ls) (h0sT3 Ls) (A := 7) (hapT3 Ls) hnz 286 ?_
  refine crit_closeG (d := (18 : Q)) (u := ofInt (286 + 1) * ((18 : Q) * (qpiL + qpiL))) (by decide) (by decide) (by decide)
    (RE.eqv [] (e1 := .add (.const rT344.y2) (.neg (.const rT344.y1))) (e2 := .const (18 : Q)) fun _ => by
      simp only [RE.ev]; decide)
    (R.le_of_eqv (ofQ_mulE _ _)) (abs_self_sub rT344.y2)
    (R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const rT344.y1) (.neg (.const rT344.y2))) (e2 := .const ⟨-18, 1, by decide⟩)
      fun _ => by simp only [RE.ev]; decide)) (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (by decide))))
    (by decide) (theta344 rT344_bd (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl)
    piHalf_le_cert pi_ge_cert (sumHT3_lo Ls) (by decide +kernel) (Q.le_refl _)

/-! ## The 286 zeros below `308` -/

/-- Turing's whole rectangle `[−95/2, 48] × [−154, 154]` (the box below `rT344`). -/
abbrev rW308 : Rct := rLow rT344 (by decide : Q.Lt 0 rT344.y1)

theorem rW308_bd : rW308.Bd 173 := rLow_bd rT344_bd _

local notation "cT3" => cXW 0 (4 ^ 48 - 1) (GLA (173 + 173)) 3

/-- The boundary lower bound of `ξ` on `rW₃₀₈` (`xi_low_wide`, as in `turing_344`). -/
theorem lowW308 : BdLowF rW308 Xi cT3 :=
  (xi_low_wide rT344_bd (by decide) (by decide) (by decide) (N := 48) (by decide) (by decide)
    (k := 0) (by decide) (by decide) (e := 3) (Nat.le_refl _) zre154 zre172).2.1

/-- `rW₃₀₈` lies in the disc `‖z − 1/4‖ ≤ 807/4`. -/
theorem hinW3 : ∀ z, rW308.In z → R.Le (norm (z + -ctr (invSucc 3) 0)) (R.ofQ (mq (806 + 1) * invSucc 3)) := fun z hz =>
  R.le_trans (R.add_le_add (abs_le_half_width (c := invSucc 3) (e := ⟨191, 4, by decide⟩)
    (R.le_trans (R.ofQ_le (by decide)) hz.1.1) (R.le_trans hz.1.2 (R.ofQ_le (by decide))))
    (abs_le_half_width (c := 0) (e := 154) (R.le_trans (R.ofQ_le (by decide)) hz.2.1) (R.le_trans hz.2.2 (R.ofQ_le (by decide)))))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide))))

/-- The left ends of the 143 intervals below `308` (in `t`). -/
def azW : Nat → Q
  | 0 => t14
  | 1 => t21
  | 2 => t25
  | 3 => t30
  | 4 => t32
  | 5 => t37
  | 6 => t40
  | 7 => t43
  | 8 => t47
  | 9 => t49
  | 10 => t52
  | 11 => t555
  | 12 => t585
  | 13 => t605
  | 14 => t645
  | 15 => t665
  | 16 => t69
  | 17 => t715
  | 18 => t75
  | 19 => t77
  | 20 => t785
  | 21 => t825
  | 22 => t845
  | 23 => t87
  | 24 => t885
  | 25 => t92
  | 26 => t94
  | 27 => t955
  | 28 => t98
  | 29 => t101
  | 30 => t1035
  | 31 => t10525
  | 32 => t107
  | 33 => t11075
  | 34 => t11175
  | 35 => t114
  | 36 => t116
  | 37 => t1185
  | 38 => t121
  | 39 => t12275
  | 40 => t124
  | 41 => t12725
  | 42 => t1295
  | 43 => t131
  | 44 => t13325
  | 45 => t1345
  | 46 => t138
  | 47 => t1395
  | 48 => t141
  | 49 => t143
  | 50 => t14575
  | 51 => t147
  | 52 => t14975
  | 53 => t15075
  | 54 => t15275
  | 55 => t156
  | 56 => t1575
  | 57 => t1585
  | 58 => t161
  | 59 => t163
  | 60 => t1655
  | 61 => t167
  | 62 => t16875
  | 63 => t16975
  | 64 => t173
  | 65 => t1745
  | 66 => t176
  | 67 => t178
  | 68 => t1795
  | 69 => t182
  | 70 => t1845
  | 71 => t1855
  | 72 => t187
  | 73 => t18925
  | 74 => t19175
  | 75 => t19275
  | 76 => t195
  | 77 => t1965
  | 78 => t19775
  | 79 => t201
  | 80 => t20225
  | 81 => t204
  | 82 => t20525
  | 83 => t20775
  | 84 => t2095
  | 85 => t2115
  | 86 => t21325
  | 87 => t21425
  | 88 => t216
  | 89 => t219
  | 90 => t2205
  | 91 => t22125
  | 92 => t22375
  | 93 => t22475
  | 94 => t22725
  | 95 => t22925
  | 96 => t231
  | 97 => t23175
  | 98 => t2335
  | 99 => tCxRSH23625
  | 100 => tCxRSH2375
  | 101 => tCxRSH2395
  | 102 => tCxRSH241
  | 103 => tCxRSH24275
  | 104 => tCxRSH244
  | 105 => tCxRSH247
  | 106 => tCxRSH248
  | 107 => tCxRSH2495
  | 108 => tCxRSH25075
  | 109 => tCxRSH253
  | 110 => tCxRSH25525
  | 111 => tCxRSH25625
  | 112 => tCxRSH2585
  | 113 => tCxRSH25975
  | 114 => tCxRSH26075
  | 115 => tCxRSH2635
  | 116 => tCxRSH2655
  | 117 => tCxRSH2665
  | 118 => tCxRSH26775
  | 119 => tCxRSH26975
  | 120 => tCxRSH27125
  | 121 => tCxRSH27325
  | 122 => tCxRSH2755
  | 123 => tCxRSH27625
  | 124 => tCxRSH278
  | 125 => tCxRSH279
  | 126 => tCxRSH28225
  | 127 => tCxRSH283
  | 128 => tCxRSH28475
  | 129 => tCxRSH2865
  | 130 => tCxRSH28775
  | 131 => tCxRSH2895
  | 132 => tCxRSH29175
  | 133 => tCxRSH2935
  | 134 => tCxRSH29475
  | 135 => tCxRSH2955
  | 136 => tCxRSH29775
  | 137 => tCxRSH29975
  | 138 => tCxRSH3015
  | 139 => tCxRSH3025
  | 140 => tCxRSH30475
  | 141 => tCxRSH3055
  | 142 => tCxRSH307
  | _ => 0

/-- The right ends. -/
def bzW : Nat → Q
  | 0 => t15
  | 1 => t22
  | 2 => t26
  | 3 => t31
  | 4 => t33
  | 5 => t38
  | 6 => t41
  | 7 => t44
  | 8 => t485
  | 9 => t50
  | 10 => t535
  | 11 => t57
  | 12 => t60
  | 13 => t615
  | 14 => t66
  | 15 => t68
  | 16 => t705
  | 17 => t73
  | 18 => t765
  | 19 => t78
  | 20 => t80
  | 21 => t84
  | 22 => t855
  | 23 => t88
  | 24 => t895
  | 25 => t935
  | 26 => t95
  | 27 => t965
  | 28 => t995
  | 29 => t1015
  | 30 => t104
  | 31 => t10575
  | 32 => t1075
  | 33 => t11125
  | 34 => t11225
  | 35 => t1145
  | 36 => t1165
  | 37 => t119
  | 38 => t1215
  | 39 => t12325
  | 40 => t1245
  | 41 => t12775
  | 42 => t130
  | 43 => t1315
  | 44 => t13375
  | 45 => t135
  | 46 => t1385
  | 47 => t140
  | 48 => t1415
  | 49 => t1435
  | 50 => t14625
  | 51 => t1475
  | 52 => t15025
  | 53 => t15125
  | 54 => t15325
  | 55 => t1565
  | 56 => t158
  | 57 => t159
  | 58 => t1615
  | 59 => t1635
  | 60 => t166
  | 61 => t1675
  | 62 => t16925
  | 63 => t17025
  | 64 => t1735
  | 65 => t175
  | 66 => t1765
  | 67 => t1785
  | 68 => t180
  | 69 => t1825
  | 70 => t185
  | 71 => t186
  | 72 => t1875
  | 73 => t18975
  | 74 => t19225
  | 75 => t1935
  | 76 => t19575
  | 77 => t19725
  | 78 => t19825
  | 79 => t2015
  | 80 => t20275
  | 81 => t2045
  | 82 => t2055
  | 83 => t208
  | 84 => t20975
  | 85 => t21175
  | 86 => t2135
  | 87 => t21475
  | 88 => t21625
  | 89 => t21925
  | 90 => t221
  | 91 => t22175
  | 92 => t22425
  | 93 => t22525
  | 94 => t2275
  | 95 => t2295
  | 96 => t2315
  | 97 => t23225
  | 98 => t23375
  | 99 => tCxRSH23675
  | 100 => tCxRSH238
  | 101 => tCxRSH23975
  | 102 => tCxRSH24125
  | 103 => tCxRSH243
  | 104 => tCxRSH24425
  | 105 => tCxRSH24725
  | 106 => tCxRSH24825
  | 107 => tCxRSH24975
  | 108 => tCxRSH25125
  | 109 => tCxRSH25325
  | 110 => tCxRSH2555
  | 111 => tCxRSH2565
  | 112 => tCxRSH25875
  | 113 => tCxRSH260
  | 114 => tCxRSH261
  | 115 => tCxRSH26375
  | 116 => tCxRSH26575
  | 117 => tCxRSH26675
  | 118 => tCxRSH268
  | 119 => tCxRSH270
  | 120 => tCxRSH27175
  | 121 => tCxRSH2735
  | 122 => tCxRSH27575
  | 123 => tCxRSH27675
  | 124 => tCxRSH2785
  | 125 => tCxRSH2795
  | 126 => tCxRSH28275
  | 127 => tCxRSH2835
  | 128 => tCxRSH285
  | 129 => tCxRSH28675
  | 130 => tCxRSH288
  | 131 => tCxRSH28975
  | 132 => tCxRSH292
  | 133 => tCxRSH29375
  | 134 => tCxRSH29525
  | 135 => tCxRSH29575
  | 136 => tCxRSH29825
  | 137 => tCxRSH300
  | 138 => tCxRSH30175
  | 139 => tCxRSH30275
  | 140 => tCxRSH305
  | 141 => tCxRSH306
  | 142 => tCxRSH30725
  | _ => 0

/-- The margins `1/(e+1)` of the points (`½`, and `¼` near the top). -/
def eW : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | 49 => 1
  | 50 => 1
  | 51 => 1
  | 52 => 1
  | 53 => 1
  | 54 => 1
  | 55 => 1
  | 56 => 1
  | 57 => 1
  | 58 => 1
  | 59 => 1
  | 60 => 1
  | 61 => 1
  | 62 => 1
  | 63 => 1
  | 64 => 1
  | 65 => 1
  | 66 => 1
  | 67 => 1
  | 68 => 1
  | 69 => 1
  | 70 => 1
  | 71 => 1
  | 72 => 1
  | 73 => 1
  | 74 => 1
  | 75 => 1
  | 76 => 1
  | 77 => 1
  | 78 => 1
  | 79 => 1
  | 80 => 1
  | 81 => 1
  | 82 => 1
  | 83 => 1
  | 84 => 1
  | 85 => 1
  | 86 => 1
  | 87 => 1
  | 88 => 1
  | 89 => 1
  | 90 => 1
  | 91 => 1
  | 92 => 1
  | 93 => 1
  | 94 => 1
  | 95 => 1
  | 96 => 1
  | 97 => 1
  | 98 => 1
  | 99 => 1
  | 100 => 1
  | 101 => 1
  | 102 => 1
  | 103 => 1
  | 104 => 1
  | 105 => 1
  | 106 => 1
  | 107 => 1
  | 108 => 1
  | 109 => 1
  | 110 => 1
  | 111 => 1
  | 112 => 1
  | 113 => 1
  | 114 => 1
  | 115 => 1
  | 116 => 1
  | 117 => 1
  | 118 => 1
  | 119 => 1
  | 120 => 1
  | 121 => 1
  | 122 => 1
  | 123 => 1
  | 124 => 1
  | 125 => 1
  | 126 => 1
  | 127 => 1
  | 128 => 1
  | 129 => 1
  | 130 => 1
  | 131 => 1
  | 132 => 1
  | 133 => 1
  | 134 => 1
  | 135 => 1
  | 136 => 1
  | 137 => 1
  | 138 => 1
  | 139 => 1
  | 140 => 1
  | 141 => 1
  | 142 => 3
  | _ => 1

def condW (a b : Q) (e : Nat) : Bool :=
  decide (Q.Le 0 (a * invSucc 1)) && decide (Q.Le (b * invSucc 1) (mq 154)) &&
  decide (Q.Le ((b + -a) * invSucc 3 + invSucc 15) (invSucc e)) && decide (Q.Le (Q.abs ((a + b) * invSucc 3)) (mq 173)) &&
  decide (Q.Lt rW308.y1 ((a + b) * invSucc 3 + -invSucc e)) && decide (Q.Lt ((a + b) * invSucc 3 + invSucc e) rW308.y2) &&
  decide (Q.Le (Q.abs (-((a + b) * invSucc 3))) (mq 173)) &&
  decide (Q.Lt rW308.y1 (-((a + b) * invSucc 3) + -invSucc e)) && decide (Q.Lt (-((a + b) * invSucc 3) + invSucc e) rW308.y2)

theorem condW_all : ∀ i, i < 143 → condW (azW i) (bzW i) (eW i) = true := by decide +kernel

theorem in_rW3 {z : Cx} (hre : z.re = R.ofQ (invSucc 3)) (h1 : R.Le (R.ofQ (-mq 154)) z.im) (h2 : R.Le z.im (R.ofQ (mq 154))) :
    rW308.In z :=
  ⟨⟨hre ▸ R.ofQ_le (by decide), hre ▸ R.ofQ_le (by decide)⟩,
   ⟨R.le_trans (R.ofQ_le (by decide)) h1, R.le_trans h2 (R.ofQ_le (by decide))⟩⟩

theorem condW_spec {a b : Q} {e : Nat} (h : condW a b e = true) :
    (((((((Q.Le 0 (a * invSucc 1) ∧ Q.Le (b * invSucc 1) (mq 154)) ∧ Q.Le ((b + -a) * invSucc 3 + invSucc 15) (invSucc e)) ∧
      Q.Le (Q.abs ((a + b) * invSucc 3)) (mq 173)) ∧ Q.Lt rW308.y1 ((a + b) * invSucc 3 + -invSucc e)) ∧
      Q.Lt ((a + b) * invSucc 3 + invSucc e) rW308.y2) ∧ Q.Le (Q.abs (-((a + b) * invSucc 3))) (mq 173)) ∧
      Q.Lt rW308.y1 (-((a + b) * invSucc 3) + -invSucc e)) ∧ Q.Lt (-((a + b) * invSucc 3) + invSucc e) rW308.y2 := by
  simp only [condW, Bool.and_eq_true, decide_eq_true_eq] at h; exact h

/-- The `ZPt` of a located zero, for `rW₃₀₈`. -/
def lzPtW {a b : Q} {e : Nat} (L : LZ a b) (h : condW a b e = true) : ZPt rW308 173 :=
  have c' := condW_spec h
  { z := wLine L.γ,
    hz := in_rW3 (lz_re L) (R.le_trans (R.ofQ_le (Q.le_trans (by decide) c'.1.1.1.1.1.1.1.1)) (lz_im_lo L))
      (R.le_trans (lz_im_hi L) (R.ofQ_le c'.1.1.1.1.1.1.1.2)),
    px := invSucc 3, py := (a + b) * invSucc 3, E0 := e, δ := (b + -a) * invSucc 3, c' := 15,
    hpx := by decide, hpy := c'.1.1.1.1.1.2, hx1 := Q.lt_of_lt_of_le (by decide : Q.Lt rW308.x1 (invSucc 3 + -(1 : Q))) (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (Q.invSucc_le_one e))),
    hx2 := Q.lt_of_le_of_lt (Q.add_le_add (Q.le_refl _) (Q.invSucc_le_one e)) (by decide : Q.Lt (invSucc 3 + (1 : Q)) rW308.x2), hy1 := c'.1.1.1.1.2, hy2 := c'.1.1.1.2,
    hδ := R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const (invSucc 3))
      (.neg (.const (invSucc 3)))) (e2 := .const 0) fun _ => by simp only [RE.ev]; decide)) (R.abs_of_nonneg (R.le_refl _))))
      (im_dev (lz_im_lo L) (lz_im_hi L))) (R.le_trans (R.le_of_eqv (zero_addW _)) (R.ofQ_le (Q.le_refl _))),
    hdc := c'.1.1.1.1.1.1.2 }

/-- The `ZPt` of the conjugate zero, for `rW₃₀₈`. -/
def lzPtCW {a b : Q} {e : Nat} (L : LZ a b) (h : condW a b e = true) : ZPt rW308 173 :=
  have c' := condW_spec h
  { z := conj (wLine L.γ),
    hz := in_rW3 (lzC_re L) (R.le_trans (R.ofQ_le (Q.neg_le_neg' c'.1.1.1.1.1.1.1.2)) (lzC_im_lo L))
      (R.le_trans (lzC_im_hi L) (R.ofQ_le (Q.le_trans (Q.neg_le_neg' c'.1.1.1.1.1.1.1.1) (by decide)))),
    px := invSucc 3, py := -((a + b) * invSucc 3), E0 := e, δ := (b + -a) * invSucc 3, c' := 15,
    hpx := by decide, hpy := c'.1.1.2, hx1 := Q.lt_of_lt_of_le (by decide : Q.Lt rW308.x1 (invSucc 3 + -(1 : Q))) (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (Q.invSucc_le_one e))),
    hx2 := Q.lt_of_le_of_lt (Q.add_le_add (Q.le_refl _) (Q.invSucc_le_one e)) (by decide : Q.Lt (invSucc 3 + (1 : Q)) rW308.x2), hy1 := c'.1.2, hy2 := c'.2,
    hδ := R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const (invSucc 3))
      (.neg (.const (invSucc 3)))) (e2 := .const 0) fun _ => by simp only [RE.ev]; decide)) (R.abs_of_nonneg (R.le_refl _))))
      (R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (negq _)))
        (RE.eqv [(wLine L.γ).im, R.ofQ ((a + b) * invSucc 3)] (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
          (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qringc)))
        (R.le_of_eqv_of_le (R.abs_neg_eqv _) (im_dev (lz_im_lo L) (lz_im_hi L)))))
      (R.le_trans (R.le_of_eqv (zero_addW _)) (R.ofQ_le (Q.le_refl _))),
    hdc := c'.1.1.1.1.1.1.2 }

/-! ## The family: index `< 143` on the line, `143 ≤ index < 286` conjugates -/

def zsW3 (Ls : (∀ i, i < 143 → LZ (azW i) (bzW i))) (i : Nat) : ZPt rW308 173 :=
  if h : i < 143 then lzPtW (Ls i h) (condW_all i h)
  else if h2 : i < 286 then lzPtCW (Ls (i - 143) (by omega)) (condW_all (i - 143) (by omega))
  else lzPtW (Ls 0 (by decide)) (condW_all 0 (by decide))

theorem zsW3_lo (Ls : (∀ i, i < 143 → LZ (azW i) (bzW i))) {i : Nat} (h : i < 143) : zsW3 Ls i = lzPtW (Ls i h) (condW_all i h) := by
  unfold zsW3; rw [dif_pos h]

theorem zsW3_hi (Ls : (∀ i, i < 143 → LZ (azW i) (bzW i))) {i : Nat} (h1 : ¬ i < 143) (h2 : i < 286) :
    zsW3 Ls i = lzPtCW (Ls (i - 143) (by omega)) (condW_all (i - 143) (by omega)) := by
  unfold zsW3; rw [dif_neg h1, dif_pos h2]

def ivLoW (i : Nat) : Q := if i < 143 then azW i * invSucc 1 else -(bzW (i - 143) * invSucc 1)
def ivHiW (i : Nat) : Q := if i < 143 then bzW i * invSucc 1 else -(azW (i - 143) * invSucc 1)

theorem h0sW3 (Ls : (∀ i, i < 143 → LZ (azW i) (bzW i))) : ∀ i, i < 286 → Eqv (Xi (zsW3 Ls i).z) (ofR (R.ofQ 0)) := fun i hi => by
  by_cases h : i < 143
  · rw [zsW3_lo Ls h]; exact xi_zero_lz _
  · rw [zsW3_hi Ls h hi]; exact xi_zero_lzC _

theorem imW3 (Ls : (∀ i, i < 143 → LZ (azW i) (bzW i))) {i : Nat} (hi : i < 286) :
    R.Le (R.ofQ (ivLoW i)) (zsW3 Ls i).z.im ∧ R.Le (zsW3 Ls i).z.im (R.ofQ (ivHiW i)) := by
  by_cases h : i < 143
  · rw [zsW3_lo Ls h]; unfold ivLoW ivHiW; rw [if_pos h, if_pos h]; exact ⟨lz_im_lo _, lz_im_hi _⟩
  · rw [zsW3_hi Ls h hi]; unfold ivLoW ivHiW; rw [if_neg h, if_neg h]; exact ⟨lzC_im_lo _, lzC_im_hi _⟩

theorem reW3 (Ls : (∀ i, i < 143 → LZ (azW i) (bzW i))) {i : Nat} (hi : i < 286) : (zsW3 Ls i).z.re = R.ofQ (invSucc 3) := by
  by_cases h : i < 143
  · rw [zsW3_lo Ls h]; rfl
  · rw [zsW3_hi Ls h hi]; rfl


/-- The separation test of index `i` against every `j` (one row of `keyW3`). -/
def keyRowW (i : Nat) : Bool :=
  decide (∀ j, j < 286 → i ≠ j → Q.Le (ivHiW i + invSucc 7) (ivLoW j) ∨ Q.Le (ivHiW j + invSucc 7) (ivLoW i))

end Cx

end TDLean.Constructive
