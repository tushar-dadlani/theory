/-
  TDLean.Constructive.CxRH308 -- **Turing's method at heights `308` and `344`: the exact zero count of `ξ` up to height
  `308`, and the Riemann hypothesis up to height `308`** (W739).

  `turing_certify_wideF` (W694) on `rT344 = [−95/2, 48] × [154, 172]` (`w = s/2`, sides at `s`-heights `308` and `344`),
  with every hypothesis discharged as at `200`/`235` (W700): the boundary lower bounds by `xi_low_wide` from
  `Re ζ ≥ ½` on the segments (`zre154`, `zre172`), the sides at `308` (`side308`, `far308`) and at `344` (`side344`,
  `far344`), the twenty-two zeros with `308 < t < 344` (`zsT3`, from Riemann–Siegel certificates), `∫_{154}^{172} Θ ≤ 8683`
  (`theta344`), the winding number (`hnz_of`) and the closing inequality (`crit_closeG`). Hence the zero count of `ξ` on
  `[−95/2, 48] × [−154, 154]` is `2πi·N` with `N ≤ 286` (`turing_344`). The `143` zeros below `308` — `79` of W583–W584,
  `20` of W700 and `44` from Riemann–Siegel certificates (`zeros_new_308`) — and their conjugates are `286` points of
  `rW308` pairwise `1/8` apart (`zsW3`, `hapW3`), so **the count is exactly `286`** (`count_exact_W308`, `wind_ge`) and
  every zero of `ξ` there has `Re w = 1/4` (`rh_upto_308T`: **the zeros of `ζ` with `|Im s| ≤ 308`, `−95 ≤ Re s ≤ 96` are
  on the critical line**).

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

/-- The intervals (and their conjugates) are pairwise `1/8` apart in `w`. -/
theorem keyW3 : ∀ i, i < 286 → ∀ j, j < 286 → i ≠ j →
    Q.Le (ivHiW i + invSucc 7) (ivLoW j) ∨ Q.Le (ivHiW j + invSucc 7) (ivLoW i) := by
  decide +kernel

theorem hapW3 (Ls : (∀ i, i < 143 → LZ (azW i) (bzW i))) : ∀ i j, i < 286 → j < 286 → i ≠ j →
    R.Le (R.ofQ (invSucc 7)) (norm ((zsW3 Ls i).z + -(zsW3 Ls j).z)) := fun i j hi hj hij => by
  rcases keyW3 i hi j hj hij with h | h
  · exact apart_of_im_gapE (imW3 Ls hi).2 (imW3 Ls hj).1 h
  · exact R.le_of_le_of_eqv (apart_of_im_gapE (imW3 Ls hj).2 (imW3 Ls hi).1 h) (norm_sub_comm _ _)

/-- **The 143 zeros below `308` exist** as a family of located zeros. -/
theorem lzsW3 : Nonempty (∀ i, i < 143 → LZ (azW i) (bzW i)) := by
  obtain ⟨⟨γ1, h11, h12, h10⟩, ⟨γ2, h21, h22, h20⟩, ⟨γ3, h31, h32, h30⟩, ⟨γ4, h41, h42, h40⟩, ⟨γ5, h51, h52, h50⟩,
    ⟨γ6, h61, h62, h60⟩, ⟨γ7, h71, h72, h70⟩, ⟨γ8, h81, h82, h80⟩, ⟨γ9, h91, h92, h90⟩, ⟨γ10, h101, h102, h100⟩⟩ := ten_zeros_50
  obtain ⟨⟨γ11, h111, h112, h110⟩, ⟨γ12, h121, h122, h120⟩, ⟨γ13, h131, h132, h130⟩, ⟨γ14, h141, h142, h140⟩, ⟨γ15, h151, h152, h150⟩, ⟨γ16, h161, h162, h160⟩, ⟨γ17, h171, h172, h170⟩, ⟨γ18, h181, h182, h180⟩, ⟨γ19, h191, h192, h190⟩, ⟨γ20, h201, h202, h200⟩, ⟨γ21, h211, h212, h210⟩, ⟨γ22, h221, h222, h220⟩, ⟨γ23, h231, h232, h230⟩, ⟨γ24, h241, h242, h240⟩, ⟨γ25, h251, h252, h250⟩, ⟨γ26, h261, h262, h260⟩, ⟨γ27, h271, h272, h270⟩, ⟨γ28, h281, h282, h280⟩, ⟨γ29, h291, h292, h290⟩⟩ := zeros_new_100
  obtain ⟨⟨γ30, h301, h302, h300⟩, ⟨γ31, h311, h312, h310⟩, ⟨γ32, h321, h322, h320⟩, ⟨γ33, h331, h332, h330⟩, ⟨γ34, h341, h342, h340⟩, ⟨γ35, h351, h352, h350⟩, ⟨γ36, h361, h362, h360⟩, ⟨γ37, h371, h372, h370⟩, ⟨γ38, h381, h382, h380⟩, ⟨γ39, h391, h392, h390⟩, ⟨γ40, h401, h402, h400⟩, ⟨γ41, h411, h412, h410⟩, ⟨γ42, h421, h422, h420⟩, ⟨γ43, h431, h432, h430⟩, ⟨γ44, h441, h442, h440⟩, ⟨γ45, h451, h452, h450⟩, ⟨γ46, h461, h462, h460⟩, ⟨γ47, h471, h472, h470⟩, ⟨γ48, h481, h482, h480⟩, ⟨γ49, h491, h492, h490⟩, ⟨γ50, h501, h502, h500⟩, ⟨γ51, h511, h512, h510⟩, ⟨γ52, h521, h522, h520⟩, ⟨γ53, h531, h532, h530⟩, ⟨γ54, h541, h542, h540⟩, ⟨γ55, h551, h552, h550⟩, ⟨γ56, h561, h562, h560⟩, ⟨γ57, h571, h572, h570⟩, ⟨γ58, h581, h582, h580⟩, ⟨γ59, h591, h592, h590⟩, ⟨γ60, h601, h602, h600⟩, ⟨γ61, h611, h612, h610⟩, ⟨γ62, h621, h622, h620⟩, ⟨γ63, h631, h632, h630⟩, ⟨γ64, h641, h642, h640⟩, ⟨γ65, h651, h652, h650⟩, ⟨γ66, h661, h662, h660⟩, ⟨γ67, h671, h672, h670⟩, ⟨γ68, h681, h682, h680⟩, ⟨γ69, h691, h692, h690⟩, ⟨γ70, h701, h702, h700⟩, ⟨γ71, h711, h712, h710⟩, ⟨γ72, h721, h722, h720⟩, ⟨γ73, h731, h732, h730⟩, ⟨γ74, h741, h742, h740⟩, ⟨γ75, h751, h752, h750⟩, ⟨γ76, h761, h762, h760⟩, ⟨γ77, h771, h772, h770⟩, ⟨γ78, h781, h782, h780⟩, ⟨γ79, h791, h792, h790⟩⟩ := zeros_new_200
  obtain ⟨⟨γ80, h801, h802, h800⟩, ⟨γ81, h811, h812, h810⟩, ⟨γ82, h821, h822, h820⟩, ⟨γ83, h831, h832, h830⟩, ⟨γ84, h841, h842, h840⟩, ⟨γ85, h851, h852, h850⟩, ⟨γ86, h861, h862, h860⟩, ⟨γ87, h871, h872, h870⟩, ⟨γ88, h881, h882, h880⟩, ⟨γ89, h891, h892, h890⟩, ⟨γ90, h901, h902, h900⟩, ⟨γ91, h911, h912, h910⟩, ⟨γ92, h921, h922, h920⟩, ⟨γ93, h931, h932, h930⟩, ⟨γ94, h941, h942, h940⟩, ⟨γ95, h951, h952, h950⟩, ⟨γ96, h961, h962, h960⟩, ⟨γ97, h971, h972, h970⟩, ⟨γ98, h981, h982, h980⟩, ⟨γ99, h991, h992, h990⟩⟩ := zeros_new_235
  obtain ⟨⟨γ100, h1001, h1002, h1000⟩, ⟨γ101, h1011, h1012, h1010⟩, ⟨γ102, h1021, h1022, h1020⟩, ⟨γ103, h1031, h1032, h1030⟩, ⟨γ104, h1041, h1042, h1040⟩, ⟨γ105, h1051, h1052, h1050⟩, ⟨γ106, h1061, h1062, h1060⟩, ⟨γ107, h1071, h1072, h1070⟩, ⟨γ108, h1081, h1082, h1080⟩, ⟨γ109, h1091, h1092, h1090⟩, ⟨γ110, h1101, h1102, h1100⟩, ⟨γ111, h1111, h1112, h1110⟩, ⟨γ112, h1121, h1122, h1120⟩, ⟨γ113, h1131, h1132, h1130⟩, ⟨γ114, h1141, h1142, h1140⟩, ⟨γ115, h1151, h1152, h1150⟩, ⟨γ116, h1161, h1162, h1160⟩, ⟨γ117, h1171, h1172, h1170⟩, ⟨γ118, h1181, h1182, h1180⟩, ⟨γ119, h1191, h1192, h1190⟩, ⟨γ120, h1201, h1202, h1200⟩, ⟨γ121, h1211, h1212, h1210⟩, ⟨γ122, h1221, h1222, h1220⟩, ⟨γ123, h1231, h1232, h1230⟩, ⟨γ124, h1241, h1242, h1240⟩, ⟨γ125, h1251, h1252, h1250⟩, ⟨γ126, h1261, h1262, h1260⟩, ⟨γ127, h1271, h1272, h1270⟩, ⟨γ128, h1281, h1282, h1280⟩, ⟨γ129, h1291, h1292, h1290⟩, ⟨γ130, h1301, h1302, h1300⟩, ⟨γ131, h1311, h1312, h1310⟩, ⟨γ132, h1321, h1322, h1320⟩, ⟨γ133, h1331, h1332, h1330⟩, ⟨γ134, h1341, h1342, h1340⟩, ⟨γ135, h1351, h1352, h1350⟩, ⟨γ136, h1361, h1362, h1360⟩, ⟨γ137, h1371, h1372, h1370⟩, ⟨γ138, h1381, h1382, h1380⟩, ⟨γ139, h1391, h1392, h1390⟩, ⟨γ140, h1401, h1402, h1400⟩, ⟨γ141, h1411, h1412, h1410⟩, ⟨γ142, h1421, h1422, h1420⟩, ⟨γ143, h1431, h1432, h1430⟩⟩ := zeros_new_308
  exact ⟨fun i hi => match i, hi with
    | 0, _ => ⟨γ1, h11, h12, h10⟩
    | 1, _ => ⟨γ2, h21, h22, h20⟩
    | 2, _ => ⟨γ3, h31, h32, h30⟩
    | 3, _ => ⟨γ4, h41, h42, h40⟩
    | 4, _ => ⟨γ5, h51, h52, h50⟩
    | 5, _ => ⟨γ6, h61, h62, h60⟩
    | 6, _ => ⟨γ7, h71, h72, h70⟩
    | 7, _ => ⟨γ8, h81, h82, h80⟩
    | 8, _ => ⟨γ9, h91, h92, h90⟩
    | 9, _ => ⟨γ10, h101, h102, h100⟩
    | 10, _ => ⟨γ11, h111, h112, h110⟩
    | 11, _ => ⟨γ12, h121, h122, h120⟩
    | 12, _ => ⟨γ13, h131, h132, h130⟩
    | 13, _ => ⟨γ14, h141, h142, h140⟩
    | 14, _ => ⟨γ15, h151, h152, h150⟩
    | 15, _ => ⟨γ16, h161, h162, h160⟩
    | 16, _ => ⟨γ17, h171, h172, h170⟩
    | 17, _ => ⟨γ18, h181, h182, h180⟩
    | 18, _ => ⟨γ19, h191, h192, h190⟩
    | 19, _ => ⟨γ20, h201, h202, h200⟩
    | 20, _ => ⟨γ21, h211, h212, h210⟩
    | 21, _ => ⟨γ22, h221, h222, h220⟩
    | 22, _ => ⟨γ23, h231, h232, h230⟩
    | 23, _ => ⟨γ24, h241, h242, h240⟩
    | 24, _ => ⟨γ25, h251, h252, h250⟩
    | 25, _ => ⟨γ26, h261, h262, h260⟩
    | 26, _ => ⟨γ27, h271, h272, h270⟩
    | 27, _ => ⟨γ28, h281, h282, h280⟩
    | 28, _ => ⟨γ29, h291, h292, h290⟩
    | 29, _ => ⟨γ30, h301, h302, h300⟩
    | 30, _ => ⟨γ31, h311, h312, h310⟩
    | 31, _ => ⟨γ32, h321, h322, h320⟩
    | 32, _ => ⟨γ33, h331, h332, h330⟩
    | 33, _ => ⟨γ34, h341, h342, h340⟩
    | 34, _ => ⟨γ35, h351, h352, h350⟩
    | 35, _ => ⟨γ36, h361, h362, h360⟩
    | 36, _ => ⟨γ37, h371, h372, h370⟩
    | 37, _ => ⟨γ38, h381, h382, h380⟩
    | 38, _ => ⟨γ39, h391, h392, h390⟩
    | 39, _ => ⟨γ40, h401, h402, h400⟩
    | 40, _ => ⟨γ41, h411, h412, h410⟩
    | 41, _ => ⟨γ42, h421, h422, h420⟩
    | 42, _ => ⟨γ43, h431, h432, h430⟩
    | 43, _ => ⟨γ44, h441, h442, h440⟩
    | 44, _ => ⟨γ45, h451, h452, h450⟩
    | 45, _ => ⟨γ46, h461, h462, h460⟩
    | 46, _ => ⟨γ47, h471, h472, h470⟩
    | 47, _ => ⟨γ48, h481, h482, h480⟩
    | 48, _ => ⟨γ49, h491, h492, h490⟩
    | 49, _ => ⟨γ50, h501, h502, h500⟩
    | 50, _ => ⟨γ51, h511, h512, h510⟩
    | 51, _ => ⟨γ52, h521, h522, h520⟩
    | 52, _ => ⟨γ53, h531, h532, h530⟩
    | 53, _ => ⟨γ54, h541, h542, h540⟩
    | 54, _ => ⟨γ55, h551, h552, h550⟩
    | 55, _ => ⟨γ56, h561, h562, h560⟩
    | 56, _ => ⟨γ57, h571, h572, h570⟩
    | 57, _ => ⟨γ58, h581, h582, h580⟩
    | 58, _ => ⟨γ59, h591, h592, h590⟩
    | 59, _ => ⟨γ60, h601, h602, h600⟩
    | 60, _ => ⟨γ61, h611, h612, h610⟩
    | 61, _ => ⟨γ62, h621, h622, h620⟩
    | 62, _ => ⟨γ63, h631, h632, h630⟩
    | 63, _ => ⟨γ64, h641, h642, h640⟩
    | 64, _ => ⟨γ65, h651, h652, h650⟩
    | 65, _ => ⟨γ66, h661, h662, h660⟩
    | 66, _ => ⟨γ67, h671, h672, h670⟩
    | 67, _ => ⟨γ68, h681, h682, h680⟩
    | 68, _ => ⟨γ69, h691, h692, h690⟩
    | 69, _ => ⟨γ70, h701, h702, h700⟩
    | 70, _ => ⟨γ71, h711, h712, h710⟩
    | 71, _ => ⟨γ72, h721, h722, h720⟩
    | 72, _ => ⟨γ73, h731, h732, h730⟩
    | 73, _ => ⟨γ74, h741, h742, h740⟩
    | 74, _ => ⟨γ75, h751, h752, h750⟩
    | 75, _ => ⟨γ76, h761, h762, h760⟩
    | 76, _ => ⟨γ77, h771, h772, h770⟩
    | 77, _ => ⟨γ78, h781, h782, h780⟩
    | 78, _ => ⟨γ79, h791, h792, h790⟩
    | 79, _ => ⟨γ80, h801, h802, h800⟩
    | 80, _ => ⟨γ81, h811, h812, h810⟩
    | 81, _ => ⟨γ82, h821, h822, h820⟩
    | 82, _ => ⟨γ83, h831, h832, h830⟩
    | 83, _ => ⟨γ84, h841, h842, h840⟩
    | 84, _ => ⟨γ85, h851, h852, h850⟩
    | 85, _ => ⟨γ86, h861, h862, h860⟩
    | 86, _ => ⟨γ87, h871, h872, h870⟩
    | 87, _ => ⟨γ88, h881, h882, h880⟩
    | 88, _ => ⟨γ89, h891, h892, h890⟩
    | 89, _ => ⟨γ90, h901, h902, h900⟩
    | 90, _ => ⟨γ91, h911, h912, h910⟩
    | 91, _ => ⟨γ92, h921, h922, h920⟩
    | 92, _ => ⟨γ93, h931, h932, h930⟩
    | 93, _ => ⟨γ94, h941, h942, h940⟩
    | 94, _ => ⟨γ95, h951, h952, h950⟩
    | 95, _ => ⟨γ96, h961, h962, h960⟩
    | 96, _ => ⟨γ97, h971, h972, h970⟩
    | 97, _ => ⟨γ98, h981, h982, h980⟩
    | 98, _ => ⟨γ99, h991, h992, h990⟩
    | 99, _ => ⟨γ100, h1001, h1002, h1000⟩
    | 100, _ => ⟨γ101, h1011, h1012, h1010⟩
    | 101, _ => ⟨γ102, h1021, h1022, h1020⟩
    | 102, _ => ⟨γ103, h1031, h1032, h1030⟩
    | 103, _ => ⟨γ104, h1041, h1042, h1040⟩
    | 104, _ => ⟨γ105, h1051, h1052, h1050⟩
    | 105, _ => ⟨γ106, h1061, h1062, h1060⟩
    | 106, _ => ⟨γ107, h1071, h1072, h1070⟩
    | 107, _ => ⟨γ108, h1081, h1082, h1080⟩
    | 108, _ => ⟨γ109, h1091, h1092, h1090⟩
    | 109, _ => ⟨γ110, h1101, h1102, h1100⟩
    | 110, _ => ⟨γ111, h1111, h1112, h1110⟩
    | 111, _ => ⟨γ112, h1121, h1122, h1120⟩
    | 112, _ => ⟨γ113, h1131, h1132, h1130⟩
    | 113, _ => ⟨γ114, h1141, h1142, h1140⟩
    | 114, _ => ⟨γ115, h1151, h1152, h1150⟩
    | 115, _ => ⟨γ116, h1161, h1162, h1160⟩
    | 116, _ => ⟨γ117, h1171, h1172, h1170⟩
    | 117, _ => ⟨γ118, h1181, h1182, h1180⟩
    | 118, _ => ⟨γ119, h1191, h1192, h1190⟩
    | 119, _ => ⟨γ120, h1201, h1202, h1200⟩
    | 120, _ => ⟨γ121, h1211, h1212, h1210⟩
    | 121, _ => ⟨γ122, h1221, h1222, h1220⟩
    | 122, _ => ⟨γ123, h1231, h1232, h1230⟩
    | 123, _ => ⟨γ124, h1241, h1242, h1240⟩
    | 124, _ => ⟨γ125, h1251, h1252, h1250⟩
    | 125, _ => ⟨γ126, h1261, h1262, h1260⟩
    | 126, _ => ⟨γ127, h1271, h1272, h1270⟩
    | 127, _ => ⟨γ128, h1281, h1282, h1280⟩
    | 128, _ => ⟨γ129, h1291, h1292, h1290⟩
    | 129, _ => ⟨γ130, h1301, h1302, h1300⟩
    | 130, _ => ⟨γ131, h1311, h1312, h1310⟩
    | 131, _ => ⟨γ132, h1321, h1322, h1320⟩
    | 132, _ => ⟨γ133, h1331, h1332, h1330⟩
    | 133, _ => ⟨γ134, h1341, h1342, h1340⟩
    | 134, _ => ⟨γ135, h1351, h1352, h1350⟩
    | 135, _ => ⟨γ136, h1361, h1362, h1360⟩
    | 136, _ => ⟨γ137, h1371, h1372, h1370⟩
    | 137, _ => ⟨γ138, h1381, h1382, h1380⟩
    | 138, _ => ⟨γ139, h1391, h1392, h1390⟩
    | 139, _ => ⟨γ140, h1401, h1402, h1400⟩
    | 140, _ => ⟨γ141, h1411, h1412, h1410⟩
    | 141, _ => ⟨γ142, h1421, h1422, h1420⟩
    | 142, _ => ⟨γ143, h1431, h1432, h1430⟩
    | k + 143, h => absurd h (by omega)⟩

/-! ## The exact count and the Riemann hypothesis up to height `308` -/

/-- **The exact count at height `308` by Turing's method**: the zero count of `ξ` on `[−95/2, 48] × [−154, 154]` is
  `2πi·286` — `≤ 286` by `turing_344`, `≥ 286` by the located zeros (`wind_ge`). -/
theorem count_exact_W308 : Eqv (xiCount rW308_bd cT3) (c2pi * ofR (R.ofQ (ofInt 286))) := by
  obtain ⟨N, hN, hle⟩ := turing_344
  obtain ⟨Ls⟩ := lzsW3
  obtain ⟨m, hm, hw⟩ := wind_ge rW308_bd (by decide) hinW3 286 (xiHolo rW308_bd)
    (xiHolo (bigSq_bd (B0 := 1) (by decide) (by decide) _)) (zsW3 Ls) (h0sW3 Ls) (hapW3 Ls) lowW308
  have e : Eqv (c2pi * ofR (R.ofQ (ofInt (m : Int)))) (c2pi * ofR (R.ofQ (ofInt N))) := eqv_trans (eqv_symm hw) hN
  have := int_close (R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects e (eqv_refl _)) (sub_self_zero _))))
    (R.ofQ_le (by decide)))
  have hN' : N = 286 := by omega
  subst hN'
  exact hN

def zsW3b (zs : Nat → ZPt rW308 173) (p : ZPt rW308 173) (i : Nat) : ZPt rW308 173 := if i = 286 then p else zs i

theorem zsW3b_last (zs : Nat → ZPt rW308 173) (p : ZPt rW308 173) : zsW3b zs p 286 = p := by simp [zsW3b]
theorem zsW3b_lt (zs : Nat → ZPt rW308 173) (p : ZPt rW308 173) {i : Nat} (h : i < 286) : zsW3b zs p i = zs i := by
  simp [zsW3b, Nat.ne_of_lt h]

/-- **No zero of `ξ` in `rW₃₀₈` is apart from the line**: with the 286 located zeros it would give winding number
  `≥ 287`, against the exact count `286`. -/
theorem no_extra_zeroW3 (Ls : (∀ i, i < 143 → LZ (azW i) (bzW i))) {w : Cx} (hw : rW308.In w) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) {A' : Nat}
    (hre : R.Le (R.ofQ (invSucc A')) (R.abs (w.re + -R.ofQ (invSucc 3)))) : False := by
  have hmar := margin_sides (xiHolo rW308_bd) lowW308 hw h0
  have h0s : ∀ i, i < 287 → Eqv (Xi (zsW3b (zsW3 Ls) (ZPt.ofMargin rW308_bd hw hmar) i).z) (ofR (R.ofQ 0)) := by
    intro i hi
    by_cases h : i = 286
    · subst h; rw [zsW3b_last]; exact h0
    · rw [zsW3b_lt _ _ (by omega)]; exact h0sW3 Ls i (by omega)
  have hre' : ∀ j, j < 286 → R.Le (R.ofQ (invSucc (A' + 7))) (norm (w + -(zsW3 Ls j).z)) := fun j hj => by
    have e : (zsW3 Ls j).z.re = R.ofQ (invSucc 3) := reW3 Ls hj
    refine R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (R.le_trans hre
      (R.le_trans ?_ (abs_re_le (w + -(zsW3 Ls j).z))))
    show R.Le (R.abs (w.re + -R.ofQ (invSucc 3))) (R.abs (w.re + -(zsW3 Ls j).z.re))
    rw [e]; exact R.le_refl _
  have hap : ∀ i j, i < 287 → j < 287 → i ≠ j →
      R.Le (R.ofQ (invSucc (A' + 7))) (norm ((zsW3b (zsW3 Ls) (ZPt.ofMargin rW308_bd hw hmar) i).z +
        -(zsW3b (zsW3 Ls) (ZPt.ofMargin rW308_bd hw hmar) j).z)) := by
    intro i j hi hj hij
    by_cases h1 : i = 286
    · subst h1; rw [zsW3b_last, zsW3b_lt _ _ (by omega)]; exact hre' j (by omega)
    · by_cases h2 : j = 286
      · subst h2; rw [zsW3b_last, zsW3b_lt _ _ (by omega)]
        exact R.le_of_le_of_eqv (hre' i (by omega)) (norm_sub_comm _ _)
      · rw [zsW3b_lt _ _ (by omega), zsW3b_lt _ _ (by omega)]
        exact R.le_trans (R.ofQ_le (invSucc_anti (by omega))) (hapW3 Ls i j (by omega) (by omega) hij)
  have hB : HoloR (bigSq (invSucc 3) 0 (4 * pw32 287 806 - 1)) Xi Xid := xiHolo (bigSq_bd (B0 := 1) (by decide) (by decide) _)
  obtain ⟨m, hm, hwind⟩ := wind_ge rW308_bd (by decide) hinW3 287 (xiHolo rW308_bd) hB _ h0s hap lowW308
  have e : Eqv (c2pi * ofR (R.ofQ (ofInt (m : Int)))) (c2pi * ofR (R.ofQ (ofInt 286))) := eqv_trans (eqv_symm hwind) count_exact_W308
  have := int_close (R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects e (eqv_refl _)) (sub_self_zero _))))
    (R.ofQ_le (by decide)))
  omega

/-- **The Riemann hypothesis up to height `308`**: every zero `w` of `ξ` in `[−95/2, 48] × [−154, 154]`
  (`s = 2w`: `−95 ≤ Re s ≤ 96`, `|Im s| ≤ 308`) has `Re w = 1/4`, i.e. `Re s = 1/2`, by Turing's count
  (`count_exact_W308`). -/
theorem rh_upto_308T {w : Cx} (hw : rW308.In w) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) : R.Eqv w.re (R.ofQ (invSucc 3)) := by
  obtain ⟨Ls⟩ := lzsW3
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
    refine no_extra_zeroW3 Ls hw h0 (A' := 4 * k + 3) ?_
    refine R.le_of_add_le_add_r (Y := R.ofQ (invSucc (4 * k + 3))) ?_
    refine R.le_trans (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (q_two_quarter k)))) ?_
    refine R.le_trans (R.ofQ_le (Q.le_of_lt hlt)) (R.le_trans T ?_)
    exact R.le_of_le_of_eqv (R.add_le_add hq (R.le_refl _)) (R.add_commW _ _)

end Cx

end TDLean.Constructive
