/-
  TDLean.Constructive.CxDHNeg -- **W1199: a certified NEGATIVE value of the Davenport–Heilbronn Weil pairing —
  `⟨F, F⟩_DH < 0` for an explicit 109-shift vector (the DH control, final step)**.

  CONTROL, NOT PROGRESS ON RH. The Davenport–Heilbronn function is a function KNOWN TO VIOLATE ITS OWN Riemann
  hypothesis (zeros off the line); it has a functional equation of ζ's kind but no Euler product. The control
  (W1188–W1199) shows that the Weil-positivity criterion of moves 16–18 is a real constraint which the functional
  equation alone does not imply. Nothing here says anything about ζ; RH stays open.

  * **`Cx.dhF`**: the vector `F = Σ_{j=0}^{108} c_j δ_{j/36}` (integer coefficients `c_j = 10⁶·c̃_j`, `|c̃_j| ≤ 1`,
    the rounded minimal eigenvector of the Gram matrix of `q_DH` on the lattice `j/36`, span 3; it oscillates at
    the frequency `≈ 85.7` of the off-line zero `0.8085 + 85.699i` of the DH function);
  * **`Cx.dhTq_in`**: `q_DH(m/36) ∈ dhTq m` for `m ≤ 108` (W1193–W1198); rows `Cx.dhR_i` (one kernel check each)
    and `Cx.dhRows_in`;
  * **`Cx.dh_wflow_neg`**: **`dhP 36 F F ≤ −130000000`** (Lean units `π·⟨F, F⟩`; numerically
    `π·(−4.3223·10⁻⁵)·10¹² ≈ −1.358·10⁸`; `Σ c_j² ≈ 3.28·10¹³`, so `⟨F,F⟩/(q(0)Σc²) ≈ −1.34·10⁻⁴`);
  * **`Cx.dh_not_pos`**: hence `¬ ∀ G, 0 ≤ dhP 36 G G` — the DH analogue of the positivity side of
    `rh_iff_wflow_pos` FAILS. By the classical explicit formula for the DH function (not formalised) this pairing
    equals `Σ_ρ H(γ) A(γ) A(−γ)` over the DH zeros, and the negative value comes from its off-line zeros.

  Meaning: positivity of the arithmetic Weil pairing is a real constraint; it does not follow from the shape of the
  data (functional equation, Γ-factor, conductor, Dirichlet coefficients of `−f′/f`). For ζ it is equivalent to RH
  (`rh_iff_wflow_pos`), which stays OPEN; this module says nothing about ζ.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDHLag1
import TDLean.Constructive.CxDHLag2
import TDLean.Constructive.CxDHLag3
import TDLean.Constructive.CxDHLag4
import TDLean.Constructive.CxDHLag5
import TDLean.Constructive.CxDHLag6

namespace TDLean.Constructive

open Q

set_option maxRecDepth 100000
set_option Elab.async false

namespace Cx

/-- **The vector** `F = Σ_j c_j δ_{j/36}` (shift index `j`, integer coefficient `c_j`). -/
def dhF : List (Int × Q) :=
  [(0, -973949),
   (1, 769196),
   (2, -168640),
   (3, -1000000),
   (4, 922737),
   (5, -532601),
   (6, 123663),
   (7, 477810),
   (8, -767221),
   (9, 964482),
   (10, -267530),
   (11, -567994),
   (12, 811731),
   (13, -837458),
   (14, 187169),
   (15, 309023),
   (16, -851285),
   (17, 660590),
   (18, -239362),
   (19, -237373),
   (20, 741934),
   (21, -688246),
   (22, 313591),
   (23, 306752),
   (24, -734294),
   (25, 724991),
   (26, -387816),
   (27, -356007),
   (28, 636437),
   (29, -875016),
   (30, 388351),
   (31, 86432),
   (32, -722078),
   (33, 888738),
   (34, -507360),
   (35, -93016),
   (36, -28725),
   (37, 44454),
   (38, 472714),
   (39, -748737),
   (40, 529520),
   (41, 77997),
   (42, -367887),
   (43, 475492),
   (44, -299626),
   (45, 242669),
   (46, 152202),
   (47, -456900),
   (48, 390849),
   (49, -51847),
   (50, 87127),
   (51, 284577),
   (52, -350780),
   (53, 358509),
   (54, 0),
   (55, -358509),
   (56, 350780),
   (57, -284577),
   (58, -87127),
   (59, 51847),
   (60, -390849),
   (61, 456900),
   (62, -152202),
   (63, -242669),
   (64, 299626),
   (65, -475492),
   (66, 367887),
   (67, -77997),
   (68, -529520),
   (69, 748737),
   (70, -472714),
   (71, -44454),
   (72, 28725),
   (73, 93016),
   (74, 507360),
   (75, -888738),
   (76, 722078),
   (77, -86432),
   (78, -388351),
   (79, 875016),
   (80, -636437),
   (81, 356007),
   (82, 387816),
   (83, -724991),
   (84, 734294),
   (85, -306752),
   (86, -313591),
   (87, 688246),
   (88, -741934),
   (89, 237373),
   (90, 239362),
   (91, -660590),
   (92, 851285),
   (93, -309023),
   (94, -187169),
   (95, 837458),
   (96, -811731),
   (97, 567994),
   (98, 267530),
   (99, -964482),
   (100, 767221),
   (101, -477810),
   (102, -123663),
   (103, 532601),
   (104, -922737),
   (105, 1000000),
   (106, 168640),
   (107, -769196),
   (108, 973949)]

/-- **`q_DH(m/36) ∈ dhTq m`** for `m ≤ 108`. -/
theorem dhTq_in : ∀ m, m ≤ 108 → InIv (dhqN 36 dh36 m) (dhTq m)
  | 0, _ => dhLag_0
  | 1, _ => dhLag_1
  | 2, _ => dhLag_2
  | 3, _ => dhLag_3
  | 4, _ => dhLag_4
  | 5, _ => dhLag_5
  | 6, _ => dhLag_6
  | 7, _ => dhLag_7
  | 8, _ => dhLag_8
  | 9, _ => dhLag_9
  | 10, _ => dhLag_10
  | 11, _ => dhLag_11
  | 12, _ => dhLag_12
  | 13, _ => dhLag_13
  | 14, _ => dhLag_14
  | 15, _ => dhLag_15
  | 16, _ => dhLag_16
  | 17, _ => dhLag_17
  | 18, _ => dhLag_18
  | 19, _ => dhLag_19
  | 20, _ => dhLag_20
  | 21, _ => dhLag_21
  | 22, _ => dhLag_22
  | 23, _ => dhLag_23
  | 24, _ => dhLag_24
  | 25, _ => dhLag_25
  | 26, _ => dhLag_26
  | 27, _ => dhLag_27
  | 28, _ => dhLag_28
  | 29, _ => dhLag_29
  | 30, _ => dhLag_30
  | 31, _ => dhLag_31
  | 32, _ => dhLag_32
  | 33, _ => dhLag_33
  | 34, _ => dhLag_34
  | 35, _ => dhLag_35
  | 36, _ => dhLag_36
  | 37, _ => dhLag_37
  | 38, _ => dhLag_38
  | 39, _ => dhLag_39
  | 40, _ => dhLag_40
  | 41, _ => dhLag_41
  | 42, _ => dhLag_42
  | 43, _ => dhLag_43
  | 44, _ => dhLag_44
  | 45, _ => dhLag_45
  | 46, _ => dhLag_46
  | 47, _ => dhLag_47
  | 48, _ => dhLag_48
  | 49, _ => dhLag_49
  | 50, _ => dhLag_50
  | 51, _ => dhLag_51
  | 52, _ => dhLag_52
  | 53, _ => dhLag_53
  | 54, _ => dhLag_54
  | 55, _ => dhLag_55
  | 56, _ => dhLag_56
  | 57, _ => dhLag_57
  | 58, _ => dhLag_58
  | 59, _ => dhLag_59
  | 60, _ => dhLag_60
  | 61, _ => dhLag_61
  | 62, _ => dhLag_62
  | 63, _ => dhLag_63
  | 64, _ => dhLag_64
  | 65, _ => dhLag_65
  | 66, _ => dhLag_66
  | 67, _ => dhLag_67
  | 68, _ => dhLag_68
  | 69, _ => dhLag_69
  | 70, _ => dhLag_70
  | 71, _ => dhLag_71
  | 72, _ => dhLag_72
  | 73, _ => dhLag_73
  | 74, _ => dhLag_74
  | 75, _ => dhLag_75
  | 76, _ => dhLag_76
  | 77, _ => dhLag_77
  | 78, _ => dhLag_78
  | 79, _ => dhLag_79
  | 80, _ => dhLag_80
  | 81, _ => dhLag_81
  | 82, _ => dhLag_82
  | 83, _ => dhLag_83
  | 84, _ => dhLag_84
  | 85, _ => dhLag_85
  | 86, _ => dhLag_86
  | 87, _ => dhLag_87
  | 88, _ => dhLag_88
  | 89, _ => dhLag_89
  | 90, _ => dhLag_90
  | 91, _ => dhLag_91
  | 92, _ => dhLag_92
  | 93, _ => dhLag_93
  | 94, _ => dhLag_94
  | 95, _ => dhLag_95
  | 96, _ => dhLag_96
  | 97, _ => dhLag_97
  | 98, _ => dhLag_98
  | 99, _ => dhLag_99
  | 100, _ => dhLag_100
  | 101, _ => dhLag_101
  | 102, _ => dhLag_102
  | 103, _ => dhLag_103
  | 104, _ => dhLag_104
  | 105, _ => dhLag_105
  | 106, _ => dhLag_106
  | 107, _ => dhLag_107
  | 108, _ => dhLag_108
  | n + 109, h => absurd (Nat.le_trans (Nat.le_add_left 109 n) h) (by decide)

/-! ## Rows -/

/-- Row facts `⟨δ_{n_i}, G⟩ ∈ R_i` along `F`. -/
def dhRowsOK (G : List (Int × Q)) : List (Int × Q) → List (Q × Q) → Prop
  | [], _ => True
  | (n, _) :: F, R :: Rs => InIv (dhRow 36 dh36 n (dhVQ G)) R ∧ dhRowsOK G F Rs
  | _ :: _, [] => False

def dhRowsI : List (Int × Q) → List (Q × Q) → Q × Q
  | (_, c) :: F, R :: Rs => geRnd (iva (ivMulR (c, c) R) (dhRowsI F Rs))
  | _, _ => (0, 0)

theorem dhRows_in (G : List (Int × Q)) :
    ∀ (F : List (Int × Q)) (Rs : List (Q × Q)), dhRowsOK G F Rs → InIv (dhP 36 dh36 (dhVQ F) (dhVQ G)) (dhRowsI F Rs)
  | [], _, _ => const_in 0
  | (_, c) :: F, R :: Rs, ⟨hR, hRs⟩ => geRnd_in (iva_spec (ivMulR_spec (const_in c) hR) (dhRows_in G F Rs hRs))
  | _ :: _, [], h => h.elim

theorem dhR_0 : InIv (dhRow 36 dh36 0 (dhVQ dhF)) (⟨782743, 200000, by decide⟩, ⟨4118101, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 0 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_1 : InIv (dhRow 36 dh36 1 (dhVQ dhF)) (⟨-3296909, 1000000, by decide⟩, ⟨-3092523, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 1 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_2 : InIv (dhRow 36 dh36 2 (dhVQ dhF)) (⟨295551, 500000, by decide⟩, ⟨24859, 31250, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 2 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_3 : InIv (dhRow 36 dh36 3 (dhVQ dhF)) (⟨4037983, 1000000, by decide⟩, ⟨4242369, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 3 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_4 : InIv (dhRow 36 dh36 4 (dhVQ dhF)) (⟨-3916303, 1000000, by decide⟩, ⟨-3711917, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 4 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_5 : InIv (dhRow 36 dh36 5 (dhVQ dhF)) (⟨2112511, 1000000, by decide⟩, ⟨2316897, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 5 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_6 : InIv (dhRow 36 dh36 6 (dhVQ dhF)) (⟨-9382, 15625, by decide⟩, ⟨-198031, 500000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 6 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_7 : InIv (dhRow 36 dh36 7 (dhVQ dhF)) (⟨-515881, 250000, by decide⟩, ⟨-929569, 500000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 7 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_8 : InIv (dhRow 36 dh36 8 (dhVQ dhF)) (⟨3092389, 1000000, by decide⟩, ⟨131871, 40000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 8 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_9 : InIv (dhRow 36 dh36 9 (dhVQ dhF)) (⟨-509349, 125000, by decide⟩, ⟨-1935203, 500000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 9 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_10 : InIv (dhRow 36 dh36 10 (dhVQ dhF)) (⟨205063, 200000, by decide⟩, ⟨1229701, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 10 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_11 : InIv (dhRow 36 dh36 11 (dhVQ dhF)) (⟨2268131, 1000000, by decide⟩, ⟨2472517, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 11 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_12 : InIv (dhRow 36 dh36 12 (dhVQ dhF)) (⟨-1722583, 500000, by decide⟩, ⟨-162039, 50000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 12 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_13 : InIv (dhRow 36 dh36 13 (dhVQ dhF)) (⟨3378561, 1000000, by decide⟩, ⟨3582947, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 13 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_14 : InIv (dhRow 36 dh36 14 (dhVQ dhF)) (⟨-43349, 50000, by decide⟩, ⟨-331297, 500000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 14 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_15 : InIv (dhRow 36 dh36 15 (dhVQ dhF)) (⟨-688129, 500000, by decide⟩, ⟨-36621, 31250, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 15 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_16 : InIv (dhRow 36 dh36 16 (dhVQ dhF)) (⟨171077, 50000, by decide⟩, ⟨1812963, 500000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 16 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_17 : InIv (dhRow 36 dh36 17 (dhVQ dhF)) (⟨-1421013, 500000, by decide⟩, ⟨-65941, 25000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 17 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_18 : InIv (dhRow 36 dh36 18 (dhVQ dhF)) (⟨878549, 1000000, by decide⟩, ⟨216587, 200000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 18 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_19 : InIv (dhRow 36 dh36 19 (dhVQ dhF)) (⟨866143, 1000000, by decide⟩, ⟨1070529, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 19 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_20 : InIv (dhRow 36 dh36 20 (dhVQ dhF)) (⟨-3191039, 1000000, by decide⟩, ⟨-2986653, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 20 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_21 : InIv (dhRow 36 dh36 21 (dhVQ dhF)) (⟨681667, 250000, by decide⟩, ⟨1465527, 500000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 21 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_22 : InIv (dhRow 36 dh36 22 (dhVQ dhF)) (⟨-1422121, 1000000, by decide⟩, ⟨-243547, 200000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 22 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_23 : InIv (dhRow 36 dh36 23 (dhVQ dhF)) (⟨-278833, 200000, by decide⟩, ⟨-1189779, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 23 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_24 : InIv (dhRow 36 dh36 24 (dhVQ dhF)) (⟨2916237, 1000000, by decide⟩, ⟨3120623, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 24 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_25 : InIv (dhRow 36 dh36 25 (dhVQ dhF)) (⟨-3122279, 1000000, by decide⟩, ⟨-2917893, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 25 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_26 : InIv (dhRow 36 dh36 26 (dhVQ dhF)) (⟨1487707, 1000000, by decide⟩, ⟨1692093, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 26 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_27 : InIv (dhRow 36 dh36 27 (dhVQ dhF)) (⟨1360857, 1000000, by decide⟩, ⟨1565243, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 27 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_28 : InIv (dhRow 36 dh36 28 (dhVQ dhF)) (⟨-2741511, 1000000, by decide⟩, ⟨-20297, 8000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 28 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_29 : InIv (dhRow 36 dh36 29 (dhVQ dhF)) (⟨3521211, 1000000, by decide⟩, ⟨3725597, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 29 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_30 : InIv (dhRow 36 dh36 30 (dhVQ dhF)) (⟨-340533, 200000, by decide⟩, ⟨-1498279, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 30 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_31 : InIv (dhRow 36 dh36 31 (dhVQ dhF)) (⟨-223791, 500000, by decide⟩, ⟨-60799, 250000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 31 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_32 : InIv (dhRow 36 dh36 32 (dhVQ dhF)) (⟨362947, 125000, by decide⟩, ⟨1553981, 500000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 32 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_33 : InIv (dhRow 36 dh36 33 (dhVQ dhF)) (⟨-1880629, 500000, by decide⟩, ⟨-444609, 125000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 33 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_34 : InIv (dhRow 36 dh36 34 (dhVQ dhF)) (⟨1009937, 500000, by decide⟩, ⟨111213, 50000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 34 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_35 : InIv (dhRow 36 dh36 35 (dhVQ dhF)) (⟨61063, 200000, by decide⟩, ⟨509701, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 35 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_36 : InIv (dhRow 36 dh36 36 (dhVQ dhF)) (⟨19121, 500000, by decide⟩, ⟨60657, 250000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 36 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_37 : InIv (dhRow 36 dh36 37 (dhVQ dhF)) (⟨-26729, 100000, by decide⟩, ⟨-7863, 125000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 37 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_38 : InIv (dhRow 36 dh36 38 (dhVQ dhF)) (⟨-255467, 125000, by decide⟩, ⟨-36787, 20000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 38 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_39 : InIv (dhRow 36 dh36 39 (dhVQ dhF)) (⟨3008487, 1000000, by decide⟩, ⟨3212873, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 39 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_40 : InIv (dhRow 36 dh36 40 (dhVQ dhF)) (⟨-2287079, 1000000, by decide⟩, ⟨-2082693, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 40 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_41 : InIv (dhRow 36 dh36 41 (dhVQ dhF)) (⟨-52809, 125000, by decide⟩, ⟨-109043, 500000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 41 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_42 : InIv (dhRow 36 dh36 42 (dhVQ dhF)) (⟨354639, 250000, by decide⟩, ⟨811471, 500000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 42 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_43 : InIv (dhRow 36 dh36 43 (dhVQ dhF)) (⟨-415499, 200000, by decide⟩, ⟨-1873109, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 43 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_44 : InIv (dhRow 36 dh36 44 (dhVQ dhF)) (⟨1126393, 1000000, by decide⟩, ⟨1330779, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 44 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_45 : InIv (dhRow 36 dh36 45 (dhVQ dhF)) (⟨-70173, 62500, by decide⟩, ⟨-459191, 500000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 45 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_46 : InIv (dhRow 36 dh36 46 (dhVQ dhF)) (⟨-6011, 8000, by decide⟩, ⟨-546989, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 46 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_47 : InIv (dhRow 36 dh36 47 (dhVQ dhF)) (⟨884221, 500000, by decide⟩, ⟨493207, 250000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 47 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_48 : InIv (dhRow 36 dh36 48 (dhVQ dhF)) (⟨-348207, 200000, by decide⟩, ⟨-1536649, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 48 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_49 : InIv (dhRow 36 dh36 49 (dhVQ dhF)) (⟨46403, 500000, by decide⟩, ⟨37149, 125000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 49 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_50 : InIv (dhRow 36 dh36 50 (dhVQ dhF)) (⟨-479921, 1000000, by decide⟩, ⟨-55107, 200000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 50 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_51 : InIv (dhRow 36 dh36 51 (dhVQ dhF)) (⟨-258729, 200000, by decide⟩, ⟨-1089259, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 51 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_52 : InIv (dhRow 36 dh36 52 (dhVQ dhF)) (⟨1340717, 1000000, by decide⟩, ⟨1545103, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 52 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_53 : InIv (dhRow 36 dh36 53 (dhVQ dhF)) (⟨-397733, 250000, by decide⟩, ⟨-693273, 500000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 53 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_54 : InIv (dhRow 36 dh36 54 (dhVQ dhF)) (⟨-102193, 1000000, by decide⟩, ⟨102193, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 54 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_55 : InIv (dhRow 36 dh36 55 (dhVQ dhF)) (⟨693273, 500000, by decide⟩, ⟨397733, 250000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 55 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_56 : InIv (dhRow 36 dh36 56 (dhVQ dhF)) (⟨-1545103, 1000000, by decide⟩, ⟨-1340717, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 56 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_57 : InIv (dhRow 36 dh36 57 (dhVQ dhF)) (⟨1089259, 1000000, by decide⟩, ⟨258729, 200000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 57 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_58 : InIv (dhRow 36 dh36 58 (dhVQ dhF)) (⟨55107, 200000, by decide⟩, ⟨479921, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 58 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_59 : InIv (dhRow 36 dh36 59 (dhVQ dhF)) (⟨-37149, 125000, by decide⟩, ⟨-46403, 500000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 59 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_60 : InIv (dhRow 36 dh36 60 (dhVQ dhF)) (⟨1536649, 1000000, by decide⟩, ⟨348207, 200000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 60 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_61 : InIv (dhRow 36 dh36 61 (dhVQ dhF)) (⟨-493207, 250000, by decide⟩, ⟨-884221, 500000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 61 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_62 : InIv (dhRow 36 dh36 62 (dhVQ dhF)) (⟨546989, 1000000, by decide⟩, ⟨6011, 8000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 62 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_63 : InIv (dhRow 36 dh36 63 (dhVQ dhF)) (⟨459191, 500000, by decide⟩, ⟨70173, 62500, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 63 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_64 : InIv (dhRow 36 dh36 64 (dhVQ dhF)) (⟨-1330779, 1000000, by decide⟩, ⟨-1126393, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 64 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_65 : InIv (dhRow 36 dh36 65 (dhVQ dhF)) (⟨1873109, 1000000, by decide⟩, ⟨415499, 200000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 65 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_66 : InIv (dhRow 36 dh36 66 (dhVQ dhF)) (⟨-811471, 500000, by decide⟩, ⟨-354639, 250000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 66 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_67 : InIv (dhRow 36 dh36 67 (dhVQ dhF)) (⟨109043, 500000, by decide⟩, ⟨52809, 125000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 67 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_68 : InIv (dhRow 36 dh36 68 (dhVQ dhF)) (⟨2082693, 1000000, by decide⟩, ⟨2287079, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 68 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_69 : InIv (dhRow 36 dh36 69 (dhVQ dhF)) (⟨-3212873, 1000000, by decide⟩, ⟨-3008487, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 69 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_70 : InIv (dhRow 36 dh36 70 (dhVQ dhF)) (⟨36787, 20000, by decide⟩, ⟨255467, 125000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 70 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_71 : InIv (dhRow 36 dh36 71 (dhVQ dhF)) (⟨7863, 125000, by decide⟩, ⟨26729, 100000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 71 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_72 : InIv (dhRow 36 dh36 72 (dhVQ dhF)) (⟨-60657, 250000, by decide⟩, ⟨-19121, 500000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 72 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_73 : InIv (dhRow 36 dh36 73 (dhVQ dhF)) (⟨-509701, 1000000, by decide⟩, ⟨-61063, 200000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 73 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_74 : InIv (dhRow 36 dh36 74 (dhVQ dhF)) (⟨-111213, 50000, by decide⟩, ⟨-1009937, 500000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 74 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_75 : InIv (dhRow 36 dh36 75 (dhVQ dhF)) (⟨444609, 125000, by decide⟩, ⟨1880629, 500000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 75 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_76 : InIv (dhRow 36 dh36 76 (dhVQ dhF)) (⟨-1553981, 500000, by decide⟩, ⟨-362947, 125000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 76 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_77 : InIv (dhRow 36 dh36 77 (dhVQ dhF)) (⟨60799, 250000, by decide⟩, ⟨223791, 500000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 77 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_78 : InIv (dhRow 36 dh36 78 (dhVQ dhF)) (⟨1498279, 1000000, by decide⟩, ⟨340533, 200000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 78 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_79 : InIv (dhRow 36 dh36 79 (dhVQ dhF)) (⟨-3725597, 1000000, by decide⟩, ⟨-3521211, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 79 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_80 : InIv (dhRow 36 dh36 80 (dhVQ dhF)) (⟨20297, 8000, by decide⟩, ⟨2741511, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 80 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_81 : InIv (dhRow 36 dh36 81 (dhVQ dhF)) (⟨-1565243, 1000000, by decide⟩, ⟨-1360857, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 81 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_82 : InIv (dhRow 36 dh36 82 (dhVQ dhF)) (⟨-1692093, 1000000, by decide⟩, ⟨-1487707, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 82 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_83 : InIv (dhRow 36 dh36 83 (dhVQ dhF)) (⟨2917893, 1000000, by decide⟩, ⟨3122279, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 83 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_84 : InIv (dhRow 36 dh36 84 (dhVQ dhF)) (⟨-3120623, 1000000, by decide⟩, ⟨-2916237, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 84 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_85 : InIv (dhRow 36 dh36 85 (dhVQ dhF)) (⟨1189779, 1000000, by decide⟩, ⟨278833, 200000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 85 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_86 : InIv (dhRow 36 dh36 86 (dhVQ dhF)) (⟨243547, 200000, by decide⟩, ⟨1422121, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 86 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_87 : InIv (dhRow 36 dh36 87 (dhVQ dhF)) (⟨-1465527, 500000, by decide⟩, ⟨-681667, 250000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 87 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_88 : InIv (dhRow 36 dh36 88 (dhVQ dhF)) (⟨2986653, 1000000, by decide⟩, ⟨3191039, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 88 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_89 : InIv (dhRow 36 dh36 89 (dhVQ dhF)) (⟨-1070529, 1000000, by decide⟩, ⟨-866143, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 89 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_90 : InIv (dhRow 36 dh36 90 (dhVQ dhF)) (⟨-216587, 200000, by decide⟩, ⟨-878549, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 90 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_91 : InIv (dhRow 36 dh36 91 (dhVQ dhF)) (⟨65941, 25000, by decide⟩, ⟨1421013, 500000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 91 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_92 : InIv (dhRow 36 dh36 92 (dhVQ dhF)) (⟨-1812963, 500000, by decide⟩, ⟨-171077, 50000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 92 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_93 : InIv (dhRow 36 dh36 93 (dhVQ dhF)) (⟨36621, 31250, by decide⟩, ⟨688129, 500000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 93 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_94 : InIv (dhRow 36 dh36 94 (dhVQ dhF)) (⟨331297, 500000, by decide⟩, ⟨43349, 50000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 94 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_95 : InIv (dhRow 36 dh36 95 (dhVQ dhF)) (⟨-3582947, 1000000, by decide⟩, ⟨-3378561, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 95 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_96 : InIv (dhRow 36 dh36 96 (dhVQ dhF)) (⟨162039, 50000, by decide⟩, ⟨1722583, 500000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 96 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_97 : InIv (dhRow 36 dh36 97 (dhVQ dhF)) (⟨-2472517, 1000000, by decide⟩, ⟨-2268131, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 97 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_98 : InIv (dhRow 36 dh36 98 (dhVQ dhF)) (⟨-1229701, 1000000, by decide⟩, ⟨-205063, 200000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 98 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_99 : InIv (dhRow 36 dh36 99 (dhVQ dhF)) (⟨1935203, 500000, by decide⟩, ⟨509349, 125000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 99 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_100 : InIv (dhRow 36 dh36 100 (dhVQ dhF)) (⟨-131871, 40000, by decide⟩, ⟨-3092389, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 100 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_101 : InIv (dhRow 36 dh36 101 (dhVQ dhF)) (⟨929569, 500000, by decide⟩, ⟨515881, 250000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 101 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_102 : InIv (dhRow 36 dh36 102 (dhVQ dhF)) (⟨198031, 500000, by decide⟩, ⟨9382, 15625, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 102 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_103 : InIv (dhRow 36 dh36 103 (dhVQ dhF)) (⟨-2316897, 1000000, by decide⟩, ⟨-2112511, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 103 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_104 : InIv (dhRow 36 dh36 104 (dhVQ dhF)) (⟨3711917, 1000000, by decide⟩, ⟨3916303, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 104 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_105 : InIv (dhRow 36 dh36 105 (dhVQ dhF)) (⟨-4242369, 1000000, by decide⟩, ⟨-4037983, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 105 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_106 : InIv (dhRow 36 dh36 106 (dhVQ dhF)) (⟨-24859, 31250, by decide⟩, ⟨-295551, 500000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 106 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_107 : InIv (dhRow 36 dh36 107 (dhVQ dhF)) (⟨3092523, 1000000, by decide⟩, ⟨3296909, 1000000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 107 dhF (by decide +kernel)) (by decide +kernel)

theorem dhR_108 : InIv (dhRow 36 dh36 108 (dhVQ dhF)) (⟨-4118101, 1000000, by decide⟩, ⟨-782743, 200000, by decide⟩) :=
  dh_subB (dhRow_in 36 dh36 dhTq dhTq_in 108 dhF (by decide +kernel)) (by decide +kernel)

/-- The row enclosures. -/
def dhRs : List (Q × Q) :=
  [(⟨782743, 200000, by decide⟩, ⟨4118101, 1000000, by decide⟩),
   (⟨-3296909, 1000000, by decide⟩, ⟨-3092523, 1000000, by decide⟩),
   (⟨295551, 500000, by decide⟩, ⟨24859, 31250, by decide⟩),
   (⟨4037983, 1000000, by decide⟩, ⟨4242369, 1000000, by decide⟩),
   (⟨-3916303, 1000000, by decide⟩, ⟨-3711917, 1000000, by decide⟩),
   (⟨2112511, 1000000, by decide⟩, ⟨2316897, 1000000, by decide⟩),
   (⟨-9382, 15625, by decide⟩, ⟨-198031, 500000, by decide⟩),
   (⟨-515881, 250000, by decide⟩, ⟨-929569, 500000, by decide⟩),
   (⟨3092389, 1000000, by decide⟩, ⟨131871, 40000, by decide⟩),
   (⟨-509349, 125000, by decide⟩, ⟨-1935203, 500000, by decide⟩),
   (⟨205063, 200000, by decide⟩, ⟨1229701, 1000000, by decide⟩),
   (⟨2268131, 1000000, by decide⟩, ⟨2472517, 1000000, by decide⟩),
   (⟨-1722583, 500000, by decide⟩, ⟨-162039, 50000, by decide⟩),
   (⟨3378561, 1000000, by decide⟩, ⟨3582947, 1000000, by decide⟩),
   (⟨-43349, 50000, by decide⟩, ⟨-331297, 500000, by decide⟩),
   (⟨-688129, 500000, by decide⟩, ⟨-36621, 31250, by decide⟩),
   (⟨171077, 50000, by decide⟩, ⟨1812963, 500000, by decide⟩),
   (⟨-1421013, 500000, by decide⟩, ⟨-65941, 25000, by decide⟩),
   (⟨878549, 1000000, by decide⟩, ⟨216587, 200000, by decide⟩),
   (⟨866143, 1000000, by decide⟩, ⟨1070529, 1000000, by decide⟩),
   (⟨-3191039, 1000000, by decide⟩, ⟨-2986653, 1000000, by decide⟩),
   (⟨681667, 250000, by decide⟩, ⟨1465527, 500000, by decide⟩),
   (⟨-1422121, 1000000, by decide⟩, ⟨-243547, 200000, by decide⟩),
   (⟨-278833, 200000, by decide⟩, ⟨-1189779, 1000000, by decide⟩),
   (⟨2916237, 1000000, by decide⟩, ⟨3120623, 1000000, by decide⟩),
   (⟨-3122279, 1000000, by decide⟩, ⟨-2917893, 1000000, by decide⟩),
   (⟨1487707, 1000000, by decide⟩, ⟨1692093, 1000000, by decide⟩),
   (⟨1360857, 1000000, by decide⟩, ⟨1565243, 1000000, by decide⟩),
   (⟨-2741511, 1000000, by decide⟩, ⟨-20297, 8000, by decide⟩),
   (⟨3521211, 1000000, by decide⟩, ⟨3725597, 1000000, by decide⟩),
   (⟨-340533, 200000, by decide⟩, ⟨-1498279, 1000000, by decide⟩),
   (⟨-223791, 500000, by decide⟩, ⟨-60799, 250000, by decide⟩),
   (⟨362947, 125000, by decide⟩, ⟨1553981, 500000, by decide⟩),
   (⟨-1880629, 500000, by decide⟩, ⟨-444609, 125000, by decide⟩),
   (⟨1009937, 500000, by decide⟩, ⟨111213, 50000, by decide⟩),
   (⟨61063, 200000, by decide⟩, ⟨509701, 1000000, by decide⟩),
   (⟨19121, 500000, by decide⟩, ⟨60657, 250000, by decide⟩),
   (⟨-26729, 100000, by decide⟩, ⟨-7863, 125000, by decide⟩),
   (⟨-255467, 125000, by decide⟩, ⟨-36787, 20000, by decide⟩),
   (⟨3008487, 1000000, by decide⟩, ⟨3212873, 1000000, by decide⟩),
   (⟨-2287079, 1000000, by decide⟩, ⟨-2082693, 1000000, by decide⟩),
   (⟨-52809, 125000, by decide⟩, ⟨-109043, 500000, by decide⟩),
   (⟨354639, 250000, by decide⟩, ⟨811471, 500000, by decide⟩),
   (⟨-415499, 200000, by decide⟩, ⟨-1873109, 1000000, by decide⟩),
   (⟨1126393, 1000000, by decide⟩, ⟨1330779, 1000000, by decide⟩),
   (⟨-70173, 62500, by decide⟩, ⟨-459191, 500000, by decide⟩),
   (⟨-6011, 8000, by decide⟩, ⟨-546989, 1000000, by decide⟩),
   (⟨884221, 500000, by decide⟩, ⟨493207, 250000, by decide⟩),
   (⟨-348207, 200000, by decide⟩, ⟨-1536649, 1000000, by decide⟩),
   (⟨46403, 500000, by decide⟩, ⟨37149, 125000, by decide⟩),
   (⟨-479921, 1000000, by decide⟩, ⟨-55107, 200000, by decide⟩),
   (⟨-258729, 200000, by decide⟩, ⟨-1089259, 1000000, by decide⟩),
   (⟨1340717, 1000000, by decide⟩, ⟨1545103, 1000000, by decide⟩),
   (⟨-397733, 250000, by decide⟩, ⟨-693273, 500000, by decide⟩),
   (⟨-102193, 1000000, by decide⟩, ⟨102193, 1000000, by decide⟩),
   (⟨693273, 500000, by decide⟩, ⟨397733, 250000, by decide⟩),
   (⟨-1545103, 1000000, by decide⟩, ⟨-1340717, 1000000, by decide⟩),
   (⟨1089259, 1000000, by decide⟩, ⟨258729, 200000, by decide⟩),
   (⟨55107, 200000, by decide⟩, ⟨479921, 1000000, by decide⟩),
   (⟨-37149, 125000, by decide⟩, ⟨-46403, 500000, by decide⟩),
   (⟨1536649, 1000000, by decide⟩, ⟨348207, 200000, by decide⟩),
   (⟨-493207, 250000, by decide⟩, ⟨-884221, 500000, by decide⟩),
   (⟨546989, 1000000, by decide⟩, ⟨6011, 8000, by decide⟩),
   (⟨459191, 500000, by decide⟩, ⟨70173, 62500, by decide⟩),
   (⟨-1330779, 1000000, by decide⟩, ⟨-1126393, 1000000, by decide⟩),
   (⟨1873109, 1000000, by decide⟩, ⟨415499, 200000, by decide⟩),
   (⟨-811471, 500000, by decide⟩, ⟨-354639, 250000, by decide⟩),
   (⟨109043, 500000, by decide⟩, ⟨52809, 125000, by decide⟩),
   (⟨2082693, 1000000, by decide⟩, ⟨2287079, 1000000, by decide⟩),
   (⟨-3212873, 1000000, by decide⟩, ⟨-3008487, 1000000, by decide⟩),
   (⟨36787, 20000, by decide⟩, ⟨255467, 125000, by decide⟩),
   (⟨7863, 125000, by decide⟩, ⟨26729, 100000, by decide⟩),
   (⟨-60657, 250000, by decide⟩, ⟨-19121, 500000, by decide⟩),
   (⟨-509701, 1000000, by decide⟩, ⟨-61063, 200000, by decide⟩),
   (⟨-111213, 50000, by decide⟩, ⟨-1009937, 500000, by decide⟩),
   (⟨444609, 125000, by decide⟩, ⟨1880629, 500000, by decide⟩),
   (⟨-1553981, 500000, by decide⟩, ⟨-362947, 125000, by decide⟩),
   (⟨60799, 250000, by decide⟩, ⟨223791, 500000, by decide⟩),
   (⟨1498279, 1000000, by decide⟩, ⟨340533, 200000, by decide⟩),
   (⟨-3725597, 1000000, by decide⟩, ⟨-3521211, 1000000, by decide⟩),
   (⟨20297, 8000, by decide⟩, ⟨2741511, 1000000, by decide⟩),
   (⟨-1565243, 1000000, by decide⟩, ⟨-1360857, 1000000, by decide⟩),
   (⟨-1692093, 1000000, by decide⟩, ⟨-1487707, 1000000, by decide⟩),
   (⟨2917893, 1000000, by decide⟩, ⟨3122279, 1000000, by decide⟩),
   (⟨-3120623, 1000000, by decide⟩, ⟨-2916237, 1000000, by decide⟩),
   (⟨1189779, 1000000, by decide⟩, ⟨278833, 200000, by decide⟩),
   (⟨243547, 200000, by decide⟩, ⟨1422121, 1000000, by decide⟩),
   (⟨-1465527, 500000, by decide⟩, ⟨-681667, 250000, by decide⟩),
   (⟨2986653, 1000000, by decide⟩, ⟨3191039, 1000000, by decide⟩),
   (⟨-1070529, 1000000, by decide⟩, ⟨-866143, 1000000, by decide⟩),
   (⟨-216587, 200000, by decide⟩, ⟨-878549, 1000000, by decide⟩),
   (⟨65941, 25000, by decide⟩, ⟨1421013, 500000, by decide⟩),
   (⟨-1812963, 500000, by decide⟩, ⟨-171077, 50000, by decide⟩),
   (⟨36621, 31250, by decide⟩, ⟨688129, 500000, by decide⟩),
   (⟨331297, 500000, by decide⟩, ⟨43349, 50000, by decide⟩),
   (⟨-3582947, 1000000, by decide⟩, ⟨-3378561, 1000000, by decide⟩),
   (⟨162039, 50000, by decide⟩, ⟨1722583, 500000, by decide⟩),
   (⟨-2472517, 1000000, by decide⟩, ⟨-2268131, 1000000, by decide⟩),
   (⟨-1229701, 1000000, by decide⟩, ⟨-205063, 200000, by decide⟩),
   (⟨1935203, 500000, by decide⟩, ⟨509349, 125000, by decide⟩),
   (⟨-131871, 40000, by decide⟩, ⟨-3092389, 1000000, by decide⟩),
   (⟨929569, 500000, by decide⟩, ⟨515881, 250000, by decide⟩),
   (⟨198031, 500000, by decide⟩, ⟨9382, 15625, by decide⟩),
   (⟨-2316897, 1000000, by decide⟩, ⟨-2112511, 1000000, by decide⟩),
   (⟨3711917, 1000000, by decide⟩, ⟨3916303, 1000000, by decide⟩),
   (⟨-4242369, 1000000, by decide⟩, ⟨-4037983, 1000000, by decide⟩),
   (⟨-24859, 31250, by decide⟩, ⟨-295551, 500000, by decide⟩),
   (⟨3092523, 1000000, by decide⟩, ⟨3296909, 1000000, by decide⟩),
   (⟨-4118101, 1000000, by decide⟩, ⟨-782743, 200000, by decide⟩)]

theorem dhRs_ok : dhRowsOK dhF dhF dhRs := ⟨dhR_0, dhR_1, dhR_2, dhR_3, dhR_4, dhR_5, dhR_6, dhR_7, dhR_8, dhR_9, dhR_10, dhR_11, dhR_12, dhR_13, dhR_14, dhR_15, dhR_16, dhR_17, dhR_18, dhR_19, dhR_20, dhR_21, dhR_22, dhR_23, dhR_24, dhR_25, dhR_26, dhR_27, dhR_28, dhR_29, dhR_30, dhR_31, dhR_32, dhR_33, dhR_34, dhR_35, dhR_36, dhR_37, dhR_38, dhR_39, dhR_40, dhR_41, dhR_42, dhR_43, dhR_44, dhR_45, dhR_46, dhR_47, dhR_48, dhR_49, dhR_50, dhR_51, dhR_52, dhR_53, dhR_54, dhR_55, dhR_56, dhR_57, dhR_58, dhR_59, dhR_60, dhR_61, dhR_62, dhR_63, dhR_64, dhR_65, dhR_66, dhR_67, dhR_68, dhR_69, dhR_70, dhR_71, dhR_72, dhR_73, dhR_74, dhR_75, dhR_76, dhR_77, dhR_78, dhR_79, dhR_80, dhR_81, dhR_82, dhR_83, dhR_84, dhR_85, dhR_86, dhR_87, dhR_88, dhR_89, dhR_90, dhR_91, dhR_92, dhR_93, dhR_94, dhR_95, dhR_96, dhR_97, dhR_98, dhR_99, dhR_100, dhR_101, dhR_102, dhR_103, dhR_104, dhR_105, dhR_106, dhR_107, dhR_108, trivial⟩

theorem dhF_val : Q.Le (dhRowsI dhF dhRs).2 (-130000000) := by decide +kernel

/-- **The DH pairing is negative at `F`**: `⟨F, F⟩_DH ≤ −130000000` (Lean units). A control; RH stays open. -/
theorem dh_wflow_neg : R.Le (dhP 36 dh36 (dhVQ dhF) (dhVQ dhF)) (R.ofQ (-130000000)) :=
  R.le_trans (dhRows_in dhF dhF dhRs dhRs_ok).2 (R.ofQ_le dhF_val)

/-- **The DH analogue of Weil positivity fails**: not every vector has a nonnegative DH pairing. -/
theorem dh_not_pos : ¬ (∀ G : DHV, R.Le (R.ofQ 0) (dhP 36 dh36 G G)) := fun h =>
  absurd (R.ofQ_le_reflect (R.le_trans (h (dhVQ dhF)) dh_wflow_neg)) (by decide)

end Cx

end TDLean.Constructive
