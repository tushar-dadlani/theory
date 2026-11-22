/-
  TDLean.Constructive.CxDHLag1 -- **W1193: the Davenport–Heilbronn values `q_DH(m/36)` enclosed, `m = 0, …, 17`
  (the DH control)**.

  CONTROL, NOT PROGRESS ON RH. The Davenport–Heilbronn function is a function KNOWN TO VIOLATE ITS OWN Riemann
  hypothesis (zeros off the line); it has a functional equation of ζ's kind but no Euler product. The control
  (W1188–W1199) shows that the Weil-positivity criterion of moves 16–18 is a real constraint which the functional
  equation alone does not imply. Nothing here says anything about ζ; RH stays open.

  Per lag `m`: the literal frequency list `dhL_m = cosL 36 m` (`rfl`), the prime sum over `n ≤ Nw` in certified
  segments of at most 6 terms (one kernel check each, `Cx.dhSeg_cert`), and one check for the conductor and
  digamma terms (`Cx.dhq_lag`). Generator: `/home/dev/pureport/port308/dh/gen/gen_dhdata.py`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDHData

namespace TDLean.Constructive

open Q

set_option maxRecDepth 100000
set_option Elab.async false

namespace Cx

def dhL_0 : List (Q × Q) := [(⟨0, 36, by decide⟩, mq 3), (⟨36, 36, by decide⟩, -mq 2), (⟨36, 36, by decide⟩, -mq 2), (⟨72, 36, by decide⟩, invSucc 1), (⟨72, 36, by decide⟩, invSucc 1)]

theorem dhL_0_eq : cosL 36 dh36 0 = dhL_0 := rfl

theorem dhC_0_0 : InIv (dhPSseg dhL_0 0 6) (⟨2071242519, 1250000000000, by decide⟩, ⟨1656994019201, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_0 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_0_1 : InIv (dhPSseg dhL_0 6 1) (⟨17312464139, 1000000000000000, by decide⟩, ⟨865623407, 50000000000000, by decide⟩) :=
  dhSeg_cert dhL_0 dhPIt dhUI 6 1 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_0 : List (Nat × (Q × Q)) :=
  [(6, (⟨2071242519, 1250000000000, by decide⟩, ⟨1656994019201, 1000000000000000, by decide⟩)),
   (1, (⟨17312464139, 1000000000000000, by decide⟩, ⟨865623407, 50000000000000, by decide⟩))]

theorem dhLag_0 : InIv (dhqN 36 dh36 0) (dhTq 0) :=
  dhq_lag 0 dhL_0 dhL_0_eq 7 2 0 ⟨2, 1, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_0 rfl ⟨dhC_0_0, dhC_0_1, trivial⟩ (by decide +kernel)

def dhL_1 : List (Q × Q) := [(⟨1, 36, by decide⟩, mq 3), (⟨37, 36, by decide⟩, -mq 2), (⟨35, 36, by decide⟩, -mq 2), (⟨73, 36, by decide⟩, invSucc 1), (⟨71, 36, by decide⟩, invSucc 1)]

theorem dhL_1_eq : cosL 36 dh36 1 = dhL_1 := rfl

theorem dhC_1_0 : InIv (dhPSseg dhL_1 0 6) (⟨284169057393, 250000000000000, by decide⟩, ⟨1136676233573, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_1 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_1_1 : InIv (dhPSseg dhL_1 6 1) (⟨31010037051, 1000000000000000, by decide⟩, ⟨7752510263, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_1 dhPIt dhUI 6 1 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_1 : List (Nat × (Q × Q)) :=
  [(6, (⟨284169057393, 250000000000000, by decide⟩, ⟨1136676233573, 1000000000000000, by decide⟩)),
   (1, (⟨31010037051, 1000000000000000, by decide⟩, ⟨7752510263, 250000000000000, by decide⟩))]

theorem dhLag_1 : InIv (dhqN 36 dh36 1) (dhTq 1) :=
  dhq_lag 1 dhL_1 dhL_1_eq 7 20 140 ⟨73, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_1 rfl ⟨dhC_1_0, dhC_1_1, trivial⟩ (by decide +kernel)

def dhL_2 : List (Q × Q) := [(⟨2, 36, by decide⟩, mq 3), (⟨38, 36, by decide⟩, -mq 2), (⟨34, 36, by decide⟩, -mq 2), (⟨74, 36, by decide⟩, invSucc 1), (⟨70, 36, by decide⟩, invSucc 1)]

theorem dhL_2_eq : cosL 36 dh36 2 = dhL_2 := rfl

theorem dhC_2_0 : InIv (dhPSseg dhL_2 0 6) (⟨-42427712731, 100000000000000, by decide⟩, ⟨-424277123309, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_2 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_2_1 : InIv (dhPSseg dhL_2 6 1) (⟨36051464011, 500000000000000, by decide⟩, ⟨72102932023, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_2 dhPIt dhUI 6 1 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_2 : List (Nat × (Q × Q)) :=
  [(6, (⟨-42427712731, 100000000000000, by decide⟩, ⟨-424277123309, 1000000000000000, by decide⟩)),
   (1, (⟨36051464011, 500000000000000, by decide⟩, ⟨72102932023, 1000000000000000, by decide⟩))]

theorem dhLag_2 : InIv (dhqN 36 dh36 2) (dhTq 2) :=
  dhq_lag 2 dhL_2 dhL_2_eq 7 20 60 ⟨37, 18, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_2 rfl ⟨dhC_2_0, dhC_2_1, trivial⟩ (by decide +kernel)

def dhL_3 : List (Q × Q) := [(⟨3, 36, by decide⟩, mq 3), (⟨39, 36, by decide⟩, -mq 2), (⟨33, 36, by decide⟩, -mq 2), (⟨75, 36, by decide⟩, invSucc 1), (⟨69, 36, by decide⟩, invSucc 1)]

theorem dhL_3_eq : cosL 36 dh36 3 = dhL_3 := rfl

theorem dhC_3_0 : InIv (dhPSseg dhL_3 0 6) (⟨-1512933027723, 500000000000000, by decide⟩, ⟨-605173210289, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_3 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_3_1 : InIv (dhPSseg dhL_3 6 2) (⟨70979326363, 500000000000000, by decide⟩, ⟨141958656727, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_3 dhPIt dhUI 6 2 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_3 : List (Nat × (Q × Q)) :=
  [(6, (⟨-1512933027723, 500000000000000, by decide⟩, ⟨-605173210289, 200000000000000, by decide⟩)),
   (2, (⟨70979326363, 500000000000000, by decide⟩, ⟨141958656727, 1000000000000000, by decide⟩))]

theorem dhLag_3 : InIv (dhqN 36 dh36 3) (dhTq 3) :=
  dhq_lag 3 dhL_3 dhL_3_eq 8 19 60 ⟨25, 12, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_3 rfl ⟨dhC_3_0, dhC_3_1, trivial⟩ (by decide +kernel)

def dhL_4 : List (Q × Q) := [(⟨4, 36, by decide⟩, mq 3), (⟨40, 36, by decide⟩, -mq 2), (⟨32, 36, by decide⟩, -mq 2), (⟨76, 36, by decide⟩, invSucc 1), (⟨68, 36, by decide⟩, invSucc 1)]

theorem dhL_4_eq : cosL 36 dh36 4 = dhL_4 := rfl

theorem dhC_4_0 : InIv (dhPSseg dhL_4 0 6) (⟨-3333861060743, 500000000000000, by decide⟩, ⟨-1333544423497, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_4 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_4_1 : InIv (dhPSseg dhL_4 6 2) (⟨3854087689, 15625000000000, by decide⟩, ⟨246661616097, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_4 dhPIt dhUI 6 2 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_4 : List (Nat × (Q × Q)) :=
  [(6, (⟨-3333861060743, 500000000000000, by decide⟩, ⟨-1333544423497, 200000000000000, by decide⟩)),
   (2, (⟨3854087689, 15625000000000, by decide⟩, ⟨246661616097, 1000000000000000, by decide⟩))]

theorem dhLag_4 : InIv (dhqN 36 dh36 4) (dhTq 4) :=
  dhq_lag 4 dhL_4 dhL_4_eq 8 19 60 ⟨19, 9, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_4 rfl ⟨dhC_4_0, dhC_4_1, trivial⟩ (by decide +kernel)

def dhL_5 : List (Q × Q) := [(⟨5, 36, by decide⟩, mq 3), (⟨41, 36, by decide⟩, -mq 2), (⟨31, 36, by decide⟩, -mq 2), (⟨77, 36, by decide⟩, invSucc 1), (⟨67, 36, by decide⟩, invSucc 1)]

theorem dhL_5_eq : cosL 36 dh36 5 = dhL_5 := rfl

theorem dhC_5_0 : InIv (dhPSseg dhL_5 0 6) (⟨-283465553269, 25000000000000, by decide⟩, ⟨-11338622126759, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_5 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_5_1 : InIv (dhPSseg dhL_5 6 2) (⟨393415285433, 1000000000000000, by decide⟩, ⟨196707644717, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_5 dhPIt dhUI 6 2 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_5 : List (Nat × (Q × Q)) :=
  [(6, (⟨-283465553269, 25000000000000, by decide⟩, ⟨-11338622126759, 1000000000000000, by decide⟩)),
   (2, (⟨393415285433, 1000000000000000, by decide⟩, ⟨196707644717, 500000000000000, by decide⟩))]

theorem dhLag_5 : InIv (dhqN 36 dh36 5) (dhTq 5) :=
  dhq_lag 5 dhL_5 dhL_5_eq 8 19 20 ⟨77, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_5 rfl ⟨dhC_5_0, dhC_5_1, trivial⟩ (by decide +kernel)

def dhL_6 : List (Q × Q) := [(⟨6, 36, by decide⟩, mq 3), (⟨42, 36, by decide⟩, -mq 2), (⟨30, 36, by decide⟩, -mq 2), (⟨78, 36, by decide⟩, invSucc 1), (⟨66, 36, by decide⟩, invSucc 1)]

theorem dhL_6_eq : cosL 36 dh36 6 = dhL_6 := rfl

theorem dhC_6_0 : InIv (dhPSseg dhL_6 0 6) (⟨-17014973267179, 1000000000000000, by decide⟩, ⟨-8507486631589, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_6 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_6_1 : InIv (dhPSseg dhL_6 6 2) (⟨29472159829, 50000000000000, by decide⟩, ⟨589443200581, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_6 dhPIt dhUI 6 2 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_6 : List (Nat × (Q × Q)) :=
  [(6, (⟨-17014973267179, 1000000000000000, by decide⟩, ⟨-8507486631589, 500000000000000, by decide⟩)),
   (2, (⟨29472159829, 50000000000000, by decide⟩, ⟨589443200581, 1000000000000000, by decide⟩))]

theorem dhLag_6 : InIv (dhqN 36 dh36 6) (dhTq 6) :=
  dhq_lag 6 dhL_6 dhL_6_eq 8 19 20 ⟨13, 6, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_6 rfl ⟨dhC_6_0, dhC_6_1, trivial⟩ (by decide +kernel)

def dhL_7 : List (Q × Q) := [(⟨7, 36, by decide⟩, mq 3), (⟨43, 36, by decide⟩, -mq 2), (⟨29, 36, by decide⟩, -mq 2), (⟨79, 36, by decide⟩, invSucc 1), (⟨65, 36, by decide⟩, invSucc 1)]

theorem dhL_7_eq : cosL 36 dh36 7 = dhL_7 := rfl

theorem dhC_7_0 : InIv (dhPSseg dhL_7 0 6) (⟨-23672509687439, 1000000000000000, by decide⟩, ⟨-11836254841719, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_7 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_7_1 : InIv (dhPSseg dhL_7 6 2) (⟨841968869383, 1000000000000000, by decide⟩, ⟨105246109173, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_7 dhPIt dhUI 6 2 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_7 : List (Nat × (Q × Q)) :=
  [(6, (⟨-23672509687439, 1000000000000000, by decide⟩, ⟨-11836254841719, 500000000000000, by decide⟩)),
   (2, (⟨841968869383, 1000000000000000, by decide⟩, ⟨105246109173, 125000000000000, by decide⟩))]

theorem dhLag_7 : InIv (dhqN 36 dh36 7) (dhTq 7) :=
  dhq_lag 7 dhL_7 dhL_7_eq 8 19 20 ⟨79, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_7 rfl ⟨dhC_7_0, dhC_7_1, trivial⟩ (by decide +kernel)

def dhL_8 : List (Q × Q) := [(⟨8, 36, by decide⟩, mq 3), (⟨44, 36, by decide⟩, -mq 2), (⟨28, 36, by decide⟩, -mq 2), (⟨80, 36, by decide⟩, invSucc 1), (⟨64, 36, by decide⟩, invSucc 1)]

theorem dhL_8_eq : cosL 36 dh36 8 = dhL_8 := rfl

theorem dhC_8_0 : InIv (dhPSseg dhL_8 0 6) (⟨-31286399885769, 1000000000000000, by decide⟩, ⟨-3910799985221, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_8 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_8_1 : InIv (dhPSseg dhL_8 6 3) (⟨1155099818261, 1000000000000000, by decide⟩, ⟨577549911131, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_8 dhPIt dhUI 6 3 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_8 : List (Nat × (Q × Q)) :=
  [(6, (⟨-31286399885769, 1000000000000000, by decide⟩, ⟨-3910799985221, 125000000000000, by decide⟩)),
   (3, (⟨1155099818261, 1000000000000000, by decide⟩, ⟨577549911131, 500000000000000, by decide⟩))]

theorem dhLag_8 : InIv (dhqN 36 dh36 8) (dhTq 8) :=
  dhq_lag 8 dhL_8 dhL_8_eq 9 18 20 ⟨20, 9, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_8 rfl ⟨dhC_8_0, dhC_8_1, trivial⟩ (by decide +kernel)

def dhL_9 : List (Q × Q) := [(⟨9, 36, by decide⟩, mq 3), (⟨45, 36, by decide⟩, -mq 2), (⟨27, 36, by decide⟩, -mq 2), (⟨81, 36, by decide⟩, invSucc 1), (⟨63, 36, by decide⟩, invSucc 1)]

theorem dhL_9_eq : cosL 36 dh36 9 = dhL_9 := rfl

theorem dhC_9_0 : InIv (dhPSseg dhL_9 0 6) (⟨-7963800793867, 200000000000000, by decide⟩, ⟨-19909501982667, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_9 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_9_1 : InIv (dhPSseg dhL_9 6 3) (⟨303217077867, 200000000000000, by decide⟩, ⟨189510674167, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_9 dhPIt dhUI 6 3 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_9 : List (Nat × (Q × Q)) :=
  [(6, (⟨-7963800793867, 200000000000000, by decide⟩, ⟨-19909501982667, 500000000000000, by decide⟩)),
   (3, (⟨303217077867, 200000000000000, by decide⟩, ⟨189510674167, 125000000000000, by decide⟩))]

theorem dhLag_9 : InIv (dhqN 36 dh36 9) (dhTq 9) :=
  dhq_lag 9 dhL_9 dhL_9_eq 9 18 20 ⟨9, 4, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_9 rfl ⟨dhC_9_0, dhC_9_1, trivial⟩ (by decide +kernel)

def dhL_10 : List (Q × Q) := [(⟨10, 36, by decide⟩, mq 3), (⟨46, 36, by decide⟩, -mq 2), (⟨26, 36, by decide⟩, -mq 2), (⟨82, 36, by decide⟩, invSucc 1), (⟨62, 36, by decide⟩, invSucc 1)]

theorem dhL_10_eq : cosL 36 dh36 10 = dhL_10 := rfl

theorem dhC_10_0 : InIv (dhPSseg dhL_10 0 6) (⟨-9843996960681, 200000000000000, by decide⟩, ⟨-12304996199851, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_10 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_10_1 : InIv (dhPSseg dhL_10 6 3) (⟨1906499975457, 1000000000000000, by decide⟩, ⟨953249989729, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_10 dhPIt dhUI 6 3 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_10 : List (Nat × (Q × Q)) :=
  [(6, (⟨-9843996960681, 200000000000000, by decide⟩, ⟨-12304996199851, 250000000000000, by decide⟩)),
   (3, (⟨1906499975457, 1000000000000000, by decide⟩, ⟨953249989729, 500000000000000, by decide⟩))]

theorem dhLag_10 : InIv (dhqN 36 dh36 10) (dhTq 10) :=
  dhq_lag 10 dhL_10 dhL_10_eq 9 18 20 ⟨41, 18, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_10 rfl ⟨dhC_10_0, dhC_10_1, trivial⟩ (by decide +kernel)

def dhL_11 : List (Q × Q) := [(⟨11, 36, by decide⟩, mq 3), (⟨47, 36, by decide⟩, -mq 2), (⟨25, 36, by decide⟩, -mq 2), (⟨83, 36, by decide⟩, invSucc 1), (⟨61, 36, by decide⟩, invSucc 1)]

theorem dhL_11_eq : cosL 36 dh36 11 = dhL_11 := rfl

theorem dhC_11_0 : InIv (dhPSseg dhL_11 0 6) (⟨-59438461820343, 1000000000000000, by decide⟩, ⟨-29719230908171, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_11 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_11_1 : InIv (dhPSseg dhL_11 6 4) (⟨230791368303, 100000000000000, by decide⟩, ⟨2307913687031, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_11 dhPIt dhUI 6 4 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_11 : List (Nat × (Q × Q)) :=
  [(6, (⟨-59438461820343, 1000000000000000, by decide⟩, ⟨-29719230908171, 500000000000000, by decide⟩)),
   (4, (⟨230791368303, 100000000000000, by decide⟩, ⟨2307913687031, 1000000000000000, by decide⟩))]

theorem dhLag_11 : InIv (dhqN 36 dh36 11) (dhTq 11) :=
  dhq_lag 11 dhL_11 dhL_11_eq 10 17 0 ⟨83, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_11 rfl ⟨dhC_11_0, dhC_11_1, trivial⟩ (by decide +kernel)

def dhL_12 : List (Q × Q) := [(⟨12, 36, by decide⟩, mq 3), (⟨48, 36, by decide⟩, -mq 2), (⟨24, 36, by decide⟩, -mq 2), (⟨84, 36, by decide⟩, invSucc 1), (⟨60, 36, by decide⟩, invSucc 1)]

theorem dhL_12_eq : cosL 36 dh36 12 = dhL_12 := rfl

theorem dhC_12_0 : InIv (dhPSseg dhL_12 0 6) (⟨-14085252376837, 200000000000000, by decide⟩, ⟨-8803282735023, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_12 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_12_1 : InIv (dhPSseg dhL_12 6 4) (⟨2701896618453, 1000000000000000, by decide⟩, ⟨1350948311227, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_12 dhPIt dhUI 6 4 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_12 : List (Nat × (Q × Q)) :=
  [(6, (⟨-14085252376837, 200000000000000, by decide⟩, ⟨-8803282735023, 125000000000000, by decide⟩)),
   (4, (⟨2701896618453, 1000000000000000, by decide⟩, ⟨1350948311227, 500000000000000, by decide⟩))]

theorem dhLag_12 : InIv (dhqN 36 dh36 12) (dhTq 12) :=
  dhq_lag 12 dhL_12 dhL_12_eq 10 17 0 ⟨7, 3, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_12 rfl ⟨dhC_12_0, dhC_12_1, trivial⟩ (by decide +kernel)

def dhL_13 : List (Q × Q) := [(⟨13, 36, by decide⟩, mq 3), (⟨49, 36, by decide⟩, -mq 2), (⟨23, 36, by decide⟩, -mq 2), (⟨85, 36, by decide⟩, invSucc 1), (⟨59, 36, by decide⟩, invSucc 1)]

theorem dhL_13_eq : cosL 36 dh36 13 = dhL_13 := rfl

theorem dhC_13_0 : InIv (dhPSseg dhL_13 0 6) (⟨-82147672515043, 1000000000000000, by decide⟩, ⟨-41073836255521, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_13 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_13_1 : InIv (dhPSseg dhL_13 6 4) (⟨3070018888127, 1000000000000000, by decide⟩, ⟨95938090379, 31250000000000, by decide⟩) :=
  dhSeg_cert dhL_13 dhPIt dhUI 6 4 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_13 : List (Nat × (Q × Q)) :=
  [(6, (⟨-82147672515043, 1000000000000000, by decide⟩, ⟨-41073836255521, 500000000000000, by decide⟩)),
   (4, (⟨3070018888127, 1000000000000000, by decide⟩, ⟨95938090379, 31250000000000, by decide⟩))]

theorem dhLag_13 : InIv (dhqN 36 dh36 13) (dhTq 13) :=
  dhq_lag 13 dhL_13 dhL_13_eq 10 17 0 ⟨85, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_13 rfl ⟨dhC_13_0, dhC_13_1, trivial⟩ (by decide +kernel)

def dhL_14 : List (Q × Q) := [(⟨14, 36, by decide⟩, mq 3), (⟨50, 36, by decide⟩, -mq 2), (⟨22, 36, by decide⟩, -mq 2), (⟨86, 36, by decide⟩, invSucc 1), (⟨58, 36, by decide⟩, invSucc 1)]

theorem dhL_14_eq : cosL 36 dh36 14 = dhL_14 := rfl

theorem dhC_14_0 : InIv (dhPSseg dhL_14 0 6) (⟨-9457055053413, 100000000000000, by decide⟩, ⟨-94570550530129, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_14 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_14_1 : InIv (dhPSseg dhL_14 6 4) (⟨3393850598453, 1000000000000000, by decide⟩, ⟨1696925301227, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_14 dhPIt dhUI 6 4 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_14 : List (Nat × (Q × Q)) :=
  [(6, (⟨-9457055053413, 100000000000000, by decide⟩, ⟨-94570550530129, 1000000000000000, by decide⟩)),
   (4, (⟨3393850598453, 1000000000000000, by decide⟩, ⟨1696925301227, 500000000000000, by decide⟩))]

theorem dhLag_14 : InIv (dhqN 36 dh36 14) (dhTq 14) :=
  dhq_lag 14 dhL_14 dhL_14_eq 10 17 0 ⟨43, 18, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_14 rfl ⟨dhC_14_0, dhC_14_1, trivial⟩ (by decide +kernel)

def dhL_15 : List (Q × Q) := [(⟨15, 36, by decide⟩, mq 3), (⟨51, 36, by decide⟩, -mq 2), (⟨21, 36, by decide⟩, -mq 2), (⟨87, 36, by decide⟩, invSucc 1), (⟨57, 36, by decide⟩, invSucc 1)]

theorem dhL_15_eq : cosL 36 dh36 15 = dhL_15 := rfl

theorem dhC_15_0 : InIv (dhPSseg dhL_15 0 6) (⟨-10764164820651, 100000000000000, by decide⟩, ⟨-107641648202509, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_15 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_15_1 : InIv (dhPSseg dhL_15 6 5) (⟨365621382047, 100000000000000, by decide⟩, ⟨3656213824471, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_15 dhPIt dhUI 6 5 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_15 : List (Nat × (Q × Q)) :=
  [(6, (⟨-10764164820651, 100000000000000, by decide⟩, ⟨-107641648202509, 1000000000000000, by decide⟩)),
   (5, (⟨365621382047, 100000000000000, by decide⟩, ⟨3656213824471, 1000000000000000, by decide⟩))]

theorem dhLag_15 : InIv (dhqN 36 dh36 15) (dhTq 15) :=
  dhq_lag 15 dhL_15 dhL_15_eq 11 16 0 ⟨29, 12, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_15 rfl ⟨dhC_15_0, dhC_15_1, trivial⟩ (by decide +kernel)

def dhL_16 : List (Q × Q) := [(⟨16, 36, by decide⟩, mq 3), (⟨52, 36, by decide⟩, -mq 2), (⟨20, 36, by decide⟩, -mq 2), (⟨88, 36, by decide⟩, invSucc 1), (⟨56, 36, by decide⟩, invSucc 1)]

theorem dhL_16_eq : cosL 36 dh36 16 = dhL_16 := rfl

theorem dhC_16_0 : InIv (dhPSseg dhL_16 0 6) (⟨-60621891719437, 500000000000000, by decide⟩, ⟨-121243783434873, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_16 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_16_1 : InIv (dhPSseg dhL_16 6 5) (⟨1927007096291, 500000000000000, by decide⟩, ⟨3854014196583, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_16 dhPIt dhUI 6 5 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_16 : List (Nat × (Q × Q)) :=
  [(6, (⟨-60621891719437, 500000000000000, by decide⟩, ⟨-121243783434873, 1000000000000000, by decide⟩)),
   (5, (⟨1927007096291, 500000000000000, by decide⟩, ⟨3854014196583, 1000000000000000, by decide⟩))]

theorem dhLag_16 : InIv (dhqN 36 dh36 16) (dhTq 16) :=
  dhq_lag 16 dhL_16 dhL_16_eq 11 16 0 ⟨22, 9, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_16 rfl ⟨dhC_16_0, dhC_16_1, trivial⟩ (by decide +kernel)

def dhL_17 : List (Q × Q) := [(⟨17, 36, by decide⟩, mq 3), (⟨53, 36, by decide⟩, -mq 2), (⟨19, 36, by decide⟩, -mq 2), (⟨89, 36, by decide⟩, invSucc 1), (⟨55, 36, by decide⟩, invSucc 1)]

theorem dhL_17_eq : cosL 36 dh36 17 = dhL_17 := rfl

theorem dhC_17_0 : InIv (dhPSseg dhL_17 0 6) (⟨-6762385676679, 50000000000000, by decide⟩, ⟨-135247713529579, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_17 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_17_1 : InIv (dhPSseg dhL_17 6 5) (⟨3993024981647, 1000000000000000, by decide⟩, ⟨249564061603, 62500000000000, by decide⟩) :=
  dhSeg_cert dhL_17 dhPIt dhUI 6 5 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_17 : List (Nat × (Q × Q)) :=
  [(6, (⟨-6762385676679, 50000000000000, by decide⟩, ⟨-135247713529579, 1000000000000000, by decide⟩)),
   (5, (⟨3993024981647, 1000000000000000, by decide⟩, ⟨249564061603, 62500000000000, by decide⟩))]

theorem dhLag_17 : InIv (dhqN 36 dh36 17) (dhTq 17) :=
  dhq_lag 17 dhL_17 dhL_17_eq 11 16 0 ⟨89, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_17 rfl ⟨dhC_17_0, dhC_17_1, trivial⟩ (by decide +kernel)

end Cx

end TDLean.Constructive
