/-
  TDLean.Constructive.CxDHLag3 -- **W1195: the Davenport–Heilbronn values `q_DH(m/36)` enclosed, `m = 36, …, 53`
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

def dhL_36 : List (Q × Q) := [(⟨36, 36, by decide⟩, mq 3), (⟨72, 36, by decide⟩, -mq 2), (⟨0, 36, by decide⟩, -mq 2), (⟨108, 36, by decide⟩, invSucc 1), (⟨36, 36, by decide⟩, invSucc 1)]

theorem dhL_36_eq : cosL 36 dh36 36 = dhL_36 := rfl

theorem dhC_36_0 : InIv (dhPSseg dhL_36 0 6) (⟨-79463646622253, 250000000000000, by decide⟩, ⟨-317854586485011, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_36 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_36_1 : InIv (dhPSseg dhL_36 6 6) (⟨-4587414946057, 1000000000000000, by decide⟩, ⟨-573426867757, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_36 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_36_2 : InIv (dhPSseg dhL_36 12 6) (⟨-3091822846269, 250000000000000, by decide⟩, ⟨-494691655243, 40000000000000, by decide⟩) :=
  dhSeg_cert dhL_36 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_36_3 : InIv (dhPSseg dhL_36 18 2) (⟨-236970941, 7812500000000, by decide⟩, ⟨-30332276447, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_36 dhPIt dhUI 18 2 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_36 : List (Nat × (Q × Q)) :=
  [(6, (⟨-79463646622253, 250000000000000, by decide⟩, ⟨-317854586485011, 1000000000000000, by decide⟩)),
   (6, (⟨-4587414946057, 1000000000000000, by decide⟩, ⟨-573426867757, 125000000000000, by decide⟩)),
   (6, (⟨-3091822846269, 250000000000000, by decide⟩, ⟨-494691655243, 40000000000000, by decide⟩)),
   (2, (⟨-236970941, 7812500000000, by decide⟩, ⟨-30332276447, 1000000000000000, by decide⟩))]

theorem dhLag_36 : InIv (dhqN 36 dh36 36) (dhTq 36) :=
  dhq_lag 36 dhL_36 dhL_36_eq 20 7 0 ⟨3, 1, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_36 rfl ⟨dhC_36_0, dhC_36_1, dhC_36_2, dhC_36_3, trivial⟩ (by decide +kernel)

def dhL_37 : List (Q × Q) := [(⟨37, 36, by decide⟩, mq 3), (⟨73, 36, by decide⟩, -mq 2), (⟨1, 36, by decide⟩, -mq 2), (⟨109, 36, by decide⟩, invSucc 1), (⟨35, 36, by decide⟩, invSucc 1)]

theorem dhL_37_eq : cosL 36 dh36 37 = dhL_37 := rfl

theorem dhC_37_0 : InIv (dhPSseg dhL_37 0 6) (⟨-39607006840283, 125000000000000, by decide⟩, ⟨-316856054718263, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_37 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_37_1 : InIv (dhPSseg dhL_37 6 6) (⟨-2906462979447, 500000000000000, by decide⟩, ⟨-5812925954893, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_37 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_37_2 : InIv (dhPSseg dhL_37 12 6) (⟨-2989032501883, 200000000000000, by decide⟩, ⟨-7472581252707, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_37 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_37_3 : InIv (dhPSseg dhL_37 18 2) (⟨-102361372289, 1000000000000000, by decide⟩, ⟨-3198792759, 31250000000000, by decide⟩) :=
  dhSeg_cert dhL_37 dhPIt dhUI 18 2 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_37 : List (Nat × (Q × Q)) :=
  [(6, (⟨-39607006840283, 125000000000000, by decide⟩, ⟨-316856054718263, 1000000000000000, by decide⟩)),
   (6, (⟨-2906462979447, 500000000000000, by decide⟩, ⟨-5812925954893, 1000000000000000, by decide⟩)),
   (6, (⟨-2989032501883, 200000000000000, by decide⟩, ⟨-7472581252707, 500000000000000, by decide⟩)),
   (2, (⟨-102361372289, 1000000000000000, by decide⟩, ⟨-3198792759, 31250000000000, by decide⟩))]

theorem dhLag_37 : InIv (dhqN 36 dh36 37) (dhTq 37) :=
  dhq_lag 37 dhL_37 dhL_37_eq 20 61 140 ⟨109, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_37 rfl ⟨dhC_37_0, dhC_37_1, dhC_37_2, dhC_37_3, trivial⟩ (by decide +kernel)

def dhL_38 : List (Q × Q) := [(⟨38, 36, by decide⟩, mq 3), (⟨74, 36, by decide⟩, -mq 2), (⟨2, 36, by decide⟩, -mq 2), (⟨110, 36, by decide⟩, invSucc 1), (⟨34, 36, by decide⟩, invSucc 1)]

theorem dhL_38_eq : cosL 36 dh36 38 = dhL_38 := rfl

theorem dhC_38_0 : InIv (dhPSseg dhL_38 0 6) (⟨-62900089059, 200000000000, by decide⟩, ⟨-314500445290999, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_38 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_38_1 : InIv (dhPSseg dhL_38 6 6) (⟨-450057147323, 62500000000000, by decide⟩, ⟨-7200914353167, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_38 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_38_2 : InIv (dhPSseg dhL_38 12 6) (⟨-8903905298793, 500000000000000, by decide⟩, ⟨-3561562118717, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_38 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_38_3 : InIv (dhPSseg dhL_38 18 3) (⟨-242369975821, 1000000000000000, by decide⟩, ⟨-12118498591, 50000000000000, by decide⟩) :=
  dhSeg_cert dhL_38 dhPIt dhUI 18 3 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_38 : List (Nat × (Q × Q)) :=
  [(6, (⟨-62900089059, 200000000000, by decide⟩, ⟨-314500445290999, 1000000000000000, by decide⟩)),
   (6, (⟨-450057147323, 62500000000000, by decide⟩, ⟨-7200914353167, 1000000000000000, by decide⟩)),
   (6, (⟨-8903905298793, 500000000000000, by decide⟩, ⟨-3561562118717, 200000000000000, by decide⟩)),
   (3, (⟨-242369975821, 1000000000000000, by decide⟩, ⟨-12118498591, 50000000000000, by decide⟩))]

theorem dhLag_38 : InIv (dhqN 36 dh36 38) (dhTq 38) :=
  dhq_lag 38 dhL_38 dhL_38_eq 21 60 60 ⟨55, 18, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_38 rfl ⟨dhC_38_0, dhC_38_1, dhC_38_2, dhC_38_3, trivial⟩ (by decide +kernel)

def dhL_39 : List (Q × Q) := [(⟨39, 36, by decide⟩, mq 3), (⟨75, 36, by decide⟩, -mq 2), (⟨3, 36, by decide⟩, -mq 2), (⟨111, 36, by decide⟩, invSucc 1), (⟨33, 36, by decide⟩, invSucc 1)]

theorem dhL_39_eq : cosL 36 dh36 39 = dhL_39 := rfl

theorem dhC_39_0 : InIv (dhPSseg dhL_39 0 6) (⟨-38845899097519, 125000000000000, by decide⟩, ⟨-310767192776151, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_39 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_39_1 : InIv (dhPSseg dhL_39 6 6) (⟨-4390510419937, 500000000000000, by decide⟩, ⟨-8781020835873, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_39 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_39_2 : InIv (dhPSseg dhL_39 12 6) (⟨-20962458185773, 1000000000000000, by decide⟩, ⟨-5240614545443, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_39 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_39_3 : InIv (dhPSseg dhL_39 18 3) (⟨-231434642217, 500000000000000, by decide⟩, ⟨-462869280433, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_39 dhPIt dhUI 18 3 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_39 : List (Nat × (Q × Q)) :=
  [(6, (⟨-38845899097519, 125000000000000, by decide⟩, ⟨-310767192776151, 1000000000000000, by decide⟩)),
   (6, (⟨-4390510419937, 500000000000000, by decide⟩, ⟨-8781020835873, 1000000000000000, by decide⟩)),
   (6, (⟨-20962458185773, 1000000000000000, by decide⟩, ⟨-5240614545443, 250000000000000, by decide⟩)),
   (3, (⟨-231434642217, 500000000000000, by decide⟩, ⟨-462869280433, 1000000000000000, by decide⟩))]

theorem dhLag_39 : InIv (dhqN 36 dh36 39) (dhTq 39) :=
  dhq_lag 39 dhL_39 dhL_39_eq 21 60 60 ⟨37, 12, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_39 rfl ⟨dhC_39_0, dhC_39_1, dhC_39_2, dhC_39_3, trivial⟩ (by decide +kernel)

def dhL_40 : List (Q × Q) := [(⟨40, 36, by decide⟩, mq 3), (⟨76, 36, by decide⟩, -mq 2), (⟨4, 36, by decide⟩, -mq 2), (⟨112, 36, by decide⟩, invSucc 1), (⟨32, 36, by decide⟩, invSucc 1)]

theorem dhL_40_eq : cosL 36 dh36 40 = dhL_40 := rfl

theorem dhC_40_0 : InIv (dhPSseg dhL_40 0 6) (⟨-152818142200339, 500000000000000, by decide⟩, ⟨-305636284396677, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_40 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_40_1 : InIv (dhPSseg dhL_40 6 6) (⟨-10583071594659, 1000000000000000, by decide⟩, ⟨-5291535795329, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_40 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_40_2 : InIv (dhPSseg dhL_40 12 6) (⟨-4883265562031, 200000000000000, by decide⟩, ⟨-12208163903077, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_40 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_40_3 : InIv (dhPSseg dhL_40 18 4) (⟨-95413933069, 125000000000000, by decide⟩, ⟨-763311460551, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_40 dhPIt dhUI 18 4 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_40 : List (Nat × (Q × Q)) :=
  [(6, (⟨-152818142200339, 500000000000000, by decide⟩, ⟨-305636284396677, 1000000000000000, by decide⟩)),
   (6, (⟨-10583071594659, 1000000000000000, by decide⟩, ⟨-5291535795329, 500000000000000, by decide⟩)),
   (6, (⟨-4883265562031, 200000000000000, by decide⟩, ⟨-12208163903077, 500000000000000, by decide⟩)),
   (4, (⟨-95413933069, 125000000000000, by decide⟩, ⟨-763311460551, 1000000000000000, by decide⟩))]

theorem dhLag_40 : InIv (dhqN 36 dh36 40) (dhTq 40) :=
  dhq_lag 40 dhL_40 dhL_40_eq 22 59 60 ⟨28, 9, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_40 rfl ⟨dhC_40_0, dhC_40_1, dhC_40_2, dhC_40_3, trivial⟩ (by decide +kernel)

def dhL_41 : List (Q × Q) := [(⟨41, 36, by decide⟩, mq 3), (⟨77, 36, by decide⟩, -mq 2), (⟨5, 36, by decide⟩, -mq 2), (⟨113, 36, by decide⟩, invSucc 1), (⟨31, 36, by decide⟩, invSucc 1)]

theorem dhL_41_eq : cosL 36 dh36 41 = dhL_41 := rfl

theorem dhC_41_0 : InIv (dhPSseg dhL_41 0 6) (⟨-299103989521513, 1000000000000000, by decide⟩, ⟨-37387998689689, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_41 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_41_1 : InIv (dhPSseg dhL_41 6 6) (⟨-1579672925333, 125000000000000, by decide⟩, ⟨-12637383398663, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_41 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_41_2 : InIv (dhPSseg dhL_41 12 6) (⟨-14088321003457, 500000000000000, by decide⟩, ⟨-28176642002913, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_41 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_41_3 : InIv (dhPSseg dhL_41 18 5) (⟨-1142268088897, 1000000000000000, by decide⟩, ⟨-35695877653, 31250000000000, by decide⟩) :=
  dhSeg_cert dhL_41 dhPIt dhUI 18 5 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_41 : List (Nat × (Q × Q)) :=
  [(6, (⟨-299103989521513, 1000000000000000, by decide⟩, ⟨-37387998689689, 125000000000000, by decide⟩)),
   (6, (⟨-1579672925333, 125000000000000, by decide⟩, ⟨-12637383398663, 1000000000000000, by decide⟩)),
   (6, (⟨-14088321003457, 500000000000000, by decide⟩, ⟨-28176642002913, 1000000000000000, by decide⟩)),
   (5, (⟨-1142268088897, 1000000000000000, by decide⟩, ⟨-35695877653, 31250000000000, by decide⟩))]

theorem dhLag_41 : InIv (dhqN 36 dh36 41) (dhTq 41) :=
  dhq_lag 41 dhL_41 dhL_41_eq 23 58 20 ⟨113, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_41 rfl ⟨dhC_41_0, dhC_41_1, dhC_41_2, dhC_41_3, trivial⟩ (by decide +kernel)

def dhL_42 : List (Q × Q) := [(⟨42, 36, by decide⟩, mq 3), (⟨78, 36, by decide⟩, -mq 2), (⟨6, 36, by decide⟩, -mq 2), (⟨114, 36, by decide⟩, invSucc 1), (⟨30, 36, by decide⟩, invSucc 1)]

theorem dhL_42_eq : cosL 36 dh36 42 = dhL_42 := rfl

theorem dhC_42_0 : InIv (dhPSseg dhL_42 0 6) (⟨-145592565969863, 500000000000000, by decide⟩, ⟨-11647405277429, 40000000000000, by decide⟩) :=
  dhSeg_cert dhL_42 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_42_1 : InIv (dhPSseg dhL_42 6 6) (⟨-1497435322321, 100000000000000, by decide⟩, ⟨-14974353219209, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_42 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_42_2 : InIv (dhPSseg dhL_42 12 6) (⟨-32250623312231, 1000000000000000, by decide⟩, ⟨-3225062330823, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_42 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_42_3 : InIv (dhPSseg dhL_42 18 5) (⟨-799887992983, 500000000000000, by decide⟩, ⟨-319955196393, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_42 dhPIt dhUI 18 5 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_42 : List (Nat × (Q × Q)) :=
  [(6, (⟨-145592565969863, 500000000000000, by decide⟩, ⟨-11647405277429, 40000000000000, by decide⟩)),
   (6, (⟨-1497435322321, 100000000000000, by decide⟩, ⟨-14974353219209, 1000000000000000, by decide⟩)),
   (6, (⟨-32250623312231, 1000000000000000, by decide⟩, ⟨-3225062330823, 100000000000000, by decide⟩)),
   (5, (⟨-799887992983, 500000000000000, by decide⟩, ⟨-319955196393, 200000000000000, by decide⟩))]

theorem dhLag_42 : InIv (dhqN 36 dh36 42) (dhTq 42) :=
  dhq_lag 42 dhL_42 dhL_42_eq 23 58 20 ⟨19, 6, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_42 rfl ⟨dhC_42_0, dhC_42_1, dhC_42_2, dhC_42_3, trivial⟩ (by decide +kernel)

def dhL_43 : List (Q × Q) := [(⟨43, 36, by decide⟩, mq 3), (⟨79, 36, by decide⟩, -mq 2), (⟨7, 36, by decide⟩, -mq 2), (⟨115, 36, by decide⟩, invSucc 1), (⟨29, 36, by decide⟩, invSucc 1)]

theorem dhL_43_eq : cosL 36 dh36 43 = dhL_43 := rfl

theorem dhC_43_0 : InIv (dhPSseg dhL_43 0 6) (⟨-281895544993201, 1000000000000000, by decide⟩, ⟨-704738862473, 2500000000000, by decide⟩) :=
  dhSeg_cert dhL_43 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_43_1 : InIv (dhPSseg dhL_43 6 6) (⟨-17624378015621, 1000000000000000, by decide⟩, ⟨-881218900581, 50000000000000, by decide⟩) :=
  dhSeg_cert dhL_43 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_43_2 : InIv (dhPSseg dhL_43 12 6) (⟨-36645494262287, 1000000000000000, by decide⟩, ⟨-18322747129143, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_43 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_43_3 : InIv (dhPSseg dhL_43 18 6) (⟨-42797755937, 20000000000000, by decide⟩, ⟨-2139887792849, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_43 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_43 : List (Nat × (Q × Q)) :=
  [(6, (⟨-281895544993201, 1000000000000000, by decide⟩, ⟨-704738862473, 2500000000000, by decide⟩)),
   (6, (⟨-17624378015621, 1000000000000000, by decide⟩, ⟨-881218900581, 50000000000000, by decide⟩)),
   (6, (⟨-36645494262287, 1000000000000000, by decide⟩, ⟨-18322747129143, 500000000000000, by decide⟩)),
   (6, (⟨-42797755937, 20000000000000, by decide⟩, ⟨-2139887792849, 1000000000000000, by decide⟩))]

theorem dhLag_43 : InIv (dhqN 36 dh36 43) (dhTq 43) :=
  dhq_lag 43 dhL_43 dhL_43_eq 24 57 20 ⟨115, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_43 rfl ⟨dhC_43_0, dhC_43_1, dhC_43_2, dhC_43_3, trivial⟩ (by decide +kernel)

def dhL_44 : List (Q × Q) := [(⟨44, 36, by decide⟩, mq 3), (⟨80, 36, by decide⟩, -mq 2), (⟨8, 36, by decide⟩, -mq 2), (⟨116, 36, by decide⟩, invSucc 1), (⟨28, 36, by decide⟩, invSucc 1)]

theorem dhL_44_eq : cosL 36 dh36 44 = dhL_44 := rfl

theorem dhC_44_0 : InIv (dhPSseg dhL_44 0 6) (⟨-10850042480793, 40000000000000, by decide⟩, ⟨-16953191375989, 62500000000000, by decide⟩) :=
  dhSeg_cert dhL_44 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_44_1 : InIv (dhPSseg dhL_44 6 6) (⟨-20605390701513, 1000000000000000, by decide⟩, ⟨-2575673837189, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_44 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_44_2 : InIv (dhPSseg dhL_44 12 6) (⟨-20684238696631, 500000000000000, by decide⟩, ⟨-41368477389261, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_44 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_44_3 : InIv (dhPSseg dhL_44 18 6) (⟨-2766345662227, 1000000000000000, by decide⟩, ⟨-1383172829113, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_44 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_44_4 : InIv (dhPSseg dhL_44 24 1) (⟨-2001, 1000000000000000, by decide⟩, ⟨2001, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_44 dhPIt dhUI 24 1 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_44 : List (Nat × (Q × Q)) :=
  [(6, (⟨-10850042480793, 40000000000000, by decide⟩, ⟨-16953191375989, 62500000000000, by decide⟩)),
   (6, (⟨-20605390701513, 1000000000000000, by decide⟩, ⟨-2575673837189, 125000000000000, by decide⟩)),
   (6, (⟨-20684238696631, 500000000000000, by decide⟩, ⟨-41368477389261, 1000000000000000, by decide⟩)),
   (6, (⟨-2766345662227, 1000000000000000, by decide⟩, ⟨-1383172829113, 500000000000000, by decide⟩)),
   (1, (⟨-2001, 1000000000000000, by decide⟩, ⟨2001, 1000000000000000, by decide⟩))]

theorem dhLag_44 : InIv (dhqN 36 dh36 44) (dhTq 44) :=
  dhq_lag 44 dhL_44 dhL_44_eq 25 56 20 ⟨29, 9, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_44 rfl ⟨dhC_44_0, dhC_44_1, dhC_44_2, dhC_44_3, dhC_44_4, trivial⟩ (by decide +kernel)

def dhL_45 : List (Q × Q) := [(⟨45, 36, by decide⟩, mq 3), (⟨81, 36, by decide⟩, -mq 2), (⟨9, 36, by decide⟩, -mq 2), (⟨117, 36, by decide⟩, invSucc 1), (⟨27, 36, by decide⟩, invSucc 1)]

theorem dhL_45_eq : cosL 36 dh36 45 = dhL_45 := rfl

theorem dhC_45_0 : InIv (dhPSseg dhL_45 0 6) (⟨-64816879089371, 250000000000000, by decide⟩, ⟨-259267516353483, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_45 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_45_1 : InIv (dhPSseg dhL_45 6 6) (⟨-23867891529307, 1000000000000000, by decide⟩, ⟨-11933945762653, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_45 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_45_2 : InIv (dhPSseg dhL_45 12 6) (⟨-23213397620669, 500000000000000, by decide⟩, ⟨-46426795237337, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_45 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_45_3 : InIv (dhPSseg dhL_45 18 6) (⟨-3482089387179, 1000000000000000, by decide⟩, ⟨-1741044691589, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_45 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_45_4 : InIv (dhPSseg dhL_45 24 1) (⟨-2001, 1000000000000000, by decide⟩, ⟨2001, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_45 dhPIt dhUI 24 1 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_45 : List (Nat × (Q × Q)) :=
  [(6, (⟨-64816879089371, 250000000000000, by decide⟩, ⟨-259267516353483, 1000000000000000, by decide⟩)),
   (6, (⟨-23867891529307, 1000000000000000, by decide⟩, ⟨-11933945762653, 500000000000000, by decide⟩)),
   (6, (⟨-23213397620669, 500000000000000, by decide⟩, ⟨-46426795237337, 1000000000000000, by decide⟩)),
   (6, (⟨-3482089387179, 1000000000000000, by decide⟩, ⟨-1741044691589, 500000000000000, by decide⟩)),
   (1, (⟨-2001, 1000000000000000, by decide⟩, ⟨2001, 1000000000000000, by decide⟩))]

theorem dhLag_45 : InIv (dhqN 36 dh36 45) (dhTq 45) :=
  dhq_lag 45 dhL_45 dhL_45_eq 25 56 20 ⟨13, 4, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_45 rfl ⟨dhC_45_0, dhC_45_1, dhC_45_2, dhC_45_3, dhC_45_4, trivial⟩ (by decide +kernel)

def dhL_46 : List (Q × Q) := [(⟨46, 36, by decide⟩, mq 3), (⟨82, 36, by decide⟩, -mq 2), (⟨10, 36, by decide⟩, -mq 2), (⟨118, 36, by decide⟩, invSucc 1), (⟨26, 36, by decide⟩, invSucc 1)]

theorem dhL_46_eq : cosL 36 dh36 46 = dhL_46 := rfl

theorem dhC_46_0 : InIv (dhPSseg dhL_46 0 6) (⟨-3843136583501, 15625000000000, by decide⟩, ⟨-245960741340063, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_46 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_46_1 : InIv (dhPSseg dhL_46 6 6) (⟨-13669840467181, 500000000000000, by decide⟩, ⟨-27339680930361, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_46 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_46_2 : InIv (dhPSseg dhL_46 12 6) (⟨-6478458792837, 125000000000000, by decide⟩, ⟨-10365534067739, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_46 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_46_3 : InIv (dhPSseg dhL_46 18 6) (⟨-2145018453241, 500000000000000, by decide⟩, ⟨-4290036902481, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_46 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_46_4 : InIv (dhPSseg dhL_46 24 2) (⟨689093487, 500000000000000, by decide⟩, ⟨55127639, 40000000000000, by decide⟩) :=
  dhSeg_cert dhL_46 dhPIt dhUI 24 2 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_46 : List (Nat × (Q × Q)) :=
  [(6, (⟨-3843136583501, 15625000000000, by decide⟩, ⟨-245960741340063, 1000000000000000, by decide⟩)),
   (6, (⟨-13669840467181, 500000000000000, by decide⟩, ⟨-27339680930361, 1000000000000000, by decide⟩)),
   (6, (⟨-6478458792837, 125000000000000, by decide⟩, ⟨-10365534067739, 200000000000000, by decide⟩)),
   (6, (⟨-2145018453241, 500000000000000, by decide⟩, ⟨-4290036902481, 1000000000000000, by decide⟩)),
   (2, (⟨689093487, 500000000000000, by decide⟩, ⟨55127639, 40000000000000, by decide⟩))]

theorem dhLag_46 : InIv (dhqN 36 dh36 46) (dhTq 46) :=
  dhq_lag 46 dhL_46 dhL_46_eq 26 55 0 ⟨59, 18, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_46 rfl ⟨dhC_46_0, dhC_46_1, dhC_46_2, dhC_46_3, dhC_46_4, trivial⟩ (by decide +kernel)

def dhL_47 : List (Q × Q) := [(⟨47, 36, by decide⟩, mq 3), (⟨83, 36, by decide⟩, -mq 2), (⟨11, 36, by decide⟩, -mq 2), (⟨119, 36, by decide⟩, invSucc 1), (⟨25, 36, by decide⟩, invSucc 1)]

theorem dhL_47_eq : cosL 36 dh36 47 = dhL_47 := rfl

theorem dhC_47_0 : InIv (dhPSseg dhL_47 0 6) (⟨-231346570317451, 1000000000000000, by decide⟩, ⟨-4626931406269, 20000000000000, by decide⟩) :=
  dhSeg_cert dhL_47 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_47_1 : InIv (dhPSseg dhL_47 6 6) (⟨-30948542206221, 1000000000000000, by decide⟩, ⟨-1547427110111, 50000000000000, by decide⟩) :=
  dhSeg_cert dhL_47 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_47_2 : InIv (dhPSseg dhL_47 12 6) (⟨-57578325233517, 1000000000000000, by decide⟩, ⟨-14394581307379, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_47 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_47_3 : InIv (dhPSseg dhL_47 18 6) (⟨-5193106154913, 1000000000000000, by decide⟩, ⟨-10142785451, 1953125000000, by decide⟩) :=
  dhSeg_cert dhL_47 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_47_4 : InIv (dhPSseg dhL_47 24 3) (⟨19323305561, 1000000000000000, by decide⟩, ⟨9661654781, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_47 dhPIt dhUI 24 3 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_47 : List (Nat × (Q × Q)) :=
  [(6, (⟨-231346570317451, 1000000000000000, by decide⟩, ⟨-4626931406269, 20000000000000, by decide⟩)),
   (6, (⟨-30948542206221, 1000000000000000, by decide⟩, ⟨-1547427110111, 50000000000000, by decide⟩)),
   (6, (⟨-57578325233517, 1000000000000000, by decide⟩, ⟨-14394581307379, 250000000000000, by decide⟩)),
   (6, (⟨-5193106154913, 1000000000000000, by decide⟩, ⟨-10142785451, 1953125000000, by decide⟩)),
   (3, (⟨19323305561, 1000000000000000, by decide⟩, ⟨9661654781, 500000000000000, by decide⟩))]

theorem dhLag_47 : InIv (dhqN 36 dh36 47) (dhTq 47) :=
  dhq_lag 47 dhL_47 dhL_47_eq 27 54 0 ⟨119, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_47 rfl ⟨dhC_47_0, dhC_47_1, dhC_47_2, dhC_47_3, dhC_47_4, trivial⟩ (by decide +kernel)

def dhL_48 : List (Q × Q) := [(⟨48, 36, by decide⟩, mq 3), (⟨84, 36, by decide⟩, -mq 2), (⟨12, 36, by decide⟩, -mq 2), (⟨120, 36, by decide⟩, invSucc 1), (⟨24, 36, by decide⟩, invSucc 1)]

theorem dhL_48_eq : cosL 36 dh36 48 = dhL_48 := rfl

theorem dhC_48_0 : InIv (dhPSseg dhL_48 0 6) (⟨-53860039939403, 250000000000000, by decide⟩, ⟨-215440159753611, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_48 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_48_1 : InIv (dhPSseg dhL_48 6 6) (⟨-3462225863443, 100000000000000, by decide⟩, ⟨-34622258630429, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_48 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_48_2 : InIv (dhPSseg dhL_48 12 6) (⟨-63685982449981, 1000000000000000, by decide⟩, ⟨-3184299122299, 50000000000000, by decide⟩) :=
  dhSeg_cert dhL_48 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_48_3 : InIv (dhPSseg dhL_48 18 6) (⟨-387138441703, 62500000000000, by decide⟩, ⟨-6194215063247, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_48 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_48_4 : InIv (dhPSseg dhL_48 24 4) (⟨19231145801, 250000000000000, by decide⟩, ⟨15384917441, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_48 dhPIt dhUI 24 4 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_48 : List (Nat × (Q × Q)) :=
  [(6, (⟨-53860039939403, 250000000000000, by decide⟩, ⟨-215440159753611, 1000000000000000, by decide⟩)),
   (6, (⟨-3462225863443, 100000000000000, by decide⟩, ⟨-34622258630429, 1000000000000000, by decide⟩)),
   (6, (⟨-63685982449981, 1000000000000000, by decide⟩, ⟨-3184299122299, 50000000000000, by decide⟩)),
   (6, (⟨-387138441703, 62500000000000, by decide⟩, ⟨-6194215063247, 1000000000000000, by decide⟩)),
   (4, (⟨19231145801, 250000000000000, by decide⟩, ⟨15384917441, 200000000000000, by decide⟩))]

theorem dhLag_48 : InIv (dhqN 36 dh36 48) (dhTq 48) :=
  dhq_lag 48 dhL_48 dhL_48_eq 28 53 0 ⟨10, 3, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_48 rfl ⟨dhC_48_0, dhC_48_1, dhC_48_2, dhC_48_3, dhC_48_4, trivial⟩ (by decide +kernel)

def dhL_49 : List (Q × Q) := [(⟨49, 36, by decide⟩, mq 3), (⟨85, 36, by decide⟩, -mq 2), (⟨13, 36, by decide⟩, -mq 2), (⟨121, 36, by decide⟩, invSucc 1), (⟨23, 36, by decide⟩, invSucc 1)]

theorem dhL_49_eq : cosL 36 dh36 49 = dhL_49 := rfl

theorem dhC_49_0 : InIv (dhPSseg dhL_49 0 6) (⟨-12390846936281, 62500000000000, by decide⟩, ⟨-39650710195299, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_49 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_49_1 : InIv (dhPSseg dhL_49 6 6) (⟨-9572153377133, 250000000000000, by decide⟩, ⟨-38288613504531, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_49 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_49_2 : InIv (dhPSseg dhL_49 12 6) (⟨-70157864528271, 1000000000000000, by decide⟩, ⟨-7015786452427, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_49 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_49_3 : InIv (dhPSseg dhL_49 18 6) (⟨-7296281578263, 1000000000000000, by decide⟩, ⟨-3648140787131, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_49 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_49_4 : InIv (dhPSseg dhL_49 24 4) (⟨99248560367, 500000000000000, by decide⟩, ⟨39699424947, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_49 dhPIt dhUI 24 4 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_49 : List (Nat × (Q × Q)) :=
  [(6, (⟨-12390846936281, 62500000000000, by decide⟩, ⟨-39650710195299, 200000000000000, by decide⟩)),
   (6, (⟨-9572153377133, 250000000000000, by decide⟩, ⟨-38288613504531, 1000000000000000, by decide⟩)),
   (6, (⟨-70157864528271, 1000000000000000, by decide⟩, ⟨-7015786452427, 100000000000000, by decide⟩)),
   (6, (⟨-7296281578263, 1000000000000000, by decide⟩, ⟨-3648140787131, 500000000000000, by decide⟩)),
   (4, (⟨99248560367, 500000000000000, by decide⟩, ⟨39699424947, 200000000000000, by decide⟩))]

theorem dhLag_49 : InIv (dhqN 36 dh36 49) (dhTq 49) :=
  dhq_lag 49 dhL_49 dhL_49_eq 28 53 0 ⟨121, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_49 rfl ⟨dhC_49_0, dhC_49_1, dhC_49_2, dhC_49_3, dhC_49_4, trivial⟩ (by decide +kernel)

def dhL_50 : List (Q × Q) := [(⟨50, 36, by decide⟩, mq 3), (⟨86, 36, by decide⟩, -mq 2), (⟨14, 36, by decide⟩, -mq 2), (⟨122, 36, by decide⟩, invSucc 1), (⟨22, 36, by decide⟩, invSucc 1)]

theorem dhL_50_eq : cosL 36 dh36 50 = dhL_50 := rfl

theorem dhC_50_0 : InIv (dhPSseg dhL_50 0 6) (⟨-89898954731453, 500000000000000, by decide⟩, ⟨-35959581891781, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_50 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_50_1 : InIv (dhPSseg dhL_50 6 6) (⟨-4187539011807, 100000000000000, by decide⟩, ⟨-41875390114069, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_50 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_50_2 : InIv (dhPSseg dhL_50 12 6) (⟨-38500597002283, 500000000000000, by decide⟩, ⟨-15400238800113, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_50 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_50_3 : InIv (dhPSseg dhL_50 18 6) (⟨-8502223622737, 1000000000000000, by decide⟩, ⟨-531388976171, 62500000000000, by decide⟩) :=
  dhSeg_cert dhL_50 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_50_4 : InIv (dhPSseg dhL_50 24 5) (⟨205514582589, 500000000000000, by decide⟩, ⟨411029169179, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_50 dhPIt dhUI 24 5 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_50 : List (Nat × (Q × Q)) :=
  [(6, (⟨-89898954731453, 500000000000000, by decide⟩, ⟨-35959581891781, 200000000000000, by decide⟩)),
   (6, (⟨-4187539011807, 100000000000000, by decide⟩, ⟨-41875390114069, 1000000000000000, by decide⟩)),
   (6, (⟨-38500597002283, 500000000000000, by decide⟩, ⟨-15400238800113, 200000000000000, by decide⟩)),
   (6, (⟨-8502223622737, 1000000000000000, by decide⟩, ⟨-531388976171, 62500000000000, by decide⟩)),
   (5, (⟨205514582589, 500000000000000, by decide⟩, ⟨411029169179, 1000000000000000, by decide⟩))]

theorem dhLag_50 : InIv (dhqN 36 dh36 50) (dhTq 50) :=
  dhq_lag 50 dhL_50 dhL_50_eq 29 52 0 ⟨61, 18, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_50 rfl ⟨dhC_50_0, dhC_50_1, dhC_50_2, dhC_50_3, dhC_50_4, trivial⟩ (by decide +kernel)

def dhL_51 : List (Q × Q) := [(⟨51, 36, by decide⟩, mq 3), (⟨87, 36, by decide⟩, -mq 2), (⟨15, 36, by decide⟩, -mq 2), (⟨123, 36, by decide⟩, invSucc 1), (⟨21, 36, by decide⟩, invSucc 1)]

theorem dhL_51_eq : cosL 36 dh36 51 = dhL_51 := rfl

theorem dhC_51_0 : InIv (dhPSseg dhL_51 0 6) (⟨-160116057913771, 1000000000000000, by decide⟩, ⟨-16011605790977, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_51 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_51_1 : InIv (dhPSseg dhL_51 6 6) (⟨-5664422451393, 125000000000000, by decide⟩, ⟨-45315379607143, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_51 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_51_2 : InIv (dhPSseg dhL_51 12 6) (⟨-10527899176881, 125000000000000, by decide⟩, ⟨-84223193411047, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_51 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_51_3 : InIv (dhPSseg dhL_51 18 6) (⟨-2453739783861, 250000000000000, by decide⟩, ⟨-9814959131443, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_51 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_51_4 : InIv (dhPSseg dhL_51 24 6) (⟨729359558213, 1000000000000000, by decide⟩, ⟨364679781107, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_51 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_51 : List (Nat × (Q × Q)) :=
  [(6, (⟨-160116057913771, 1000000000000000, by decide⟩, ⟨-16011605790977, 100000000000000, by decide⟩)),
   (6, (⟨-5664422451393, 125000000000000, by decide⟩, ⟨-45315379607143, 1000000000000000, by decide⟩)),
   (6, (⟨-10527899176881, 125000000000000, by decide⟩, ⟨-84223193411047, 1000000000000000, by decide⟩)),
   (6, (⟨-2453739783861, 250000000000000, by decide⟩, ⟨-9814959131443, 1000000000000000, by decide⟩)),
   (6, (⟨729359558213, 1000000000000000, by decide⟩, ⟨364679781107, 500000000000000, by decide⟩))]

theorem dhLag_51 : InIv (dhqN 36 dh36 51) (dhTq 51) :=
  dhq_lag 51 dhL_51 dhL_51_eq 30 51 0 ⟨41, 12, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_51 rfl ⟨dhC_51_0, dhC_51_1, dhC_51_2, dhC_51_3, dhC_51_4, trivial⟩ (by decide +kernel)

def dhL_52 : List (Q × Q) := [(⟨52, 36, by decide⟩, mq 3), (⟨88, 36, by decide⟩, -mq 2), (⟨16, 36, by decide⟩, -mq 2), (⟨124, 36, by decide⟩, invSucc 1), (⟨20, 36, by decide⟩, invSucc 1)]

theorem dhL_52_eq : cosL 36 dh36 52 = dhL_52 := rfl

theorem dhC_52_0 : InIv (dhPSseg dhL_52 0 6) (⟨-5573868823183, 40000000000000, by decide⟩, ⟨-69673360287787, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_52 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_52_1 : InIv (dhPSseg dhL_52 6 6) (⟨-4859770740531, 100000000000000, by decide⟩, ⟨-48597707401309, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_52 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_52_2 : InIv (dhPSseg dhL_52 12 6) (⟨-45915542647949, 500000000000000, by decide⟩, ⟨-91831085291897, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_52 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_52_3 : InIv (dhPSseg dhL_52 18 6) (⟨-11237406051161, 1000000000000000, by decide⟩, ⟨-280935151179, 25000000000000, by decide⟩) :=
  dhSeg_cert dhL_52 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_52_4 : InIv (dhPSseg dhL_52 24 6) (⟨232413843687, 200000000000000, by decide⟩, ⟨290517305609, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_52 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_52_5 : InIv (dhPSseg dhL_52 30 1) (⟨184643051, 1000000000000000, by decide⟩, ⟨46161763, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_52 dhPIt dhUI 30 1 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_52 : List (Nat × (Q × Q)) :=
  [(6, (⟨-5573868823183, 40000000000000, by decide⟩, ⟨-69673360287787, 500000000000000, by decide⟩)),
   (6, (⟨-4859770740531, 100000000000000, by decide⟩, ⟨-48597707401309, 1000000000000000, by decide⟩)),
   (6, (⟨-45915542647949, 500000000000000, by decide⟩, ⟨-91831085291897, 1000000000000000, by decide⟩)),
   (6, (⟨-11237406051161, 1000000000000000, by decide⟩, ⟨-280935151179, 25000000000000, by decide⟩)),
   (6, (⟨232413843687, 200000000000000, by decide⟩, ⟨290517305609, 250000000000000, by decide⟩)),
   (1, (⟨184643051, 1000000000000000, by decide⟩, ⟨46161763, 250000000000000, by decide⟩))]

theorem dhLag_52 : InIv (dhqN 36 dh36 52) (dhTq 52) :=
  dhq_lag 52 dhL_52 dhL_52_eq 31 50 0 ⟨31, 9, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_52 rfl ⟨dhC_52_0, dhC_52_1, dhC_52_2, dhC_52_3, dhC_52_4, dhC_52_5, trivial⟩ (by decide +kernel)

def dhL_53 : List (Q × Q) := [(⟨53, 36, by decide⟩, mq 3), (⟨89, 36, by decide⟩, -mq 2), (⟨17, 36, by decide⟩, -mq 2), (⟨125, 36, by decide⟩, invSucc 1), (⟨19, 36, by decide⟩, invSucc 1)]

theorem dhL_53_eq : cosL 36 dh36 53 = dhL_53 := rfl

theorem dhC_53_0 : InIv (dhPSseg dhL_53 0 6) (⟨-117646712613307, 1000000000000000, by decide⟩, ⟨-58823356304653, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_53 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_53_1 : InIv (dhPSseg dhL_53 6 6) (⟨-51746969431941, 1000000000000000, by decide⟩, ⟨-2587348471397, 50000000000000, by decide⟩) :=
  dhSeg_cert dhL_53 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_53_2 : InIv (dhPSseg dhL_53 12 6) (⟨-99832092183297, 1000000000000000, by decide⟩, ⟨-3119752880603, 31250000000000, by decide⟩) :=
  dhSeg_cert dhL_53 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_53_3 : InIv (dhPSseg dhL_53 18 6) (⟨-2554496460933, 200000000000000, by decide⟩, ⟨-1596560287583, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_53 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_53_4 : InIv (dhPSseg dhL_53 24 6) (⟨429425084429, 250000000000000, by decide⟩, ⟨1717700341717, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_53 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_53_5 : InIv (dhPSseg dhL_53 30 2) (⟨9025494863, 1000000000000000, by decide⟩, ⟨564093679, 62500000000000, by decide⟩) :=
  dhSeg_cert dhL_53 dhPIt dhUI 30 2 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_53 : List (Nat × (Q × Q)) :=
  [(6, (⟨-117646712613307, 1000000000000000, by decide⟩, ⟨-58823356304653, 500000000000000, by decide⟩)),
   (6, (⟨-51746969431941, 1000000000000000, by decide⟩, ⟨-2587348471397, 50000000000000, by decide⟩)),
   (6, (⟨-99832092183297, 1000000000000000, by decide⟩, ⟨-3119752880603, 31250000000000, by decide⟩)),
   (6, (⟨-2554496460933, 200000000000000, by decide⟩, ⟨-1596560287583, 125000000000000, by decide⟩)),
   (6, (⟨429425084429, 250000000000000, by decide⟩, ⟨1717700341717, 1000000000000000, by decide⟩)),
   (2, (⟨9025494863, 1000000000000000, by decide⟩, ⟨564093679, 62500000000000, by decide⟩))]

theorem dhLag_53 : InIv (dhqN 36 dh36 53) (dhTq 53) :=
  dhq_lag 53 dhL_53 dhL_53_eq 32 49 0 ⟨125, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_53 rfl ⟨dhC_53_0, dhC_53_1, dhC_53_2, dhC_53_3, dhC_53_4, dhC_53_5, trivial⟩ (by decide +kernel)

end Cx

end TDLean.Constructive
