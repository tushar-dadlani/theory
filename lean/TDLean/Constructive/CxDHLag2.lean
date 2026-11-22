/-
  TDLean.Constructive.CxDHLag2 -- **W1194: the Davenport–Heilbronn values `q_DH(m/36)` enclosed, `m = 18, …, 35`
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

def dhL_18 : List (Q × Q) := [(⟨18, 36, by decide⟩, mq 3), (⟨54, 36, by decide⟩, -mq 2), (⟨18, 36, by decide⟩, -mq 2), (⟨90, 36, by decide⟩, invSucc 1), (⟨54, 36, by decide⟩, invSucc 1)]

theorem dhL_18_eq : cosL 36 dh36 18 = dhL_18 := rfl

theorem dhC_18_0 : InIv (dhPSseg dhL_18 0 6) (⟨-149524195792987, 1000000000000000, by decide⟩, ⟨-74762097894493, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_18 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_18_1 : InIv (dhPSseg dhL_18 6 6) (⟨163158379739, 40000000000000, by decide⟩, ⟨1019739874369, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_18 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_18 : List (Nat × (Q × Q)) :=
  [(6, (⟨-149524195792987, 1000000000000000, by decide⟩, ⟨-74762097894493, 500000000000000, by decide⟩)),
   (6, (⟨163158379739, 40000000000000, by decide⟩, ⟨1019739874369, 250000000000000, by decide⟩))]

theorem dhLag_18 : InIv (dhqN 36 dh36 18) (dhTq 18) :=
  dhq_lag 18 dhL_18 dhL_18_eq 12 15 0 ⟨5, 2, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_18 rfl ⟨dhC_18_0, dhC_18_1, trivial⟩ (by decide +kernel)

def dhL_19 : List (Q × Q) := [(⟨19, 36, by decide⟩, mq 3), (⟨55, 36, by decide⟩, -mq 2), (⟨17, 36, by decide⟩, -mq 2), (⟨91, 36, by decide⟩, invSucc 1), (⟨53, 36, by decide⟩, invSucc 1)]

theorem dhL_19_eq : cosL 36 dh36 19 = dhL_19 := rfl

theorem dhC_19_0 : InIv (dhPSseg dhL_19 0 6) (⟨-3278879750389, 20000000000000, by decide⟩, ⟨-163943987515449, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_19 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_19_1 : InIv (dhPSseg dhL_19 6 6) (⟨411378115017, 100000000000000, by decide⟩, ⟨4113781154171, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_19 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_19 : List (Nat × (Q × Q)) :=
  [(6, (⟨-3278879750389, 20000000000000, by decide⟩, ⟨-163943987515449, 1000000000000000, by decide⟩)),
   (6, (⟨411378115017, 100000000000000, by decide⟩, ⟨4113781154171, 1000000000000000, by decide⟩))]

theorem dhLag_19 : InIv (dhqN 36 dh36 19) (dhTq 19) :=
  dhq_lag 19 dhL_19 dhL_19_eq 12 15 0 ⟨91, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_19 rfl ⟨dhC_19_0, dhC_19_1, trivial⟩ (by decide +kernel)

def dhL_20 : List (Q × Q) := [(⟨20, 36, by decide⟩, mq 3), (⟨56, 36, by decide⟩, -mq 2), (⟨16, 36, by decide⟩, -mq 2), (⟨92, 36, by decide⟩, invSucc 1), (⟨52, 36, by decide⟩, invSucc 1)]

theorem dhL_20_eq : cosL 36 dh36 20 = dhL_20 := rfl

theorem dhC_20_0 : InIv (dhPSseg dhL_20 0 6) (⟨-5574307687979, 31250000000000, by decide⟩, ⟨-178377846011327, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_20 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_20_1 : InIv (dhPSseg dhL_20 6 6) (⟨4096104752281, 1000000000000000, by decide⟩, ⟨2048052378141, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_20 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_20 : List (Nat × (Q × Q)) :=
  [(6, (⟨-5574307687979, 31250000000000, by decide⟩, ⟨-178377846011327, 1000000000000000, by decide⟩)),
   (6, (⟨4096104752281, 1000000000000000, by decide⟩, ⟨2048052378141, 500000000000000, by decide⟩))]

theorem dhLag_20 : InIv (dhqN 36 dh36 20) (dhTq 20) :=
  dhq_lag 20 dhL_20 dhL_20_eq 12 15 0 ⟨23, 9, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_20 rfl ⟨dhC_20_0, dhC_20_1, trivial⟩ (by decide +kernel)

def dhL_21 : List (Q × Q) := [(⟨21, 36, by decide⟩, mq 3), (⟨57, 36, by decide⟩, -mq 2), (⟨15, 36, by decide⟩, -mq 2), (⟨93, 36, by decide⟩, invSucc 1), (⟨51, 36, by decide⟩, invSucc 1)]

theorem dhL_21_eq : cosL 36 dh36 21 = dhL_21 := rfl

theorem dhC_21_0 : InIv (dhPSseg dhL_21 0 6) (⟨-192696528582979, 1000000000000000, by decide⟩, ⟨-96348264289489, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_21 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_21_1 : InIv (dhPSseg dhL_21 6 6) (⟨804885487173, 200000000000000, by decide⟩, ⟨2012213719933, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_21 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_21_2 : InIv (dhPSseg dhL_21 12 1) (⟨-82181851, 250000000000000, by decide⟩, ⟨-328723403, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_21 dhPIt dhUI 12 1 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_21 : List (Nat × (Q × Q)) :=
  [(6, (⟨-192696528582979, 1000000000000000, by decide⟩, ⟨-96348264289489, 500000000000000, by decide⟩)),
   (6, (⟨804885487173, 200000000000000, by decide⟩, ⟨2012213719933, 500000000000000, by decide⟩)),
   (1, (⟨-82181851, 250000000000000, by decide⟩, ⟨-328723403, 1000000000000000, by decide⟩))]

theorem dhLag_21 : InIv (dhqN 36 dh36 21) (dhTq 21) :=
  dhq_lag 21 dhL_21 dhL_21_eq 13 14 0 ⟨31, 12, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_21 rfl ⟨dhC_21_0, dhC_21_1, dhC_21_2, trivial⟩ (by decide +kernel)

def dhL_22 : List (Q × Q) := [(⟨22, 36, by decide⟩, mq 3), (⟨58, 36, by decide⟩, -mq 2), (⟨14, 36, by decide⟩, -mq 2), (⟨94, 36, by decide⟩, invSucc 1), (⟨50, 36, by decide⟩, invSucc 1)]

theorem dhL_22_eq : cosL 36 dh36 22 = dhL_22 := rfl

theorem dhC_22_0 : InIv (dhPSseg dhL_22 0 6) (⟨-206770792524761, 1000000000000000, by decide⟩, ⟨-5169269813019, 25000000000000, by decide⟩) :=
  dhSeg_cert dhL_22 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_22_1 : InIv (dhPSseg dhL_22 6 6) (⟨194862316849, 50000000000000, by decide⟩, ⟨3897246340981, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_22 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_22_2 : InIv (dhPSseg dhL_22 12 1) (⟨-1040859241, 200000000000000, by decide⟩, ⟨-1301073051, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_22 dhPIt dhUI 12 1 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_22 : List (Nat × (Q × Q)) :=
  [(6, (⟨-206770792524761, 1000000000000000, by decide⟩, ⟨-5169269813019, 25000000000000, by decide⟩)),
   (6, (⟨194862316849, 50000000000000, by decide⟩, ⟨3897246340981, 1000000000000000, by decide⟩)),
   (1, (⟨-1040859241, 200000000000000, by decide⟩, ⟨-1301073051, 250000000000000, by decide⟩))]

theorem dhLag_22 : InIv (dhqN 36 dh36 22) (dhTq 22) :=
  dhq_lag 22 dhL_22 dhL_22_eq 13 14 0 ⟨47, 18, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_22 rfl ⟨dhC_22_0, dhC_22_1, dhC_22_2, trivial⟩ (by decide +kernel)

def dhL_23 : List (Q × Q) := [(⟨23, 36, by decide⟩, mq 3), (⟨59, 36, by decide⟩, -mq 2), (⟨13, 36, by decide⟩, -mq 2), (⟨95, 36, by decide⟩, invSucc 1), (⟨49, 36, by decide⟩, invSucc 1)]

theorem dhL_23_eq : cosL 36 dh36 23 = dhL_23 := rfl

theorem dhC_23_0 : InIv (dhPSseg dhL_23 0 6) (⟨-220474410294113, 1000000000000000, by decide⟩, ⟨-3444912660783, 15625000000000, by decide⟩) :=
  dhSeg_cert dhL_23 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_23_1 : InIv (dhPSseg dhL_23 6 6) (⟨3713058591687, 1000000000000000, by decide⟩, ⟨464132324461, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_23 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_23_2 : InIv (dhPSseg dhL_23 12 1) (⟨-2138676343, 100000000000000, by decide⟩, ⟨-21386759429, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_23 dhPIt dhUI 12 1 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_23 : List (Nat × (Q × Q)) :=
  [(6, (⟨-220474410294113, 1000000000000000, by decide⟩, ⟨-3444912660783, 15625000000000, by decide⟩)),
   (6, (⟨3713058591687, 1000000000000000, by decide⟩, ⟨464132324461, 125000000000000, by decide⟩)),
   (1, (⟨-2138676343, 100000000000000, by decide⟩, ⟨-21386759429, 1000000000000000, by decide⟩))]

theorem dhLag_23 : InIv (dhqN 36 dh36 23) (dhTq 23) :=
  dhq_lag 23 dhL_23 dhL_23_eq 13 14 0 ⟨95, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_23 rfl ⟨dhC_23_0, dhC_23_1, dhC_23_2, trivial⟩ (by decide +kernel)

def dhL_24 : List (Q × Q) := [(⟨24, 36, by decide⟩, mq 3), (⟨60, 36, by decide⟩, -mq 2), (⟨12, 36, by decide⟩, -mq 2), (⟨96, 36, by decide⟩, invSucc 1), (⟨48, 36, by decide⟩, invSucc 1)]

theorem dhL_24_eq : cosL 36 dh36 24 = dhL_24 := rfl

theorem dhC_24_0 : InIv (dhPSseg dhL_24 0 6) (⟨-233697137934071, 1000000000000000, by decide⟩, ⟨-23369713793007, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_24 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_24_1 : InIv (dhPSseg dhL_24 6 6) (⟨1735180668021, 500000000000000, by decide⟩, ⟨3470361340043, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_24 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_24_2 : InIv (dhPSseg dhL_24 12 2) (⟨-29939912219, 500000000000000, by decide⟩, ⟨-59879820437, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_24 dhPIt dhUI 12 2 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_24 : List (Nat × (Q × Q)) :=
  [(6, (⟨-233697137934071, 1000000000000000, by decide⟩, ⟨-23369713793007, 100000000000000, by decide⟩)),
   (6, (⟨1735180668021, 500000000000000, by decide⟩, ⟨3470361340043, 1000000000000000, by decide⟩)),
   (2, (⟨-29939912219, 500000000000000, by decide⟩, ⟨-59879820437, 1000000000000000, by decide⟩))]

theorem dhLag_24 : InIv (dhqN 36 dh36 24) (dhTq 24) :=
  dhq_lag 24 dhL_24 dhL_24_eq 14 13 0 ⟨8, 3, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_24 rfl ⟨dhC_24_0, dhC_24_1, dhC_24_2, trivial⟩ (by decide +kernel)

def dhL_25 : List (Q × Q) := [(⟨25, 36, by decide⟩, mq 3), (⟨61, 36, by decide⟩, -mq 2), (⟨11, 36, by decide⟩, -mq 2), (⟨97, 36, by decide⟩, invSucc 1), (⟨47, 36, by decide⟩, invSucc 1)]

theorem dhL_25_eq : cosL 36 dh36 25 = dhL_25 := rfl

theorem dhC_25_0 : InIv (dhPSseg dhL_25 0 6) (⟨-246334007228807, 1000000000000000, by decide⟩, ⟨-123167003612403, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_25 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_25_1 : InIv (dhPSseg dhL_25 6 6) (⟨395956463263, 125000000000000, by decide⟩, ⟨633530342021, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_25 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_25_2 : InIv (dhPSseg dhL_25 12 2) (⟨-29758942847, 200000000000000, by decide⟩, ⟨-74397355117, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_25 dhPIt dhUI 12 2 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_25 : List (Nat × (Q × Q)) :=
  [(6, (⟨-246334007228807, 1000000000000000, by decide⟩, ⟨-123167003612403, 500000000000000, by decide⟩)),
   (6, (⟨395956463263, 125000000000000, by decide⟩, ⟨633530342021, 200000000000000, by decide⟩)),
   (2, (⟨-29758942847, 200000000000000, by decide⟩, ⟨-74397355117, 500000000000000, by decide⟩))]

theorem dhLag_25 : InIv (dhqN 36 dh36 25) (dhTq 25) :=
  dhq_lag 25 dhL_25 dhL_25_eq 14 13 0 ⟨97, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_25 rfl ⟨dhC_25_0, dhC_25_1, dhC_25_2, trivial⟩ (by decide +kernel)

def dhL_26 : List (Q × Q) := [(⟨26, 36, by decide⟩, mq 3), (⟨62, 36, by decide⟩, -mq 2), (⟨10, 36, by decide⟩, -mq 2), (⟨98, 36, by decide⟩, invSucc 1), (⟨46, 36, by decide⟩, invSucc 1)]

theorem dhL_26_eq : cosL 36 dh36 26 = dhL_26 := rfl

theorem dhC_26_0 : InIv (dhPSseg dhL_26 0 6) (⟨-64568669881177, 250000000000000, by decide⟩, ⟨-258274679520707, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_26 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_26_1 : InIv (dhPSseg dhL_26 6 6) (⟨2803426837933, 1000000000000000, by decide⟩, ⟨1401713420967, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_26 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_26_2 : InIv (dhPSseg dhL_26 12 3) (⟨-160299032269, 500000000000000, by decide⟩, ⟨-320598060537, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_26 dhPIt dhUI 12 3 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_26 : List (Nat × (Q × Q)) :=
  [(6, (⟨-64568669881177, 250000000000000, by decide⟩, ⟨-258274679520707, 1000000000000000, by decide⟩)),
   (6, (⟨2803426837933, 1000000000000000, by decide⟩, ⟨1401713420967, 500000000000000, by decide⟩)),
   (3, (⟨-160299032269, 500000000000000, by decide⟩, ⟨-320598060537, 1000000000000000, by decide⟩))]

theorem dhLag_26 : InIv (dhqN 36 dh36 26) (dhTq 26) :=
  dhq_lag 26 dhL_26 dhL_26_eq 15 12 0 ⟨49, 18, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_26 rfl ⟨dhC_26_0, dhC_26_1, dhC_26_2, trivial⟩ (by decide +kernel)

def dhL_27 : List (Q × Q) := [(⟨27, 36, by decide⟩, mq 3), (⟨63, 36, by decide⟩, -mq 2), (⟨9, 36, by decide⟩, -mq 2), (⟨99, 36, by decide⟩, invSucc 1), (⟨45, 36, by decide⟩, invSucc 1)]

theorem dhL_27_eq : cosL 36 dh36 27 = dhL_27 := rfl

theorem dhC_27_0 : InIv (dhPSseg dhL_27 0 6) (⟨-269390125184053, 1000000000000000, by decide⟩, ⟨-67347531295013, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_27 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_27_1 : InIv (dhPSseg dhL_27 6 6) (⟨1188091933793, 500000000000000, by decide⟩, ⟨2376183871587, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_27 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_27_2 : InIv (dhPSseg dhL_27 12 3) (⟨-37984781751, 62500000000000, by decide⟩, ⟨-121551300803, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_27 dhPIt dhUI 12 3 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_27 : List (Nat × (Q × Q)) :=
  [(6, (⟨-269390125184053, 1000000000000000, by decide⟩, ⟨-67347531295013, 250000000000000, by decide⟩)),
   (6, (⟨1188091933793, 500000000000000, by decide⟩, ⟨2376183871587, 1000000000000000, by decide⟩)),
   (3, (⟨-37984781751, 62500000000000, by decide⟩, ⟨-121551300803, 200000000000000, by decide⟩))]

theorem dhLag_27 : InIv (dhqN 36 dh36 27) (dhTq 27) :=
  dhq_lag 27 dhL_27 dhL_27_eq 15 12 20 ⟨11, 4, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_27 rfl ⟨dhC_27_0, dhC_27_1, dhC_27_2, trivial⟩ (by decide +kernel)

def dhL_28 : List (Q × Q) := [(⟨28, 36, by decide⟩, mq 3), (⟨64, 36, by decide⟩, -mq 2), (⟨8, 36, by decide⟩, -mq 2), (⟨100, 36, by decide⟩, invSucc 1), (⟨44, 36, by decide⟩, invSucc 1)]

theorem dhL_28_eq : cosL 36 dh36 28 = dhL_28 := rfl

theorem dhC_28_0 : InIv (dhPSseg dhL_28 0 6) (⟨-139773626710803, 500000000000000, by decide⟩, ⟨-55909450683521, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_28 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_28_1 : InIv (dhPSseg dhL_28 6 6) (⟨942209965561, 500000000000000, by decide⟩, ⟨1884419935123, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_28 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_28_2 : InIv (dhPSseg dhL_28 12 4) (⟨-260681010313, 250000000000000, by decide⟩, ⟨-1042724037251, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_28 dhPIt dhUI 12 4 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_28 : List (Nat × (Q × Q)) :=
  [(6, (⟨-139773626710803, 500000000000000, by decide⟩, ⟨-55909450683521, 200000000000000, by decide⟩)),
   (6, (⟨942209965561, 500000000000000, by decide⟩, ⟨1884419935123, 1000000000000000, by decide⟩)),
   (4, (⟨-260681010313, 250000000000000, by decide⟩, ⟨-1042724037251, 1000000000000000, by decide⟩))]

theorem dhLag_28 : InIv (dhqN 36 dh36 28) (dhTq 28) :=
  dhq_lag 28 dhL_28 dhL_28_eq 16 11 20 ⟨25, 9, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_28 rfl ⟨dhC_28_0, dhC_28_1, dhC_28_2, trivial⟩ (by decide +kernel)

def dhL_29 : List (Q × Q) := [(⟨29, 36, by decide⟩, mq 3), (⟨65, 36, by decide⟩, -mq 2), (⟨7, 36, by decide⟩, -mq 2), (⟨101, 36, by decide⟩, invSucc 1), (⟨43, 36, by decide⟩, invSucc 1)]

theorem dhL_29_eq : cosL 36 dh36 29 = dhL_29 := rfl

theorem dhC_29_0 : InIv (dhPSseg dhL_29 0 6) (⟨-144307573591881, 500000000000000, by decide⟩, ⟨-288615147179761, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_29 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_29_1 : InIv (dhPSseg dhL_29 6 6) (⟨6633160823, 5000000000000, by decide⟩, ⟨1326632168601, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_29 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_29_2 : InIv (dhPSseg dhL_29 12 4) (⟨-827382474747, 500000000000000, by decide⟩, ⟨-1654764945493, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_29 dhPIt dhUI 12 4 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_29 : List (Nat × (Q × Q)) :=
  [(6, (⟨-144307573591881, 500000000000000, by decide⟩, ⟨-288615147179761, 1000000000000000, by decide⟩)),
   (6, (⟨6633160823, 5000000000000, by decide⟩, ⟨1326632168601, 1000000000000000, by decide⟩)),
   (4, (⟨-827382474747, 500000000000000, by decide⟩, ⟨-1654764945493, 1000000000000000, by decide⟩))]

theorem dhLag_29 : InIv (dhqN 36 dh36 29) (dhTq 29) :=
  dhq_lag 29 dhL_29 dhL_29_eq 16 11 20 ⟨101, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_29 rfl ⟨dhC_29_0, dhC_29_1, dhC_29_2, trivial⟩ (by decide +kernel)

def dhL_30 : List (Q × Q) := [(⟨30, 36, by decide⟩, mq 3), (⟨66, 36, by decide⟩, -mq 2), (⟨6, 36, by decide⟩, -mq 2), (⟨102, 36, by decide⟩, invSucc 1), (⟨42, 36, by decide⟩, invSucc 1)]

theorem dhL_30_eq : cosL 36 dh36 30 = dhL_30 := rfl

theorem dhC_30_0 : InIv (dhPSseg dhL_30 0 6) (⟨-37064209798063, 125000000000000, by decide⟩, ⟨-296513678380503, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_30 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_30_1 : InIv (dhPSseg dhL_30 6 6) (⟨350658852039, 500000000000000, by decide⟩, ⟨701317708079, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_30 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_30_2 : InIv (dhPSseg dhL_30 12 5) (⟨-2465757925847, 1000000000000000, by decide⟩, ⟨-1232878960923, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_30 dhPIt dhUI 12 5 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_30 : List (Nat × (Q × Q)) :=
  [(6, (⟨-37064209798063, 125000000000000, by decide⟩, ⟨-296513678380503, 1000000000000000, by decide⟩)),
   (6, (⟨350658852039, 500000000000000, by decide⟩, ⟨701317708079, 1000000000000000, by decide⟩)),
   (5, (⟨-2465757925847, 1000000000000000, by decide⟩, ⟨-1232878960923, 500000000000000, by decide⟩))]

theorem dhLag_30 : InIv (dhqN 36 dh36 30) (dhTq 30) :=
  dhq_lag 30 dhL_30 dhL_30_eq 17 10 20 ⟨17, 6, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_30 rfl ⟨dhC_30_0, dhC_30_1, dhC_30_2, trivial⟩ (by decide +kernel)

def dhL_31 : List (Q × Q) := [(⟨31, 36, by decide⟩, mq 3), (⟨67, 36, by decide⟩, -mq 2), (⟨5, 36, by decide⟩, -mq 2), (⟨103, 36, by decide⟩, invSucc 1), (⟨41, 36, by decide⟩, invSucc 1)]

theorem dhL_31_eq : cosL 36 dh36 31 = dhL_31 := rfl

theorem dhC_31_0 : InIv (dhPSseg dhL_31 0 6) (⟨-303213952486059, 1000000000000000, by decide⟩, ⟨-151606976241029, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_31 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_31_1 : InIv (dhPSseg dhL_31 6 6) (⟨3486842807, 500000000000000, by decide⟩, ⟨1394737923, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_31 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_31_2 : InIv (dhPSseg dhL_31 12 5) (⟨-3495429680591, 1000000000000000, by decide⟩, ⟨-349542967659, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_31 dhPIt dhUI 12 5 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_31 : List (Nat × (Q × Q)) :=
  [(6, (⟨-303213952486059, 1000000000000000, by decide⟩, ⟨-151606976241029, 500000000000000, by decide⟩)),
   (6, (⟨3486842807, 500000000000000, by decide⟩, ⟨1394737923, 200000000000000, by decide⟩)),
   (5, (⟨-3495429680591, 1000000000000000, by decide⟩, ⟨-349542967659, 100000000000000, by decide⟩))]

theorem dhLag_31 : InIv (dhqN 36 dh36 31) (dhTq 31) :=
  dhq_lag 31 dhL_31 dhL_31_eq 17 10 20 ⟨103, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_31 rfl ⟨dhC_31_0, dhC_31_1, dhC_31_2, trivial⟩ (by decide +kernel)

def dhL_32 : List (Q × Q) := [(⟨32, 36, by decide⟩, mq 3), (⟨68, 36, by decide⟩, -mq 2), (⟨4, 36, by decide⟩, -mq 2), (⟨104, 36, by decide⟩, invSucc 1), (⟨40, 36, by decide⟩, invSucc 1)]

theorem dhL_32_eq : cosL 36 dh36 32 = dhL_32 := rfl

theorem dhC_32_0 : InIv (dhPSseg dhL_32 0 6) (⟨-308689337600533, 1000000000000000, by decide⟩, ⟨-77172334399133, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_32 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_32_1 : InIv (dhPSseg dhL_32 6 6) (⟨-757902754733, 1000000000000000, by decide⟩, ⟨-189475687683, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_32 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_32_2 : InIv (dhPSseg dhL_32 12 5) (⟨-4759125623899, 1000000000000000, by decide⟩, ⟨-2379562809949, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_32 dhPIt dhUI 12 5 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_32 : List (Nat × (Q × Q)) :=
  [(6, (⟨-308689337600533, 1000000000000000, by decide⟩, ⟨-77172334399133, 250000000000000, by decide⟩)),
   (6, (⟨-757902754733, 1000000000000000, by decide⟩, ⟨-189475687683, 250000000000000, by decide⟩)),
   (5, (⟨-4759125623899, 1000000000000000, by decide⟩, ⟨-2379562809949, 500000000000000, by decide⟩))]

theorem dhLag_32 : InIv (dhqN 36 dh36 32) (dhTq 32) :=
  dhq_lag 32 dhL_32 dhL_32_eq 17 10 60 ⟨26, 9, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_32 rfl ⟨dhC_32_0, dhC_32_1, dhC_32_2, trivial⟩ (by decide +kernel)

def dhL_33 : List (Q × Q) := [(⟨33, 36, by decide⟩, mq 3), (⟨69, 36, by decide⟩, -mq 2), (⟨3, 36, by decide⟩, -mq 2), (⟨105, 36, by decide⟩, invSucc 1), (⟨39, 36, by decide⟩, invSucc 1)]

theorem dhL_33_eq : cosL 36 dh36 33 = dhL_33 := rfl

theorem dhC_33_0 : InIv (dhPSseg dhL_33 0 6) (⟨-156456685048417, 500000000000000, by decide⟩, ⟨-312913370092833, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_33 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_33_1 : InIv (dhPSseg dhL_33 6 6) (⟨-199351810113, 125000000000000, by decide⟩, ⟨-1594814476903, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_33 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_33_2 : InIv (dhPSseg dhL_33 12 6) (⟨-3135057216627, 500000000000000, by decide⟩, ⟨-6270114429253, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_33 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_33 : List (Nat × (Q × Q)) :=
  [(6, (⟨-156456685048417, 500000000000000, by decide⟩, ⟨-312913370092833, 1000000000000000, by decide⟩)),
   (6, (⟨-199351810113, 125000000000000, by decide⟩, ⟨-1594814476903, 1000000000000000, by decide⟩)),
   (6, (⟨-3135057216627, 500000000000000, by decide⟩, ⟨-6270114429253, 1000000000000000, by decide⟩))]

theorem dhLag_33 : InIv (dhqN 36 dh36 33) (dhTq 33) :=
  dhq_lag 33 dhL_33 dhL_33_eq 18 9 60 ⟨35, 12, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_33 rfl ⟨dhC_33_0, dhC_33_1, dhC_33_2, trivial⟩ (by decide +kernel)

def dhL_34 : List (Q × Q) := [(⟨34, 36, by decide⟩, mq 3), (⟨70, 36, by decide⟩, -mq 2), (⟨2, 36, by decide⟩, -mq 2), (⟨106, 36, by decide⟩, invSucc 1), (⟨38, 36, by decide⟩, invSucc 1)]

theorem dhL_34_eq : cosL 36 dh36 34 = dhL_34 := rfl

theorem dhC_34_0 : InIv (dhPSseg dhL_34 0 6) (⟨-315862678749229, 1000000000000000, by decide⟩, ⟨-78965669686307, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_34 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_34_1 : InIv (dhPSseg dhL_34 6 6) (⟨-2505264356841, 1000000000000000, by decide⟩, ⟨-62631608821, 25000000000000, by decide⟩) :=
  dhSeg_cert dhL_34 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_34_2 : InIv (dhPSseg dhL_34 12 6) (⟨-8036989883177, 1000000000000000, by decide⟩, ⟨-1004623734897, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_34 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_34_3 : InIv (dhPSseg dhL_34 18 1) (⟨-2001, 1000000000000000, by decide⟩, ⟨1, 500000000000, by decide⟩) :=
  dhSeg_cert dhL_34 dhPIt dhUI 18 1 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_34 : List (Nat × (Q × Q)) :=
  [(6, (⟨-315862678749229, 1000000000000000, by decide⟩, ⟨-78965669686307, 250000000000000, by decide⟩)),
   (6, (⟨-2505264356841, 1000000000000000, by decide⟩, ⟨-62631608821, 25000000000000, by decide⟩)),
   (6, (⟨-8036989883177, 1000000000000000, by decide⟩, ⟨-1004623734897, 125000000000000, by decide⟩)),
   (1, (⟨-2001, 1000000000000000, by decide⟩, ⟨1, 500000000000, by decide⟩))]

theorem dhLag_34 : InIv (dhqN 36 dh36 34) (dhTq 34) :=
  dhq_lag 34 dhL_34 dhL_34_eq 19 8 60 ⟨53, 18, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_34 rfl ⟨dhC_34_0, dhC_34_1, dhC_34_2, dhC_34_3, trivial⟩ (by decide +kernel)

def dhL_35 : List (Q × Q) := [(⟨35, 36, by decide⟩, mq 3), (⟨71, 36, by decide⟩, -mq 2), (⟨1, 36, by decide⟩, -mq 2), (⟨107, 36, by decide⟩, invSucc 1), (⟨37, 36, by decide⟩, invSucc 1)]

theorem dhL_35_eq : cosL 36 dh36 35 = dhL_35 := rfl

theorem dhC_35_0 : InIv (dhPSseg dhL_35 0 6) (⟨-317516606022311, 1000000000000000, by decide⟩, ⟨-31751660601831, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_35 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_35_1 : InIv (dhPSseg dhL_35 6 6) (⟨-174737048323, 50000000000000, by decide⟩, ⟨-3494740962459, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_35 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_35_2 : InIv (dhPSseg dhL_35 12 6) (⟨-10066974688391, 1000000000000000, by decide⟩, ⟨-1006697468439, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_35 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_35_3 : InIv (dhPSseg dhL_35 18 1) (⟨-3792655783, 1000000000000000, by decide⟩, ⟨-1896325891, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_35 dhPIt dhUI 18 1 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_35 : List (Nat × (Q × Q)) :=
  [(6, (⟨-317516606022311, 1000000000000000, by decide⟩, ⟨-31751660601831, 100000000000000, by decide⟩)),
   (6, (⟨-174737048323, 50000000000000, by decide⟩, ⟨-3494740962459, 1000000000000000, by decide⟩)),
   (6, (⟨-10066974688391, 1000000000000000, by decide⟩, ⟨-1006697468439, 100000000000000, by decide⟩)),
   (1, (⟨-3792655783, 1000000000000000, by decide⟩, ⟨-1896325891, 500000000000000, by decide⟩))]

theorem dhLag_35 : InIv (dhqN 36 dh36 35) (dhTq 35) :=
  dhq_lag 35 dhL_35 dhL_35_eq 19 8 140 ⟨107, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_35 rfl ⟨dhC_35_0, dhC_35_1, dhC_35_2, dhC_35_3, trivial⟩ (by decide +kernel)

end Cx

end TDLean.Constructive
