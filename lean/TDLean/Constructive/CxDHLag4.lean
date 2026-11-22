/-
  TDLean.Constructive.CxDHLag4 -- **W1196: the Davenport–Heilbronn values `q_DH(m/36)` enclosed, `m = 54, …, 71`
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

def dhL_54 : List (Q × Q) := [(⟨54, 36, by decide⟩, mq 3), (⟨90, 36, by decide⟩, -mq 2), (⟨18, 36, by decide⟩, -mq 2), (⟨126, 36, by decide⟩, invSucc 1), (⟨18, 36, by decide⟩, invSucc 1)]

theorem dhL_54_eq : cosL 36 dh36 54 = dhL_54 := rfl

theorem dhC_54_0 : InIv (dhPSseg dhL_54 0 6) (⟨-5948303072997, 62500000000000, by decide⟩, ⟨-95172849163951, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_54 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_54_1 : InIv (dhPSseg dhL_54 6 6) (⟨-54787521778221, 1000000000000000, by decide⟩, ⟨-2739376088711, 50000000000000, by decide⟩) :=
  dhSeg_cert dhL_54 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_54_2 : InIv (dhPSseg dhL_54 12 6) (⟨-54116718306713, 500000000000000, by decide⟩, ⟨-4329337464377, 40000000000000, by decide⟩) :=
  dhSeg_cert dhL_54 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_54_3 : InIv (dhPSseg dhL_54 18 6) (⟨-14423105830733, 1000000000000000, by decide⟩, ⟨-3605776456683, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_54 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_54_4 : InIv (dhPSseg dhL_54 24 6) (⟨1202397553963, 500000000000000, by decide⟩, ⟨2404795111927, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_54 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_54_5 : InIv (dhPSseg dhL_54 30 3) (⟨5806349087, 125000000000000, by decide⟩, ⟨46450796697, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_54 dhPIt dhUI 30 3 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_54 : List (Nat × (Q × Q)) :=
  [(6, (⟨-5948303072997, 62500000000000, by decide⟩, ⟨-95172849163951, 1000000000000000, by decide⟩)),
   (6, (⟨-54787521778221, 1000000000000000, by decide⟩, ⟨-2739376088711, 50000000000000, by decide⟩)),
   (6, (⟨-54116718306713, 500000000000000, by decide⟩, ⟨-4329337464377, 40000000000000, by decide⟩)),
   (6, (⟨-14423105830733, 1000000000000000, by decide⟩, ⟨-3605776456683, 250000000000000, by decide⟩)),
   (6, (⟨1202397553963, 500000000000000, by decide⟩, ⟨2404795111927, 1000000000000000, by decide⟩)),
   (3, (⟨5806349087, 125000000000000, by decide⟩, ⟨46450796697, 1000000000000000, by decide⟩))]

theorem dhLag_54 : InIv (dhqN 36 dh36 54) (dhTq 54) :=
  dhq_lag 54 dhL_54 dhL_54_eq 33 48 0 ⟨7, 2, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_54 rfl ⟨dhC_54_0, dhC_54_1, dhC_54_2, dhC_54_3, dhC_54_4, dhC_54_5, trivial⟩ (by decide +kernel)

def dhL_55 : List (Q × Q) := [(⟨55, 36, by decide⟩, mq 3), (⟨91, 36, by decide⟩, -mq 2), (⟨19, 36, by decide⟩, -mq 2), (⟨127, 36, by decide⟩, invSucc 1), (⟨17, 36, by decide⟩, invSucc 1)]

theorem dhL_55_eq : cosL 36 dh36 55 = dhL_55 := rfl

theorem dhC_55_0 : InIv (dhPSseg dhL_55 0 6) (⟨-72081945396499, 1000000000000000, by decide⟩, ⟨-36040972696249, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_55 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_55_1 : InIv (dhPSseg dhL_55 6 6) (⟨-14432180249127, 250000000000000, by decide⟩, ⟨-57728720992507, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_55 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_55_2 : InIv (dhPSseg dhL_55 12 6) (⟨-58521170561233, 500000000000000, by decide⟩, ⟨-23408468223693, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_55 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_55_3 : InIv (dhPSseg dhL_55 18 6) (⟨-16192194564141, 1000000000000000, by decide⟩, ⟨-809609728007, 50000000000000, by decide⟩) :=
  dhSeg_cert dhL_55 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_55_4 : InIv (dhPSseg dhL_55 24 6) (⟨403986965117, 125000000000000, by decide⟩, ⟨3231895724937, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_55 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_55_5 : InIv (dhPSseg dhL_55 30 4) (⟨133232026031, 1000000000000000, by decide⟩, ⟨8327001877, 62500000000000, by decide⟩) :=
  dhSeg_cert dhL_55 dhPIt dhUI 30 4 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_55 : List (Nat × (Q × Q)) :=
  [(6, (⟨-72081945396499, 1000000000000000, by decide⟩, ⟨-36040972696249, 500000000000000, by decide⟩)),
   (6, (⟨-14432180249127, 250000000000000, by decide⟩, ⟨-57728720992507, 1000000000000000, by decide⟩)),
   (6, (⟨-58521170561233, 500000000000000, by decide⟩, ⟨-23408468223693, 200000000000000, by decide⟩)),
   (6, (⟨-16192194564141, 1000000000000000, by decide⟩, ⟨-809609728007, 50000000000000, by decide⟩)),
   (6, (⟨403986965117, 125000000000000, by decide⟩, ⟨3231895724937, 1000000000000000, by decide⟩)),
   (4, (⟨133232026031, 1000000000000000, by decide⟩, ⟨8327001877, 62500000000000, by decide⟩))]

theorem dhLag_55 : InIv (dhqN 36 dh36 55) (dhTq 55) :=
  dhq_lag 55 dhL_55 dhL_55_eq 34 47 0 ⟨127, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_55 rfl ⟨dhC_55_0, dhC_55_1, dhC_55_2, dhC_55_3, dhC_55_4, dhC_55_5, trivial⟩ (by decide +kernel)

def dhL_56 : List (Q × Q) := [(⟨56, 36, by decide⟩, mq 3), (⟨92, 36, by decide⟩, -mq 2), (⟨20, 36, by decide⟩, -mq 2), (⟨128, 36, by decide⟩, invSucc 1), (⟨16, 36, by decide⟩, invSucc 1)]

theorem dhL_56_eq : cosL 36 dh36 56 = dhL_56 := rfl

theorem dhC_56_0 : InIv (dhPSseg dhL_56 0 6) (⟨-48530816451933, 1000000000000000, by decide⟩, ⟨-12132704111983, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_56 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_56_1 : InIv (dhPSseg dhL_56 6 6) (⟨-30283264576467, 500000000000000, by decide⟩, ⟨-60566529148933, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_56 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_56_2 : InIv (dhPSseg dhL_56 12 6) (⟨-63133014123299, 500000000000000, by decide⟩, ⟨-126266028242597, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_56 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_56_3 : InIv (dhPSseg dhL_56 18 6) (⟨-9041333219833, 500000000000000, by decide⟩, ⟨-3616533287133, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_56 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_56_4 : InIv (dhPSseg dhL_56 24 6) (⟨4207544368617, 1000000000000000, by decide⟩, ⟨2103772186309, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_56 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_56_5 : InIv (dhPSseg dhL_56 30 5) (⟨57177075309, 200000000000000, by decide⟩, ⟨142942690273, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_56 dhPIt dhUI 30 5 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_56 : List (Nat × (Q × Q)) :=
  [(6, (⟨-48530816451933, 1000000000000000, by decide⟩, ⟨-12132704111983, 250000000000000, by decide⟩)),
   (6, (⟨-30283264576467, 500000000000000, by decide⟩, ⟨-60566529148933, 1000000000000000, by decide⟩)),
   (6, (⟨-63133014123299, 500000000000000, by decide⟩, ⟨-126266028242597, 1000000000000000, by decide⟩)),
   (6, (⟨-9041333219833, 500000000000000, by decide⟩, ⟨-3616533287133, 200000000000000, by decide⟩)),
   (6, (⟨4207544368617, 1000000000000000, by decide⟩, ⟨2103772186309, 500000000000000, by decide⟩)),
   (5, (⟨57177075309, 200000000000000, by decide⟩, ⟨142942690273, 500000000000000, by decide⟩))]

theorem dhLag_56 : InIv (dhqN 36 dh36 56) (dhTq 56) :=
  dhq_lag 56 dhL_56 dhL_56_eq 35 46 0 ⟨32, 9, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_56 rfl ⟨dhC_56_0, dhC_56_1, dhC_56_2, dhC_56_3, dhC_56_4, dhC_56_5, trivial⟩ (by decide +kernel)

def dhL_57 : List (Q × Q) := [(⟨57, 36, by decide⟩, mq 3), (⟨93, 36, by decide⟩, -mq 2), (⟨21, 36, by decide⟩, -mq 2), (⟨129, 36, by decide⟩, invSucc 1), (⟨15, 36, by decide⟩, invSucc 1)]

theorem dhL_57_eq : cosL 36 dh36 57 = dhL_57 := rfl

theorem dhC_57_0 : InIv (dhPSseg dhL_57 0 6) (⟨-12338138743621, 500000000000000, by decide⟩, ⟨-24676277483241, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_57 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_57_1 : InIv (dhPSseg dhL_57 6 6) (⟨-63296437655673, 1000000000000000, by decide⟩, ⟨-7912054706459, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_57 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_57_2 : InIv (dhPSseg dhL_57 12 6) (⟨-135910405620389, 1000000000000000, by decide⟩, ⟨-33977601404097, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_57 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_57_3 : InIv (dhPSseg dhL_57 18 6) (⟨-20097439392083, 1000000000000000, by decide⟩, ⟨-10048719694041, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_57 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_57_4 : InIv (dhPSseg dhL_57 24 6) (⟨5340283242841, 1000000000000000, by decide⟩, ⟨2670141623421, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_57 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_57_5 : InIv (dhPSseg dhL_57 30 5) (⟨15822293537, 31250000000000, by decide⟩, ⟨101262679437, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_57 dhPIt dhUI 30 5 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_57 : List (Nat × (Q × Q)) :=
  [(6, (⟨-12338138743621, 500000000000000, by decide⟩, ⟨-24676277483241, 1000000000000000, by decide⟩)),
   (6, (⟨-63296437655673, 1000000000000000, by decide⟩, ⟨-7912054706459, 125000000000000, by decide⟩)),
   (6, (⟨-135910405620389, 1000000000000000, by decide⟩, ⟨-33977601404097, 250000000000000, by decide⟩)),
   (6, (⟨-20097439392083, 1000000000000000, by decide⟩, ⟨-10048719694041, 500000000000000, by decide⟩)),
   (6, (⟨5340283242841, 1000000000000000, by decide⟩, ⟨2670141623421, 500000000000000, by decide⟩)),
   (5, (⟨15822293537, 31250000000000, by decide⟩, ⟨101262679437, 200000000000000, by decide⟩))]

theorem dhLag_57 : InIv (dhqN 36 dh36 57) (dhTq 57) :=
  dhq_lag 57 dhL_57 dhL_57_eq 35 46 0 ⟨43, 12, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_57 rfl ⟨dhC_57_0, dhC_57_1, dhC_57_2, dhC_57_3, dhC_57_4, dhC_57_5, trivial⟩ (by decide +kernel)

def dhL_58 : List (Q × Q) := [(⟨58, 36, by decide⟩, mq 3), (⟨94, 36, by decide⟩, -mq 2), (⟨22, 36, by decide⟩, -mq 2), (⟨130, 36, by decide⟩, invSucc 1), (⟨14, 36, by decide⟩, invSucc 1)]

theorem dhL_58_eq : cosL 36 dh36 58 = dhL_58 := rfl

theorem dhC_58_0 : InIv (dhPSseg dhL_58 0 6) (⟨-168785913853, 250000000000000, by decide⟩, ⟨-675143651411, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_58 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_58_1 : InIv (dhPSseg dhL_58 6 6) (⟨-32956968956451, 500000000000000, by decide⟩, ⟨-65913937908901, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_58 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_58_2 : InIv (dhPSseg dhL_58 12 6) (⟨-72982911654021, 500000000000000, by decide⟩, ⟨-145965823304041, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_58 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_58_3 : InIv (dhPSseg dhL_58 18 6) (⟨-2223943135617, 100000000000000, by decide⟩, ⟨-22239431352169, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_58 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_58_4 : InIv (dhPSseg dhL_58 24 6) (⟨3319327267739, 500000000000000, by decide⟩, ⟨6638654539479, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_58 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_58_5 : InIv (dhPSseg dhL_58 30 6) (⟨395539954321, 500000000000000, by decide⟩, ⟨791079912643, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_58 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_58_6 : InIv (dhPSseg dhL_58 36 1) (⟨-841, 500000000000000, by decide⟩, ⟨2319, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_58 dhPIt dhUI 36 1 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_58 : List (Nat × (Q × Q)) :=
  [(6, (⟨-168785913853, 250000000000000, by decide⟩, ⟨-675143651411, 1000000000000000, by decide⟩)),
   (6, (⟨-32956968956451, 500000000000000, by decide⟩, ⟨-65913937908901, 1000000000000000, by decide⟩)),
   (6, (⟨-72982911654021, 500000000000000, by decide⟩, ⟨-145965823304041, 1000000000000000, by decide⟩)),
   (6, (⟨-2223943135617, 100000000000000, by decide⟩, ⟨-22239431352169, 1000000000000000, by decide⟩)),
   (6, (⟨3319327267739, 500000000000000, by decide⟩, ⟨6638654539479, 1000000000000000, by decide⟩)),
   (6, (⟨395539954321, 500000000000000, by decide⟩, ⟨791079912643, 1000000000000000, by decide⟩)),
   (1, (⟨-841, 500000000000000, by decide⟩, ⟨2319, 1000000000000000, by decide⟩))]

theorem dhLag_58 : InIv (dhqN 36 dh36 58) (dhTq 58) :=
  dhq_lag 58 dhL_58 dhL_58_eq 37 44 0 ⟨65, 18, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_58 rfl ⟨dhC_58_0, dhC_58_1, dhC_58_2, dhC_58_3, dhC_58_4, dhC_58_5, dhC_58_6, trivial⟩ (by decide +kernel)

def dhL_59 : List (Q × Q) := [(⟨59, 36, by decide⟩, mq 3), (⟨95, 36, by decide⟩, -mq 2), (⟨23, 36, by decide⟩, -mq 2), (⟨131, 36, by decide⟩, invSucc 1), (⟨13, 36, by decide⟩, invSucc 1)]

theorem dhL_59_eq : cosL 36 dh36 59 = dhL_59 := rfl

theorem dhC_59_0 : InIv (dhPSseg dhL_59 0 6) (⟨23315769890569, 1000000000000000, by decide⟩, ⟨2331576989457, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_59 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_59_1 : InIv (dhPSseg dhL_59 6 6) (⟨-17103630333199, 250000000000000, by decide⟩, ⟨-13682904265759, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_59 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_59_2 : InIv (dhPSseg dhL_59 12 6) (⟨-78206231812819, 500000000000000, by decide⟩, ⟨-156412463621637, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_59 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_59_3 : InIv (dhPSseg dhL_59 18 6) (⟨-1531972516669, 62500000000000, by decide⟩, ⟨-24511560262703, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_59 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_59_4 : InIv (dhPSseg dhL_59 24 6) (⟨4055600219199, 500000000000000, by decide⟩, ⟨8111200442399, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_59 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_59_5 : InIv (dhPSseg dhL_59 30 6) (⟨1127752047949, 1000000000000000, by decide⟩, ⟨22555041039, 20000000000000, by decide⟩) :=
  dhSeg_cert dhL_59 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_59_6 : InIv (dhPSseg dhL_59 36 2) (⟨193230887, 200000000000000, by decide⟩, ⟨241539609, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_59 dhPIt dhUI 36 2 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_59 : List (Nat × (Q × Q)) :=
  [(6, (⟨23315769890569, 1000000000000000, by decide⟩, ⟨2331576989457, 100000000000000, by decide⟩)),
   (6, (⟨-17103630333199, 250000000000000, by decide⟩, ⟨-13682904265759, 200000000000000, by decide⟩)),
   (6, (⟨-78206231812819, 500000000000000, by decide⟩, ⟨-156412463621637, 1000000000000000, by decide⟩)),
   (6, (⟨-1531972516669, 62500000000000, by decide⟩, ⟨-24511560262703, 1000000000000000, by decide⟩)),
   (6, (⟨4055600219199, 500000000000000, by decide⟩, ⟨8111200442399, 1000000000000000, by decide⟩)),
   (6, (⟨1127752047949, 1000000000000000, by decide⟩, ⟨22555041039, 20000000000000, by decide⟩)),
   (2, (⟨193230887, 200000000000000, by decide⟩, ⟨241539609, 250000000000000, by decide⟩))]

theorem dhLag_59 : InIv (dhqN 36 dh36 59) (dhTq 59) :=
  dhq_lag 59 dhL_59 dhL_59_eq 38 43 0 ⟨131, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_59 rfl ⟨dhC_59_0, dhC_59_1, dhC_59_2, dhC_59_3, dhC_59_4, dhC_59_5, dhC_59_6, trivial⟩ (by decide +kernel)

def dhL_60 : List (Q × Q) := [(⟨60, 36, by decide⟩, mq 3), (⟨96, 36, by decide⟩, -mq 2), (⟨24, 36, by decide⟩, -mq 2), (⟨132, 36, by decide⟩, invSucc 1), (⟨12, 36, by decide⟩, invSucc 1)]

theorem dhL_60_eq : cosL 36 dh36 60 = dhL_60 := rfl

theorem dhC_60_0 : InIv (dhPSseg dhL_60 0 6) (⟨9427929599543, 200000000000000, by decide⟩, ⟨11784912000429, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_60 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_60_1 : InIv (dhPSseg dhL_60 6 6) (⟨-70793679323531, 1000000000000000, by decide⟩, ⟨-7079367931953, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_60 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_60_2 : InIv (dhPSseg dhL_60 12 6) (⟨-41803383581979, 250000000000000, by decide⟩, ⟨-33442706864783, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_60 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_60_3 : InIv (dhPSseg dhL_60 18 6) (⟨-1345837202923, 50000000000000, by decide⟩, ⟨-26916744054459, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_60 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_60_4 : InIv (dhPSseg dhL_60 24 6) (⟨4883231571737, 500000000000000, by decide⟩, ⟨390658525899, 40000000000000, by decide⟩) :=
  dhSeg_cert dhL_60 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_60_5 : InIv (dhPSseg dhL_60 30 6) (⟨375400555317, 250000000000000, by decide⟩, ⟨1501602225269, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_60 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_60_6 : InIv (dhPSseg dhL_60 36 3) (⟨3822238473, 500000000000000, by decide⟩, ⟨7644480947, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_60 dhPIt dhUI 36 3 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_60 : List (Nat × (Q × Q)) :=
  [(6, (⟨9427929599543, 200000000000000, by decide⟩, ⟨11784912000429, 250000000000000, by decide⟩)),
   (6, (⟨-70793679323531, 1000000000000000, by decide⟩, ⟨-7079367931953, 100000000000000, by decide⟩)),
   (6, (⟨-41803383581979, 250000000000000, by decide⟩, ⟨-33442706864783, 200000000000000, by decide⟩)),
   (6, (⟨-1345837202923, 50000000000000, by decide⟩, ⟨-26916744054459, 1000000000000000, by decide⟩)),
   (6, (⟨4883231571737, 500000000000000, by decide⟩, ⟨390658525899, 40000000000000, by decide⟩)),
   (6, (⟨375400555317, 250000000000000, by decide⟩, ⟨1501602225269, 1000000000000000, by decide⟩)),
   (3, (⟨3822238473, 500000000000000, by decide⟩, ⟨7644480947, 1000000000000000, by decide⟩))]

theorem dhLag_60 : InIv (dhqN 36 dh36 60) (dhTq 60) :=
  dhq_lag 60 dhL_60 dhL_60_eq 39 42 0 ⟨11, 3, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_60 rfl ⟨dhC_60_0, dhC_60_1, dhC_60_2, dhC_60_3, dhC_60_4, dhC_60_5, dhC_60_6, trivial⟩ (by decide +kernel)

def dhL_61 : List (Q × Q) := [(⟨61, 36, by decide⟩, mq 3), (⟨97, 36, by decide⟩, -mq 2), (⟨25, 36, by decide⟩, -mq 2), (⟨133, 36, by decide⟩, invSucc 1), (⟨11, 36, by decide⟩, invSucc 1)]

theorem dhL_61_eq : cosL 36 dh36 61 = dhL_61 := rfl

theorem dhC_61_0 : InIv (dhPSseg dhL_61 0 6) (⟨441497969967, 6250000000000, by decide⟩, ⟨70639675198721, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_61 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_61_1 : InIv (dhPSseg dhL_61 6 6) (⟨-73046903293281, 1000000000000000, by decide⟩, ⟨-228271572779, 3125000000000, by decide⟩) :=
  dhSeg_cert dhL_61 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_61_2 : InIv (dhPSseg dhL_61 12 6) (⟨-22282976626379, 125000000000000, by decide⟩, ⟨-178263813007031, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_61 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_61_3 : InIv (dhPSseg dhL_61 18 6) (⟨-5891580133243, 200000000000000, by decide⟩, ⟨-14728950331107, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_61 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_61_4 : InIv (dhPSseg dhL_61 24 6) (⟨725811552661, 62500000000000, by decide⟩, ⟨11612984846577, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_61 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_61_5 : InIv (dhPSseg dhL_61 30 6) (⟨118618927381, 62500000000000, by decide⟩, ⟨1897902842097, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_61 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_61_6 : InIv (dhPSseg dhL_61 36 4) (⟨10419398369, 500000000000000, by decide⟩, ⟨20838800739, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_61 dhPIt dhUI 36 4 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_61 : List (Nat × (Q × Q)) :=
  [(6, (⟨441497969967, 6250000000000, by decide⟩, ⟨70639675198721, 1000000000000000, by decide⟩)),
   (6, (⟨-73046903293281, 1000000000000000, by decide⟩, ⟨-228271572779, 3125000000000, by decide⟩)),
   (6, (⟨-22282976626379, 125000000000000, by decide⟩, ⟨-178263813007031, 1000000000000000, by decide⟩)),
   (6, (⟨-5891580133243, 200000000000000, by decide⟩, ⟨-14728950331107, 500000000000000, by decide⟩)),
   (6, (⟨725811552661, 62500000000000, by decide⟩, ⟨11612984846577, 1000000000000000, by decide⟩)),
   (6, (⟨118618927381, 62500000000000, by decide⟩, ⟨1897902842097, 1000000000000000, by decide⟩)),
   (4, (⟨10419398369, 500000000000000, by decide⟩, ⟨20838800739, 1000000000000000, by decide⟩))]

theorem dhLag_61 : InIv (dhqN 36 dh36 61) (dhTq 61) :=
  dhq_lag 61 dhL_61 dhL_61_eq 40 41 0 ⟨133, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_61 rfl ⟨dhC_61_0, dhC_61_1, dhC_61_2, dhC_61_3, dhC_61_4, dhC_61_5, dhC_61_6, trivial⟩ (by decide +kernel)

def dhL_62 : List (Q × Q) := [(⟨62, 36, by decide⟩, mq 3), (⟨98, 36, by decide⟩, -mq 2), (⟨26, 36, by decide⟩, -mq 2), (⟨134, 36, by decide⟩, invSucc 1), (⟨10, 36, by decide⟩, invSucc 1)]

theorem dhL_62_eq : cosL 36 dh36 62 = dhL_62 := rfl

theorem dhC_62_0 : InIv (dhPSseg dhL_62 0 6) (⟨9365545352027, 100000000000000, by decide⟩, ⟨93655453524271, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_62 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_62_1 : InIv (dhPSseg dhL_62 6 6) (⟨-75169684650223, 1000000000000000, by decide⟩, ⟨-37584842323111, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_62 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_62_2 : InIv (dhPSseg dhL_62 12 6) (⟨-37888131136861, 200000000000000, by decide⟩, ⟨-11840040980019, 62500000000000, by decide⟩) :=
  dhSeg_cert dhL_62 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_62_3 : InIv (dhPSseg dhL_62 18 6) (⟨-16068974012373, 500000000000000, by decide⟩, ⟨-6427589604149, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_62 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_62_4 : InIv (dhPSseg dhL_62 24 6) (⟨6829653863787, 500000000000000, by decide⟩, ⟨546372309263, 40000000000000, by decide⟩) :=
  dhSeg_cert dhL_62 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_62_5 : InIv (dhPSseg dhL_62 30 6) (⟨2301926307927, 1000000000000000, by decide⟩, ⟨287740788991, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_62 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_62_6 : InIv (dhPSseg dhL_62 36 5) (⟨3434155597, 125000000000000, by decide⟩, ⟨27473248777, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_62 dhPIt dhUI 36 5 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_62 : List (Nat × (Q × Q)) :=
  [(6, (⟨9365545352027, 100000000000000, by decide⟩, ⟨93655453524271, 1000000000000000, by decide⟩)),
   (6, (⟨-75169684650223, 1000000000000000, by decide⟩, ⟨-37584842323111, 500000000000000, by decide⟩)),
   (6, (⟨-37888131136861, 200000000000000, by decide⟩, ⟨-11840040980019, 62500000000000, by decide⟩)),
   (6, (⟨-16068974012373, 500000000000000, by decide⟩, ⟨-6427589604149, 200000000000000, by decide⟩)),
   (6, (⟨6829653863787, 500000000000000, by decide⟩, ⟨546372309263, 40000000000000, by decide⟩)),
   (6, (⟨2301926307927, 1000000000000000, by decide⟩, ⟨287740788991, 125000000000000, by decide⟩)),
   (5, (⟨3434155597, 125000000000000, by decide⟩, ⟨27473248777, 1000000000000000, by decide⟩))]

theorem dhLag_62 : InIv (dhqN 36 dh36 62) (dhTq 62) :=
  dhq_lag 62 dhL_62 dhL_62_eq 41 40 0 ⟨67, 18, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_62 rfl ⟨dhC_62_0, dhC_62_1, dhC_62_2, dhC_62_3, dhC_62_4, dhC_62_5, dhC_62_6, trivial⟩ (by decide +kernel)

def dhL_63 : List (Q × Q) := [(⟨63, 36, by decide⟩, mq 3), (⟨99, 36, by decide⟩, -mq 2), (⟨27, 36, by decide⟩, -mq 2), (⟨135, 36, by decide⟩, invSucc 1), (⟨9, 36, by decide⟩, invSucc 1)]

theorem dhL_63_eq : cosL 36 dh36 63 = dhL_63 := rfl

theorem dhC_63_0 : InIv (dhPSseg dhL_63 0 6) (⟨58007062178489, 500000000000000, by decide⟩, ⟨116014124360979, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_63 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_63_1 : InIv (dhPSseg dhL_63 6 6) (⟨-19289378700633, 250000000000000, by decide⟩, ⟨-77157514798531, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_63 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_63_2 : InIv (dhPSseg dhL_63 12 6) (⟨-100310709176619, 500000000000000, by decide⟩, ⟨-200621418349237, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_63 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_63_3 : InIv (dhPSseg dhL_63 18 6) (⟨-34959804068829, 1000000000000000, by decide⟩, ⟨-8739951016207, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_63 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_63_4 : InIv (dhPSseg dhL_63 24 6) (⟨795698699517, 50000000000000, by decide⟩, ⟨15913973994341, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_63 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_63_5 : InIv (dhPSseg dhL_63 30 6) (⟨1349472520127, 500000000000000, by decide⟩, ⟨539789008851, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_63 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_63_6 : InIv (dhPSseg dhL_63 36 6) (⟨18751787789, 1000000000000000, by decide⟩, ⟨1875179179, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_63 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_63 : List (Nat × (Q × Q)) :=
  [(6, (⟨58007062178489, 500000000000000, by decide⟩, ⟨116014124360979, 1000000000000000, by decide⟩)),
   (6, (⟨-19289378700633, 250000000000000, by decide⟩, ⟨-77157514798531, 1000000000000000, by decide⟩)),
   (6, (⟨-100310709176619, 500000000000000, by decide⟩, ⟨-200621418349237, 1000000000000000, by decide⟩)),
   (6, (⟨-34959804068829, 1000000000000000, by decide⟩, ⟨-8739951016207, 250000000000000, by decide⟩)),
   (6, (⟨795698699517, 50000000000000, by decide⟩, ⟨15913973994341, 1000000000000000, by decide⟩)),
   (6, (⟨1349472520127, 500000000000000, by decide⟩, ⟨539789008851, 200000000000000, by decide⟩)),
   (6, (⟨18751787789, 1000000000000000, by decide⟩, ⟨1875179179, 100000000000000, by decide⟩))]

theorem dhLag_63 : InIv (dhqN 36 dh36 63) (dhTq 63) :=
  dhq_lag 63 dhL_63 dhL_63_eq 42 39 0 ⟨15, 4, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_63 rfl ⟨dhC_63_0, dhC_63_1, dhC_63_2, dhC_63_3, dhC_63_4, dhC_63_5, dhC_63_6, trivial⟩ (by decide +kernel)

def dhL_64 : List (Q × Q) := [(⟨64, 36, by decide⟩, mq 3), (⟨100, 36, by decide⟩, -mq 2), (⟨28, 36, by decide⟩, -mq 2), (⟨136, 36, by decide⟩, invSucc 1), (⟨8, 36, by decide⟩, invSucc 1)]

theorem dhL_64_eq : cosL 36 dh36 64 = dhL_64 := rfl

theorem dhC_64_0 : InIv (dhPSseg dhL_64 0 6) (⟨68770060827891, 500000000000000, by decide⟩, ⟨137540121659783, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_64 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_64_1 : InIv (dhPSseg dhL_64 6 6) (⟨-79005885158383, 1000000000000000, by decide⟩, ⟨-39502942577191, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_64 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_64_2 : InIv (dhPSseg dhL_64 12 6) (⟨-52920876891919, 250000000000000, by decide⟩, ⟨-8467340302547, 40000000000000, by decide⟩) :=
  dhSeg_cert dhL_64 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_64_3 : InIv (dhPSseg dhL_64 18 6) (⟨-37926386733241, 1000000000000000, by decide⟩, ⟨-948159668231, 25000000000000, by decide⟩) :=
  dhSeg_cert dhL_64 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_64_4 : InIv (dhPSseg dhL_64 24 6) (⟨2298190727843, 125000000000000, by decide⟩, ⟨3677105165349, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_64 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_64_5 : InIv (dhPSseg dhL_64 30 6) (⟨768557861143, 250000000000000, by decide⟩, ⟨3074231448573, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_64 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_64_6 : InIv (dhPSseg dhL_64 36 6) (⟨-1997346657, 250000000000000, by decide⟩, ⟨-7989382627, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_64 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_64_7 : InIv (dhPSseg dhL_64 42 1) (⟨-1214659, 6250000000000, by decide⟩, ⟨-194341439, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_64 dhPIt dhUI 42 1 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_64 : List (Nat × (Q × Q)) :=
  [(6, (⟨68770060827891, 500000000000000, by decide⟩, ⟨137540121659783, 1000000000000000, by decide⟩)),
   (6, (⟨-79005885158383, 1000000000000000, by decide⟩, ⟨-39502942577191, 500000000000000, by decide⟩)),
   (6, (⟨-52920876891919, 250000000000000, by decide⟩, ⟨-8467340302547, 40000000000000, by decide⟩)),
   (6, (⟨-37926386733241, 1000000000000000, by decide⟩, ⟨-948159668231, 25000000000000, by decide⟩)),
   (6, (⟨2298190727843, 125000000000000, by decide⟩, ⟨3677105165349, 200000000000000, by decide⟩)),
   (6, (⟨768557861143, 250000000000000, by decide⟩, ⟨3074231448573, 1000000000000000, by decide⟩)),
   (6, (⟨-1997346657, 250000000000000, by decide⟩, ⟨-7989382627, 1000000000000000, by decide⟩)),
   (1, (⟨-1214659, 6250000000000, by decide⟩, ⟨-194341439, 1000000000000000, by decide⟩))]

theorem dhLag_64 : InIv (dhqN 36 dh36 64) (dhTq 64) :=
  dhq_lag 64 dhL_64 dhL_64_eq 43 38 20 ⟨34, 9, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_64 rfl ⟨dhC_64_0, dhC_64_1, dhC_64_2, dhC_64_3, dhC_64_4, dhC_64_5, dhC_64_6, dhC_64_7, trivial⟩ (by decide +kernel)

def dhL_65 : List (Q × Q) := [(⟨65, 36, by decide⟩, mq 3), (⟨101, 36, by decide⟩, -mq 2), (⟨29, 36, by decide⟩, -mq 2), (⟨137, 36, by decide⟩, invSucc 1), (⟨7, 36, by decide⟩, invSucc 1)]

theorem dhL_65_eq : cosL 36 dh36 65 = dhL_65 := rfl

theorem dhC_65_0 : InIv (dhPSseg dhL_65 0 6) (⟨39515284991267, 250000000000000, by decide⟩, ⟨158061139969069, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_65 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_65_1 : InIv (dhPSseg dhL_65 6 6) (⟨-80710287125953, 1000000000000000, by decide⟩, ⟨-2522196472561, 31250000000000, by decide⟩) :=
  dhSeg_cert dhL_65 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_65_2 : InIv (dhPSseg dhL_65 12 6) (⟨-222517088722817, 1000000000000000, by decide⟩, ⟨-6953659022463, 31250000000000, by decide⟩) :=
  dhSeg_cert dhL_65 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_65_3 : InIv (dhPSseg dhL_65 18 6) (⟨-41040613952759, 1000000000000000, by decide⟩, ⟨-20520306974379, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_65 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_65_4 : InIv (dhPSseg dhL_65 24 6) (⟨21082505416659, 1000000000000000, by decide⟩, ⟨1054125271033, 50000000000000, by decide⟩) :=
  dhSeg_cert dhL_65 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_65_5 : InIv (dhPSseg dhL_65 30 6) (⟨426632241297, 125000000000000, by decide⟩, ⟨3413057934377, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_65 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_65_6 : InIv (dhPSseg dhL_65 36 6) (⟨-30235993887, 500000000000000, by decide⟩, ⟨-60471983773, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_65 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_65_7 : InIv (dhPSseg dhL_65 42 2) (⟨-1861276723, 500000000000000, by decide⟩, ⟨-744509889, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_65 dhPIt dhUI 42 2 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_65 : List (Nat × (Q × Q)) :=
  [(6, (⟨39515284991267, 250000000000000, by decide⟩, ⟨158061139969069, 1000000000000000, by decide⟩)),
   (6, (⟨-80710287125953, 1000000000000000, by decide⟩, ⟨-2522196472561, 31250000000000, by decide⟩)),
   (6, (⟨-222517088722817, 1000000000000000, by decide⟩, ⟨-6953659022463, 31250000000000, by decide⟩)),
   (6, (⟨-41040613952759, 1000000000000000, by decide⟩, ⟨-20520306974379, 500000000000000, by decide⟩)),
   (6, (⟨21082505416659, 1000000000000000, by decide⟩, ⟨1054125271033, 50000000000000, by decide⟩)),
   (6, (⟨426632241297, 125000000000000, by decide⟩, ⟨3413057934377, 1000000000000000, by decide⟩)),
   (6, (⟨-30235993887, 500000000000000, by decide⟩, ⟨-60471983773, 1000000000000000, by decide⟩)),
   (2, (⟨-1861276723, 500000000000000, by decide⟩, ⟨-744509889, 200000000000000, by decide⟩))]

theorem dhLag_65 : InIv (dhqN 36 dh36 65) (dhTq 65) :=
  dhq_lag 65 dhL_65 dhL_65_eq 44 37 20 ⟨137, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_65 rfl ⟨dhC_65_0, dhC_65_1, dhC_65_2, dhC_65_3, dhC_65_4, dhC_65_5, dhC_65_6, dhC_65_7, trivial⟩ (by decide +kernel)

def dhL_66 : List (Q × Q) := [(⟨66, 36, by decide⟩, mq 3), (⟨102, 36, by decide⟩, -mq 2), (⟨30, 36, by decide⟩, -mq 2), (⟨138, 36, by decide⟩, invSucc 1), (⟨6, 36, by decide⟩, invSucc 1)]

theorem dhL_66_eq : cosL 36 dh36 66 = dhL_66 := rfl

theorem dhC_66_0 : InIv (dhPSseg dhL_66 0 6) (⟨177481057284601, 1000000000000000, by decide⟩, ⟨88740528644301, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_66 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_66_1 : InIv (dhPSseg dhL_66 6 6) (⟨-10283276514177, 125000000000000, by decide⟩, ⟨-16453242421883, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_66 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_66_2 : InIv (dhPSseg dhL_66 12 6) (⟨-233041869582411, 1000000000000000, by decide⟩, ⟨-23304186957841, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_66 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_66_3 : InIv (dhPSseg dhL_66 18 6) (⟨-22152701831079, 500000000000000, by decide⟩, ⟨-44305403658157, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_66 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_66_4 : InIv (dhPSseg dhL_66 24 6) (⟨24013454963953, 1000000000000000, by decide⟩, ⟨12006727483977, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_66 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_66_5 : InIv (dhPSseg dhL_66 30 6) (⟨3700696907159, 1000000000000000, by decide⟩, ⟨92517422779, 25000000000000, by decide⟩) :=
  dhSeg_cert dhL_66 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_66_6 : InIv (dhPSseg dhL_66 36 6) (⟨-73379728393, 500000000000000, by decide⟩, ⟨-29351890557, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_66 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_66_7 : InIv (dhPSseg dhL_66 42 4) (⟨-99962777, 6250000000000, by decide⟩, ⟨-15994040319, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_66 dhPIt dhUI 42 4 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_66 : List (Nat × (Q × Q)) :=
  [(6, (⟨177481057284601, 1000000000000000, by decide⟩, ⟨88740528644301, 500000000000000, by decide⟩)),
   (6, (⟨-10283276514177, 125000000000000, by decide⟩, ⟨-16453242421883, 200000000000000, by decide⟩)),
   (6, (⟨-233041869582411, 1000000000000000, by decide⟩, ⟨-23304186957841, 100000000000000, by decide⟩)),
   (6, (⟨-22152701831079, 500000000000000, by decide⟩, ⟨-44305403658157, 1000000000000000, by decide⟩)),
   (6, (⟨24013454963953, 1000000000000000, by decide⟩, ⟨12006727483977, 500000000000000, by decide⟩)),
   (6, (⟨3700696907159, 1000000000000000, by decide⟩, ⟨92517422779, 25000000000000, by decide⟩)),
   (6, (⟨-73379728393, 500000000000000, by decide⟩, ⟨-29351890557, 200000000000000, by decide⟩)),
   (4, (⟨-99962777, 6250000000000, by decide⟩, ⟨-15994040319, 1000000000000000, by decide⟩))]

theorem dhLag_66 : InIv (dhqN 36 dh36 66) (dhTq 66) :=
  dhq_lag 66 dhL_66 dhL_66_eq 46 35 20 ⟨23, 6, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_66 rfl ⟨dhC_66_0, dhC_66_1, dhC_66_2, dhC_66_3, dhC_66_4, dhC_66_5, dhC_66_6, dhC_66_7, trivial⟩ (by decide +kernel)

def dhL_67 : List (Q × Q) := [(⟨67, 36, by decide⟩, mq 3), (⟨103, 36, by decide⟩, -mq 2), (⟨31, 36, by decide⟩, -mq 2), (⟨139, 36, by decide⟩, invSucc 1), (⟨5, 36, by decide⟩, invSucc 1)]

theorem dhL_67_eq : cosL 36 dh36 67 = dhL_67 := rfl

theorem dhC_67_0 : InIv (dhPSseg dhL_67 0 6) (⟨195780601936511, 1000000000000000, by decide⟩, ⟨6118143810641, 31250000000000, by decide⟩) :=
  dhSeg_cert dhL_67 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_67_1 : InIv (dhPSseg dhL_67 6 6) (⟨-83669151528949, 1000000000000000, by decide⟩, ⟨-20917287881237, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_67 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_67_2 : InIv (dhPSseg dhL_67 12 6) (⟨-121593082920763, 500000000000000, by decide⟩, ⟨-9727446633501, 40000000000000, by decide⟩) :=
  dhSeg_cert dhL_67 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_67_3 : InIv (dhPSseg dhL_67 18 6) (⟨-5965459224527, 125000000000000, by decide⟩, ⟨-9544734758443, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_67 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_67_4 : InIv (dhPSseg dhL_67 24 6) (⟨27186916656499, 1000000000000000, by decide⟩, ⟨54373833321, 2000000000000, by decide⟩) :=
  dhSeg_cert dhL_67 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_67_5 : InIv (dhPSseg dhL_67 30 6) (⟨3922420784417, 1000000000000000, by decide⟩, ⟨1961210394209, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_67 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_67_6 : InIv (dhPSseg dhL_67 36 6) (⟨-274915234803, 1000000000000000, by decide⟩, ⟨-137457615401, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_67 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_67_7 : InIv (dhPSseg dhL_67 42 5) (⟨-18510892449, 500000000000000, by decide⟩, ⟨-37021780897, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_67 dhPIt dhUI 42 5 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_67 : List (Nat × (Q × Q)) :=
  [(6, (⟨195780601936511, 1000000000000000, by decide⟩, ⟨6118143810641, 31250000000000, by decide⟩)),
   (6, (⟨-83669151528949, 1000000000000000, by decide⟩, ⟨-20917287881237, 250000000000000, by decide⟩)),
   (6, (⟨-121593082920763, 500000000000000, by decide⟩, ⟨-9727446633501, 40000000000000, by decide⟩)),
   (6, (⟨-5965459224527, 125000000000000, by decide⟩, ⟨-9544734758443, 200000000000000, by decide⟩)),
   (6, (⟨27186916656499, 1000000000000000, by decide⟩, ⟨54373833321, 2000000000000, by decide⟩)),
   (6, (⟨3922420784417, 1000000000000000, by decide⟩, ⟨1961210394209, 500000000000000, by decide⟩)),
   (6, (⟨-274915234803, 1000000000000000, by decide⟩, ⟨-137457615401, 500000000000000, by decide⟩)),
   (5, (⟨-18510892449, 500000000000000, by decide⟩, ⟨-37021780897, 1000000000000000, by decide⟩))]

theorem dhLag_67 : InIv (dhqN 36 dh36 67) (dhTq 67) :=
  dhq_lag 67 dhL_67 dhL_67_eq 47 34 20 ⟨139, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_67 rfl ⟨dhC_67_0, dhC_67_1, dhC_67_2, dhC_67_3, dhC_67_4, dhC_67_5, dhC_67_6, dhC_67_7, trivial⟩ (by decide +kernel)

def dhL_68 : List (Q × Q) := [(⟨68, 36, by decide⟩, mq 3), (⟨104, 36, by decide⟩, -mq 2), (⟨32, 36, by decide⟩, -mq 2), (⟨140, 36, by decide⟩, invSucc 1), (⟨4, 36, by decide⟩, invSucc 1)]

theorem dhL_68_eq : cosL 36 dh36 68 = dhL_68 := rfl

theorem dhC_68_0 : InIv (dhPSseg dhL_68 0 6) (⟨851775584871, 4000000000000, by decide⟩, ⟨212943896221751, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_68 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_68_1 : InIv (dhPSseg dhL_68 6 6) (⟨-42457298390363, 500000000000000, by decide⟩, ⟨-3396583871069, 40000000000000, by decide⟩) :=
  dhSeg_cert dhL_68 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_68_2 : InIv (dhPSseg dhL_68 12 6) (⟨-252895818395647, 1000000000000000, by decide⟩, ⟨-126447909195823, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_68 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_68_3 : InIv (dhPSseg dhL_68 18 6) (⟨-51298342289709, 1000000000000000, by decide⟩, ⟨-12824585571427, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_68 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_68_4 : InIv (dhPSseg dhL_68 24 6) (⟨3826429085771, 125000000000000, by decide⟩, ⟨30611432690169, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_68 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_68_5 : InIv (dhPSseg dhL_68 30 6) (⟨812700394329, 200000000000000, by decide⟩, ⟨2031750987823, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_68 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_68_6 : InIv (dhPSseg dhL_68 36 6) (⟨-453002762963, 1000000000000000, by decide⟩, ⟨-226501379481, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_68 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_68_7 : InIv (dhPSseg dhL_68 42 6) (⟨-25737023561, 500000000000000, by decide⟩, ⟨-51474043121, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_68 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_68 : List (Nat × (Q × Q)) :=
  [(6, (⟨851775584871, 4000000000000, by decide⟩, ⟨212943896221751, 1000000000000000, by decide⟩)),
   (6, (⟨-42457298390363, 500000000000000, by decide⟩, ⟨-3396583871069, 40000000000000, by decide⟩)),
   (6, (⟨-252895818395647, 1000000000000000, by decide⟩, ⟨-126447909195823, 500000000000000, by decide⟩)),
   (6, (⟨-51298342289709, 1000000000000000, by decide⟩, ⟨-12824585571427, 250000000000000, by decide⟩)),
   (6, (⟨3826429085771, 125000000000000, by decide⟩, ⟨30611432690169, 1000000000000000, by decide⟩)),
   (6, (⟨812700394329, 200000000000000, by decide⟩, ⟨2031750987823, 500000000000000, by decide⟩)),
   (6, (⟨-453002762963, 1000000000000000, by decide⟩, ⟨-226501379481, 500000000000000, by decide⟩)),
   (6, (⟨-25737023561, 500000000000000, by decide⟩, ⟨-51474043121, 1000000000000000, by decide⟩))]

theorem dhLag_68 : InIv (dhqN 36 dh36 68) (dhTq 68) :=
  dhq_lag 68 dhL_68 dhL_68_eq 48 33 20 ⟨35, 9, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_68 rfl ⟨dhC_68_0, dhC_68_1, dhC_68_2, dhC_68_3, dhC_68_4, dhC_68_5, dhC_68_6, dhC_68_7, trivial⟩ (by decide +kernel)

def dhL_69 : List (Q × Q) := [(⟨69, 36, by decide⟩, mq 3), (⟨105, 36, by decide⟩, -mq 2), (⟨33, 36, by decide⟩, -mq 2), (⟨141, 36, by decide⟩, invSucc 1), (⟨3, 36, by decide⟩, invSucc 1)]

theorem dhL_69_eq : cosL 36 dh36 69 = dhL_69 := rfl

theorem dhC_69_0 : InIv (dhPSseg dhL_69 0 6) (⟨228955062425267, 1000000000000000, by decide⟩, ⟨57238765607317, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_69 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_69_1 : InIv (dhPSseg dhL_69 6 6) (⟨-21499509819231, 250000000000000, by decide⟩, ⟨-85998039272923, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_69 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_69_2 : InIv (dhPSseg dhL_69 12 6) (⟨-131062487535513, 500000000000000, by decide⟩, ⟨-10484999002681, 40000000000000, by decide⟩) :=
  dhSeg_cert dhL_69 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_69_3 : InIv (dhPSseg dhL_69 18 6) (⟨-55032327077413, 1000000000000000, by decide⟩, ⟨-13758081768353, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_69 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_69_4 : InIv (dhPSseg dhL_69 24 6) (⟨34295545244829, 1000000000000000, by decide⟩, ⟨3429554524883, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_69 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_69_5 : InIv (dhPSseg dhL_69 30 6) (⟨821842575667, 200000000000000, by decide⟩, ⟨128412902573, 31250000000000, by decide⟩) :=
  dhSeg_cert dhL_69 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_69_6 : InIv (dhPSseg dhL_69 36 6) (⟨-172271370601, 250000000000000, by decide⟩, ⟨-689085478403, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_69 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_69_7 : InIv (dhPSseg dhL_69 42 6) (⟨-39405164853, 1000000000000000, by decide⟩, ⟨-9851290213, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_69 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_69_8 : InIv (dhPSseg dhL_69 48 2) (⟨-9073027, 3906250000000, by decide⟩, ⟨-2322690911, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_69 dhPIt dhUI 48 2 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_69 : List (Nat × (Q × Q)) :=
  [(6, (⟨228955062425267, 1000000000000000, by decide⟩, ⟨57238765607317, 250000000000000, by decide⟩)),
   (6, (⟨-21499509819231, 250000000000000, by decide⟩, ⟨-85998039272923, 1000000000000000, by decide⟩)),
   (6, (⟨-131062487535513, 500000000000000, by decide⟩, ⟨-10484999002681, 40000000000000, by decide⟩)),
   (6, (⟨-55032327077413, 1000000000000000, by decide⟩, ⟨-13758081768353, 250000000000000, by decide⟩)),
   (6, (⟨34295545244829, 1000000000000000, by decide⟩, ⟨3429554524883, 100000000000000, by decide⟩)),
   (6, (⟨821842575667, 200000000000000, by decide⟩, ⟨128412902573, 31250000000000, by decide⟩)),
   (6, (⟨-172271370601, 250000000000000, by decide⟩, ⟨-689085478403, 1000000000000000, by decide⟩)),
   (6, (⟨-39405164853, 1000000000000000, by decide⟩, ⟨-9851290213, 250000000000000, by decide⟩)),
   (2, (⟨-9073027, 3906250000000, by decide⟩, ⟨-2322690911, 1000000000000000, by decide⟩))]

theorem dhLag_69 : InIv (dhqN 36 dh36 69) (dhTq 69) :=
  dhq_lag 69 dhL_69 dhL_69_eq 50 31 60 ⟨47, 12, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_69 rfl ⟨dhC_69_0, dhC_69_1, dhC_69_2, dhC_69_3, dhC_69_4, dhC_69_5, dhC_69_6, dhC_69_7, dhC_69_8, trivial⟩ (by decide +kernel)

def dhL_70 : List (Q × Q) := [(⟨70, 36, by decide⟩, mq 3), (⟨106, 36, by decide⟩, -mq 2), (⟨34, 36, by decide⟩, -mq 2), (⟨142, 36, by decide⟩, invSucc 1), (⟨2, 36, by decide⟩, invSucc 1)]

theorem dhL_70_eq : cosL 36 dh36 70 = dhL_70 := rfl

theorem dhC_70_0 : InIv (dhPSseg dhL_70 0 6) (⟨48759644571203, 200000000000000, by decide⟩, ⟨15237388928751, 62500000000000, by decide⟩) :=
  dhSeg_cert dhL_70 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_70_1 : InIv (dhPSseg dhL_70 6 6) (⟨-86914970425717, 1000000000000000, by decide⟩, ⟨-21728742605429, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_70 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_70_2 : InIv (dhPSseg dhL_70 12 6) (⟨-270846483305759, 1000000000000000, by decide⟩, ⟨-135423241650879, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_70 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_70_3 : InIv (dhPSseg dhL_70 18 6) (⟨-11785709218821, 200000000000000, by decide⟩, ⟨-7366068261263, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_70 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_70_4 : InIv (dhPSseg dhL_70 24 6) (⟨7649559304871, 200000000000000, by decide⟩, ⟨9561949132089, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_70 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_70_5 : InIv (dhPSseg dhL_70 30 6) (⟨4044825913983, 1000000000000000, by decide⟩, ⟨126400809937, 31250000000000, by decide⟩) :=
  dhSeg_cert dhL_70 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_70_6 : InIv (dhPSseg dhL_70 36 6) (⟨-123903354283, 125000000000000, by decide⟩, ⟨-991226830263, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_70 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_70_7 : InIv (dhPSseg dhL_70 42 6) (⟨19147170671, 1000000000000000, by decide⟩, ⟨1196698417, 62500000000000, by decide⟩) :=
  dhSeg_cert dhL_70 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_70_8 : InIv (dhPSseg dhL_70 48 3) (⟨-4350952857, 200000000000000, by decide⟩, ⟨-5438690071, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_70 dhPIt dhUI 48 3 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_70 : List (Nat × (Q × Q)) :=
  [(6, (⟨48759644571203, 200000000000000, by decide⟩, ⟨15237388928751, 62500000000000, by decide⟩)),
   (6, (⟨-86914970425717, 1000000000000000, by decide⟩, ⟨-21728742605429, 250000000000000, by decide⟩)),
   (6, (⟨-270846483305759, 1000000000000000, by decide⟩, ⟨-135423241650879, 500000000000000, by decide⟩)),
   (6, (⟨-11785709218821, 200000000000000, by decide⟩, ⟨-7366068261263, 125000000000000, by decide⟩)),
   (6, (⟨7649559304871, 200000000000000, by decide⟩, ⟨9561949132089, 250000000000000, by decide⟩)),
   (6, (⟨4044825913983, 1000000000000000, by decide⟩, ⟨126400809937, 31250000000000, by decide⟩)),
   (6, (⟨-123903354283, 125000000000000, by decide⟩, ⟨-991226830263, 1000000000000000, by decide⟩)),
   (6, (⟨19147170671, 1000000000000000, by decide⟩, ⟨1196698417, 62500000000000, by decide⟩)),
   (3, (⟨-4350952857, 200000000000000, by decide⟩, ⟨-5438690071, 250000000000000, by decide⟩))]

theorem dhLag_70 : InIv (dhqN 36 dh36 70) (dhTq 70) :=
  dhq_lag 70 dhL_70 dhL_70_eq 51 30 60 ⟨71, 18, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_70 rfl ⟨dhC_70_0, dhC_70_1, dhC_70_2, dhC_70_3, dhC_70_4, dhC_70_5, dhC_70_6, dhC_70_7, dhC_70_8, trivial⟩ (by decide +kernel)

def dhL_71 : List (Q × Q) := [(⟨71, 36, by decide⟩, mq 3), (⟨107, 36, by decide⟩, -mq 2), (⟨35, 36, by decide⟩, -mq 2), (⟨143, 36, by decide⟩, invSucc 1), (⟨1, 36, by decide⟩, invSucc 1)]

theorem dhL_71_eq : cosL 36 dh36 71 = dhL_71 := rfl

theorem dhC_71_0 : InIv (dhPSseg dhL_71 0 6) (⟨257457499806943, 1000000000000000, by decide⟩, ⟨2011386717273, 7812500000000, by decide⟩) :=
  dhSeg_cert dhL_71 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_71_1 : InIv (dhPSseg dhL_71 6 6) (⟨-87654903055321, 1000000000000000, by decide⟩, ⟨-2191372576283, 25000000000000, by decide⟩) :=
  dhSeg_cert dhL_71 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_71_2 : InIv (dhPSseg dhL_71 12 6) (⟨-279038674777137, 1000000000000000, by decide⟩, ⟨-17439917173321, 62500000000000, by decide⟩) :=
  dhSeg_cert dhL_71 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_71_3 : InIv (dhPSseg dhL_71 18 6) (⟨-7871843332429, 125000000000000, by decide⟩, ⟨-62974746655431, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_71 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_71_4 : InIv (dhPSseg dhL_71 24 6) (⟨5309591089577, 125000000000000, by decide⟩, ⟨42476728720617, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_71 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_71_5 : InIv (dhPSseg dhL_71 30 6) (⟨3855613488083, 1000000000000000, by decide⟩, ⟨963903373021, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_71 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_71_6 : InIv (dhPSseg dhL_71 36 6) (⟨-8546814123, 6250000000000, by decide⟩, ⟨-1367490255679, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_71 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_71_7 : InIv (dhPSseg dhL_71 42 6) (⟨1126105823, 7812500000000, by decide⟩, ⟨28828309869, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_71 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_71_8 : InIv (dhPSseg dhL_71 48 5) (⟨-68843154527, 1000000000000000, by decide⟩, ⟨-34421575263, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_71 dhPIt dhUI 48 5 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_71 : List (Nat × (Q × Q)) :=
  [(6, (⟨257457499806943, 1000000000000000, by decide⟩, ⟨2011386717273, 7812500000000, by decide⟩)),
   (6, (⟨-87654903055321, 1000000000000000, by decide⟩, ⟨-2191372576283, 25000000000000, by decide⟩)),
   (6, (⟨-279038674777137, 1000000000000000, by decide⟩, ⟨-17439917173321, 62500000000000, by decide⟩)),
   (6, (⟨-7871843332429, 125000000000000, by decide⟩, ⟨-62974746655431, 1000000000000000, by decide⟩)),
   (6, (⟨5309591089577, 125000000000000, by decide⟩, ⟨42476728720617, 1000000000000000, by decide⟩)),
   (6, (⟨3855613488083, 1000000000000000, by decide⟩, ⟨963903373021, 250000000000000, by decide⟩)),
   (6, (⟨-8546814123, 6250000000000, by decide⟩, ⟨-1367490255679, 1000000000000000, by decide⟩)),
   (6, (⟨1126105823, 7812500000000, by decide⟩, ⟨28828309869, 200000000000000, by decide⟩)),
   (5, (⟨-68843154527, 1000000000000000, by decide⟩, ⟨-34421575263, 500000000000000, by decide⟩))]

theorem dhLag_71 : InIv (dhqN 36 dh36 71) (dhTq 71) :=
  dhq_lag 71 dhL_71 dhL_71_eq 53 28 140 ⟨143, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_71 rfl ⟨dhC_71_0, dhC_71_1, dhC_71_2, dhC_71_3, dhC_71_4, dhC_71_5, dhC_71_6, dhC_71_7, dhC_71_8, trivial⟩ (by decide +kernel)

end Cx

end TDLean.Constructive
