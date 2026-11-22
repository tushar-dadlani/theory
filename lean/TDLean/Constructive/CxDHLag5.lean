/-
  TDLean.Constructive.CxDHLag5 -- **W1197: the Davenport–Heilbronn values `q_DH(m/36)` enclosed, `m = 72, …, 89`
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

def dhL_72 : List (Q × Q) := [(⟨72, 36, by decide⟩, mq 3), (⟨108, 36, by decide⟩, -mq 2), (⟨36, 36, by decide⟩, -mq 2), (⟨144, 36, by decide⟩, invSucc 1), (⟨0, 36, by decide⟩, invSucc 1)]

theorem dhL_72_eq : cosL 36 dh36 72 = dhL_72 := rfl

theorem dhC_72_0 : InIv (dhPSseg dhL_72 0 6) (⟨67479253893751, 250000000000000, by decide⟩, ⟨53983403115801, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_72 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_72_1 : InIv (dhPSseg dhL_72 6 6) (⟨-705434615323, 8000000000000, by decide⟩, ⟨-44089663455687, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_72 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_72_2 : InIv (dhPSseg dhL_72 12 6) (⟨-35834985234577, 125000000000000, by decide⟩, ⟨-57335976374523, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_72 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_72_3 : InIv (dhPSseg dhL_72 18 6) (⟨-16774507359943, 250000000000000, by decide⟩, ⟨-67098029435771, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_72 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_72_4 : InIv (dhPSseg dhL_72 24 6) (⟨46990884013483, 1000000000000000, by decide⟩, ⟨11747721004371, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_72 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_72_5 : InIv (dhPSseg dhL_72 30 6) (⟨352684801013, 100000000000000, by decide⟩, ⟨3526848014131, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_72 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_72_6 : InIv (dhPSseg dhL_72 36 6) (⟨-1825939199793, 1000000000000000, by decide⟩, ⟨-114121199737, 62500000000000, by decide⟩) :=
  dhSeg_cert dhL_72 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_72_7 : InIv (dhPSseg dhL_72 42 6) (⟨355536545061, 1000000000000000, by decide⟩, ⟨177768274531, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_72 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_72_8 : InIv (dhPSseg dhL_72 48 6) (⟨-18562811279, 125000000000000, by decide⟩, ⟨-148502486231, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_72 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_72 : List (Nat × (Q × Q)) :=
  [(6, (⟨67479253893751, 250000000000000, by decide⟩, ⟨53983403115801, 200000000000000, by decide⟩)),
   (6, (⟨-705434615323, 8000000000000, by decide⟩, ⟨-44089663455687, 500000000000000, by decide⟩)),
   (6, (⟨-35834985234577, 125000000000000, by decide⟩, ⟨-57335976374523, 200000000000000, by decide⟩)),
   (6, (⟨-16774507359943, 250000000000000, by decide⟩, ⟨-67098029435771, 1000000000000000, by decide⟩)),
   (6, (⟨46990884013483, 1000000000000000, by decide⟩, ⟨11747721004371, 250000000000000, by decide⟩)),
   (6, (⟨352684801013, 100000000000000, by decide⟩, ⟨3526848014131, 1000000000000000, by decide⟩)),
   (6, (⟨-1825939199793, 1000000000000000, by decide⟩, ⟨-114121199737, 62500000000000, by decide⟩)),
   (6, (⟨355536545061, 1000000000000000, by decide⟩, ⟨177768274531, 500000000000000, by decide⟩)),
   (6, (⟨-18562811279, 125000000000000, by decide⟩, ⟨-148502486231, 1000000000000000, by decide⟩))]

theorem dhLag_72 : InIv (dhqN 36 dh36 72) (dhTq 72) :=
  dhq_lag 72 dhL_72 dhL_72_eq 54 27 0 ⟨4, 1, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_72 rfl ⟨dhC_72_0, dhC_72_1, dhC_72_2, dhC_72_3, dhC_72_4, dhC_72_5, dhC_72_6, dhC_72_7, dhC_72_8, trivial⟩ (by decide +kernel)

def dhL_73 : List (Q × Q) := [(⟨73, 36, by decide⟩, mq 3), (⟨109, 36, by decide⟩, -mq 2), (⟨37, 36, by decide⟩, -mq 2), (⟨145, 36, by decide⟩, invSucc 1), (⟨1, 36, by decide⟩, invSucc 1)]

theorem dhL_73_eq : cosL 36 dh36 73 = dhL_73 := rfl

theorem dhC_73_0 : InIv (dhPSseg dhL_73 0 6) (⟨70290223114287, 250000000000000, by decide⟩, ⟨281160892461149, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_73 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_73_1 : InIv (dhPSseg dhL_73 6 6) (⟨-2211038205377, 25000000000000, by decide⟩, ⟨-88441528211079, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_73 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_73_2 : InIv (dhPSseg dhL_73 12 6) (⟨-146874218497827, 500000000000000, by decide⟩, ⟨-293748436991653, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_73 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_73_3 : InIv (dhPSseg dhL_73 18 6) (⟨-71210342384721, 1000000000000000, by decide⟩, ⟨-890129279759, 12500000000000, by decide⟩) :=
  dhSeg_cert dhL_73 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_73_4 : InIv (dhPSseg dhL_73 24 6) (⟨25899402303413, 500000000000000, by decide⟩, ⟨51798804610827, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_73 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_73_5 : InIv (dhPSseg dhL_73 30 6) (⟨3043801889617, 1000000000000000, by decide⟩, ⟨1521900946809, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_73 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_73_6 : InIv (dhPSseg dhL_73 36 6) (⟨-1187318547869, 500000000000000, by decide⟩, ⟨-2374637091737, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_73 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_73_7 : InIv (dhPSseg dhL_73 42 6) (⟨336645377859, 500000000000000, by decide⟩, ⟨673290759719, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_73 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_73_8 : InIv (dhPSseg dhL_73 48 6) (⟨-67416415613, 250000000000000, by decide⟩, ⟨-269665658451, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_73 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_73_9 : InIv (dhPSseg dhL_73 54 2) (⟨-177381, 1000000000000000, by decide⟩, ⟨-8669, 50000000000000, by decide⟩) :=
  dhSeg_cert dhL_73 dhPIt dhUI 54 2 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_73 : List (Nat × (Q × Q)) :=
  [(6, (⟨70290223114287, 250000000000000, by decide⟩, ⟨281160892461149, 1000000000000000, by decide⟩)),
   (6, (⟨-2211038205377, 25000000000000, by decide⟩, ⟨-88441528211079, 1000000000000000, by decide⟩)),
   (6, (⟨-146874218497827, 500000000000000, by decide⟩, ⟨-293748436991653, 1000000000000000, by decide⟩)),
   (6, (⟨-71210342384721, 1000000000000000, by decide⟩, ⟨-890129279759, 12500000000000, by decide⟩)),
   (6, (⟨25899402303413, 500000000000000, by decide⟩, ⟨51798804610827, 1000000000000000, by decide⟩)),
   (6, (⟨3043801889617, 1000000000000000, by decide⟩, ⟨1521900946809, 500000000000000, by decide⟩)),
   (6, (⟨-1187318547869, 500000000000000, by decide⟩, ⟨-2374637091737, 1000000000000000, by decide⟩)),
   (6, (⟨336645377859, 500000000000000, by decide⟩, ⟨673290759719, 1000000000000000, by decide⟩)),
   (6, (⟨-67416415613, 250000000000000, by decide⟩, ⟨-269665658451, 1000000000000000, by decide⟩)),
   (2, (⟨-177381, 1000000000000000, by decide⟩, ⟨-8669, 50000000000000, by decide⟩))]

theorem dhLag_73 : InIv (dhqN 36 dh36 73) (dhTq 73) :=
  dhq_lag 73 dhL_73 dhL_73_eq 56 187 140 ⟨145, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_73 rfl ⟨dhC_73_0, dhC_73_1, dhC_73_2, dhC_73_3, dhC_73_4, dhC_73_5, dhC_73_6, dhC_73_7, dhC_73_8, dhC_73_9, trivial⟩ (by decide +kernel)

def dhL_74 : List (Q × Q) := [(⟨74, 36, by decide⟩, mq 3), (⟨110, 36, by decide⟩, -mq 2), (⟨38, 36, by decide⟩, -mq 2), (⟨146, 36, by decide⟩, invSucc 1), (⟨2, 36, by decide⟩, invSucc 1)]

theorem dhL_74_eq : cosL 36 dh36 74 = dhL_74 := rfl

theorem dhC_74_0 : InIv (dhPSseg dhL_74 0 6) (⟨145586626375163, 500000000000000, by decide⟩, ⟨291173252754327, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_74 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_74_1 : InIv (dhPSseg dhL_74 6 6) (⟨-3535791685209, 40000000000000, by decide⟩, ⟨-5524674507889, 62500000000000, by decide⟩) :=
  dhSeg_cert dhL_74 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_74_2 : InIv (dhPSseg dhL_74 12 6) (⟨-300222672525707, 1000000000000000, by decide⟩, ⟨-150111336260853, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_74 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_74_3 : InIv (dhPSseg dhL_74 18 6) (⟨-18806160812751, 250000000000000, by decide⟩, ⟨-75224643247003, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_74 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_74_4 : InIv (dhPSseg dhL_74 24 6) (⟨28454516344259, 500000000000000, by decide⟩, ⟨56909032692519, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_74 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_74_5 : InIv (dhPSseg dhL_74 30 6) (⟨59793688401, 25000000000000, by decide⟩, ⟨2391747540041, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_74 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_74_6 : InIv (dhPSseg dhL_74 36 6) (⟨-604329477731, 200000000000000, by decide⟩, ⟨-1510823692327, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_74 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_74_7 : InIv (dhPSseg dhL_74 42 6) (⟨1117362763209, 1000000000000000, by decide⟩, ⟨111736276721, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_74 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_74_8 : InIv (dhPSseg dhL_74 48 6) (⟨-44111817351, 100000000000000, by decide⟩, ⟨-441118169509, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_74 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_74_9 : InIv (dhPSseg dhL_74 54 3) (⟨-84604309, 250000000000000, by decide⟩, ⟨-67682647, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_74 dhPIt dhUI 54 3 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_74 : List (Nat × (Q × Q)) :=
  [(6, (⟨145586626375163, 500000000000000, by decide⟩, ⟨291173252754327, 1000000000000000, by decide⟩)),
   (6, (⟨-3535791685209, 40000000000000, by decide⟩, ⟨-5524674507889, 62500000000000, by decide⟩)),
   (6, (⟨-300222672525707, 1000000000000000, by decide⟩, ⟨-150111336260853, 500000000000000, by decide⟩)),
   (6, (⟨-18806160812751, 250000000000000, by decide⟩, ⟨-75224643247003, 1000000000000000, by decide⟩)),
   (6, (⟨28454516344259, 500000000000000, by decide⟩, ⟨56909032692519, 1000000000000000, by decide⟩)),
   (6, (⟨59793688401, 25000000000000, by decide⟩, ⟨2391747540041, 1000000000000000, by decide⟩)),
   (6, (⟨-604329477731, 200000000000000, by decide⟩, ⟨-1510823692327, 500000000000000, by decide⟩)),
   (6, (⟨1117362763209, 1000000000000000, by decide⟩, ⟨111736276721, 100000000000000, by decide⟩)),
   (6, (⟨-44111817351, 100000000000000, by decide⟩, ⟨-441118169509, 1000000000000000, by decide⟩)),
   (3, (⟨-84604309, 250000000000000, by decide⟩, ⟨-67682647, 200000000000000, by decide⟩))]

theorem dhLag_74 : InIv (dhqN 36 dh36 74) (dhTq 74) :=
  dhq_lag 74 dhL_74 dhL_74_eq 57 186 60 ⟨73, 18, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_74 rfl ⟨dhC_74_0, dhC_74_1, dhC_74_2, dhC_74_3, dhC_74_4, dhC_74_5, dhC_74_6, dhC_74_7, dhC_74_8, dhC_74_9, trivial⟩ (by decide +kernel)

def dhL_75 : List (Q × Q) := [(⟨75, 36, by decide⟩, mq 3), (⟨111, 36, by decide⟩, -mq 2), (⟨39, 36, by decide⟩, -mq 2), (⟨147, 36, by decide⟩, invSucc 1), (⟨3, 36, by decide⟩, invSucc 1)]

theorem dhL_75_eq : cosL 36 dh36 75 = dhL_75 := rfl

theorem dhC_75_0 : InIv (dhPSseg dhL_75 0 6) (⟨29993821875149, 100000000000000, by decide⟩, ⟨299938218755491, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_75 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_75_1 : InIv (dhPSseg dhL_75 6 6) (⟨-17598480663281, 200000000000000, by decide⟩, ⟨-21998100828101, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_75 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_75_2 : InIv (dhPSseg dhL_75 12 6) (⟨-38260115107279, 125000000000000, by decide⟩, ⟨-306080920854231, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_75 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_75_3 : InIv (dhPSseg dhL_75 18 6) (⟨-79093805199831, 1000000000000000, by decide⟩, ⟨-7909380519583, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_75 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_75_4 : InIv (dhPSseg dhL_75 24 6) (⟨62330110450429, 1000000000000000, by decide⟩, ⟨6233011045443, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_75 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_75_5 : InIv (dhPSseg dhL_75 30 6) (⟨1555957358893, 1000000000000000, by decide⟩, ⟨777978681447, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_75 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_75_6 : InIv (dhPSseg dhL_75 36 6) (⟨-3775033519681, 1000000000000000, by decide⟩, ⟨-23593959473, 6250000000000, by decide⟩) :=
  dhSeg_cert dhL_75 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_75_7 : InIv (dhPSseg dhL_75 42 6) (⟨170771115343, 100000000000000, by decide⟩, ⟨1707711157431, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_75 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_75_8 : InIv (dhPSseg dhL_75 48 6) (⟨-83948394599, 125000000000000, by decide⟩, ⟨-671587152791, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_75 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_75_9 : InIv (dhPSseg dhL_75 54 5) (⟨-2421114071, 1000000000000000, by decide⟩, ⟨-242111007, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_75 dhPIt dhUI 54 5 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_75 : List (Nat × (Q × Q)) :=
  [(6, (⟨29993821875149, 100000000000000, by decide⟩, ⟨299938218755491, 1000000000000000, by decide⟩)),
   (6, (⟨-17598480663281, 200000000000000, by decide⟩, ⟨-21998100828101, 250000000000000, by decide⟩)),
   (6, (⟨-38260115107279, 125000000000000, by decide⟩, ⟨-306080920854231, 1000000000000000, by decide⟩)),
   (6, (⟨-79093805199831, 1000000000000000, by decide⟩, ⟨-7909380519583, 100000000000000, by decide⟩)),
   (6, (⟨62330110450429, 1000000000000000, by decide⟩, ⟨6233011045443, 100000000000000, by decide⟩)),
   (6, (⟨1555957358893, 1000000000000000, by decide⟩, ⟨777978681447, 500000000000000, by decide⟩)),
   (6, (⟨-3775033519681, 1000000000000000, by decide⟩, ⟨-23593959473, 6250000000000, by decide⟩)),
   (6, (⟨170771115343, 100000000000000, by decide⟩, ⟨1707711157431, 1000000000000000, by decide⟩)),
   (6, (⟨-83948394599, 125000000000000, by decide⟩, ⟨-671587152791, 1000000000000000, by decide⟩)),
   (5, (⟨-2421114071, 1000000000000000, by decide⟩, ⟨-242111007, 100000000000000, by decide⟩))]

theorem dhLag_75 : InIv (dhqN 36 dh36 75) (dhTq 75) :=
  dhq_lag 75 dhL_75 dhL_75_eq 59 184 60 ⟨49, 12, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_75 rfl ⟨dhC_75_0, dhC_75_1, dhC_75_2, dhC_75_3, dhC_75_4, dhC_75_5, dhC_75_6, dhC_75_7, dhC_75_8, dhC_75_9, trivial⟩ (by decide +kernel)

def dhL_76 : List (Q × Q) := [(⟨76, 36, by decide⟩, mq 3), (⟨112, 36, by decide⟩, -mq 2), (⟨40, 36, by decide⟩, -mq 2), (⟨148, 36, by decide⟩, invSucc 1), (⟨4, 36, by decide⟩, invSucc 1)]

theorem dhL_76_eq : cosL 36 dh36 76 = dhL_76 := rfl

theorem dhC_76_0 : InIv (dhPSseg dhL_76 0 6) (⟨15372014059547, 50000000000000, by decide⟩, ⟨307440281194941, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_76 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_76_1 : InIv (dhPSseg dhL_76 6 6) (⟨-87187368196237, 1000000000000000, by decide⟩, ⟨-21796842048059, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_76 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_76_2 : InIv (dhPSseg dhL_76 12 6) (⟨-311301514384687, 1000000000000000, by decide⟩, ⟨-155650757190343, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_76 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_76_3 : InIv (dhPSseg dhL_76 18 6) (⟨-647054199221, 7812500000000, by decide⟩, ⟨-82822937496287, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_76 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_76_4 : InIv (dhPSseg dhL_76 24 6) (⟨68070580084429, 1000000000000000, by decide⟩, ⟨6807058008843, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_76 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_76_5 : InIv (dhPSseg dhL_76 30 6) (⟨52170376767, 100000000000000, by decide⟩, ⟨521703771671, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_76 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_76_6 : InIv (dhPSseg dhL_76 36 6) (⟨-2321429464977, 500000000000000, by decide⟩, ⟨-4642858925953, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_76 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_76_7 : InIv (dhPSseg dhL_76 42 6) (⟨1232147256137, 500000000000000, by decide⟩, ⟨98571780651, 40000000000000, by decide⟩) :=
  dhSeg_cert dhL_76 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_76_8 : InIv (dhPSseg dhL_76 48 6) (⟨-969799745683, 1000000000000000, by decide⟩, ⟨-484899870841, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_76 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_76_9 : InIv (dhPSseg dhL_76 54 6) (⟨-6502976221, 500000000000000, by decide⟩, ⟨-13005948441, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_76 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_76_10 : InIv (dhPSseg dhL_76 60 1) (⟨-1, 6250000000000, by decide⟩, ⟨3841, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_76 dhPIt dhUI 60 1 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_76 : List (Nat × (Q × Q)) :=
  [(6, (⟨15372014059547, 50000000000000, by decide⟩, ⟨307440281194941, 1000000000000000, by decide⟩)),
   (6, (⟨-87187368196237, 1000000000000000, by decide⟩, ⟨-21796842048059, 250000000000000, by decide⟩)),
   (6, (⟨-311301514384687, 1000000000000000, by decide⟩, ⟨-155650757190343, 500000000000000, by decide⟩)),
   (6, (⟨-647054199221, 7812500000000, by decide⟩, ⟨-82822937496287, 1000000000000000, by decide⟩)),
   (6, (⟨68070580084429, 1000000000000000, by decide⟩, ⟨6807058008843, 100000000000000, by decide⟩)),
   (6, (⟨52170376767, 100000000000000, by decide⟩, ⟨521703771671, 1000000000000000, by decide⟩)),
   (6, (⟨-2321429464977, 500000000000000, by decide⟩, ⟨-4642858925953, 1000000000000000, by decide⟩)),
   (6, (⟨1232147256137, 500000000000000, by decide⟩, ⟨98571780651, 40000000000000, by decide⟩)),
   (6, (⟨-969799745683, 1000000000000000, by decide⟩, ⟨-484899870841, 500000000000000, by decide⟩)),
   (6, (⟨-6502976221, 500000000000000, by decide⟩, ⟨-13005948441, 1000000000000000, by decide⟩)),
   (1, (⟨-1, 6250000000000, by decide⟩, ⟨3841, 1000000000000000, by decide⟩))]

theorem dhLag_76 : InIv (dhqN 36 dh36 76) (dhTq 76) :=
  dhq_lag 76 dhL_76 dhL_76_eq 61 182 20 ⟨37, 9, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_76 rfl ⟨dhC_76_0, dhC_76_1, dhC_76_2, dhC_76_3, dhC_76_4, dhC_76_5, dhC_76_6, dhC_76_7, dhC_76_8, dhC_76_9, dhC_76_10, trivial⟩ (by decide +kernel)

def dhL_77 : List (Q × Q) := [(⟨77, 36, by decide⟩, mq 3), (⟨113, 36, by decide⟩, -mq 2), (⟨41, 36, by decide⟩, -mq 2), (⟨149, 36, by decide⟩, invSucc 1), (⟨5, 36, by decide⟩, invSucc 1)]

theorem dhL_77_eq : cosL 36 dh36 77 = dhL_77 := rfl

theorem dhC_77_0 : InIv (dhPSseg dhL_77 0 6) (⟨156837392780149, 500000000000000, by decide⟩, ⟨313674785564299, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_77 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_77_1 : InIv (dhPSseg dhL_77 6 6) (⟨-859319573021, 10000000000000, by decide⟩, ⟨-85931957298099, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_77 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_77_2 : InIv (dhPSseg dhL_77 12 6) (⟨-19741424093533, 62500000000000, by decide⟩, ⟨-315862785492527, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_77 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_77_3 : InIv (dhPSseg dhL_77 18 6) (⟨-86420671796259, 1000000000000000, by decide⟩, ⟨-43210335896129, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_77 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_77_4 : InIv (dhPSseg dhL_77 24 6) (⟨7413898378239, 100000000000000, by decide⟩, ⟨74138983786391, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_77 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_77_5 : InIv (dhPSseg dhL_77 30 6) (⟨-145148165627, 200000000000000, by decide⟩, ⟨-362870412067, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_77 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_77_6 : InIv (dhPSseg dhL_77 36 6) (⟨-2816593530307, 500000000000000, by decide⟩, ⟨-5633187056613, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_77 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_77_7 : InIv (dhPSseg dhL_77 42 6) (⟨3407071425639, 1000000000000000, by decide⟩, ⟨85176785741, 25000000000000, by decide⟩) :=
  dhSeg_cert dhL_77 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_77_8 : InIv (dhPSseg dhL_77 48 6) (⟨-1344483073567, 1000000000000000, by decide⟩, ⟨-672241534783, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_77 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_77_9 : InIv (dhPSseg dhL_77 54 6) (⟨-25034337793, 500000000000000, by decide⟩, ⟨-10013734317, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_77 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_77_10 : InIv (dhPSseg dhL_77 60 2) (⟨47340259, 15625000000000, by decide⟩, ⟨3029780577, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_77 dhPIt dhUI 60 2 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_77 : List (Nat × (Q × Q)) :=
  [(6, (⟨156837392780149, 500000000000000, by decide⟩, ⟨313674785564299, 1000000000000000, by decide⟩)),
   (6, (⟨-859319573021, 10000000000000, by decide⟩, ⟨-85931957298099, 1000000000000000, by decide⟩)),
   (6, (⟨-19741424093533, 62500000000000, by decide⟩, ⟨-315862785492527, 1000000000000000, by decide⟩)),
   (6, (⟨-86420671796259, 1000000000000000, by decide⟩, ⟨-43210335896129, 500000000000000, by decide⟩)),
   (6, (⟨7413898378239, 100000000000000, by decide⟩, ⟨74138983786391, 1000000000000000, by decide⟩)),
   (6, (⟨-145148165627, 200000000000000, by decide⟩, ⟨-362870412067, 500000000000000, by decide⟩)),
   (6, (⟨-2816593530307, 500000000000000, by decide⟩, ⟨-5633187056613, 1000000000000000, by decide⟩)),
   (6, (⟨3407071425639, 1000000000000000, by decide⟩, ⟨85176785741, 25000000000000, by decide⟩)),
   (6, (⟨-1344483073567, 1000000000000000, by decide⟩, ⟨-672241534783, 500000000000000, by decide⟩)),
   (6, (⟨-25034337793, 500000000000000, by decide⟩, ⟨-10013734317, 200000000000000, by decide⟩)),
   (2, (⟨47340259, 15625000000000, by decide⟩, ⟨3029780577, 1000000000000000, by decide⟩))]

theorem dhLag_77 : InIv (dhqN 36 dh36 77) (dhTq 77) :=
  dhq_lag 77 dhL_77 dhL_77_eq 62 181 20 ⟨149, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_77 rfl ⟨dhC_77_0, dhC_77_1, dhC_77_2, dhC_77_3, dhC_77_4, dhC_77_5, dhC_77_6, dhC_77_7, dhC_77_8, dhC_77_9, dhC_77_10, trivial⟩ (by decide +kernel)

def dhL_78 : List (Q × Q) := [(⟨78, 36, by decide⟩, mq 3), (⟨114, 36, by decide⟩, -mq 2), (⟨42, 36, by decide⟩, -mq 2), (⟨150, 36, by decide⟩, invSucc 1), (⟨6, 36, by decide⟩, invSucc 1)]

theorem dhL_78_eq : cosL 36 dh36 78 = dhL_78 := rfl

theorem dhC_78_0 : InIv (dhPSseg dhL_78 0 6) (⟨79662361743151, 250000000000000, by decide⟩, ⟨63729889395321, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_78 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_78_1 : InIv (dhPSseg dhL_78 6 6) (⟨-10522290112387, 125000000000000, by decide⟩, ⟨-16835664179019, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_78 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_78_2 : InIv (dhPSseg dhL_78 12 6) (⟨-319743066585213, 1000000000000000, by decide⟩, ⟨-79935766645303, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_78 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_78_3 : InIv (dhPSseg dhL_78 18 6) (⟨-17977955741707, 200000000000000, by decide⟩, ⟨-44944889352267, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_78 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_78_4 : InIv (dhPSseg dhL_78 24 6) (⟨40271931868091, 500000000000000, by decide⟩, ⟨80543863740183, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_78 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_78_5 : InIv (dhPSseg dhL_78 30 6) (⟨-2201104019027, 1000000000000000, by decide⟩, ⟨-1100552007513, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_78 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_78_6 : InIv (dhPSseg dhL_78 36 6) (⟨-6754081352797, 1000000000000000, by decide⟩, ⟨-1688520337199, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_78 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_78_7 : InIv (dhPSseg dhL_78 42 6) (⟨2278000239709, 500000000000000, by decide⟩, ⟨4556000483419, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_78 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_78_8 : InIv (dhPSseg dhL_78 48 6) (⟨-1804364273829, 1000000000000000, by decide⟩, ⟨-451091067457, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_78 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_78_9 : InIv (dhPSseg dhL_78 54 6) (⟨-13306119401, 100000000000000, by decide⟩, ⟨-133061190009, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_78 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_78_10 : InIv (dhPSseg dhL_78 60 4) (⟨978277229, 40000000000000, by decide⟩, ⟨12228467363, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_78 dhPIt dhUI 60 4 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_78 : List (Nat × (Q × Q)) :=
  [(6, (⟨79662361743151, 250000000000000, by decide⟩, ⟨63729889395321, 200000000000000, by decide⟩)),
   (6, (⟨-10522290112387, 125000000000000, by decide⟩, ⟨-16835664179019, 200000000000000, by decide⟩)),
   (6, (⟨-319743066585213, 1000000000000000, by decide⟩, ⟨-79935766645303, 250000000000000, by decide⟩)),
   (6, (⟨-17977955741707, 200000000000000, by decide⟩, ⟨-44944889352267, 500000000000000, by decide⟩)),
   (6, (⟨40271931868091, 500000000000000, by decide⟩, ⟨80543863740183, 1000000000000000, by decide⟩)),
   (6, (⟨-2201104019027, 1000000000000000, by decide⟩, ⟨-1100552007513, 500000000000000, by decide⟩)),
   (6, (⟨-6754081352797, 1000000000000000, by decide⟩, ⟨-1688520337199, 250000000000000, by decide⟩)),
   (6, (⟨2278000239709, 500000000000000, by decide⟩, ⟨4556000483419, 1000000000000000, by decide⟩)),
   (6, (⟨-1804364273829, 1000000000000000, by decide⟩, ⟨-451091067457, 250000000000000, by decide⟩)),
   (6, (⟨-13306119401, 100000000000000, by decide⟩, ⟨-133061190009, 1000000000000000, by decide⟩)),
   (4, (⟨978277229, 40000000000000, by decide⟩, ⟨12228467363, 500000000000000, by decide⟩))]

theorem dhLag_78 : InIv (dhqN 36 dh36 78) (dhTq 78) :=
  dhq_lag 78 dhL_78 dhL_78_eq 64 179 20 ⟨25, 6, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_78 rfl ⟨dhC_78_0, dhC_78_1, dhC_78_2, dhC_78_3, dhC_78_4, dhC_78_5, dhC_78_6, dhC_78_7, dhC_78_8, dhC_78_9, dhC_78_10, trivial⟩ (by decide +kernel)

def dhL_79 : List (Q × Q) := [(⟨79, 36, by decide⟩, mq 3), (⟨115, 36, by decide⟩, -mq 2), (⟨43, 36, by decide⟩, -mq 2), (⟨151, 36, by decide⟩, invSucc 1), (⟨7, 36, by decide⟩, invSucc 1)]

theorem dhL_79_eq : cosL 36 dh36 79 = dhL_79 := rfl

theorem dhC_79_0 : InIv (dhPSseg dhL_79 0 6) (⟨322372653568111, 1000000000000000, by decide⟩, ⟨20148290848257, 62500000000000, by decide⟩) :=
  dhSeg_cert dhL_79 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_79_1 : InIv (dhPSseg dhL_79 6 6) (⟨-8187860925233, 100000000000000, by decide⟩, ⟨-81878609248329, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_79 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_79_2 : InIv (dhPSseg dhL_79 12 6) (⟨-322920690042197, 1000000000000000, by decide⟩, ⟨-80730172509549, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_79 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_79_3 : InIv (dhPSseg dhL_79 18 6) (⟨-46608482803763, 500000000000000, by decide⟩, ⟨-3728678624141, 40000000000000, by decide⟩) :=
  dhSeg_cert dhL_79 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_79_4 : InIv (dhPSseg dhL_79 24 6) (⟨87293762137677, 1000000000000000, by decide⟩, ⟨43646881070839, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_79 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_79_5 : InIv (dhPSseg dhL_79 30 6) (⟨-3919113395511, 1000000000000000, by decide⟩, ⟨-391911339151, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_79 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_79_6 : InIv (dhPSseg dhL_79 36 6) (⟨-4006802623821, 500000000000000, by decide⟩, ⟨-8013605243641, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_79 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_79_7 : InIv (dhPSseg dhL_79 42 6) (⟨2965520129753, 500000000000000, by decide⟩, ⟨5931040263507, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_79 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_79_8 : InIv (dhPSseg dhL_79 48 6) (⟨-1179085239927, 500000000000000, by decide⟩, ⟨-2358170475853, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_79 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_79_9 : InIv (dhPSseg dhL_79 54 6) (⟨-140717709111, 500000000000000, by decide⟩, ⟨-281435414221, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_79 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_79_10 : InIv (dhPSseg dhL_79 60 6) (⟨21013203757, 250000000000000, by decide⟩, ⟨84052819029, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_79 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_79 : List (Nat × (Q × Q)) :=
  [(6, (⟨322372653568111, 1000000000000000, by decide⟩, ⟨20148290848257, 62500000000000, by decide⟩)),
   (6, (⟨-8187860925233, 100000000000000, by decide⟩, ⟨-81878609248329, 1000000000000000, by decide⟩)),
   (6, (⟨-322920690042197, 1000000000000000, by decide⟩, ⟨-80730172509549, 250000000000000, by decide⟩)),
   (6, (⟨-46608482803763, 500000000000000, by decide⟩, ⟨-3728678624141, 40000000000000, by decide⟩)),
   (6, (⟨87293762137677, 1000000000000000, by decide⟩, ⟨43646881070839, 500000000000000, by decide⟩)),
   (6, (⟨-3919113395511, 1000000000000000, by decide⟩, ⟨-391911339151, 100000000000000, by decide⟩)),
   (6, (⟨-4006802623821, 500000000000000, by decide⟩, ⟨-8013605243641, 1000000000000000, by decide⟩)),
   (6, (⟨2965520129753, 500000000000000, by decide⟩, ⟨5931040263507, 1000000000000000, by decide⟩)),
   (6, (⟨-1179085239927, 500000000000000, by decide⟩, ⟨-2358170475853, 1000000000000000, by decide⟩)),
   (6, (⟨-140717709111, 500000000000000, by decide⟩, ⟨-281435414221, 1000000000000000, by decide⟩)),
   (6, (⟨21013203757, 250000000000000, by decide⟩, ⟨84052819029, 1000000000000000, by decide⟩))]

theorem dhLag_79 : InIv (dhqN 36 dh36 79) (dhTq 79) :=
  dhq_lag 79 dhL_79 dhL_79_eq 66 177 20 ⟨151, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_79 rfl ⟨dhC_79_0, dhC_79_1, dhC_79_2, dhC_79_3, dhC_79_4, dhC_79_5, dhC_79_6, dhC_79_7, dhC_79_8, dhC_79_9, dhC_79_10, trivial⟩ (by decide +kernel)

def dhL_80 : List (Q × Q) := [(⟨80, 36, by decide⟩, mq 3), (⟨116, 36, by decide⟩, -mq 2), (⟨44, 36, by decide⟩, -mq 2), (⟨152, 36, by decide⟩, invSucc 1), (⟨8, 36, by decide⟩, invSucc 1)]

theorem dhL_80_eq : cosL 36 dh36 80 = dhL_80 := rfl

theorem dhC_80_0 : InIv (dhPSseg dhL_80 0 6) (⟨162426396743537, 500000000000000, by decide⟩, ⟨12994111739643, 40000000000000, by decide⟩) :=
  dhSeg_cert dhL_80 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_80_1 : InIv (dhPSseg dhL_80 6 6) (⟨-39501834341733, 500000000000000, by decide⟩, ⟨-15800733735893, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_80 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_80_2 : InIv (dhPSseg dhL_80 12 6) (⟨-325373988258939, 1000000000000000, by decide⟩, ⟨-162686994127469, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_80 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_80_3 : InIv (dhPSseg dhL_80 18 6) (⟨-96390181865299, 1000000000000000, by decide⟩, ⟨-48195090930649, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_80 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_80_4 : InIv (dhPSseg dhL_80 24 6) (⟨47198610589373, 500000000000000, by decide⟩, ⟨94397221182747, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_80 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_80_5 : InIv (dhPSseg dhL_80 30 6) (⟨-5894496548093, 1000000000000000, by decide⟩, ⟨-1473624136023, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_80 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_80_6 : InIv (dhPSseg dhL_80 36 6) (⟨-9419822186287, 1000000000000000, by decide⟩, ⟨-4709911091143, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_80 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_80_7 : InIv (dhPSseg dhL_80 42 6) (⟨7552149351799, 1000000000000000, by decide⟩, ⟨37760746779, 5000000000000, by decide⟩) :=
  dhSeg_cert dhL_80 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_80_8 : InIv (dhPSseg dhL_80 48 6) (⟨-1507314412513, 500000000000000, by decide⟩, ⟨-120585152841, 40000000000000, by decide⟩) :=
  dhSeg_cert dhL_80 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_80_9 : InIv (dhPSseg dhL_80 54 6) (⟨-64330407341, 125000000000000, by decide⟩, ⟨-514643254727, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_80 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_80_10 : InIv (dhPSseg dhL_80 60 6) (⟨19945727547, 100000000000000, by decide⟩, ⟨199457279471, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_80 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_80_11 : InIv (dhPSseg dhL_80 66 2) (⟨1614133, 7812500000000, by decide⟩, ⟨8264521, 40000000000000, by decide⟩) :=
  dhSeg_cert dhL_80 dhPIt dhUI 66 2 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_80 : List (Nat × (Q × Q)) :=
  [(6, (⟨162426396743537, 500000000000000, by decide⟩, ⟨12994111739643, 40000000000000, by decide⟩)),
   (6, (⟨-39501834341733, 500000000000000, by decide⟩, ⟨-15800733735893, 200000000000000, by decide⟩)),
   (6, (⟨-325373988258939, 1000000000000000, by decide⟩, ⟨-162686994127469, 500000000000000, by decide⟩)),
   (6, (⟨-96390181865299, 1000000000000000, by decide⟩, ⟨-48195090930649, 500000000000000, by decide⟩)),
   (6, (⟨47198610589373, 500000000000000, by decide⟩, ⟨94397221182747, 1000000000000000, by decide⟩)),
   (6, (⟨-5894496548093, 1000000000000000, by decide⟩, ⟨-1473624136023, 250000000000000, by decide⟩)),
   (6, (⟨-9419822186287, 1000000000000000, by decide⟩, ⟨-4709911091143, 500000000000000, by decide⟩)),
   (6, (⟨7552149351799, 1000000000000000, by decide⟩, ⟨37760746779, 5000000000000, by decide⟩)),
   (6, (⟨-1507314412513, 500000000000000, by decide⟩, ⟨-120585152841, 40000000000000, by decide⟩)),
   (6, (⟨-64330407341, 125000000000000, by decide⟩, ⟨-514643254727, 1000000000000000, by decide⟩)),
   (6, (⟨19945727547, 100000000000000, by decide⟩, ⟨199457279471, 1000000000000000, by decide⟩)),
   (2, (⟨1614133, 7812500000000, by decide⟩, ⟨8264521, 40000000000000, by decide⟩))]

theorem dhLag_80 : InIv (dhqN 36 dh36 80) (dhTq 80) :=
  dhq_lag 80 dhL_80 dhL_80_eq 68 175 20 ⟨38, 9, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_80 rfl ⟨dhC_80_0, dhC_80_1, dhC_80_2, dhC_80_3, dhC_80_4, dhC_80_5, dhC_80_6, dhC_80_7, dhC_80_8, dhC_80_9, dhC_80_10, dhC_80_11, trivial⟩ (by decide +kernel)

def dhL_81 : List (Q × Q) := [(⟨81, 36, by decide⟩, mq 3), (⟨117, 36, by decide⟩, -mq 2), (⟨45, 36, by decide⟩, -mq 2), (⟨153, 36, by decide⟩, invSucc 1), (⟨9, 36, by decide⟩, invSucc 1)]

theorem dhL_81_eq : cosL 36 dh36 81 = dhL_81 := rfl

theorem dhC_81_0 : InIv (dhPSseg dhL_81 0 6) (⟨163049127434873, 500000000000000, by decide⟩, ⟨326098254873747, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_81 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_81_1 : InIv (dhPSseg dhL_81 6 6) (⟨-37812747261979, 500000000000000, by decide⟩, ⟨-75625494519957, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_81 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_81_2 : InIv (dhPSseg dhL_81 12 6) (⟨-65416258725379, 200000000000000, by decide⟩, ⟨-163540646811447, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_81 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_81_3 : InIv (dhPSseg dhL_81 18 6) (⟨-6212536637269, 62500000000000, by decide⟩, ⟨-99400586192303, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_81 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_81_4 : InIv (dhPSseg dhL_81 24 6) (⟨50931391525629, 500000000000000, by decide⟩, ⟨101862783055259, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_81 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_81_5 : InIv (dhPSseg dhL_81 30 6) (⟨-8141981067279, 1000000000000000, by decide⟩, ⟨-4070990531639, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_81 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_81_6 : InIv (dhPSseg dhL_81 36 6) (⟨-1098079560987, 100000000000000, by decide⟩, ⟨-10980795605869, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_81 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_81_7 : InIv (dhPSseg dhL_81 42 6) (⟨9439286342191, 1000000000000000, by decide⟩, ⟨589955396637, 62500000000000, by decide⟩) :=
  dhSeg_cert dhL_81 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_81_8 : InIv (dhPSseg dhL_81 48 6) (⟨-378246644273, 100000000000000, by decide⟩, ⟨-3782466438729, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_81 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_81_9 : InIv (dhPSseg dhL_81 54 6) (⟨-852136626037, 1000000000000000, by decide⟩, ⟨-213034155509, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_81 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_81_10 : InIv (dhPSseg dhL_81 60 6) (⟨96987664713, 250000000000000, by decide⟩, ⟨387950662853, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_81 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_81_11 : InIv (dhPSseg dhL_81 66 4) (⟨4140123239, 1000000000000000, by decide⟩, ⟨103503181, 25000000000000, by decide⟩) :=
  dhSeg_cert dhL_81 dhPIt dhUI 66 4 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_81 : List (Nat × (Q × Q)) :=
  [(6, (⟨163049127434873, 500000000000000, by decide⟩, ⟨326098254873747, 1000000000000000, by decide⟩)),
   (6, (⟨-37812747261979, 500000000000000, by decide⟩, ⟨-75625494519957, 1000000000000000, by decide⟩)),
   (6, (⟨-65416258725379, 200000000000000, by decide⟩, ⟨-163540646811447, 500000000000000, by decide⟩)),
   (6, (⟨-6212536637269, 62500000000000, by decide⟩, ⟨-99400586192303, 1000000000000000, by decide⟩)),
   (6, (⟨50931391525629, 500000000000000, by decide⟩, ⟨101862783055259, 1000000000000000, by decide⟩)),
   (6, (⟨-8141981067279, 1000000000000000, by decide⟩, ⟨-4070990531639, 500000000000000, by decide⟩)),
   (6, (⟨-1098079560987, 100000000000000, by decide⟩, ⟨-10980795605869, 1000000000000000, by decide⟩)),
   (6, (⟨9439286342191, 1000000000000000, by decide⟩, ⟨589955396637, 62500000000000, by decide⟩)),
   (6, (⟨-378246644273, 100000000000000, by decide⟩, ⟨-3782466438729, 1000000000000000, by decide⟩)),
   (6, (⟨-852136626037, 1000000000000000, by decide⟩, ⟨-213034155509, 250000000000000, by decide⟩)),
   (6, (⟨96987664713, 250000000000000, by decide⟩, ⟨387950662853, 1000000000000000, by decide⟩)),
   (4, (⟨4140123239, 1000000000000000, by decide⟩, ⟨103503181, 25000000000000, by decide⟩))]

theorem dhLag_81 : InIv (dhqN 36 dh36 81) (dhTq 81) :=
  dhq_lag 81 dhL_81 dhL_81_eq 70 173 0 ⟨17, 4, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_81 rfl ⟨dhC_81_0, dhC_81_1, dhC_81_2, dhC_81_3, dhC_81_4, dhC_81_5, dhC_81_6, dhC_81_7, dhC_81_8, dhC_81_9, dhC_81_10, dhC_81_11, trivial⟩ (by decide +kernel)

def dhL_82 : List (Q × Q) := [(⟨82, 36, by decide⟩, mq 3), (⟨118, 36, by decide⟩, -mq 2), (⟨46, 36, by decide⟩, -mq 2), (⟨154, 36, by decide⟩, invSucc 1), (⟨10, 36, by decide⟩, invSucc 1)]

theorem dhL_82_eq : cosL 36 dh36 82 = dhL_82 := rfl

theorem dhC_82_0 : InIv (dhPSseg dhL_82 0 6) (⟨326117425856381, 1000000000000000, by decide⟩, ⟨163058712930191, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_82 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_82_1 : InIv (dhPSseg dhL_82 6 6) (⟨-35925065912429, 500000000000000, by decide⟩, ⟨-71850131820857, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_82 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_82_2 : InIv (dhPSseg dhL_82 12 6) (⟨-164010469268761, 500000000000000, by decide⟩, ⟨-328020938533521, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_82 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_82_3 : InIv (dhPSseg dhL_82 18 6) (⟨-102239424796211, 1000000000000000, by decide⟩, ⟨-10223942479221, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_82 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_82_4 : InIv (dhPSseg dhL_82 24 6) (⟨27423369297797, 250000000000000, by decide⟩, ⟨109693477195189, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_82 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_82_5 : InIv (dhPSseg dhL_82 30 6) (⟨-5338147271787, 500000000000000, by decide⟩, ⟨-10676294539573, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_82 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_82_6 : InIv (dhPSseg dhL_82 36 6) (⟨-12704588959529, 1000000000000000, by decide⟩, ⟨-1588073619441, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_82 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_82_7 : InIv (dhPSseg dhL_82 42 6) (⟨5806204908289, 500000000000000, by decide⟩, ⟨11612409820579, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_82 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_82_8 : InIv (dhPSseg dhL_82 48 6) (⟨-4670410466351, 1000000000000000, by decide⟩, ⟨-93408209247, 20000000000000, by decide⟩) :=
  dhSeg_cert dhL_82 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_82_9 : InIv (dhPSseg dhL_82 54 6) (⟨-2565170763, 1953125000000, by decide⟩, ⟨-262673485331, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_82 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_82_10 : InIv (dhPSseg dhL_82 60 6) (⟨333406655987, 500000000000000, by decide⟩, ⟨26672532639, 40000000000000, by decide⟩) :=
  dhSeg_cert dhL_82 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_82_11 : InIv (dhPSseg dhL_82 66 6) (⟨11495117973, 1000000000000000, by decide⟩, ⟨5747560987, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_82 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_82 : List (Nat × (Q × Q)) :=
  [(6, (⟨326117425856381, 1000000000000000, by decide⟩, ⟨163058712930191, 500000000000000, by decide⟩)),
   (6, (⟨-35925065912429, 500000000000000, by decide⟩, ⟨-71850131820857, 1000000000000000, by decide⟩)),
   (6, (⟨-164010469268761, 500000000000000, by decide⟩, ⟨-328020938533521, 1000000000000000, by decide⟩)),
   (6, (⟨-102239424796211, 1000000000000000, by decide⟩, ⟨-10223942479221, 100000000000000, by decide⟩)),
   (6, (⟨27423369297797, 250000000000000, by decide⟩, ⟨109693477195189, 1000000000000000, by decide⟩)),
   (6, (⟨-5338147271787, 500000000000000, by decide⟩, ⟨-10676294539573, 1000000000000000, by decide⟩)),
   (6, (⟨-12704588959529, 1000000000000000, by decide⟩, ⟨-1588073619441, 125000000000000, by decide⟩)),
   (6, (⟨5806204908289, 500000000000000, by decide⟩, ⟨11612409820579, 1000000000000000, by decide⟩)),
   (6, (⟨-4670410466351, 1000000000000000, by decide⟩, ⟨-93408209247, 20000000000000, by decide⟩)),
   (6, (⟨-2565170763, 1953125000000, by decide⟩, ⟨-262673485331, 200000000000000, by decide⟩)),
   (6, (⟨333406655987, 500000000000000, by decide⟩, ⟨26672532639, 40000000000000, by decide⟩)),
   (6, (⟨11495117973, 1000000000000000, by decide⟩, ⟨5747560987, 500000000000000, by decide⟩))]

theorem dhLag_82 : InIv (dhqN 36 dh36 82) (dhTq 82) :=
  dhq_lag 82 dhL_82 dhL_82_eq 72 171 0 ⟨77, 18, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_82 rfl ⟨dhC_82_0, dhC_82_1, dhC_82_2, dhC_82_3, dhC_82_4, dhC_82_5, dhC_82_6, dhC_82_7, dhC_82_8, dhC_82_9, dhC_82_10, dhC_82_11, trivial⟩ (by decide +kernel)

def dhL_83 : List (Q × Q) := [(⟨83, 36, by decide⟩, mq 3), (⟨119, 36, by decide⟩, -mq 2), (⟨47, 36, by decide⟩, -mq 2), (⟨155, 36, by decide⟩, invSucc 1), (⟨11, 36, by decide⟩, invSucc 1)]

theorem dhL_83_eq : cosL 36 dh36 83 = dhL_83 := rfl

theorem dhC_83_0 : InIv (dhPSseg dhL_83 0 6) (⟨10153709205851, 31250000000000, by decide⟩, ⟨324918694591233, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_83 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_83_1 : InIv (dhPSseg dhL_83 6 6) (⟨-13556730271187, 200000000000000, by decide⟩, ⟨-33891825675967, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_83 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_83_2 : InIv (dhPSseg dhL_83 12 6) (⟨-164085627691139, 500000000000000, by decide⟩, ⟨-328171255378277, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_83 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_83_3 : InIv (dhPSseg dhL_83 18 6) (⟨-104897943860689, 1000000000000000, by decide⟩, ⟨-6556121491043, 62500000000000, by decide⟩) :=
  dhSeg_cert dhL_83 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_83_4 : InIv (dhPSseg dhL_83 24 6) (⟨7364818176741, 62500000000000, by decide⟩, ⟨117837090831857, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_83 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_83_5 : InIv (dhPSseg dhL_83 30 6) (⟨-3378041141871, 250000000000000, by decide⟩, ⟨-13512164563483, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_83 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_83_6 : InIv (dhPSseg dhL_83 36 6) (⟨-7299632838201, 500000000000000, by decide⟩, ⟨-14599265672401, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_83 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_83_7 : InIv (dhPSseg dhL_83 42 6) (⟨2818295672171, 200000000000000, by decide⟩, ⟨1761434795607, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_83 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_83_8 : InIv (dhPSseg dhL_83 48 6) (⟨-2843594014637, 500000000000000, by decide⟩, ⟨-5687188025273, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_83 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_83_9 : InIv (dhPSseg dhL_83 54 6) (⟨-479446895773, 250000000000000, by decide⟩, ⟨-1917787579091, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_83 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_83_10 : InIv (dhPSseg dhL_83 60 6) (⟨263331395409, 250000000000000, by decide⟩, ⟨1053325585637, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_83 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_83_11 : InIv (dhPSseg dhL_83 66 6) (⟨24375044681, 1000000000000000, by decide⟩, ⟨12187524341, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_83 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_83_12 : InIv (dhPSseg dhL_83 72 2) (⟨-32238431, 250000000000000, by decide⟩, ⟨-128949723, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_83 dhPIt dhUI 72 2 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_83 : List (Nat × (Q × Q)) :=
  [(6, (⟨10153709205851, 31250000000000, by decide⟩, ⟨324918694591233, 1000000000000000, by decide⟩)),
   (6, (⟨-13556730271187, 200000000000000, by decide⟩, ⟨-33891825675967, 500000000000000, by decide⟩)),
   (6, (⟨-164085627691139, 500000000000000, by decide⟩, ⟨-328171255378277, 1000000000000000, by decide⟩)),
   (6, (⟨-104897943860689, 1000000000000000, by decide⟩, ⟨-6556121491043, 62500000000000, by decide⟩)),
   (6, (⟨7364818176741, 62500000000000, by decide⟩, ⟨117837090831857, 1000000000000000, by decide⟩)),
   (6, (⟨-3378041141871, 250000000000000, by decide⟩, ⟨-13512164563483, 1000000000000000, by decide⟩)),
   (6, (⟨-7299632838201, 500000000000000, by decide⟩, ⟨-14599265672401, 1000000000000000, by decide⟩)),
   (6, (⟨2818295672171, 200000000000000, by decide⟩, ⟨1761434795607, 125000000000000, by decide⟩)),
   (6, (⟨-2843594014637, 500000000000000, by decide⟩, ⟨-5687188025273, 1000000000000000, by decide⟩)),
   (6, (⟨-479446895773, 250000000000000, by decide⟩, ⟨-1917787579091, 1000000000000000, by decide⟩)),
   (6, (⟨263331395409, 250000000000000, by decide⟩, ⟨1053325585637, 1000000000000000, by decide⟩)),
   (6, (⟨24375044681, 1000000000000000, by decide⟩, ⟨12187524341, 500000000000000, by decide⟩)),
   (2, (⟨-32238431, 250000000000000, by decide⟩, ⟨-128949723, 1000000000000000, by decide⟩))]

theorem dhLag_83 : InIv (dhqN 36 dh36 83) (dhTq 83) :=
  dhq_lag 83 dhL_83 dhL_83_eq 74 169 0 ⟨155, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_83 rfl ⟨dhC_83_0, dhC_83_1, dhC_83_2, dhC_83_3, dhC_83_4, dhC_83_5, dhC_83_6, dhC_83_7, dhC_83_8, dhC_83_9, dhC_83_10, dhC_83_11, dhC_83_12, trivial⟩ (by decide +kernel)

def dhL_84 : List (Q × Q) := [(⟨84, 36, by decide⟩, mq 3), (⟨120, 36, by decide⟩, -mq 2), (⟨48, 36, by decide⟩, -mq 2), (⟨156, 36, by decide⟩, invSucc 1), (⟨12, 36, by decide⟩, invSucc 1)]

theorem dhL_84_eq : cosL 36 dh36 84 = dhL_84 := rfl

theorem dhC_84_0 : InIv (dhPSseg dhL_84 0 6) (⟨322510449202553, 1000000000000000, by decide⟩, ⟨161255224603277, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_84 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_84_1 : InIv (dhPSseg dhL_84 6 6) (⟨-31766061943481, 500000000000000, by decide⟩, ⟨-63532123882961, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_84 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_84_2 : InIv (dhPSseg dhL_84 12 6) (⟨-163755288276309, 500000000000000, by decide⟩, ⟨-327510576548617, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_84 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_84_3 : InIv (dhPSseg dhL_84 18 6) (⟨-10736738958541, 100000000000000, by decide⟩, ⟨-107367389581409, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_84 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_84_4 : InIv (dhPSseg dhL_84 24 6) (⟨126209809235353, 1000000000000000, by decide⟩, ⟨63104904619677, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_84 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_84_5 : InIv (dhPSseg dhL_84 30 6) (⟨-3332863745903, 200000000000000, by decide⟩, ⟨-8332159362757, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_84 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_84_6 : InIv (dhPSseg dhL_84 36 6) (⟨-4168222300407, 250000000000000, by decide⟩, ⟨-16672889197627, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_84 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_84_7 : InIv (dhPSseg dhL_84 42 6) (⟨4224112640229, 250000000000000, by decide⟩, ⟨16896450564917, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_84 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_84_8 : InIv (dhPSseg dhL_84 48 6) (⟨-6841526264883, 1000000000000000, by decide⟩, ⟨-3420763130441, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_84 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_84_9 : InIv (dhPSseg dhL_84 54 6) (⟨-671212248463, 250000000000000, by decide⟩, ⟨-2684848989851, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_84 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_84_10 : InIv (dhPSseg dhL_84 60 6) (⟨19559597683, 12500000000000, by decide⟩, ⟨1564767818641, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_84 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_84_11 : InIv (dhPSseg dhL_84 66 6) (⟨28177917129, 500000000000000, by decide⟩, ⟨56355838259, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_84 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_84_12 : InIv (dhPSseg dhL_84 72 4) (⟨-259697407, 40000000000000, by decide⟩, ⟨-3246215587, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_84 dhPIt dhUI 72 4 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_84 : List (Nat × (Q × Q)) :=
  [(6, (⟨322510449202553, 1000000000000000, by decide⟩, ⟨161255224603277, 500000000000000, by decide⟩)),
   (6, (⟨-31766061943481, 500000000000000, by decide⟩, ⟨-63532123882961, 1000000000000000, by decide⟩)),
   (6, (⟨-163755288276309, 500000000000000, by decide⟩, ⟨-327510576548617, 1000000000000000, by decide⟩)),
   (6, (⟨-10736738958541, 100000000000000, by decide⟩, ⟨-107367389581409, 1000000000000000, by decide⟩)),
   (6, (⟨126209809235353, 1000000000000000, by decide⟩, ⟨63104904619677, 500000000000000, by decide⟩)),
   (6, (⟨-3332863745903, 200000000000000, by decide⟩, ⟨-8332159362757, 500000000000000, by decide⟩)),
   (6, (⟨-4168222300407, 250000000000000, by decide⟩, ⟨-16672889197627, 1000000000000000, by decide⟩)),
   (6, (⟨4224112640229, 250000000000000, by decide⟩, ⟨16896450564917, 1000000000000000, by decide⟩)),
   (6, (⟨-6841526264883, 1000000000000000, by decide⟩, ⟨-3420763130441, 500000000000000, by decide⟩)),
   (6, (⟨-671212248463, 250000000000000, by decide⟩, ⟨-2684848989851, 1000000000000000, by decide⟩)),
   (6, (⟨19559597683, 12500000000000, by decide⟩, ⟨1564767818641, 1000000000000000, by decide⟩)),
   (6, (⟨28177917129, 500000000000000, by decide⟩, ⟨56355838259, 1000000000000000, by decide⟩)),
   (4, (⟨-259697407, 40000000000000, by decide⟩, ⟨-3246215587, 500000000000000, by decide⟩))]

theorem dhLag_84 : InIv (dhqN 36 dh36 84) (dhTq 84) :=
  dhq_lag 84 dhL_84 dhL_84_eq 76 167 0 ⟨13, 3, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_84 rfl ⟨dhC_84_0, dhC_84_1, dhC_84_2, dhC_84_3, dhC_84_4, dhC_84_5, dhC_84_6, dhC_84_7, dhC_84_8, dhC_84_9, dhC_84_10, dhC_84_11, dhC_84_12, trivial⟩ (by decide +kernel)

def dhL_85 : List (Q × Q) := [(⟨85, 36, by decide⟩, mq 3), (⟨121, 36, by decide⟩, -mq 2), (⟨49, 36, by decide⟩, -mq 2), (⟨157, 36, by decide⟩, invSucc 1), (⟨13, 36, by decide⟩, invSucc 1)]

theorem dhL_85_eq : cosL 36 dh36 85 = dhL_85 := rfl

theorem dhC_85_0 : InIv (dhPSseg dhL_85 0 6) (⟨159450538921299, 500000000000000, by decide⟩, ⟨318901077846599, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_85 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_85_1 : InIv (dhPSseg dhL_85 6 6) (⟨-59201620187711, 1000000000000000, by decide⟩, ⟨-5920162018371, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_85 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_85_2 : InIv (dhPSseg dhL_85 12 6) (⟨-8150430861, 25000000000, by decide⟩, ⟨-326017234435999, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_85 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_85_3 : InIv (dhPSseg dhL_85 18 6) (⟨-27409752041511, 250000000000000, by decide⟩, ⟨-109639008162043, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_85 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_85_4 : InIv (dhPSseg dhL_85 24 6) (⟨26944582840447, 200000000000000, by decide⟩, ⟨33680728551559, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_85 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_85_5 : InIv (dhPSseg dhL_85 30 6) (⟨-5036871155043, 250000000000000, by decide⟩, ⟨-20147484616171, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_85 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_85_6 : InIv (dhPSseg dhL_85 36 6) (⟨-2366690372043, 125000000000000, by decide⟩, ⟨-18933522972343, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_85 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_85_7 : InIv (dhPSseg dhL_85 42 6) (⟨20047285002657, 1000000000000000, by decide⟩, ⟨10023642503329, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_85 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_85_8 : InIv (dhPSseg dhL_85 48 6) (⟨-2035538076641, 250000000000000, by decide⟩, ⟨-8142152302563, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_85 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_85_9 : InIv (dhPSseg dhL_85 54 6) (⟨-726800714689, 200000000000000, by decide⟩, ⟨-908500892361, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_85 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_85_10 : InIv (dhPSseg dhL_85 60 6) (⟨1109210178893, 500000000000000, by decide⟩, ⟨2218420361787, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_85 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_85_11 : InIv (dhPSseg dhL_85 66 6) (⟨12217552151, 100000000000000, by decide⟩, ⟨122175525511, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_85 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_85_12 : InIv (dhPSseg dhL_85 72 6) (⟨-4930432171, 125000000000000, by decide⟩, ⟨-39443453367, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_85 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_85 : List (Nat × (Q × Q)) :=
  [(6, (⟨159450538921299, 500000000000000, by decide⟩, ⟨318901077846599, 1000000000000000, by decide⟩)),
   (6, (⟨-59201620187711, 1000000000000000, by decide⟩, ⟨-5920162018371, 100000000000000, by decide⟩)),
   (6, (⟨-8150430861, 25000000000, by decide⟩, ⟨-326017234435999, 1000000000000000, by decide⟩)),
   (6, (⟨-27409752041511, 250000000000000, by decide⟩, ⟨-109639008162043, 1000000000000000, by decide⟩)),
   (6, (⟨26944582840447, 200000000000000, by decide⟩, ⟨33680728551559, 250000000000000, by decide⟩)),
   (6, (⟨-5036871155043, 250000000000000, by decide⟩, ⟨-20147484616171, 1000000000000000, by decide⟩)),
   (6, (⟨-2366690372043, 125000000000000, by decide⟩, ⟨-18933522972343, 1000000000000000, by decide⟩)),
   (6, (⟨20047285002657, 1000000000000000, by decide⟩, ⟨10023642503329, 500000000000000, by decide⟩)),
   (6, (⟨-2035538076641, 250000000000000, by decide⟩, ⟨-8142152302563, 1000000000000000, by decide⟩)),
   (6, (⟨-726800714689, 200000000000000, by decide⟩, ⟨-908500892361, 250000000000000, by decide⟩)),
   (6, (⟨1109210178893, 500000000000000, by decide⟩, ⟨2218420361787, 1000000000000000, by decide⟩)),
   (6, (⟨12217552151, 100000000000000, by decide⟩, ⟨122175525511, 1000000000000000, by decide⟩)),
   (6, (⟨-4930432171, 125000000000000, by decide⟩, ⟨-39443453367, 1000000000000000, by decide⟩))]

theorem dhLag_85 : InIv (dhqN 36 dh36 85) (dhTq 85) :=
  dhq_lag 85 dhL_85 dhL_85_eq 78 165 0 ⟨157, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_85 rfl ⟨dhC_85_0, dhC_85_1, dhC_85_2, dhC_85_3, dhC_85_4, dhC_85_5, dhC_85_6, dhC_85_7, dhC_85_8, dhC_85_9, dhC_85_10, dhC_85_11, dhC_85_12, trivial⟩ (by decide +kernel)

def dhL_86 : List (Q × Q) := [(⟨86, 36, by decide⟩, mq 3), (⟨122, 36, by decide⟩, -mq 2), (⟨50, 36, by decide⟩, -mq 2), (⟨158, 36, by decide⟩, invSucc 1), (⟨14, 36, by decide⟩, invSucc 1)]

theorem dhL_86_eq : cosL 36 dh36 86 = dhL_86 := rfl

theorem dhC_86_0 : InIv (dhPSseg dhL_86 0 6) (⟨12563959273461, 40000000000000, by decide⟩, ⟨157049490920263, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_86 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_86_1 : InIv (dhPSseg dhL_86 6 6) (⟨-27449105513977, 500000000000000, by decide⟩, ⟨-54898211023953, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_86 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_86_2 : InIv (dhPSseg dhL_86 12 6) (⟨-323669561435881, 1000000000000000, by decide⟩, ⟨-8091739035797, 25000000000000, by decide⟩) :=
  dhSeg_cert dhL_86 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_86_3 : InIv (dhPSseg dhL_86 18 6) (⟨-111704045798261, 1000000000000000, by decide⟩, ⟨-5585202289713, 50000000000000, by decide⟩) :=
  dhSeg_cert dhL_86 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_86_4 : InIv (dhPSseg dhL_86 24 6) (⟨71638497466127, 500000000000000, by decide⟩, ⟨28655398987251, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_86 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_86_5 : InIv (dhPSseg dhL_86 30 6) (⟨-599409745749, 25000000000000, by decide⟩, ⟨-23976389825959, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_86 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_86_6 : InIv (dhPSseg dhL_86 36 6) (⟨-21389230441689, 1000000000000000, by decide⟩, ⟨-2673653804711, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_86 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_86_7 : InIv (dhPSseg dhL_86 42 6) (⟨23563940271973, 1000000000000000, by decide⟩, ⟨11781970137987, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_86 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_86_8 : InIv (dhPSseg dhL_86 48 6) (⟨-95977932877, 10000000000000, by decide⟩, ⟨-9597793283699, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_86 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_86_9 : InIv (dhPSseg dhL_86 54 6) (⟨-4784703232377, 1000000000000000, by decide⟩, ⟨-598087903547, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_86 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_86_10 : InIv (dhPSseg dhL_86 60 6) (⟨1515781778937, 500000000000000, by decide⟩, ⟨4850501699, 1600000000000, by decide⟩) :=
  dhSeg_cert dhL_86 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_86_11 : InIv (dhPSseg dhL_86 66 6) (⟨236572141241, 1000000000000000, by decide⟩, ⟨118286072621, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_86 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_86_12 : InIv (dhPSseg dhL_86 72 6) (⟨-119367197061, 1000000000000000, by decide⟩, ⟨-5968359653, 50000000000000, by decide⟩) :=
  dhSeg_cert dhL_86 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_86_13 : InIv (dhPSseg dhL_86 78 2) (⟨-945672591, 1000000000000000, by decide⟩, ⟨-94566859, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_86 dhPIt dhUI 78 2 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_86 : List (Nat × (Q × Q)) :=
  [(6, (⟨12563959273461, 40000000000000, by decide⟩, ⟨157049490920263, 500000000000000, by decide⟩)),
   (6, (⟨-27449105513977, 500000000000000, by decide⟩, ⟨-54898211023953, 1000000000000000, by decide⟩)),
   (6, (⟨-323669561435881, 1000000000000000, by decide⟩, ⟨-8091739035797, 25000000000000, by decide⟩)),
   (6, (⟨-111704045798261, 1000000000000000, by decide⟩, ⟨-5585202289713, 50000000000000, by decide⟩)),
   (6, (⟨71638497466127, 500000000000000, by decide⟩, ⟨28655398987251, 200000000000000, by decide⟩)),
   (6, (⟨-599409745749, 25000000000000, by decide⟩, ⟨-23976389825959, 1000000000000000, by decide⟩)),
   (6, (⟨-21389230441689, 1000000000000000, by decide⟩, ⟨-2673653804711, 125000000000000, by decide⟩)),
   (6, (⟨23563940271973, 1000000000000000, by decide⟩, ⟨11781970137987, 500000000000000, by decide⟩)),
   (6, (⟨-95977932877, 10000000000000, by decide⟩, ⟨-9597793283699, 1000000000000000, by decide⟩)),
   (6, (⟨-4784703232377, 1000000000000000, by decide⟩, ⟨-598087903547, 125000000000000, by decide⟩)),
   (6, (⟨1515781778937, 500000000000000, by decide⟩, ⟨4850501699, 1600000000000, by decide⟩)),
   (6, (⟨236572141241, 1000000000000000, by decide⟩, ⟨118286072621, 500000000000000, by decide⟩)),
   (6, (⟨-119367197061, 1000000000000000, by decide⟩, ⟨-5968359653, 50000000000000, by decide⟩)),
   (2, (⟨-945672591, 1000000000000000, by decide⟩, ⟨-94566859, 100000000000000, by decide⟩))]

theorem dhLag_86 : InIv (dhqN 36 dh36 86) (dhTq 86) :=
  dhq_lag 86 dhL_86 dhL_86_eq 80 163 0 ⟨79, 18, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_86 rfl ⟨dhC_86_0, dhC_86_1, dhC_86_2, dhC_86_3, dhC_86_4, dhC_86_5, dhC_86_6, dhC_86_7, dhC_86_8, dhC_86_9, dhC_86_10, dhC_86_11, dhC_86_12, dhC_86_13, trivial⟩ (by decide +kernel)

def dhL_87 : List (Q × Q) := [(⟨87, 36, by decide⟩, mq 3), (⟨123, 36, by decide⟩, -mq 2), (⟨51, 36, by decide⟩, -mq 2), (⟨159, 36, by decide⟩, invSucc 1), (⟨15, 36, by decide⟩, invSucc 1)]

theorem dhL_87_eq : cosL 36 dh36 87 = dhL_87 := rfl

theorem dhC_87_0 : InIv (dhPSseg dhL_87 0 6) (⟨7703341684699, 25000000000000, by decide⟩, ⟨308133667391961, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_87 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_87_1 : InIv (dhPSseg dhL_87 6 6) (⟨-5072045538963, 100000000000000, by decide⟩, ⟨-50720455385629, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_87 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_87_2 : InIv (dhPSseg dhL_87 12 6) (⟨-160222944965859, 500000000000000, by decide⟩, ⟨-320445889927717, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_87 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_87_3 : InIv (dhPSseg dhL_87 18 6) (⟨-113553748677731, 1000000000000000, by decide⟩, ⟨-11355374867373, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_87 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_87_4 : InIv (dhPSseg dhL_87 24 6) (⟨18977654781323, 125000000000000, by decide⟩, ⟨30364247650917, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_87 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_87_5 : InIv (dhPSseg dhL_87 30 6) (⟨-14082880974693, 500000000000000, by decide⟩, ⟨-5633152389077, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_87 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_87_6 : InIv (dhPSseg dhL_87 36 6) (⟨-60120187597, 2500000000000, by decide⟩, ⟨-24048075034799, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_87 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_87_7 : InIv (dhPSseg dhL_87 42 6) (⟨13733187477379, 500000000000000, by decide⟩, ⟨27466374958759, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_87 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_87_8 : InIv (dhPSseg dhL_87 48 6) (⟨-11217176341677, 1000000000000000, by decide⟩, ⟨-2804294084419, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_87 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_87_9 : InIv (dhPSseg dhL_87 54 6) (⟨-1231279976231, 200000000000000, by decide⟩, ⟨-3078199938577, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_87 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_87_10 : InIv (dhPSseg dhL_87 60 6) (⟨2010738880853, 500000000000000, by decide⟩, ⟨4021477765707, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_87 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_87_11 : InIv (dhPSseg dhL_87 66 6) (⟨414283728257, 1000000000000000, by decide⟩, ⟨207141866129, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_87 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_87_12 : InIv (dhPSseg dhL_87 72 6) (⟨-65021564773, 250000000000000, by decide⟩, ⟨-260086255091, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_87 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_87_13 : InIv (dhPSseg dhL_87 78 4) (⟨-6425473609, 500000000000000, by decide⟩, ⟨-12850943217, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_87 dhPIt dhUI 78 4 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_87 : List (Nat × (Q × Q)) :=
  [(6, (⟨7703341684699, 25000000000000, by decide⟩, ⟨308133667391961, 1000000000000000, by decide⟩)),
   (6, (⟨-5072045538963, 100000000000000, by decide⟩, ⟨-50720455385629, 1000000000000000, by decide⟩)),
   (6, (⟨-160222944965859, 500000000000000, by decide⟩, ⟨-320445889927717, 1000000000000000, by decide⟩)),
   (6, (⟨-113553748677731, 1000000000000000, by decide⟩, ⟨-11355374867373, 100000000000000, by decide⟩)),
   (6, (⟨18977654781323, 125000000000000, by decide⟩, ⟨30364247650917, 200000000000000, by decide⟩)),
   (6, (⟨-14082880974693, 500000000000000, by decide⟩, ⟨-5633152389077, 200000000000000, by decide⟩)),
   (6, (⟨-60120187597, 2500000000000, by decide⟩, ⟨-24048075034799, 1000000000000000, by decide⟩)),
   (6, (⟨13733187477379, 500000000000000, by decide⟩, ⟨27466374958759, 1000000000000000, by decide⟩)),
   (6, (⟨-11217176341677, 1000000000000000, by decide⟩, ⟨-2804294084419, 250000000000000, by decide⟩)),
   (6, (⟨-1231279976231, 200000000000000, by decide⟩, ⟨-3078199938577, 500000000000000, by decide⟩)),
   (6, (⟨2010738880853, 500000000000000, by decide⟩, ⟨4021477765707, 1000000000000000, by decide⟩)),
   (6, (⟨414283728257, 1000000000000000, by decide⟩, ⟨207141866129, 500000000000000, by decide⟩)),
   (6, (⟨-65021564773, 250000000000000, by decide⟩, ⟨-260086255091, 1000000000000000, by decide⟩)),
   (4, (⟨-6425473609, 500000000000000, by decide⟩, ⟨-12850943217, 1000000000000000, by decide⟩))]

theorem dhLag_87 : InIv (dhqN 36 dh36 87) (dhTq 87) :=
  dhq_lag 87 dhL_87 dhL_87_eq 82 161 0 ⟨53, 12, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_87 rfl ⟨dhC_87_0, dhC_87_1, dhC_87_2, dhC_87_3, dhC_87_4, dhC_87_5, dhC_87_6, dhC_87_7, dhC_87_8, dhC_87_9, dhC_87_10, dhC_87_11, dhC_87_12, dhC_87_13, trivial⟩ (by decide +kernel)

def dhL_88 : List (Q × Q) := [(⟨88, 36, by decide⟩, mq 3), (⟨124, 36, by decide⟩, -mq 2), (⟨52, 36, by decide⟩, -mq 2), (⟨160, 36, by decide⟩, invSucc 1), (⟨16, 36, by decide⟩, invSucc 1)]

theorem dhL_88_eq : cosL 36 dh36 88 = dhL_88 := rfl

theorem dhC_88_0 : InIv (dhPSseg dhL_88 0 6) (⟨60219715011781, 200000000000000, by decide⟩, ⟨150549287531453, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_88 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_88_1 : InIv (dhPSseg dhL_88 6 6) (⟨-46682410850493, 1000000000000000, by decide⟩, ⟨-11670602711623, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_88 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_88_2 : InIv (dhPSseg dhL_88 12 6) (⟨-39540569039871, 125000000000000, by decide⟩, ⟨-316324552314967, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_88 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_88_3 : InIv (dhPSseg dhL_88 18 6) (⟨-921434904001, 8000000000000, by decide⟩, ⟨-28794840749031, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_88 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_88_4 : InIv (dhPSseg dhL_88 24 6) (⟨32065972534941, 200000000000000, by decide⟩, ⟨80164931339353, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_88 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_88_5 : InIv (dhPSseg dhL_88 30 6) (⟨-32731067149161, 1000000000000000, by decide⟩, ⟨-818276678629, 25000000000000, by decide⟩) :=
  dhSeg_cert dhL_88 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_88_6 : InIv (dhPSseg dhL_88 36 6) (⟨-1682382513051, 62500000000000, by decide⟩, ⟨-5383624040963, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_88 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_88_7 : InIv (dhPSseg dhL_88 42 6) (⟨7943636909227, 250000000000000, by decide⟩, ⟨31774547640909, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_88 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_88_8 : InIv (dhPSseg dhL_88 48 6) (⟨-13009028601879, 1000000000000000, by decide⟩, ⟨-6504514298939, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_88 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_88_9 : InIv (dhPSseg dhL_88 54 6) (⟨-485534089393, 62500000000000, by decide⟩, ⟨-7768545426287, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_88 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_88_10 : InIv (dhPSseg dhL_88 60 6) (⟨2602721658041, 500000000000000, by decide⟩, ⟨5205443320083, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_88 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_88_11 : InIv (dhPSseg dhL_88 66 6) (⟨670048317363, 1000000000000000, by decide⟩, ⟨167512080341, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_88 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_88_12 : InIv (dhPSseg dhL_88 72 6) (⟨-474410417441, 1000000000000000, by decide⟩, ⟨-741266271, 1562500000000, by decide⟩) :=
  dhSeg_cert dhL_88 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_88_13 : InIv (dhPSseg dhL_88 78 6) (⟨-23251365783, 500000000000000, by decide⟩, ⟨-9300545513, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_88 dhPIt dhUI 78 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_88_14 : InIv (dhPSseg dhL_88 84 1) (⟨-2001, 1000000000000000, by decide⟩, ⟨2001, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_88 dhPIt dhUI 84 1 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_88 : List (Nat × (Q × Q)) :=
  [(6, (⟨60219715011781, 200000000000000, by decide⟩, ⟨150549287531453, 500000000000000, by decide⟩)),
   (6, (⟨-46682410850493, 1000000000000000, by decide⟩, ⟨-11670602711623, 250000000000000, by decide⟩)),
   (6, (⟨-39540569039871, 125000000000000, by decide⟩, ⟨-316324552314967, 1000000000000000, by decide⟩)),
   (6, (⟨-921434904001, 8000000000000, by decide⟩, ⟨-28794840749031, 250000000000000, by decide⟩)),
   (6, (⟨32065972534941, 200000000000000, by decide⟩, ⟨80164931339353, 500000000000000, by decide⟩)),
   (6, (⟨-32731067149161, 1000000000000000, by decide⟩, ⟨-818276678629, 25000000000000, by decide⟩)),
   (6, (⟨-1682382513051, 62500000000000, by decide⟩, ⟨-5383624040963, 200000000000000, by decide⟩)),
   (6, (⟨7943636909227, 250000000000000, by decide⟩, ⟨31774547640909, 1000000000000000, by decide⟩)),
   (6, (⟨-13009028601879, 1000000000000000, by decide⟩, ⟨-6504514298939, 500000000000000, by decide⟩)),
   (6, (⟨-485534089393, 62500000000000, by decide⟩, ⟨-7768545426287, 1000000000000000, by decide⟩)),
   (6, (⟨2602721658041, 500000000000000, by decide⟩, ⟨5205443320083, 1000000000000000, by decide⟩)),
   (6, (⟨670048317363, 1000000000000000, by decide⟩, ⟨167512080341, 250000000000000, by decide⟩)),
   (6, (⟨-474410417441, 1000000000000000, by decide⟩, ⟨-741266271, 1562500000000, by decide⟩)),
   (6, (⟨-23251365783, 500000000000000, by decide⟩, ⟨-9300545513, 200000000000000, by decide⟩)),
   (1, (⟨-2001, 1000000000000000, by decide⟩, ⟨2001, 1000000000000000, by decide⟩))]

theorem dhLag_88 : InIv (dhqN 36 dh36 88) (dhTq 88) :=
  dhq_lag 88 dhL_88 dhL_88_eq 85 158 0 ⟨40, 9, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_88 rfl ⟨dhC_88_0, dhC_88_1, dhC_88_2, dhC_88_3, dhC_88_4, dhC_88_5, dhC_88_6, dhC_88_7, dhC_88_8, dhC_88_9, dhC_88_10, dhC_88_11, dhC_88_12, dhC_88_13, dhC_88_14, trivial⟩ (by decide +kernel)

def dhL_89 : List (Q × Q) := [(⟨89, 36, by decide⟩, mq 3), (⟨125, 36, by decide⟩, -mq 2), (⟨53, 36, by decide⟩, -mq 2), (⟨161, 36, by decide⟩, invSucc 1), (⟨17, 36, by decide⟩, invSucc 1)]

theorem dhL_89_eq : cosL 36 dh36 89 = dhL_89 := rfl

theorem dhC_89_0 : InIv (dhPSseg dhL_89 0 6) (⟨293099206015691, 1000000000000000, by decide⟩, ⟨73274801504923, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_89 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_89_1 : InIv (dhPSseg dhL_89 6 6) (⟨-4274492921757, 100000000000000, by decide⟩, ⟨-42744929213569, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_89 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_89_2 : InIv (dhPSseg dhL_89 12 6) (⟨-311283880989087, 1000000000000000, by decide⟩, ⟨-155641940492543, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_89 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_89_3 : InIv (dhPSseg dhL_89 18 6) (⟨-58286067480557, 500000000000000, by decide⟩, ⟨-116572134957113, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_89 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_89_4 : InIv (dhPSseg dhL_89 24 6) (⟨168777241629003, 1000000000000000, by decide⟩, ⟨42194310408251, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_89 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_89_5 : InIv (dhPSseg dhL_89 30 6) (⟨-301767354133, 8000000000000, by decide⟩, ⟨-1178778726957, 31250000000000, by decide⟩) :=
  dhSeg_cert dhL_89 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_89_6 : InIv (dhPSseg dhL_89 36 6) (⟨-15003714696437, 500000000000000, by decide⟩, ⟨-30007429388873, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_89 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_89_7 : InIv (dhPSseg dhL_89 42 6) (⟨18254208452159, 500000000000000, by decide⟩, ⟨36508416908319, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_89 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_89_8 : InIv (dhPSseg dhL_89 48 6) (⟨-14982077201691, 1000000000000000, by decide⟩, ⟨-1498207719769, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_89 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_89_9 : InIv (dhPSseg dhL_89 54 6) (⟨-4820295895141, 500000000000000, by decide⟩, ⟨-9640591786281, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_89 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_89_10 : InIv (dhPSseg dhL_89 60 6) (⟨3300370283901, 500000000000000, by decide⟩, ⟨6600740571803, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_89 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_89_11 : InIv (dhPSseg dhL_89 66 6) (⟨1018603943363, 1000000000000000, by decide⟩, ⟨254650986841, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_89 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_89_12 : InIv (dhPSseg dhL_89 72 6) (⟨-387574723043, 500000000000000, by decide⟩, ⟨-155029888417, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_89 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_89_13 : InIv (dhPSseg dhL_89 78 6) (⟨-51585510891, 500000000000000, by decide⟩, ⟨-103171017781, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_89 dhPIt dhUI 78 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_89_14 : InIv (dhPSseg dhL_89 84 3) (⟨776141001, 1000000000000000, by decide⟩, ⟨388072501, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_89 dhPIt dhUI 84 3 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_89 : List (Nat × (Q × Q)) :=
  [(6, (⟨293099206015691, 1000000000000000, by decide⟩, ⟨73274801504923, 250000000000000, by decide⟩)),
   (6, (⟨-4274492921757, 100000000000000, by decide⟩, ⟨-42744929213569, 1000000000000000, by decide⟩)),
   (6, (⟨-311283880989087, 1000000000000000, by decide⟩, ⟨-155641940492543, 500000000000000, by decide⟩)),
   (6, (⟨-58286067480557, 500000000000000, by decide⟩, ⟨-116572134957113, 1000000000000000, by decide⟩)),
   (6, (⟨168777241629003, 1000000000000000, by decide⟩, ⟨42194310408251, 250000000000000, by decide⟩)),
   (6, (⟨-301767354133, 8000000000000, by decide⟩, ⟨-1178778726957, 31250000000000, by decide⟩)),
   (6, (⟨-15003714696437, 500000000000000, by decide⟩, ⟨-30007429388873, 1000000000000000, by decide⟩)),
   (6, (⟨18254208452159, 500000000000000, by decide⟩, ⟨36508416908319, 1000000000000000, by decide⟩)),
   (6, (⟨-14982077201691, 1000000000000000, by decide⟩, ⟨-1498207719769, 100000000000000, by decide⟩)),
   (6, (⟨-4820295895141, 500000000000000, by decide⟩, ⟨-9640591786281, 1000000000000000, by decide⟩)),
   (6, (⟨3300370283901, 500000000000000, by decide⟩, ⟨6600740571803, 1000000000000000, by decide⟩)),
   (6, (⟨1018603943363, 1000000000000000, by decide⟩, ⟨254650986841, 250000000000000, by decide⟩)),
   (6, (⟨-387574723043, 500000000000000, by decide⟩, ⟨-155029888417, 200000000000000, by decide⟩)),
   (6, (⟨-51585510891, 500000000000000, by decide⟩, ⟨-103171017781, 1000000000000000, by decide⟩)),
   (3, (⟨776141001, 1000000000000000, by decide⟩, ⟨388072501, 500000000000000, by decide⟩))]

theorem dhLag_89 : InIv (dhqN 36 dh36 89) (dhTq 89) :=
  dhq_lag 89 dhL_89 dhL_89_eq 87 156 0 ⟨161, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_89 rfl ⟨dhC_89_0, dhC_89_1, dhC_89_2, dhC_89_3, dhC_89_4, dhC_89_5, dhC_89_6, dhC_89_7, dhC_89_8, dhC_89_9, dhC_89_10, dhC_89_11, dhC_89_12, dhC_89_13, dhC_89_14, trivial⟩ (by decide +kernel)

end Cx

end TDLean.Constructive
