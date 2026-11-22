/-
  TDLean.Constructive.CxDHLag6 -- **W1198: the Davenport–Heilbronn values `q_DH(m/36)` enclosed, `m = 90, …, 108`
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

def dhL_90 : List (Q × Q) := [(⟨90, 36, by decide⟩, mq 3), (⟨126, 36, by decide⟩, -mq 2), (⟨54, 36, by decide⟩, -mq 2), (⟨162, 36, by decide⟩, invSucc 1), (⟨18, 36, by decide⟩, invSucc 1)]

theorem dhL_90_eq : cosL 36 dh36 90 = dhL_90 := rfl

theorem dhC_90_0 : InIv (dhPSseg dhL_90 0 6) (⟨284241061424653, 1000000000000000, by decide⟩, ⟨142120530714327, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_90 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_90_1 : InIv (dhPSseg dhL_90 6 6) (⟨-1554768882567, 40000000000000, by decide⟩, ⟨-19434611030087, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_90 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_90_2 : InIv (dhPSseg dhL_90 12 6) (⟨-152651104166767, 500000000000000, by decide⟩, ⟨-305302208329533, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_90 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_90_3 : InIv (dhPSseg dhL_90 18 6) (⟨-117723310756367, 1000000000000000, by decide⟩, ⟨-58861655376183, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_90 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_90_4 : InIv (dhPSseg dhL_90 24 6) (⟨177137748537867, 1000000000000000, by decide⟩, ⟨44284437135467, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_90 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_90_5 : InIv (dhPSseg dhL_90 30 6) (⟨-2701859928083, 62500000000000, by decide⟩, ⟨-43229758845327, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_90 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_90_6 : InIv (dhPSseg dhL_90 36 6) (⟨-16662033016057, 500000000000000, by decide⟩, ⟨-33324066028113, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_90 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_90_7 : InIv (dhPSseg dhL_90 42 6) (⟨41687941342883, 1000000000000000, by decide⟩, ⟨10421985336721, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_90 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_90_8 : InIv (dhPSseg dhL_90 48 6) (⟨-8572524637249, 500000000000000, by decide⟩, ⟨-17145049270497, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_90 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_90_9 : InIv (dhPSseg dhL_90 54 6) (⟨-5895995435823, 500000000000000, by decide⟩, ⟨-2358398173529, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_90 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_90_10 : InIv (dhPSseg dhL_90 60 6) (⟨2056162465917, 250000000000000, by decide⟩, ⟨8224649867669, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_90 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_90_11 : InIv (dhPSseg dhL_90 66 6) (⟨1474688641063, 1000000000000000, by decide⟩, ⟨184336080633, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_90 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_90_12 : InIv (dhPSseg dhL_90 72 6) (⟨-587556559503, 500000000000000, by decide⟩, ⟨-235022623001, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_90 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_90_13 : InIv (dhPSseg dhL_90 78 6) (⟨-34897137967, 200000000000000, by decide⟩, ⟨-87242842917, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_90 dhPIt dhUI 78 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_90_14 : InIv (dhPSseg dhL_90 84 6) (⟨318687763, 25000000000000, by decide⟩, ⟨12747514521, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_90 dhPIt dhUI 84 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_90 : List (Nat × (Q × Q)) :=
  [(6, (⟨284241061424653, 1000000000000000, by decide⟩, ⟨142120530714327, 500000000000000, by decide⟩)),
   (6, (⟨-1554768882567, 40000000000000, by decide⟩, ⟨-19434611030087, 500000000000000, by decide⟩)),
   (6, (⟨-152651104166767, 500000000000000, by decide⟩, ⟨-305302208329533, 1000000000000000, by decide⟩)),
   (6, (⟨-117723310756367, 1000000000000000, by decide⟩, ⟨-58861655376183, 500000000000000, by decide⟩)),
   (6, (⟨177137748537867, 1000000000000000, by decide⟩, ⟨44284437135467, 250000000000000, by decide⟩)),
   (6, (⟨-2701859928083, 62500000000000, by decide⟩, ⟨-43229758845327, 1000000000000000, by decide⟩)),
   (6, (⟨-16662033016057, 500000000000000, by decide⟩, ⟨-33324066028113, 1000000000000000, by decide⟩)),
   (6, (⟨41687941342883, 1000000000000000, by decide⟩, ⟨10421985336721, 250000000000000, by decide⟩)),
   (6, (⟨-8572524637249, 500000000000000, by decide⟩, ⟨-17145049270497, 1000000000000000, by decide⟩)),
   (6, (⟨-5895995435823, 500000000000000, by decide⟩, ⟨-2358398173529, 200000000000000, by decide⟩)),
   (6, (⟨2056162465917, 250000000000000, by decide⟩, ⟨8224649867669, 1000000000000000, by decide⟩)),
   (6, (⟨1474688641063, 1000000000000000, by decide⟩, ⟨184336080633, 125000000000000, by decide⟩)),
   (6, (⟨-587556559503, 500000000000000, by decide⟩, ⟨-235022623001, 200000000000000, by decide⟩)),
   (6, (⟨-34897137967, 200000000000000, by decide⟩, ⟨-87242842917, 500000000000000, by decide⟩)),
   (6, (⟨318687763, 25000000000000, by decide⟩, ⟨12747514521, 1000000000000000, by decide⟩))]

theorem dhLag_90 : InIv (dhqN 36 dh36 90) (dhTq 90) :=
  dhq_lag 90 dhL_90 dhL_90_eq 90 153 0 ⟨9, 2, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_90 rfl ⟨dhC_90_0, dhC_90_1, dhC_90_2, dhC_90_3, dhC_90_4, dhC_90_5, dhC_90_6, dhC_90_7, dhC_90_8, dhC_90_9, dhC_90_10, dhC_90_11, dhC_90_12, dhC_90_13, dhC_90_14, trivial⟩ (by decide +kernel)

def dhL_91 : List (Q × Q) := [(⟨91, 36, by decide⟩, mq 3), (⟨127, 36, by decide⟩, -mq 2), (⟨55, 36, by decide⟩, -mq 2), (⟨163, 36, by decide⟩, invSucc 1), (⟨19, 36, by decide⟩, invSucc 1)]

theorem dhL_91_eq : cosL 36 dh36 91 = dhL_91 := rfl

theorem dhC_91_0 : InIv (dhPSseg dhL_91 0 6) (⟨2197037139617, 8000000000000, by decide⟩, ⟨137314821228063, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_91 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_91_1 : InIv (dhPSseg dhL_91 6 6) (⟨-273742189577, 7812500000000, by decide⟩, ⟨-7007800052371, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_91 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_91_2 : InIv (dhPSseg dhL_91 12 6) (⟨-74589466685941, 250000000000000, by decide⟩, ⟨-298357866739763, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_91 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_91_3 : InIv (dhPSseg dhL_91 18 6) (⟨-29656034145389, 250000000000000, by decide⟩, ⟨-23724827315511, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_91 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_91_4 : InIv (dhPSseg dhL_91 24 6) (⟨185385756825683, 1000000000000000, by decide⟩, ⟨46346439207421, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_91 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_91_5 : InIv (dhPSseg dhL_91 30 6) (⟨-49355399445699, 1000000000000000, by decide⟩, ⟨-24677699720849, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_91 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_91_6 : InIv (dhPSseg dhL_91 36 6) (⟨-4609511695959, 125000000000000, by decide⟩, ⟨-36876093563671, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_91 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_91_7 : InIv (dhPSseg dhL_91 42 6) (⟨23666539769249, 500000000000000, by decide⟩, ⟨47333079542499, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_91 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_91_8 : InIv (dhPSseg dhL_91 48 6) (⟨-3901334390737, 200000000000000, by decide⟩, ⟨-4876667987421, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_91 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_91_9 : InIv (dhPSseg dhL_91 54 6) (⟨-2848438916977, 200000000000000, by decide⟩, ⟨-3560548645221, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_91 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_91_10 : InIv (dhPSseg dhL_91 60 6) (⟨10094451550479, 1000000000000000, by decide⟩, ⟨126180644431, 12500000000000, by decide⟩) :=
  dhSeg_cert dhL_91 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_91_11 : InIv (dhPSseg dhL_91 66 6) (⟨513260111317, 250000000000000, by decide⟩, ⟨2053040449269, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_91 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_91_12 : InIv (dhPSseg dhL_91 72 6) (⟨-1687111210179, 1000000000000000, by decide⟩, ⟨-843555603089, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_91 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_91_13 : InIv (dhPSseg dhL_91 78 6) (⟨-251595632391, 1000000000000000, by decide⟩, ⟨-25159562839, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_91 dhPIt dhUI 78 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_91_14 : InIv (dhPSseg dhL_91 84 6) (⟨1158432891, 25000000000000, by decide⟩, ⟨46337319641, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_91 dhPIt dhUI 84 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_91_15 : InIv (dhPSseg dhL_91 90 2) (⟨639717077, 1000000000000000, by decide⟩, ⟨319860539, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_91 dhPIt dhUI 90 2 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_91 : List (Nat × (Q × Q)) :=
  [(6, (⟨2197037139617, 8000000000000, by decide⟩, ⟨137314821228063, 500000000000000, by decide⟩)),
   (6, (⟨-273742189577, 7812500000000, by decide⟩, ⟨-7007800052371, 200000000000000, by decide⟩)),
   (6, (⟨-74589466685941, 250000000000000, by decide⟩, ⟨-298357866739763, 1000000000000000, by decide⟩)),
   (6, (⟨-29656034145389, 250000000000000, by decide⟩, ⟨-23724827315511, 200000000000000, by decide⟩)),
   (6, (⟨185385756825683, 1000000000000000, by decide⟩, ⟨46346439207421, 250000000000000, by decide⟩)),
   (6, (⟨-49355399445699, 1000000000000000, by decide⟩, ⟨-24677699720849, 500000000000000, by decide⟩)),
   (6, (⟨-4609511695959, 125000000000000, by decide⟩, ⟨-36876093563671, 1000000000000000, by decide⟩)),
   (6, (⟨23666539769249, 500000000000000, by decide⟩, ⟨47333079542499, 1000000000000000, by decide⟩)),
   (6, (⟨-3901334390737, 200000000000000, by decide⟩, ⟨-4876667987421, 250000000000000, by decide⟩)),
   (6, (⟨-2848438916977, 200000000000000, by decide⟩, ⟨-3560548645221, 250000000000000, by decide⟩)),
   (6, (⟨10094451550479, 1000000000000000, by decide⟩, ⟨126180644431, 12500000000000, by decide⟩)),
   (6, (⟨513260111317, 250000000000000, by decide⟩, ⟨2053040449269, 1000000000000000, by decide⟩)),
   (6, (⟨-1687111210179, 1000000000000000, by decide⟩, ⟨-843555603089, 500000000000000, by decide⟩)),
   (6, (⟨-251595632391, 1000000000000000, by decide⟩, ⟨-25159562839, 100000000000000, by decide⟩)),
   (6, (⟨1158432891, 25000000000000, by decide⟩, ⟨46337319641, 1000000000000000, by decide⟩)),
   (2, (⟨639717077, 1000000000000000, by decide⟩, ⟨319860539, 500000000000000, by decide⟩))]

theorem dhLag_91 : InIv (dhqN 36 dh36 91) (dhTq 91) :=
  dhq_lag 91 dhL_91 dhL_91_eq 92 151 0 ⟨163, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_91 rfl ⟨dhC_91_0, dhC_91_1, dhC_91_2, dhC_91_3, dhC_91_4, dhC_91_5, dhC_91_6, dhC_91_7, dhC_91_8, dhC_91_9, dhC_91_10, dhC_91_11, dhC_91_12, dhC_91_13, dhC_91_14, dhC_91_15, trivial⟩ (by decide +kernel)

def dhL_92 : List (Q × Q) := [(⟨92, 36, by decide⟩, mq 3), (⟨128, 36, by decide⟩, -mq 2), (⟨56, 36, by decide⟩, -mq 2), (⟨164, 36, by decide⟩, invSucc 1), (⟨20, 36, by decide⟩, invSucc 1)]

theorem dhL_92_eq : cosL 36 dh36 92 = dhL_92 := rfl

theorem dhC_92_0 : InIv (dhPSseg dhL_92 0 6) (⟨264370450264439, 1000000000000000, by decide⟩, ⟨6609261256711, 25000000000000, by decide⟩) :=
  dhSeg_cert dhL_92 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_92_1 : InIv (dhPSseg dhL_92 6 6) (⟨-1953629151719, 62500000000000, by decide⟩, ⟨-31258066423503, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_92 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_92_2 : InIv (dhPSseg dhL_92 12 6) (⟨-145214594305617, 500000000000000, by decide⟩, ⟨-290429188607233, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_92 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_92_3 : InIv (dhPSseg dhL_92 18 6) (⟨-2385317172647, 20000000000000, by decide⟩, ⟨-119265858628349, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_92 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_92_4 : InIv (dhPSseg dhL_92 24 6) (⟨193495639916839, 1000000000000000, by decide⟩, ⟨4837390998021, 25000000000000, by decide⟩) :=
  dhSeg_cert dhL_92 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_92_5 : InIv (dhPSseg dhL_92 30 6) (⟨-14044658343237, 250000000000000, by decide⟩, ⟨-56178633368947, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_92 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_92_6 : InIv (dhPSseg dhL_92 36 6) (⟨-2541973465043, 62500000000000, by decide⟩, ⟨-40671575436687, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_92 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_92_7 : InIv (dhPSseg dhL_92 42 6) (⟨53463790077057, 1000000000000000, by decide⟩, ⟨26731895040529, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_92 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_92_8 : InIv (dhPSseg dhL_92 48 6) (⟨-5518918093159, 250000000000000, by decide⟩, ⟨-4415134473727, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_92 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_92_9 : InIv (dhPSseg dhL_92 54 6) (⟨-4252663710127, 250000000000000, by decide⟩, ⟨-17010654836507, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_92 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_92_10 : InIv (dhPSseg dhL_92 60 6) (⟨12227425975037, 1000000000000000, by decide⟩, ⟨6113712989519, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_92 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_92_11 : InIv (dhPSseg dhL_92 66 6) (⟨1384198695391, 500000000000000, by decide⟩, ⟨2768397394783, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_92 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_92_12 : InIv (dhPSseg dhL_92 72 6) (⟨-464790698717, 200000000000000, by decide⟩, ⟨-145247093099, 62500000000000, by decide⟩) :=
  dhSeg_cert dhL_92 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_92_13 : InIv (dhPSseg dhL_92 78 6) (⟨-162824873059, 500000000000000, by decide⟩, ⟨-325649742117, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_92 dhPIt dhUI 78 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_92_14 : InIv (dhPSseg dhL_92 84 6) (⟨103553982331, 1000000000000000, by decide⟩, ⟨25888496583, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_92 dhPIt dhUI 84 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_92_15 : InIv (dhPSseg dhL_92 90 5) (⟨5121367567, 500000000000000, by decide⟩, ⟨2048547827, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_92 dhPIt dhUI 90 5 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_92 : List (Nat × (Q × Q)) :=
  [(6, (⟨264370450264439, 1000000000000000, by decide⟩, ⟨6609261256711, 25000000000000, by decide⟩)),
   (6, (⟨-1953629151719, 62500000000000, by decide⟩, ⟨-31258066423503, 1000000000000000, by decide⟩)),
   (6, (⟨-145214594305617, 500000000000000, by decide⟩, ⟨-290429188607233, 1000000000000000, by decide⟩)),
   (6, (⟨-2385317172647, 20000000000000, by decide⟩, ⟨-119265858628349, 1000000000000000, by decide⟩)),
   (6, (⟨193495639916839, 1000000000000000, by decide⟩, ⟨4837390998021, 25000000000000, by decide⟩)),
   (6, (⟨-14044658343237, 250000000000000, by decide⟩, ⟨-56178633368947, 1000000000000000, by decide⟩)),
   (6, (⟨-2541973465043, 62500000000000, by decide⟩, ⟨-40671575436687, 1000000000000000, by decide⟩)),
   (6, (⟨53463790077057, 1000000000000000, by decide⟩, ⟨26731895040529, 500000000000000, by decide⟩)),
   (6, (⟨-5518918093159, 250000000000000, by decide⟩, ⟨-4415134473727, 200000000000000, by decide⟩)),
   (6, (⟨-4252663710127, 250000000000000, by decide⟩, ⟨-17010654836507, 1000000000000000, by decide⟩)),
   (6, (⟨12227425975037, 1000000000000000, by decide⟩, ⟨6113712989519, 500000000000000, by decide⟩)),
   (6, (⟨1384198695391, 500000000000000, by decide⟩, ⟨2768397394783, 1000000000000000, by decide⟩)),
   (6, (⟨-464790698717, 200000000000000, by decide⟩, ⟨-145247093099, 62500000000000, by decide⟩)),
   (6, (⟨-162824873059, 500000000000000, by decide⟩, ⟨-325649742117, 1000000000000000, by decide⟩)),
   (6, (⟨103553982331, 1000000000000000, by decide⟩, ⟨25888496583, 250000000000000, by decide⟩)),
   (5, (⟨5121367567, 500000000000000, by decide⟩, ⟨2048547827, 200000000000000, by decide⟩))]

theorem dhLag_92 : InIv (dhqN 36 dh36 92) (dhTq 92) :=
  dhq_lag 92 dhL_92 dhL_92_eq 95 148 0 ⟨41, 9, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_92 rfl ⟨dhC_92_0, dhC_92_1, dhC_92_2, dhC_92_3, dhC_92_4, dhC_92_5, dhC_92_6, dhC_92_7, dhC_92_8, dhC_92_9, dhC_92_10, dhC_92_11, dhC_92_12, dhC_92_13, dhC_92_14, dhC_92_15, trivial⟩ (by decide +kernel)

def dhL_93 : List (Q × Q) := [(⟨93, 36, by decide⟩, mq 3), (⟨129, 36, by decide⟩, -mq 2), (⟨57, 36, by decide⟩, -mq 2), (⟨165, 36, by decide⟩, invSucc 1), (⟨21, 36, by decide⟩, invSucc 1)]

theorem dhL_93_eq : cosL 36 dh36 93 = dhL_93 := rfl

theorem dhC_93_0 : InIv (dhPSseg dhL_93 0 6) (⟨253568986027929, 1000000000000000, by decide⟩, ⟨25356898603193, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_93 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_93_1 : InIv (dhPSseg dhL_93 6 6) (⟨-13765464570473, 500000000000000, by decide⟩, ⟨-5506185827389, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_93 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_93_2 : InIv (dhPSseg dhL_93 12 6) (⟨-281496478679823, 1000000000000000, by decide⟩, ⟨-140748239337911, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_93 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_93_3 : InIv (dhPSseg dhL_93 18 6) (⟨-5981986155221, 50000000000000, by decide⟩, ⟨-119639723100419, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_93 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_93_4 : InIv (dhPSseg dhL_93 24 6) (⟨201441771235721, 1000000000000000, by decide⟩, ⟨100720885619861, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_93 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_93_5 : InIv (dhPSseg dhL_93 30 6) (⟨-6372179841737, 100000000000000, by decide⟩, ⟨-63721798413369, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_93 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_93_6 : InIv (dhPSseg dhL_93 36 6) (⟨-44718575092299, 1000000000000000, by decide⟩, ⟨-22359287544149, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_93 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_93_7 : InIv (dhPSseg dhL_93 42 6) (⟨7512503943057, 125000000000000, by decide⟩, ⟨60100031548457, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_93 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_93_8 : InIv (dhPSseg dhL_93 48 6) (⟨-4972155532947, 200000000000000, by decide⟩, ⟨-12430388830367, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_93 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_93_9 : InIv (dhPSseg dhL_93 54 6) (⟨-10058411774511, 500000000000000, by decide⟩, ⟨-20116823545021, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_93 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_93_10 : InIv (dhPSseg dhL_93 60 6) (⟨14640853484141, 1000000000000000, by decide⟩, ⟨7320426744071, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_93 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_93_11 : InIv (dhPSseg dhL_93 66 6) (⟨3635497512411, 1000000000000000, by decide⟩, ⟨908874379103, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_93 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_93_12 : InIv (dhPSseg dhL_93 72 6) (⟨-3098449743203, 1000000000000000, by decide⟩, ⟨-1549224869601, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_93 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_93_13 : InIv (dhPSseg dhL_93 78 6) (⟨-387796927681, 1000000000000000, by decide⟩, ⟨-2423730773, 6250000000000, by decide⟩) :=
  dhSeg_cert dhL_93 dhPIt dhUI 78 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_93_14 : InIv (dhPSseg dhL_93 84 6) (⟨185855074271, 1000000000000000, by decide⟩, ⟨1451992799, 7812500000000, by decide⟩) :=
  dhSeg_cert dhL_93 dhPIt dhUI 84 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_93_15 : InIv (dhPSseg dhL_93 90 6) (⟨4198901103, 125000000000000, by decide⟩, ⟨1343648513, 40000000000000, by decide⟩) :=
  dhSeg_cert dhL_93 dhPIt dhUI 90 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_93_16 : InIv (dhPSseg dhL_93 96 1) (⟨691949, 31250000000000, by decide⟩, ⟨22146369, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_93 dhPIt dhUI 96 1 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_93 : List (Nat × (Q × Q)) :=
  [(6, (⟨253568986027929, 1000000000000000, by decide⟩, ⟨25356898603193, 100000000000000, by decide⟩)),
   (6, (⟨-13765464570473, 500000000000000, by decide⟩, ⟨-5506185827389, 200000000000000, by decide⟩)),
   (6, (⟨-281496478679823, 1000000000000000, by decide⟩, ⟨-140748239337911, 500000000000000, by decide⟩)),
   (6, (⟨-5981986155221, 50000000000000, by decide⟩, ⟨-119639723100419, 1000000000000000, by decide⟩)),
   (6, (⟨201441771235721, 1000000000000000, by decide⟩, ⟨100720885619861, 500000000000000, by decide⟩)),
   (6, (⟨-6372179841737, 100000000000000, by decide⟩, ⟨-63721798413369, 1000000000000000, by decide⟩)),
   (6, (⟨-44718575092299, 1000000000000000, by decide⟩, ⟨-22359287544149, 500000000000000, by decide⟩)),
   (6, (⟨7512503943057, 125000000000000, by decide⟩, ⟨60100031548457, 1000000000000000, by decide⟩)),
   (6, (⟨-4972155532947, 200000000000000, by decide⟩, ⟨-12430388830367, 500000000000000, by decide⟩)),
   (6, (⟨-10058411774511, 500000000000000, by decide⟩, ⟨-20116823545021, 1000000000000000, by decide⟩)),
   (6, (⟨14640853484141, 1000000000000000, by decide⟩, ⟨7320426744071, 500000000000000, by decide⟩)),
   (6, (⟨3635497512411, 1000000000000000, by decide⟩, ⟨908874379103, 250000000000000, by decide⟩)),
   (6, (⟨-3098449743203, 1000000000000000, by decide⟩, ⟨-1549224869601, 500000000000000, by decide⟩)),
   (6, (⟨-387796927681, 1000000000000000, by decide⟩, ⟨-2423730773, 6250000000000, by decide⟩)),
   (6, (⟨185855074271, 1000000000000000, by decide⟩, ⟨1451992799, 7812500000000, by decide⟩)),
   (6, (⟨4198901103, 125000000000000, by decide⟩, ⟨1343648513, 40000000000000, by decide⟩)),
   (1, (⟨691949, 31250000000000, by decide⟩, ⟨22146369, 1000000000000000, by decide⟩))]

theorem dhLag_93 : InIv (dhqN 36 dh36 93) (dhTq 93) :=
  dhq_lag 93 dhL_93 dhL_93_eq 97 146 0 ⟨55, 12, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_93 rfl ⟨dhC_93_0, dhC_93_1, dhC_93_2, dhC_93_3, dhC_93_4, dhC_93_5, dhC_93_6, dhC_93_7, dhC_93_8, dhC_93_9, dhC_93_10, dhC_93_11, dhC_93_12, dhC_93_13, dhC_93_14, dhC_93_15, dhC_93_16, trivial⟩ (by decide +kernel)

def dhL_94 : List (Q × Q) := [(⟨94, 36, by decide⟩, mq 3), (⟨130, 36, by decide⟩, -mq 2), (⟨58, 36, by decide⟩, -mq 2), (⟨166, 36, by decide⟩, invSucc 1), (⟨22, 36, by decide⟩, invSucc 1)]

theorem dhL_94_eq : cosL 36 dh36 94 = dhL_94 := rfl

theorem dhC_94_0 : InIv (dhPSseg dhL_94 0 6) (⟨242330750908929, 1000000000000000, by decide⟩, ⟨24233075091293, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_94 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_94_1 : InIv (dhPSseg dhL_94 6 6) (⟨-5965524249501, 250000000000000, by decide⟩, ⟨-23862096994003, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_94 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_94_2 : InIv (dhPSseg dhL_94 12 6) (⟨-135781689024477, 500000000000000, by decide⟩, ⟨-271563378044953, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_94 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_94_3 : InIv (dhPSseg dhL_94 18 6) (⟨-119736976193437, 1000000000000000, by decide⟩, ⟨-29934244047359, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_94 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_94_4 : InIv (dhPSseg dhL_94 24 6) (⟨104599262103359, 500000000000000, by decide⟩, ⟨209198524210719, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_94 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_94_5 : InIv (dhPSseg dhL_94 30 6) (⟨-35992938750123, 500000000000000, by decide⟩, ⟨-14397175499249, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_94 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_94_6 : InIv (dhPSseg dhL_94 36 6) (⟨-12256288991229, 250000000000000, by decide⟩, ⟨-9805031192183, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_94 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_94_7 : InIv (dhPSseg dhL_94 42 6) (⟨6726176252659, 100000000000000, by decide⟩, ⟨67261762530591, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_94 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_94_8 : InIv (dhPSseg dhL_94 48 6) (⟨-27870714963369, 1000000000000000, by decide⟩, ⟨-3483839369921, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_94 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_94_9 : InIv (dhPSseg dhL_94 54 6) (⟨-4716030524187, 200000000000000, by decide⟩, ⟨-11790076308467, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_94 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_94_10 : InIv (dhPSseg dhL_94 60 6) (⟨8676007212297, 500000000000000, by decide⟩, ⟨3470402885719, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_94 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_94_11 : InIv (dhPSseg dhL_94 66 6) (⟨4669078844959, 1000000000000000, by decide⟩, ⟨14590871403, 3125000000000, by decide⟩) :=
  dhSeg_cert dhL_94 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_94_12 : InIv (dhPSseg dhL_94 72 6) (⟨-402340973301, 100000000000000, by decide⟩, ⟨-4023409729009, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_94 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_94_13 : InIv (dhPSseg dhL_94 78 6) (⟨-214593036873, 500000000000000, by decide⟩, ⟨-85837213949, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_94 dhPIt dhUI 78 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_94_14 : InIv (dhPSseg dhL_94 84 6) (⟨294698155141, 1000000000000000, by decide⟩, ⟨147349079571, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_94 dhPIt dhUI 84 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_94_15 : InIv (dhPSseg dhL_94 90 6) (⟨66532945563, 1000000000000000, by decide⟩, ⟨16633237391, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_94 dhPIt dhUI 90 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_94_16 : InIv (dhPSseg dhL_94 96 4) (⟨2331245471, 1000000000000000, by decide⟩, ⟨36425773, 15625000000000, by decide⟩) :=
  dhSeg_cert dhL_94 dhPIt dhUI 96 4 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_94 : List (Nat × (Q × Q)) :=
  [(6, (⟨242330750908929, 1000000000000000, by decide⟩, ⟨24233075091293, 100000000000000, by decide⟩)),
   (6, (⟨-5965524249501, 250000000000000, by decide⟩, ⟨-23862096994003, 1000000000000000, by decide⟩)),
   (6, (⟨-135781689024477, 500000000000000, by decide⟩, ⟨-271563378044953, 1000000000000000, by decide⟩)),
   (6, (⟨-119736976193437, 1000000000000000, by decide⟩, ⟨-29934244047359, 250000000000000, by decide⟩)),
   (6, (⟨104599262103359, 500000000000000, by decide⟩, ⟨209198524210719, 1000000000000000, by decide⟩)),
   (6, (⟨-35992938750123, 500000000000000, by decide⟩, ⟨-14397175499249, 200000000000000, by decide⟩)),
   (6, (⟨-12256288991229, 250000000000000, by decide⟩, ⟨-9805031192183, 200000000000000, by decide⟩)),
   (6, (⟨6726176252659, 100000000000000, by decide⟩, ⟨67261762530591, 1000000000000000, by decide⟩)),
   (6, (⟨-27870714963369, 1000000000000000, by decide⟩, ⟨-3483839369921, 125000000000000, by decide⟩)),
   (6, (⟨-4716030524187, 200000000000000, by decide⟩, ⟨-11790076308467, 500000000000000, by decide⟩)),
   (6, (⟨8676007212297, 500000000000000, by decide⟩, ⟨3470402885719, 200000000000000, by decide⟩)),
   (6, (⟨4669078844959, 1000000000000000, by decide⟩, ⟨14590871403, 3125000000000, by decide⟩)),
   (6, (⟨-402340973301, 100000000000000, by decide⟩, ⟨-4023409729009, 1000000000000000, by decide⟩)),
   (6, (⟨-214593036873, 500000000000000, by decide⟩, ⟨-85837213949, 200000000000000, by decide⟩)),
   (6, (⟨294698155141, 1000000000000000, by decide⟩, ⟨147349079571, 500000000000000, by decide⟩)),
   (6, (⟨66532945563, 1000000000000000, by decide⟩, ⟨16633237391, 250000000000000, by decide⟩)),
   (4, (⟨2331245471, 1000000000000000, by decide⟩, ⟨36425773, 15625000000000, by decide⟩))]

theorem dhLag_94 : InIv (dhqN 36 dh36 94) (dhTq 94) :=
  dhq_lag 94 dhL_94 dhL_94_eq 100 143 0 ⟨83, 18, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_94 rfl ⟨dhC_94_0, dhC_94_1, dhC_94_2, dhC_94_3, dhC_94_4, dhC_94_5, dhC_94_6, dhC_94_7, dhC_94_8, dhC_94_9, dhC_94_10, dhC_94_11, dhC_94_12, dhC_94_13, dhC_94_14, dhC_94_15, dhC_94_16, trivial⟩ (by decide +kernel)

def dhL_95 : List (Q × Q) := [(⟨95, 36, by decide⟩, mq 3), (⟨131, 36, by decide⟩, -mq 2), (⟨59, 36, by decide⟩, -mq 2), (⟨167, 36, by decide⟩, invSucc 1), (⟨23, 36, by decide⟩, invSucc 1)]

theorem dhL_95_eq : cosL 36 dh36 95 = dhL_95 := rfl

theorem dhC_95_0 : InIv (dhPSseg dhL_95 0 6) (⟨57690311518443, 250000000000000, by decide⟩, ⟨230761246077773, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_95 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_95_1 : InIv (dhPSseg dhL_95 6 6) (⟨-2532009823813, 125000000000000, by decide⟩, ⟨-20256078586503, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_95 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_95_2 : InIv (dhPSseg dhL_95 12 6) (⟨-52129755888047, 200000000000000, by decide⟩, ⟨-130324389718117, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_95 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_95_3 : InIv (dhPSseg dhL_95 18 6) (⟨-11954886409507, 100000000000000, by decide⟩, ⟨-119548864091069, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_95 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_95_4 : InIv (dhPSseg dhL_95 24 6) (⟨27092534031777, 125000000000000, by decide⟩, ⟨216740272258217, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_95 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_95_5 : InIv (dhPSseg dhL_95 30 6) (⟨-80935866712197, 1000000000000000, by decide⟩, ⟨-20233966677049, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_95 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_95_6 : InIv (dhPSseg dhL_95 36 6) (⟨-53603246121601, 1000000000000000, by decide⟩, ⟨-67004057647, 1250000000000, by decide⟩) :=
  dhSeg_cert dhL_95 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_95_7 : InIv (dhPSseg dhL_95 42 6) (⟨14993788321871, 200000000000000, by decide⟩, ⟨18742235403339, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_95 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_95_8 : InIv (dhPSseg dhL_95 48 6) (⟨-31114211401921, 1000000000000000, by decide⟩, ⟨-194463821237, 6250000000000, by decide⟩) :=
  dhSeg_cert dhL_95 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_95_9 : InIv (dhPSseg dhL_95 54 6) (⟨-13710046983377, 500000000000000, by decide⟩, ⟨-27420093962753, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_95 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_95_10 : InIv (dhPSseg dhL_95 60 6) (⟨10189094571597, 500000000000000, by decide⟩, ⟨4075637829439, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_95 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_95_11 : InIv (dhPSseg dhL_95 66 6) (⟨5883879423233, 1000000000000000, by decide⟩, ⟨2941939713617, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_95 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_95_12 : InIv (dhPSseg dhL_95 72 6) (⟨-1022328647397, 200000000000000, by decide⟩, ⟨-638955404123, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_95 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_95_13 : InIv (dhPSseg dhL_95 78 6) (⟨-22048304049, 50000000000000, by decide⟩, ⟨-440966076979, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_95 dhPIt dhUI 78 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_95_14 : InIv (dhPSseg dhL_95 84 6) (⟨215770394309, 500000000000000, by decide⟩, ⟨431540792619, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_95 dhPIt dhUI 84 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_95_15 : InIv (dhPSseg dhL_95 90 6) (⟨26115014823, 250000000000000, by decide⟩, ⟨104460063293, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_95 dhPIt dhUI 90 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_95_16 : InIv (dhPSseg dhL_95 96 6) (⟨2047938279, 125000000000000, by decide⟩, ⟨16383510233, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_95 dhPIt dhUI 96 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_95_17 : InIv (dhPSseg dhL_95 102 1) (⟨-611727, 250000000000000, by decide⟩, ⟨-2442907, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_95 dhPIt dhUI 102 1 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_95 : List (Nat × (Q × Q)) :=
  [(6, (⟨57690311518443, 250000000000000, by decide⟩, ⟨230761246077773, 1000000000000000, by decide⟩)),
   (6, (⟨-2532009823813, 125000000000000, by decide⟩, ⟨-20256078586503, 1000000000000000, by decide⟩)),
   (6, (⟨-52129755888047, 200000000000000, by decide⟩, ⟨-130324389718117, 500000000000000, by decide⟩)),
   (6, (⟨-11954886409507, 100000000000000, by decide⟩, ⟨-119548864091069, 1000000000000000, by decide⟩)),
   (6, (⟨27092534031777, 125000000000000, by decide⟩, ⟨216740272258217, 1000000000000000, by decide⟩)),
   (6, (⟨-80935866712197, 1000000000000000, by decide⟩, ⟨-20233966677049, 250000000000000, by decide⟩)),
   (6, (⟨-53603246121601, 1000000000000000, by decide⟩, ⟨-67004057647, 1250000000000, by decide⟩)),
   (6, (⟨14993788321871, 200000000000000, by decide⟩, ⟨18742235403339, 250000000000000, by decide⟩)),
   (6, (⟨-31114211401921, 1000000000000000, by decide⟩, ⟨-194463821237, 6250000000000, by decide⟩)),
   (6, (⟨-13710046983377, 500000000000000, by decide⟩, ⟨-27420093962753, 1000000000000000, by decide⟩)),
   (6, (⟨10189094571597, 500000000000000, by decide⟩, ⟨4075637829439, 200000000000000, by decide⟩)),
   (6, (⟨5883879423233, 1000000000000000, by decide⟩, ⟨2941939713617, 500000000000000, by decide⟩)),
   (6, (⟨-1022328647397, 200000000000000, by decide⟩, ⟨-638955404123, 125000000000000, by decide⟩)),
   (6, (⟨-22048304049, 50000000000000, by decide⟩, ⟨-440966076979, 1000000000000000, by decide⟩)),
   (6, (⟨215770394309, 500000000000000, by decide⟩, ⟨431540792619, 1000000000000000, by decide⟩)),
   (6, (⟨26115014823, 250000000000000, by decide⟩, ⟨104460063293, 1000000000000000, by decide⟩)),
   (6, (⟨2047938279, 125000000000000, by decide⟩, ⟨16383510233, 1000000000000000, by decide⟩)),
   (1, (⟨-611727, 250000000000000, by decide⟩, ⟨-2442907, 1000000000000000, by decide⟩))]

theorem dhLag_95 : InIv (dhqN 36 dh36 95) (dhTq 95) :=
  dhq_lag 95 dhL_95 dhL_95_eq 103 140 0 ⟨167, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_95 rfl ⟨dhC_95_0, dhC_95_1, dhC_95_2, dhC_95_3, dhC_95_4, dhC_95_5, dhC_95_6, dhC_95_7, dhC_95_8, dhC_95_9, dhC_95_10, dhC_95_11, dhC_95_12, dhC_95_13, dhC_95_14, dhC_95_15, dhC_95_16, dhC_95_17, trivial⟩ (by decide +kernel)

def dhL_96 : List (Q × Q) := [(⟨96, 36, by decide⟩, mq 3), (⟨132, 36, by decide⟩, -mq 2), (⟨60, 36, by decide⟩, -mq 2), (⟨168, 36, by decide⟩, invSucc 1), (⟨24, 36, by decide⟩, invSucc 1)]

theorem dhL_96_eq : cosL 36 dh36 96 = dhL_96 := rfl

theorem dhC_96_0 : InIv (dhPSseg dhL_96 0 6) (⟨27370746586099, 125000000000000, by decide⟩, ⟨218965972692793, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_96 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_96_1 : InIv (dhPSseg dhL_96 6 6) (⟨-1671738251027, 100000000000000, by decide⟩, ⟨-16717382506269, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_96 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_96_2 : InIv (dhPSseg dhL_96 12 6) (⟨-124398518708643, 500000000000000, by decide⟩, ⟨-49759407482657, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_96 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_96_3 : InIv (dhPSseg dhL_96 18 6) (⟨-11906663300499, 100000000000000, by decide⟩, ⟨-119066633000989, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_96 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_96_4 : InIv (dhPSseg dhL_96 24 6) (⟨112020694401301, 500000000000000, by decide⟩, ⟨224041388806603, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_96 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_96_5 : InIv (dhPSseg dhL_96 30 6) (⟨-22631895821097, 250000000000000, by decide⟩, ⟨-90527583280387, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_96 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_96_6 : InIv (dhPSseg dhL_96 36 6) (⟨-5847989304587, 100000000000000, by decide⟩, ⟨-58479893041869, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_96 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_96_7 : InIv (dhPSseg dhL_96 42 6) (⟨20810381844661, 250000000000000, by decide⟩, ⟨16648305476529, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_96 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_96_8 : InIv (dhPSseg dhL_96 48 6) (⟨-2162499632111, 62500000000000, by decide⟩, ⟨-1383999764391, 40000000000000, by decide⟩) :=
  dhSeg_cert dhL_96 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_96_9 : InIv (dhPSseg dhL_96 54 6) (⟨-15828049748493, 500000000000000, by decide⟩, ⟨-6331219898597, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_96 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_96_10 : InIv (dhPSseg dhL_96 60 6) (⟨2967082248343, 125000000000000, by decide⟩, ⟨4747331598149, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_96 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_96_11 : InIv (dhPSseg dhL_96 66 6) (⟨1458927456407, 200000000000000, by decide⟩, ⟨1823659321509, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_96 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_96_12 : InIv (dhPSseg dhL_96 72 6) (⟨-6375960029109, 1000000000000000, by decide⟩, ⟨-1593990006277, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_96 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_96_13 : InIv (dhPSseg dhL_96 78 6) (⟨-8285716921, 20000000000000, by decide⟩, ⟨-414285842049, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_96 dhPIt dhUI 78 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_96_14 : InIv (dhPSseg dhL_96 84 6) (⟨597840538383, 1000000000000000, by decide⟩, ⟨37365033899, 62500000000000, by decide⟩) :=
  dhSeg_cert dhL_96 dhPIt dhUI 84 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_96_15 : InIv (dhPSseg dhL_96 90 6) (⟨1784565593, 12500000000000, by decide⟩, ⟨142765251441, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_96 dhPIt dhUI 90 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_96_16 : InIv (dhPSseg dhL_96 96 6) (⟨14572729931, 250000000000000, by decide⟩, ⟨2331636949, 40000000000000, by decide⟩) :=
  dhSeg_cert dhL_96 dhPIt dhUI 96 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_96_17 : InIv (dhPSseg dhL_96 102 4) (⟨-987184561, 1000000000000000, by decide⟩, ⟨-12339757, 12500000000000, by decide⟩) :=
  dhSeg_cert dhL_96 dhPIt dhUI 102 4 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_96 : List (Nat × (Q × Q)) :=
  [(6, (⟨27370746586099, 125000000000000, by decide⟩, ⟨218965972692793, 1000000000000000, by decide⟩)),
   (6, (⟨-1671738251027, 100000000000000, by decide⟩, ⟨-16717382506269, 1000000000000000, by decide⟩)),
   (6, (⟨-124398518708643, 500000000000000, by decide⟩, ⟨-49759407482657, 200000000000000, by decide⟩)),
   (6, (⟨-11906663300499, 100000000000000, by decide⟩, ⟨-119066633000989, 1000000000000000, by decide⟩)),
   (6, (⟨112020694401301, 500000000000000, by decide⟩, ⟨224041388806603, 1000000000000000, by decide⟩)),
   (6, (⟨-22631895821097, 250000000000000, by decide⟩, ⟨-90527583280387, 1000000000000000, by decide⟩)),
   (6, (⟨-5847989304587, 100000000000000, by decide⟩, ⟨-58479893041869, 1000000000000000, by decide⟩)),
   (6, (⟨20810381844661, 250000000000000, by decide⟩, ⟨16648305476529, 200000000000000, by decide⟩)),
   (6, (⟨-2162499632111, 62500000000000, by decide⟩, ⟨-1383999764391, 40000000000000, by decide⟩)),
   (6, (⟨-15828049748493, 500000000000000, by decide⟩, ⟨-6331219898597, 200000000000000, by decide⟩)),
   (6, (⟨2967082248343, 125000000000000, by decide⟩, ⟨4747331598149, 200000000000000, by decide⟩)),
   (6, (⟨1458927456407, 200000000000000, by decide⟩, ⟨1823659321509, 250000000000000, by decide⟩)),
   (6, (⟨-6375960029109, 1000000000000000, by decide⟩, ⟨-1593990006277, 250000000000000, by decide⟩)),
   (6, (⟨-8285716921, 20000000000000, by decide⟩, ⟨-414285842049, 1000000000000000, by decide⟩)),
   (6, (⟨597840538383, 1000000000000000, by decide⟩, ⟨37365033899, 62500000000000, by decide⟩)),
   (6, (⟨1784565593, 12500000000000, by decide⟩, ⟨142765251441, 1000000000000000, by decide⟩)),
   (6, (⟨14572729931, 250000000000000, by decide⟩, ⟨2331636949, 40000000000000, by decide⟩)),
   (4, (⟨-987184561, 1000000000000000, by decide⟩, ⟨-12339757, 12500000000000, by decide⟩))]

theorem dhLag_96 : InIv (dhqN 36 dh36 96) (dhTq 96) :=
  dhq_lag 96 dhL_96 dhL_96_eq 106 137 0 ⟨14, 3, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_96 rfl ⟨dhC_96_0, dhC_96_1, dhC_96_2, dhC_96_3, dhC_96_4, dhC_96_5, dhC_96_6, dhC_96_7, dhC_96_8, dhC_96_9, dhC_96_10, dhC_96_11, dhC_96_12, dhC_96_13, dhC_96_14, dhC_96_15, dhC_96_16, dhC_96_17, trivial⟩ (by decide +kernel)

def dhL_97 : List (Q × Q) := [(⟨97, 36, by decide⟩, mq 3), (⟨133, 36, by decide⟩, -mq 2), (⟨61, 36, by decide⟩, -mq 2), (⟨169, 36, by decide⟩, invSucc 1), (⟨25, 36, by decide⟩, invSucc 1)]

theorem dhL_97_eq : cosL 36 dh36 97 = dhL_97 := rfl

theorem dhC_97_0 : InIv (dhPSseg dhL_97 0 6) (⟨103525215999951, 500000000000000, by decide⟩, ⟨207050432003903, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_97 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_97_1 : InIv (dhPSseg dhL_97 6 6) (⟨-6625258674563, 500000000000000, by decide⟩, ⟨-106004138761, 8000000000000, by decide⟩) :=
  dhSeg_cert dhL_97 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_97_2 : InIv (dhPSseg dhL_97 12 6) (⟨-295193939727, 1250000000000, by decide⟩, ⟨-236155151777599, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_97 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_97_3 : InIv (dhPSseg dhL_97 18 6) (⟨-29570382279717, 250000000000000, by decide⟩, ⟨-118281529114867, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_97 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_97_4 : InIv (dhPSseg dhL_97 24 6) (⟨28884530909533, 125000000000000, by decide⟩, ⟨46215249456053, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_97 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_97_5 : InIv (dhPSseg dhL_97 30 6) (⟨-20143368889061, 200000000000000, by decide⟩, ⟨-12589605555163, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_97 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_97_6 : InIv (dhPSseg dhL_97 36 6) (⟨-6366637550241, 100000000000000, by decide⟩, ⟨-63666375498409, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_97 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_97_7 : InIv (dhPSseg dhL_97 42 6) (⟨92099478420353, 1000000000000000, by decide⟩, ⟨46049739212177, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_97 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_97_8 : InIv (dhPSseg dhL_97 48 6) (⟨-29950617369, 781250000000, by decide⟩, ⟨-38336790228319, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_97 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_97_9 : InIv (dhPSseg dhL_97 54 6) (⟨-18153810561069, 500000000000000, by decide⟩, ⟨-36307621118137, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_97 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_97_10 : InIv (dhPSseg dhL_97 60 6) (⟨27444701302043, 1000000000000000, by decide⟩, ⟨6861175326511, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_97 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_97_11 : InIv (dhPSseg dhL_97 66 6) (⟨8916090456173, 1000000000000000, by decide⟩, ⟨4458045230087, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_97 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_97_12 : InIv (dhPSseg dhL_97 72 6) (⟨-3914584941679, 500000000000000, by decide⟩, ⟨-7829169879357, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_97 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_97_13 : InIv (dhPSseg dhL_97 78 6) (⟨-170147132811, 500000000000000, by decide⟩, ⟨-340294261621, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_97 dhPIt dhUI 78 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_97_14 : InIv (dhPSseg dhL_97 84 6) (⟨159010993623, 200000000000000, by decide⟩, ⟨198763743029, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_97 dhPIt dhUI 84 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_97_15 : InIv (dhPSseg dhL_97 90 6) (⟨176841207433, 1000000000000000, by decide⟩, ⟨88420605717, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_97 dhPIt dhUI 90 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_97_16 : InIv (dhPSseg dhL_97 96 6) (⟨143465760689, 1000000000000000, by decide⟩, ⟨14346576469, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_97 dhPIt dhUI 96 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_97_17 : InIv (dhPSseg dhL_97 102 6) (⟨-1847713577, 1000000000000000, by decide⟩, ⟨-230963697, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_97 dhPIt dhUI 102 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_97_18 : InIv (dhPSseg dhL_97 108 1) (⟨-3494951, 1000000000000000, by decide⟩, ⟨-69819, 20000000000000, by decide⟩) :=
  dhSeg_cert dhL_97 dhPIt dhUI 108 1 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_97 : List (Nat × (Q × Q)) :=
  [(6, (⟨103525215999951, 500000000000000, by decide⟩, ⟨207050432003903, 1000000000000000, by decide⟩)),
   (6, (⟨-6625258674563, 500000000000000, by decide⟩, ⟨-106004138761, 8000000000000, by decide⟩)),
   (6, (⟨-295193939727, 1250000000000, by decide⟩, ⟨-236155151777599, 1000000000000000, by decide⟩)),
   (6, (⟨-29570382279717, 250000000000000, by decide⟩, ⟨-118281529114867, 1000000000000000, by decide⟩)),
   (6, (⟨28884530909533, 125000000000000, by decide⟩, ⟨46215249456053, 200000000000000, by decide⟩)),
   (6, (⟨-20143368889061, 200000000000000, by decide⟩, ⟨-12589605555163, 125000000000000, by decide⟩)),
   (6, (⟨-6366637550241, 100000000000000, by decide⟩, ⟨-63666375498409, 1000000000000000, by decide⟩)),
   (6, (⟨92099478420353, 1000000000000000, by decide⟩, ⟨46049739212177, 500000000000000, by decide⟩)),
   (6, (⟨-29950617369, 781250000000, by decide⟩, ⟨-38336790228319, 1000000000000000, by decide⟩)),
   (6, (⟨-18153810561069, 500000000000000, by decide⟩, ⟨-36307621118137, 1000000000000000, by decide⟩)),
   (6, (⟨27444701302043, 1000000000000000, by decide⟩, ⟨6861175326511, 250000000000000, by decide⟩)),
   (6, (⟨8916090456173, 1000000000000000, by decide⟩, ⟨4458045230087, 500000000000000, by decide⟩)),
   (6, (⟨-3914584941679, 500000000000000, by decide⟩, ⟨-7829169879357, 1000000000000000, by decide⟩)),
   (6, (⟨-170147132811, 500000000000000, by decide⟩, ⟨-340294261621, 1000000000000000, by decide⟩)),
   (6, (⟨159010993623, 200000000000000, by decide⟩, ⟨198763743029, 250000000000000, by decide⟩)),
   (6, (⟨176841207433, 1000000000000000, by decide⟩, ⟨88420605717, 500000000000000, by decide⟩)),
   (6, (⟨143465760689, 1000000000000000, by decide⟩, ⟨14346576469, 100000000000000, by decide⟩)),
   (6, (⟨-1847713577, 1000000000000000, by decide⟩, ⟨-230963697, 125000000000000, by decide⟩)),
   (1, (⟨-3494951, 1000000000000000, by decide⟩, ⟨-69819, 20000000000000, by decide⟩))]

theorem dhLag_97 : InIv (dhqN 36 dh36 97) (dhTq 97) :=
  dhq_lag 97 dhL_97 dhL_97_eq 109 134 0 ⟨169, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_97 rfl ⟨dhC_97_0, dhC_97_1, dhC_97_2, dhC_97_3, dhC_97_4, dhC_97_5, dhC_97_6, dhC_97_7, dhC_97_8, dhC_97_9, dhC_97_10, dhC_97_11, dhC_97_12, dhC_97_13, dhC_97_14, dhC_97_15, dhC_97_16, dhC_97_17, dhC_97_18, trivial⟩ (by decide +kernel)

def dhL_98 : List (Q × Q) := [(⟨98, 36, by decide⟩, mq 3), (⟨134, 36, by decide⟩, -mq 2), (⟨62, 36, by decide⟩, -mq 2), (⟨170, 36, by decide⟩, invSucc 1), (⟨26, 36, by decide⟩, invSucc 1)]

theorem dhL_98_eq : cosL 36 dh36 98 = dhL_98 := rfl

theorem dhC_98_0 : InIv (dhPSseg dhL_98 0 6) (⟨195121020875517, 1000000000000000, by decide⟩, ⟨97560510439759, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_98 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_98_1 : InIv (dhPSseg dhL_98 6 6) (⟨-4929995849449, 500000000000000, by decide⟩, ⟨-9859991694897, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_98 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_98_2 : InIv (dhPSseg dhL_98 12 6) (⟨-22289625471493, 100000000000000, by decide⟩, ⟨-222896254710929, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_98 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_98_3 : InIv (dhPSseg dhL_98 18 6) (⟨-58592399316187, 500000000000000, by decide⟩, ⟨-117184798628373, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_98 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_98_4 : InIv (dhPSseg dhL_98 24 6) (⟨23781922109959, 100000000000000, by decide⟩, ⟨237819221103591, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_98 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_98_5 : InIv (dhPSseg dhL_98 30 6) (⟨-111459467423429, 1000000000000000, by decide⟩, ⟨-27864866854857, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_98 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_98_6 : InIv (dhPSseg dhL_98 36 6) (⟨-69118453456219, 1000000000000000, by decide⟩, ⟨-34559226726109, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_98 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_98_7 : InIv (dhPSseg dhL_98 42 6) (⟨101562753320377, 1000000000000000, by decide⟩, ⟨50781376662189, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_98 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_98_8 : InIv (dhPSseg dhL_98 48 6) (⟨-8466665378187, 200000000000000, by decide⟩, ⟨-21166663443467, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_98 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_98_9 : InIv (dhPSseg dhL_98 54 6) (⟨-41394110752719, 1000000000000000, by decide⟩, ⟨-20697055374359, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_98 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_98_10 : InIv (dhPSseg dhL_98 60 6) (⟨31519599435893, 1000000000000000, by decide⟩, ⟨15759799719947, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_98 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_98_11 : InIv (dhPSseg dhL_98 66 6) (⟨10762976980451, 1000000000000000, by decide⟩, ⟨2690744246113, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_98 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_98_12 : InIv (dhPSseg dhL_98 72 6) (⟨-592755160857, 62500000000000, by decide⟩, ⟨-9484082569711, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_98 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_98_13 : InIv (dhPSseg dhL_98 78 6) (⟨-210140236361, 1000000000000000, by decide⟩, ⟨-5253505809, 25000000000000, by decide⟩) :=
  dhSeg_cert dhL_98 dhPIt dhUI 78 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_98_14 : InIv (dhPSseg dhL_98 84 6) (⟨256160410373, 250000000000000, by decide⟩, ⟨1024641645493, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_98 dhPIt dhUI 84 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_98_15 : InIv (dhPSseg dhL_98 90 6) (⟨2020806367, 10000000000000, by decide⟩, ⟨202080640701, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_98 dhPIt dhUI 90 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_98_16 : InIv (dhPSseg dhL_98 96 6) (⟨143565993341, 500000000000000, by decide⟩, ⟨287131990683, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_98 dhPIt dhUI 96 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_98_17 : InIv (dhPSseg dhL_98 102 6) (⟨4762104943, 500000000000000, by decide⟩, ⟨9524213887, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_98 dhPIt dhUI 102 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_98_18 : InIv (dhPSseg dhL_98 108 4) (⟨-640686309, 200000000000000, by decide⟩, ⟨-400428443, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_98 dhPIt dhUI 108 4 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_98 : List (Nat × (Q × Q)) :=
  [(6, (⟨195121020875517, 1000000000000000, by decide⟩, ⟨97560510439759, 500000000000000, by decide⟩)),
   (6, (⟨-4929995849449, 500000000000000, by decide⟩, ⟨-9859991694897, 1000000000000000, by decide⟩)),
   (6, (⟨-22289625471493, 100000000000000, by decide⟩, ⟨-222896254710929, 1000000000000000, by decide⟩)),
   (6, (⟨-58592399316187, 500000000000000, by decide⟩, ⟨-117184798628373, 1000000000000000, by decide⟩)),
   (6, (⟨23781922109959, 100000000000000, by decide⟩, ⟨237819221103591, 1000000000000000, by decide⟩)),
   (6, (⟨-111459467423429, 1000000000000000, by decide⟩, ⟨-27864866854857, 250000000000000, by decide⟩)),
   (6, (⟨-69118453456219, 1000000000000000, by decide⟩, ⟨-34559226726109, 500000000000000, by decide⟩)),
   (6, (⟨101562753320377, 1000000000000000, by decide⟩, ⟨50781376662189, 500000000000000, by decide⟩)),
   (6, (⟨-8466665378187, 200000000000000, by decide⟩, ⟨-21166663443467, 500000000000000, by decide⟩)),
   (6, (⟨-41394110752719, 1000000000000000, by decide⟩, ⟨-20697055374359, 500000000000000, by decide⟩)),
   (6, (⟨31519599435893, 1000000000000000, by decide⟩, ⟨15759799719947, 500000000000000, by decide⟩)),
   (6, (⟨10762976980451, 1000000000000000, by decide⟩, ⟨2690744246113, 250000000000000, by decide⟩)),
   (6, (⟨-592755160857, 62500000000000, by decide⟩, ⟨-9484082569711, 1000000000000000, by decide⟩)),
   (6, (⟨-210140236361, 1000000000000000, by decide⟩, ⟨-5253505809, 25000000000000, by decide⟩)),
   (6, (⟨256160410373, 250000000000000, by decide⟩, ⟨1024641645493, 1000000000000000, by decide⟩)),
   (6, (⟨2020806367, 10000000000000, by decide⟩, ⟨202080640701, 1000000000000000, by decide⟩)),
   (6, (⟨143565993341, 500000000000000, by decide⟩, ⟨287131990683, 1000000000000000, by decide⟩)),
   (6, (⟨4762104943, 500000000000000, by decide⟩, ⟨9524213887, 1000000000000000, by decide⟩)),
   (4, (⟨-640686309, 200000000000000, by decide⟩, ⟨-400428443, 125000000000000, by decide⟩))]

theorem dhLag_98 : InIv (dhqN 36 dh36 98) (dhTq 98) :=
  dhq_lag 98 dhL_98 dhL_98_eq 112 131 0 ⟨85, 18, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_98 rfl ⟨dhC_98_0, dhC_98_1, dhC_98_2, dhC_98_3, dhC_98_4, dhC_98_5, dhC_98_6, dhC_98_7, dhC_98_8, dhC_98_9, dhC_98_10, dhC_98_11, dhC_98_12, dhC_98_13, dhC_98_14, dhC_98_15, dhC_98_16, dhC_98_17, dhC_98_18, trivial⟩ (by decide +kernel)

def dhL_99 : List (Q × Q) := [(⟨99, 36, by decide⟩, mq 3), (⟨135, 36, by decide⟩, -mq 2), (⟨63, 36, by decide⟩, -mq 2), (⟨171, 36, by decide⟩, invSucc 1), (⟨27, 36, by decide⟩, invSucc 1)]

theorem dhL_99_eq : cosL 36 dh36 99 = dhL_99 := rfl

theorem dhC_99_0 : InIv (dhPSseg dhL_99 0 6) (⟨18328725134807, 100000000000000, by decide⟩, ⟨183287251352071, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_99 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_99_1 : InIv (dhPSseg dhL_99 6 6) (⟨-409394634463, 62500000000000, by decide⟩, ⟨-6550314147407, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_99 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_99_2 : InIv (dhPSseg dhL_99 12 6) (⟨-41838695680949, 200000000000000, by decide⟩, ⟨-26149184800093, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_99 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_99_3 : InIv (dhPSseg dhL_99 18 6) (⟨-115767687741179, 1000000000000000, by decide⟩, ⟨-57883843868589, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_99 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_99_4 : InIv (dhPSseg dhL_99 24 6) (⟨48848936739393, 200000000000000, by decide⟩, ⟨122122341850483, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_99 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_99_5 : InIv (dhPSseg dhL_99 30 6) (⟨-24542253889449, 200000000000000, by decide⟩, ⟨-30677817360811, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_99 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_99_6 : InIv (dhPSseg dhL_99 36 6) (⟨-9351125776919, 125000000000000, by decide⟩, ⟨-74809006211351, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_99 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_99_7 : InIv (dhPSseg dhL_99 42 6) (⟨111651310664611, 1000000000000000, by decide⟩, ⟨27912827667153, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_99 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_99_8 : InIv (dhPSseg dhL_99 48 6) (⟨-46598331223009, 1000000000000000, by decide⟩, ⟨-728098925297, 15625000000000, by decide⟩) :=
  dhSeg_cert dhL_99 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_99_9 : InIv (dhPSseg dhL_99 54 6) (⟨-9387004059847, 200000000000000, by decide⟩, ⟨-23467510147617, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_99 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_99_10 : InIv (dhPSseg dhL_99 60 6) (⟨35978632735093, 1000000000000000, by decide⟩, ⟨17989316369547, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_99 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_99_11 : InIv (dhPSseg dhL_99 66 6) (⟨12850034889673, 1000000000000000, by decide⟩, ⟨6425017446837, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_99 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_99_12 : InIv (dhPSseg dhL_99 72 6) (⟨-227070157483, 20000000000000, by decide⟩, ⟨-11353507870149, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_99 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_99_13 : InIv (dhPSseg dhL_99 78 6) (⟨-2994530987, 200000000000000, by decide⟩, ⟨-7486325467, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_99 dhPIt dhUI 78 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_99_14 : InIv (dhPSseg dhL_99 84 6) (⟨257611624439, 200000000000000, by decide⟩, ⟨322014531549, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_99 dhPIt dhUI 84 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_99_15 : InIv (dhPSseg dhL_99 90 6) (⟨53469058167, 250000000000000, by decide⟩, ⟨213876236669, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_99 dhPIt dhUI 90 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_99_16 : InIv (dhPSseg dhL_99 96 6) (⟨252256777629, 500000000000000, by decide⟩, ⟨504513559259, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_99 dhPIt dhUI 96 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_99_17 : InIv (dhPSseg dhL_99 102 6) (⟨45638413267, 1000000000000000, by decide⟩, ⟨11409604317, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_99 dhPIt dhUI 102 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_99_18 : InIv (dhPSseg dhL_99 108 6) (⟨-3911281437, 250000000000000, by decide⟩, ⟨-15645121747, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_99 dhPIt dhUI 108 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_99_19 : InIv (dhPSseg dhL_99 114 1) (⟨-2001, 1000000000000000, by decide⟩, ⟨2001, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_99 dhPIt dhUI 114 1 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_99 : List (Nat × (Q × Q)) :=
  [(6, (⟨18328725134807, 100000000000000, by decide⟩, ⟨183287251352071, 1000000000000000, by decide⟩)),
   (6, (⟨-409394634463, 62500000000000, by decide⟩, ⟨-6550314147407, 1000000000000000, by decide⟩)),
   (6, (⟨-41838695680949, 200000000000000, by decide⟩, ⟨-26149184800093, 125000000000000, by decide⟩)),
   (6, (⟨-115767687741179, 1000000000000000, by decide⟩, ⟨-57883843868589, 500000000000000, by decide⟩)),
   (6, (⟨48848936739393, 200000000000000, by decide⟩, ⟨122122341850483, 500000000000000, by decide⟩)),
   (6, (⟨-24542253889449, 200000000000000, by decide⟩, ⟨-30677817360811, 250000000000000, by decide⟩)),
   (6, (⟨-9351125776919, 125000000000000, by decide⟩, ⟨-74809006211351, 1000000000000000, by decide⟩)),
   (6, (⟨111651310664611, 1000000000000000, by decide⟩, ⟨27912827667153, 250000000000000, by decide⟩)),
   (6, (⟨-46598331223009, 1000000000000000, by decide⟩, ⟨-728098925297, 15625000000000, by decide⟩)),
   (6, (⟨-9387004059847, 200000000000000, by decide⟩, ⟨-23467510147617, 500000000000000, by decide⟩)),
   (6, (⟨35978632735093, 1000000000000000, by decide⟩, ⟨17989316369547, 500000000000000, by decide⟩)),
   (6, (⟨12850034889673, 1000000000000000, by decide⟩, ⟨6425017446837, 500000000000000, by decide⟩)),
   (6, (⟨-227070157483, 20000000000000, by decide⟩, ⟨-11353507870149, 1000000000000000, by decide⟩)),
   (6, (⟨-2994530987, 200000000000000, by decide⟩, ⟨-7486325467, 500000000000000, by decide⟩)),
   (6, (⟨257611624439, 200000000000000, by decide⟩, ⟨322014531549, 250000000000000, by decide⟩)),
   (6, (⟨53469058167, 250000000000000, by decide⟩, ⟨213876236669, 1000000000000000, by decide⟩)),
   (6, (⟨252256777629, 500000000000000, by decide⟩, ⟨504513559259, 1000000000000000, by decide⟩)),
   (6, (⟨45638413267, 1000000000000000, by decide⟩, ⟨11409604317, 250000000000000, by decide⟩)),
   (6, (⟨-3911281437, 250000000000000, by decide⟩, ⟨-15645121747, 1000000000000000, by decide⟩)),
   (1, (⟨-2001, 1000000000000000, by decide⟩, ⟨2001, 1000000000000000, by decide⟩))]

theorem dhLag_99 : InIv (dhqN 36 dh36 99) (dhTq 99) :=
  dhq_lag 99 dhL_99 dhL_99_eq 115 128 0 ⟨19, 4, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_99 rfl ⟨dhC_99_0, dhC_99_1, dhC_99_2, dhC_99_3, dhC_99_4, dhC_99_5, dhC_99_6, dhC_99_7, dhC_99_8, dhC_99_9, dhC_99_10, dhC_99_11, dhC_99_12, dhC_99_13, dhC_99_14, dhC_99_15, dhC_99_16, dhC_99_17, dhC_99_18, dhC_99_19, trivial⟩ (by decide +kernel)

def dhL_100 : List (Q × Q) := [(⟨100, 36, by decide⟩, mq 3), (⟨136, 36, by decide⟩, -mq 2), (⟨64, 36, by decide⟩, -mq 2), (⟨172, 36, by decide⟩, invSucc 1), (⟨28, 36, by decide⟩, invSucc 1)]

theorem dhL_100_eq : cosL 36 dh36 100 = dhL_100 := rfl

theorem dhC_100_0 : InIv (dhPSseg dhL_100 0 6) (⟨85829656153957, 500000000000000, by decide⟩, ⟨34331862462383, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_100 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_100_1 : InIv (dhPSseg dhL_100 6 6) (⟨-3325993298483, 1000000000000000, by decide⟩, ⟨-1662996647241, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_100 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_100_2 : InIv (dhPSseg dhL_100 12 6) (⟨-19521987922201, 100000000000000, by decide⟩, ⟨-195219879218009, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_100 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_100_3 : InIv (dhPSseg dhL_100 18 6) (⟨-114021442640951, 1000000000000000, by decide⟩, ⟨-2280428852739, 20000000000000, by decide⟩) :=
  dhSeg_cert dhL_100 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_100_4 : InIv (dhPSseg dhL_100 24 6) (⟨125163504246389, 500000000000000, by decide⟩, ⟨250327008496779, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_100 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_100_5 : InIv (dhPSseg dhL_100 30 6) (⟨-26885613549047, 200000000000000, by decide⟩, ⟨-67214033870617, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_100 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_100_6 : InIv (dhPSseg dhL_100 36 6) (⟨-630745640401, 7812500000000, by decide⟩, ⟨-80735441967327, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_100 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_100_7 : InIv (dhPSseg dhL_100 42 6) (⟨12238588641271, 100000000000000, by decide⟩, ⟨122385886416711, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_100 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_100_8 : InIv (dhPSseg dhL_100 48 6) (⟨-12785132590481, 250000000000000, by decide⟩, ⟨-51140530357923, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_100 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_100_9 : InIv (dhPSseg dhL_100 54 6) (⟨-26474900836097, 500000000000000, by decide⟩, ⟨-52949801668193, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_100 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_100_10 : InIv (dhPSseg dhL_100 60 6) (⟨8167816309289, 200000000000000, by decide⟩, ⟨20419540775223, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_100 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_100_11 : InIv (dhPSseg dhL_100 66 6) (⟨3038400443729, 200000000000000, by decide⟩, ⟨7596001111323, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_100 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_100_12 : InIv (dhPSseg dhL_100 72 6) (⟨-269005111173, 20000000000000, by decide⟩, ⟨-13450255554649, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_100 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_100_13 : InIv (dhPSseg dhL_100 78 6) (⟨25405958199, 100000000000000, by decide⟩, ⟨254059585991, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_100 dhPIt dhUI 78 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_100_14 : InIv (dhPSseg dhL_100 84 6) (⟨793380986951, 500000000000000, by decide⟩, ⟨1586761977903, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_100 dhPIt dhUI 84 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_100_15 : InIv (dhPSseg dhL_100 90 6) (⟨103810346383, 500000000000000, by decide⟩, ⟨207620696767, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_100 dhPIt dhUI 90 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_100_16 : InIv (dhPSseg dhL_100 96 6) (⟨810834423973, 1000000000000000, by decide⟩, ⟨405417213987, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_100 dhPIt dhUI 96 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_100_17 : InIv (dhPSseg dhL_100 102 6) (⟨118857045989, 1000000000000000, by decide⟩, ⟨11885704999, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_100 dhPIt dhUI 102 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_100_18 : InIv (dhPSseg dhL_100 108 6) (⟨-393799793, 10000000000000, by decide⟩, ⟨-39379975299, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_100 dhPIt dhUI 108 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_100_19 : InIv (dhPSseg dhL_100 114 4) (⟨-33609871, 250000000000000, by decide⟩, ⟨-134435483, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_100 dhPIt dhUI 114 4 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_100 : List (Nat × (Q × Q)) :=
  [(6, (⟨85829656153957, 500000000000000, by decide⟩, ⟨34331862462383, 200000000000000, by decide⟩)),
   (6, (⟨-3325993298483, 1000000000000000, by decide⟩, ⟨-1662996647241, 500000000000000, by decide⟩)),
   (6, (⟨-19521987922201, 100000000000000, by decide⟩, ⟨-195219879218009, 1000000000000000, by decide⟩)),
   (6, (⟨-114021442640951, 1000000000000000, by decide⟩, ⟨-2280428852739, 20000000000000, by decide⟩)),
   (6, (⟨125163504246389, 500000000000000, by decide⟩, ⟨250327008496779, 1000000000000000, by decide⟩)),
   (6, (⟨-26885613549047, 200000000000000, by decide⟩, ⟨-67214033870617, 500000000000000, by decide⟩)),
   (6, (⟨-630745640401, 7812500000000, by decide⟩, ⟨-80735441967327, 1000000000000000, by decide⟩)),
   (6, (⟨12238588641271, 100000000000000, by decide⟩, ⟨122385886416711, 1000000000000000, by decide⟩)),
   (6, (⟨-12785132590481, 250000000000000, by decide⟩, ⟨-51140530357923, 1000000000000000, by decide⟩)),
   (6, (⟨-26474900836097, 500000000000000, by decide⟩, ⟨-52949801668193, 1000000000000000, by decide⟩)),
   (6, (⟨8167816309289, 200000000000000, by decide⟩, ⟨20419540775223, 500000000000000, by decide⟩)),
   (6, (⟨3038400443729, 200000000000000, by decide⟩, ⟨7596001111323, 500000000000000, by decide⟩)),
   (6, (⟨-269005111173, 20000000000000, by decide⟩, ⟨-13450255554649, 1000000000000000, by decide⟩)),
   (6, (⟨25405958199, 100000000000000, by decide⟩, ⟨254059585991, 1000000000000000, by decide⟩)),
   (6, (⟨793380986951, 500000000000000, by decide⟩, ⟨1586761977903, 1000000000000000, by decide⟩)),
   (6, (⟨103810346383, 500000000000000, by decide⟩, ⟨207620696767, 1000000000000000, by decide⟩)),
   (6, (⟨810834423973, 1000000000000000, by decide⟩, ⟨405417213987, 500000000000000, by decide⟩)),
   (6, (⟨118857045989, 1000000000000000, by decide⟩, ⟨11885704999, 100000000000000, by decide⟩)),
   (6, (⟨-393799793, 10000000000000, by decide⟩, ⟨-39379975299, 1000000000000000, by decide⟩)),
   (4, (⟨-33609871, 250000000000000, by decide⟩, ⟨-134435483, 1000000000000000, by decide⟩))]

theorem dhLag_100 : InIv (dhqN 36 dh36 100) (dhTq 100) :=
  dhq_lag 100 dhL_100 dhL_100_eq 118 125 0 ⟨43, 9, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_100 rfl ⟨dhC_100_0, dhC_100_1, dhC_100_2, dhC_100_3, dhC_100_4, dhC_100_5, dhC_100_6, dhC_100_7, dhC_100_8, dhC_100_9, dhC_100_10, dhC_100_11, dhC_100_12, dhC_100_13, dhC_100_14, dhC_100_15, dhC_100_16, dhC_100_17, dhC_100_18, dhC_100_19, trivial⟩ (by decide +kernel)

def dhL_101 : List (Q × Q) := [(⟨101, 36, by decide⟩, mq 3), (⟨137, 36, by decide⟩, -mq 2), (⟨65, 36, by decide⟩, -mq 2), (⟨173, 36, by decide⟩, invSucc 1), (⟨29, 36, by decide⟩, invSucc 1)]

theorem dhL_101_eq : cosL 36 dh36 101 = dhL_101 := rfl

theorem dhC_101_0 : InIv (dhPSseg dhL_101 0 6) (⟨160345218913769, 1000000000000000, by decide⟩, ⟨16034521891777, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_101 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_101_1 : InIv (dhPSseg dhL_101 6 6) (⟨-38307546389, 200000000000000, by decide⟩, ⟨-23942215993, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_101 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_101_2 : InIv (dhPSseg dhL_101 12 6) (⟨-181129375269657, 1000000000000000, by decide⟩, ⟨-22641171908207, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_101 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_101_3 : InIv (dhPSseg dhL_101 18 6) (⟨-27984327381841, 250000000000000, by decide⟩, ⟨-111937309523363, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_101 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_101_4 : InIv (dhPSseg dhL_101 24 6) (⟨51208113782283, 200000000000000, by decide⟩, ⟨32005071114427, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_101 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_101_5 : InIv (dhPSseg dhL_101 30 6) (⟨-146565679545883, 1000000000000000, by decide⟩, ⟨-73282839770941, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_101 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_101_6 : InIv (dhPSseg dhL_101 36 6) (⟨-10859367166011, 125000000000000, by decide⟩, ⟨-86874937324087, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_101 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_101_7 : InIv (dhPSseg dhL_101 42 6) (⟨13379899723507, 100000000000000, by decide⟩, ⟨133798997239071, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_101 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_101_8 : InIv (dhPSseg dhL_101 48 6) (⟨-55968651441067, 1000000000000000, by decide⟩, ⟨-27984325718533, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_101 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_101_9 : InIv (dhPSseg dhL_101 54 6) (⟨-59457906782103, 1000000000000000, by decide⟩, ⟨-29728953389051, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_101 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_101_10 : InIv (dhPSseg dhL_101 60 6) (⟨11529556554187, 250000000000000, by decide⟩, ⟨46118226220749, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_101 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_101_11 : InIv (dhPSseg dhL_101 66 6) (⟨17803617002171, 1000000000000000, by decide⟩, ⟨4450904251543, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_101 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_101_12 : InIv (dhPSseg dhL_101 72 6) (⟨-15787135401191, 1000000000000000, by decide⟩, ⟨-1578713539719, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_101 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_101_13 : InIv (dhPSseg dhL_101 78 6) (⟨605807577747, 1000000000000000, by decide⟩, ⟨151451895437, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_101 dhPIt dhUI 78 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_101_14 : InIv (dhPSseg dhL_101 84 6) (⟨480552690073, 250000000000000, by decide⟩, ⟨1922210764293, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_101 dhPIt dhUI 84 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_101_15 : InIv (dhPSseg dhL_101 90 6) (⟨178706714421, 1000000000000000, by decide⟩, ⟨89353359211, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_101 dhPIt dhUI 90 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_101_16 : InIv (dhPSseg dhL_101 96 6) (⟨1221318550381, 1000000000000000, by decide⟩, ⟨610659277191, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_101 dhPIt dhUI 96 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_101_17 : InIv (dhPSseg dhL_101 102 6) (⟨241542257473, 1000000000000000, by decide⟩, ⟨120771130737, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_101 dhPIt dhUI 102 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_101_18 : InIv (dhPSseg dhL_101 108 6) (⟨-7714918719, 100000000000000, by decide⟩, ⟨-77149183189, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_101 dhPIt dhUI 108 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_101_19 : InIv (dhPSseg dhL_101 114 6) (⟨-1035590407, 200000000000000, by decide⟩, ⟨-2588974017, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_101 dhPIt dhUI 114 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_101_20 : InIv (dhPSseg dhL_101 120 2) (⟨53138327, 1000000000000000, by decide⟩, ⟨6642791, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_101 dhPIt dhUI 120 2 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_101 : List (Nat × (Q × Q)) :=
  [(6, (⟨160345218913769, 1000000000000000, by decide⟩, ⟨16034521891777, 100000000000000, by decide⟩)),
   (6, (⟨-38307546389, 200000000000000, by decide⟩, ⟨-23942215993, 125000000000000, by decide⟩)),
   (6, (⟨-181129375269657, 1000000000000000, by decide⟩, ⟨-22641171908207, 125000000000000, by decide⟩)),
   (6, (⟨-27984327381841, 250000000000000, by decide⟩, ⟨-111937309523363, 1000000000000000, by decide⟩)),
   (6, (⟨51208113782283, 200000000000000, by decide⟩, ⟨32005071114427, 125000000000000, by decide⟩)),
   (6, (⟨-146565679545883, 1000000000000000, by decide⟩, ⟨-73282839770941, 500000000000000, by decide⟩)),
   (6, (⟨-10859367166011, 125000000000000, by decide⟩, ⟨-86874937324087, 1000000000000000, by decide⟩)),
   (6, (⟨13379899723507, 100000000000000, by decide⟩, ⟨133798997239071, 1000000000000000, by decide⟩)),
   (6, (⟨-55968651441067, 1000000000000000, by decide⟩, ⟨-27984325718533, 500000000000000, by decide⟩)),
   (6, (⟨-59457906782103, 1000000000000000, by decide⟩, ⟨-29728953389051, 500000000000000, by decide⟩)),
   (6, (⟨11529556554187, 250000000000000, by decide⟩, ⟨46118226220749, 1000000000000000, by decide⟩)),
   (6, (⟨17803617002171, 1000000000000000, by decide⟩, ⟨4450904251543, 250000000000000, by decide⟩)),
   (6, (⟨-15787135401191, 1000000000000000, by decide⟩, ⟨-1578713539719, 100000000000000, by decide⟩)),
   (6, (⟨605807577747, 1000000000000000, by decide⟩, ⟨151451895437, 250000000000000, by decide⟩)),
   (6, (⟨480552690073, 250000000000000, by decide⟩, ⟨1922210764293, 1000000000000000, by decide⟩)),
   (6, (⟨178706714421, 1000000000000000, by decide⟩, ⟨89353359211, 500000000000000, by decide⟩)),
   (6, (⟨1221318550381, 1000000000000000, by decide⟩, ⟨610659277191, 500000000000000, by decide⟩)),
   (6, (⟨241542257473, 1000000000000000, by decide⟩, ⟨120771130737, 500000000000000, by decide⟩)),
   (6, (⟨-7714918719, 100000000000000, by decide⟩, ⟨-77149183189, 1000000000000000, by decide⟩)),
   (6, (⟨-1035590407, 200000000000000, by decide⟩, ⟨-2588974017, 500000000000000, by decide⟩)),
   (2, (⟨53138327, 1000000000000000, by decide⟩, ⟨6642791, 125000000000000, by decide⟩))]

theorem dhLag_101 : InIv (dhqN 36 dh36 101) (dhTq 101) :=
  dhq_lag 101 dhL_101 dhL_101_eq 122 121 0 ⟨173, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_101 rfl ⟨dhC_101_0, dhC_101_1, dhC_101_2, dhC_101_3, dhC_101_4, dhC_101_5, dhC_101_6, dhC_101_7, dhC_101_8, dhC_101_9, dhC_101_10, dhC_101_11, dhC_101_12, dhC_101_13, dhC_101_14, dhC_101_15, dhC_101_16, dhC_101_17, dhC_101_18, dhC_101_19, dhC_101_20, trivial⟩ (by decide +kernel)

def dhL_102 : List (Q × Q) := [(⟨102, 36, by decide⟩, mq 3), (⟨138, 36, by decide⟩, -mq 2), (⟨66, 36, by decide⟩, -mq 2), (⟨174, 36, by decide⟩, invSucc 1), (⟨30, 36, by decide⟩, invSucc 1)]

theorem dhL_102_eq : cosL 36 dh36 102 = dhL_102 := rfl

theorem dhC_102_0 : InIv (dhPSseg dhL_102 0 6) (⟨149402197356769, 1000000000000000, by decide⟩, ⟨14940219736077, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_102 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_102_1 : InIv (dhPSseg dhL_102 6 6) (⟨2848543956379, 1000000000000000, by decide⟩, ⟨142427198019, 50000000000000, by decide⟩) :=
  dhSeg_cert dhL_102 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_102_2 : InIv (dhPSseg dhL_102 12 6) (⟨-167031571097787, 1000000000000000, by decide⟩, ⟨-83515785546893, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_102 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_102_3 : InIv (dhPSseg dhL_102 18 6) (⟨-21901306919217, 200000000000000, by decide⟩, ⟨-27376633648021, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_102 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_102_4 : InIv (dhPSseg dhL_102 24 6) (⟨16334983648579, 62500000000000, by decide⟩, ⟨52271947676253, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_102 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_102_5 : InIv (dhPSseg dhL_102 30 6) (⟨-19884990259709, 125000000000000, by decide⟩, ⟨-159079922073671, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_102 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_102_6 : InIv (dhPSseg dhL_102 36 6) (⟨-93203301962221, 1000000000000000, by decide⟩, ⟨-4660165097911, 50000000000000, by decide⟩) :=
  dhSeg_cert dhL_102 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_102_7 : InIv (dhPSseg dhL_102 42 6) (⟨145932239390803, 1000000000000000, by decide⟩, ⟨36483059848701, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_102 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_102_8 : InIv (dhPSseg dhL_102 48 6) (⟨-61091421593821, 1000000000000000, by decide⟩, ⟨-3054571079491, 50000000000000, by decide⟩) :=
  dhSeg_cert dhL_102 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_102_9 : InIv (dhPSseg dhL_102 54 6) (⟨-66478787539469, 1000000000000000, by decide⟩, ⟨-16619696883867, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_102 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_102_10 : InIv (dhPSseg dhL_102 60 6) (⟨10366669418561, 200000000000000, by decide⟩, ⟨25916673548403, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_102 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_102_11 : InIv (dhPSseg dhL_102 66 6) (⟨10349808637529, 500000000000000, by decide⟩, ⟨20699617279059, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_102 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_102_12 : InIv (dhPSseg dhL_102 72 6) (⟨-2297119646969, 125000000000000, by decide⟩, ⟨-18376957171751, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_102 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_102_13 : InIv (dhPSseg dhL_102 78 6) (⟨1049122435671, 1000000000000000, by decide⟩, ⟨131140304959, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_102 dhPIt dhUI 78 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_102_14 : InIv (dhPSseg dhL_102 84 6) (⟨1147931022523, 500000000000000, by decide⟩, ⟨2295862049047, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_102 dhPIt dhUI 84 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_102_15 : InIv (dhPSseg dhL_102 90 6) (⟨61263497531, 500000000000000, by decide⟩, ⟨122526999063, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_102 dhPIt dhUI 90 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_102_16 : InIv (dhPSseg dhL_102 96 6) (⟨1751189892037, 1000000000000000, by decide⟩, ⟨875594948019, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_102 dhPIt dhUI 96 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_102_17 : InIv (dhPSseg dhL_102 102 6) (⟨426056197143, 1000000000000000, by decide⟩, ⟨53257025143, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_102 dhPIt dhUI 102 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_102_18 : InIv (dhPSseg dhL_102 108 6) (⟨-32924625803, 250000000000000, by decide⟩, ⟨-131698499211, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_102 dhPIt dhUI 108 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_102_19 : InIv (dhPSseg dhL_102 114 6) (⟨-203103449, 6250000000000, by decide⟩, ⟨-32496547839, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_102 dhPIt dhUI 114 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_102_20 : InIv (dhPSseg dhL_102 120 5) (⟨754962583, 250000000000000, by decide⟩, ⟨3019854333, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_102 dhPIt dhUI 120 5 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_102 : List (Nat × (Q × Q)) :=
  [(6, (⟨149402197356769, 1000000000000000, by decide⟩, ⟨14940219736077, 100000000000000, by decide⟩)),
   (6, (⟨2848543956379, 1000000000000000, by decide⟩, ⟨142427198019, 50000000000000, by decide⟩)),
   (6, (⟨-167031571097787, 1000000000000000, by decide⟩, ⟨-83515785546893, 500000000000000, by decide⟩)),
   (6, (⟨-21901306919217, 200000000000000, by decide⟩, ⟨-27376633648021, 250000000000000, by decide⟩)),
   (6, (⟨16334983648579, 62500000000000, by decide⟩, ⟨52271947676253, 200000000000000, by decide⟩)),
   (6, (⟨-19884990259709, 125000000000000, by decide⟩, ⟨-159079922073671, 1000000000000000, by decide⟩)),
   (6, (⟨-93203301962221, 1000000000000000, by decide⟩, ⟨-4660165097911, 50000000000000, by decide⟩)),
   (6, (⟨145932239390803, 1000000000000000, by decide⟩, ⟨36483059848701, 250000000000000, by decide⟩)),
   (6, (⟨-61091421593821, 1000000000000000, by decide⟩, ⟨-3054571079491, 50000000000000, by decide⟩)),
   (6, (⟨-66478787539469, 1000000000000000, by decide⟩, ⟨-16619696883867, 250000000000000, by decide⟩)),
   (6, (⟨10366669418561, 200000000000000, by decide⟩, ⟨25916673548403, 500000000000000, by decide⟩)),
   (6, (⟨10349808637529, 500000000000000, by decide⟩, ⟨20699617279059, 1000000000000000, by decide⟩)),
   (6, (⟨-2297119646969, 125000000000000, by decide⟩, ⟨-18376957171751, 1000000000000000, by decide⟩)),
   (6, (⟨1049122435671, 1000000000000000, by decide⟩, ⟨131140304959, 125000000000000, by decide⟩)),
   (6, (⟨1147931022523, 500000000000000, by decide⟩, ⟨2295862049047, 1000000000000000, by decide⟩)),
   (6, (⟨61263497531, 500000000000000, by decide⟩, ⟨122526999063, 1000000000000000, by decide⟩)),
   (6, (⟨1751189892037, 1000000000000000, by decide⟩, ⟨875594948019, 500000000000000, by decide⟩)),
   (6, (⟨426056197143, 1000000000000000, by decide⟩, ⟨53257025143, 125000000000000, by decide⟩)),
   (6, (⟨-32924625803, 250000000000000, by decide⟩, ⟨-131698499211, 1000000000000000, by decide⟩)),
   (6, (⟨-203103449, 6250000000000, by decide⟩, ⟨-32496547839, 1000000000000000, by decide⟩)),
   (5, (⟨754962583, 250000000000000, by decide⟩, ⟨3019854333, 1000000000000000, by decide⟩))]

theorem dhLag_102 : InIv (dhqN 36 dh36 102) (dhTq 102) :=
  dhq_lag 102 dhL_102 dhL_102_eq 125 118 0 ⟨29, 6, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_102 rfl ⟨dhC_102_0, dhC_102_1, dhC_102_2, dhC_102_3, dhC_102_4, dhC_102_5, dhC_102_6, dhC_102_7, dhC_102_8, dhC_102_9, dhC_102_10, dhC_102_11, dhC_102_12, dhC_102_13, dhC_102_14, dhC_102_15, dhC_102_16, dhC_102_17, dhC_102_18, dhC_102_19, dhC_102_20, trivial⟩ (by decide +kernel)

def dhL_103 : List (Q × Q) := [(⟨103, 36, by decide⟩, mq 3), (⟨139, 36, by decide⟩, -mq 2), (⟨67, 36, by decide⟩, -mq 2), (⟨175, 36, by decide⟩, invSucc 1), (⟨31, 36, by decide⟩, invSucc 1)]

theorem dhL_103_eq : cosL 36 dh36 103 = dhL_103 := rfl

theorem dhC_103_0 : InIv (dhPSseg dhL_103 0 6) (⟨34709060069951, 250000000000000, by decide⟩, ⟨27767248056761, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_103 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_103_1 : InIv (dhPSseg dhL_103 6 6) (⟨5789743174667, 1000000000000000, by decide⟩, ⟨1447435794667, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_103 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_103_2 : InIv (dhPSseg dhL_103 12 6) (⟨-153023159359527, 1000000000000000, by decide⟩, ⟨-76511579677763, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_103 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_103_3 : InIv (dhPSseg dhL_103 18 6) (⟨-106720364042787, 1000000000000000, by decide⟩, ⟨-53360182019393, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_103 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_103_4 : InIv (dhPSseg dhL_103 24 6) (⟨266258890314713, 1000000000000000, by decide⟩, ⟨133129445159357, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_103 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_103_5 : InIv (dhPSseg dhL_103 30 6) (⟨-85963306284543, 500000000000000, by decide⟩, ⟨-34385322513017, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_103 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_103_6 : InIv (dhPSseg dhL_103 36 6) (⟨-9969634555031, 100000000000000, by decide⟩, ⟨-99696345546309, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_103 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_103_7 : InIv (dhPSseg dhL_103 42 6) (⟨158805623333139, 1000000000000000, by decide⟩, ⟨7940281166857, 50000000000000, by decide⟩) :=
  dhSeg_cert dhL_103 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_103_8 : InIv (dhPSseg dhL_103 48 6) (⟨-66517567953571, 1000000000000000, by decide⟩, ⟨-6651756794957, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_103 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_103_9 : InIv (dhPSseg dhL_103 54 6) (⟨-74031895854801, 1000000000000000, by decide⟩, ⟨-185079739627, 2500000000000, by decide⟩) :=
  dhSeg_cert dhL_103 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_103_10 : InIv (dhPSseg dhL_103 60 6) (⟨11600344904283, 200000000000000, by decide⟩, ⟨7250215565677, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_103 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_103_11 : InIv (dhPSseg dhL_103 66 6) (⟨23894741072109, 1000000000000000, by decide⟩, ⟨2389474107611, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_103 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_103_12 : InIv (dhPSseg dhL_103 72 6) (⟨-21232530656311, 1000000000000000, by decide⟩, ⟨-2123253065231, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_103 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_103_13 : InIv (dhPSseg dhL_103 78 6) (⟨318571051819, 200000000000000, by decide⟩, ⟨199106907887, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_103 dhPIt dhUI 78 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_103_14 : InIv (dhPSseg dhL_103 84 6) (⟨2709173391841, 1000000000000000, by decide⟩, ⟨1354586697921, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_103 dhPIt dhUI 84 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_103_15 : InIv (dhPSseg dhL_103 90 6) (⟨6894846423, 200000000000000, by decide⟩, ⟨8618559029, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_103 dhPIt dhUI 90 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_103_16 : InIv (dhPSseg dhL_103 96 6) (⟨2415672406497, 1000000000000000, by decide⟩, ⟨1207836205249, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_103 dhPIt dhUI 96 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_103_17 : InIv (dhPSseg dhL_103 102 6) (⟨342380507211, 500000000000000, by decide⟩, ⟨684761018423, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_103 dhPIt dhUI 102 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_103_18 : InIv (dhPSseg dhL_103 108 6) (⟨-5144342029, 25000000000000, by decide⟩, ⟨-205773677159, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_103 dhPIt dhUI 108 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_103_19 : InIv (dhPSseg dhL_103 114 6) (⟨-51290352053, 500000000000000, by decide⟩, ⟨-20516140021, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_103 dhPIt dhUI 114 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_103_20 : InIv (dhPSseg dhL_103 120 6) (⟨169852151, 12500000000000, by decide⟩, ⟨13588176081, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_103 dhPIt dhUI 120 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_103_21 : InIv (dhPSseg dhL_103 126 3) (⟨38675279, 250000000000000, by decide⟩, ⟨154705117, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_103 dhPIt dhUI 126 3 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_103 : List (Nat × (Q × Q)) :=
  [(6, (⟨34709060069951, 250000000000000, by decide⟩, ⟨27767248056761, 200000000000000, by decide⟩)),
   (6, (⟨5789743174667, 1000000000000000, by decide⟩, ⟨1447435794667, 250000000000000, by decide⟩)),
   (6, (⟨-153023159359527, 1000000000000000, by decide⟩, ⟨-76511579677763, 500000000000000, by decide⟩)),
   (6, (⟨-106720364042787, 1000000000000000, by decide⟩, ⟨-53360182019393, 500000000000000, by decide⟩)),
   (6, (⟨266258890314713, 1000000000000000, by decide⟩, ⟨133129445159357, 500000000000000, by decide⟩)),
   (6, (⟨-85963306284543, 500000000000000, by decide⟩, ⟨-34385322513017, 200000000000000, by decide⟩)),
   (6, (⟨-9969634555031, 100000000000000, by decide⟩, ⟨-99696345546309, 1000000000000000, by decide⟩)),
   (6, (⟨158805623333139, 1000000000000000, by decide⟩, ⟨7940281166857, 50000000000000, by decide⟩)),
   (6, (⟨-66517567953571, 1000000000000000, by decide⟩, ⟨-6651756794957, 100000000000000, by decide⟩)),
   (6, (⟨-74031895854801, 1000000000000000, by decide⟩, ⟨-185079739627, 2500000000000, by decide⟩)),
   (6, (⟨11600344904283, 200000000000000, by decide⟩, ⟨7250215565677, 125000000000000, by decide⟩)),
   (6, (⟨23894741072109, 1000000000000000, by decide⟩, ⟨2389474107611, 100000000000000, by decide⟩)),
   (6, (⟨-21232530656311, 1000000000000000, by decide⟩, ⟨-2123253065231, 100000000000000, by decide⟩)),
   (6, (⟨318571051819, 200000000000000, by decide⟩, ⟨199106907887, 125000000000000, by decide⟩)),
   (6, (⟨2709173391841, 1000000000000000, by decide⟩, ⟨1354586697921, 500000000000000, by decide⟩)),
   (6, (⟨6894846423, 200000000000000, by decide⟩, ⟨8618559029, 250000000000000, by decide⟩)),
   (6, (⟨2415672406497, 1000000000000000, by decide⟩, ⟨1207836205249, 500000000000000, by decide⟩)),
   (6, (⟨342380507211, 500000000000000, by decide⟩, ⟨684761018423, 1000000000000000, by decide⟩)),
   (6, (⟨-5144342029, 25000000000000, by decide⟩, ⟨-205773677159, 1000000000000000, by decide⟩)),
   (6, (⟨-51290352053, 500000000000000, by decide⟩, ⟨-20516140021, 200000000000000, by decide⟩)),
   (6, (⟨169852151, 12500000000000, by decide⟩, ⟨13588176081, 1000000000000000, by decide⟩)),
   (3, (⟨38675279, 250000000000000, by decide⟩, ⟨154705117, 1000000000000000, by decide⟩))]

theorem dhLag_103 : InIv (dhqN 36 dh36 103) (dhTq 103) :=
  dhq_lag 103 dhL_103 dhL_103_eq 129 114 0 ⟨175, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_103 rfl ⟨dhC_103_0, dhC_103_1, dhC_103_2, dhC_103_3, dhC_103_4, dhC_103_5, dhC_103_6, dhC_103_7, dhC_103_8, dhC_103_9, dhC_103_10, dhC_103_11, dhC_103_12, dhC_103_13, dhC_103_14, dhC_103_15, dhC_103_16, dhC_103_17, dhC_103_18, dhC_103_19, dhC_103_20, dhC_103_21, trivial⟩ (by decide +kernel)

def dhL_104 : List (Q × Q) := [(⟨104, 36, by decide⟩, mq 3), (⟨140, 36, by decide⟩, -mq 2), (⟨68, 36, by decide⟩, -mq 2), (⟨176, 36, by decide⟩, invSucc 1), (⟨32, 36, by decide⟩, invSucc 1)]

theorem dhL_104_eq : cosL 36 dh36 104 = dhL_104 := rfl

theorem dhC_104_0 : InIv (dhPSseg dhL_104 0 6) (⟨25730215535177, 200000000000000, by decide⟩, ⟨64325538839943, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_104 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_104_1 : InIv (dhPSseg dhL_104 6 6) (⟨8627551331093, 1000000000000000, by decide⟩, ⟨4313775667547, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_104 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_104_2 : InIv (dhPSseg dhL_104 12 6) (⟨-69587272453689, 500000000000000, by decide⟩, ⟨-139174544903377, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_104 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_104_3 : InIv (dhPSseg dhL_104 18 6) (⟨-103570044063139, 1000000000000000, by decide⟩, ⟨-51785022029569, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_104 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_104_4 : InIv (dhPSseg dhL_104 24 6) (⟨67678099537037, 250000000000000, by decide⟩, ⟨270712398152149, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_104 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_104_5 : InIv (dhPSseg dhL_104 30 6) (⟨-92530784124303, 500000000000000, by decide⟩, ⟨-37012313648921, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_104 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_104_6 : InIv (dhPSseg dhL_104 36 6) (⟨-106329877768943, 1000000000000000, by decide⟩, ⟨-53164938882471, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_104 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_104_7 : InIv (dhPSseg dhL_104 42 6) (⟨673350705999, 3906250000000, by decide⟩, ⟨34475556147949, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_104 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_104_8 : InIv (dhPSseg dhL_104 48 6) (⟨-72255817653703, 1000000000000000, by decide⟩, ⟨-36127908824851, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_104 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_104_9 : InIv (dhPSseg dhL_104 54 6) (⟨-16427336727721, 200000000000000, by decide⟩, ⟨-20534170908651, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_104 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_104_10 : InIv (dhPSseg dhL_104 60 6) (⟨64640638849379, 1000000000000000, by decide⟩, ⟨3232031942669, 50000000000000, by decide⟩) :=
  dhSeg_cert dhL_104 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_104_11 : InIv (dhPSseg dhL_104 66 6) (⟨2740372642813, 100000000000000, by decide⟩, ⟨27403726432131, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_104 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_104_12 : InIv (dhPSseg dhL_104 72 6) (⟨-1522916601053, 62500000000000, by decide⟩, ⟨-24366665612847, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_104 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_104_13 : InIv (dhPSseg dhL_104 78 6) (⟨2245857151353, 1000000000000000, by decide⟩, ⟨1122928577677, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_104 dhPIt dhUI 78 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_104_14 : InIv (dhPSseg dhL_104 84 6) (⟨1581801182179, 500000000000000, by decide⟩, ⟨3163602368359, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_104 dhPIt dhUI 84 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_104_15 : InIv (dhPSseg dhL_104 90 6) (⟨-1407169953, 15625000000000, by decide⟩, ⟨-90058872991, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_104 dhPIt dhUI 90 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_104_16 : InIv (dhPSseg dhL_104 96 6) (⟨645998010263, 200000000000000, by decide⟩, ⟨807497513829, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_104 dhPIt dhUI 96 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_104_17 : InIv (dhPSseg dhL_104 102 6) (⟨1030018858733, 1000000000000000, by decide⟩, ⟨515009431367, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_104 dhPIt dhUI 102 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_104_18 : InIv (dhPSseg dhL_104 108 6) (⟨-302120474829, 1000000000000000, by decide⟩, ⟨-75530117707, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_104 dhPIt dhUI 108 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_104_19 : InIv (dhPSseg dhL_104 114 6) (⟨-58980294027, 250000000000000, by decide⟩, ⟨-235921172107, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_104 dhPIt dhUI 114 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_104_20 : InIv (dhPSseg dhL_104 120 6) (⟨24006364483, 1000000000000000, by decide⟩, ⟨6001592121, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_104 dhPIt dhUI 120 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_104_21 : InIv (dhPSseg dhL_104 126 6) (⟨166015853, 1000000000000000, by decide⟩, ⟨83009927, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_104 dhPIt dhUI 126 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_104 : List (Nat × (Q × Q)) :=
  [(6, (⟨25730215535177, 200000000000000, by decide⟩, ⟨64325538839943, 500000000000000, by decide⟩)),
   (6, (⟨8627551331093, 1000000000000000, by decide⟩, ⟨4313775667547, 500000000000000, by decide⟩)),
   (6, (⟨-69587272453689, 500000000000000, by decide⟩, ⟨-139174544903377, 1000000000000000, by decide⟩)),
   (6, (⟨-103570044063139, 1000000000000000, by decide⟩, ⟨-51785022029569, 500000000000000, by decide⟩)),
   (6, (⟨67678099537037, 250000000000000, by decide⟩, ⟨270712398152149, 1000000000000000, by decide⟩)),
   (6, (⟨-92530784124303, 500000000000000, by decide⟩, ⟨-37012313648921, 200000000000000, by decide⟩)),
   (6, (⟨-106329877768943, 1000000000000000, by decide⟩, ⟨-53164938882471, 500000000000000, by decide⟩)),
   (6, (⟨673350705999, 3906250000000, by decide⟩, ⟨34475556147949, 200000000000000, by decide⟩)),
   (6, (⟨-72255817653703, 1000000000000000, by decide⟩, ⟨-36127908824851, 500000000000000, by decide⟩)),
   (6, (⟨-16427336727721, 200000000000000, by decide⟩, ⟨-20534170908651, 250000000000000, by decide⟩)),
   (6, (⟨64640638849379, 1000000000000000, by decide⟩, ⟨3232031942669, 50000000000000, by decide⟩)),
   (6, (⟨2740372642813, 100000000000000, by decide⟩, ⟨27403726432131, 1000000000000000, by decide⟩)),
   (6, (⟨-1522916601053, 62500000000000, by decide⟩, ⟨-24366665612847, 1000000000000000, by decide⟩)),
   (6, (⟨2245857151353, 1000000000000000, by decide⟩, ⟨1122928577677, 500000000000000, by decide⟩)),
   (6, (⟨1581801182179, 500000000000000, by decide⟩, ⟨3163602368359, 1000000000000000, by decide⟩)),
   (6, (⟨-1407169953, 15625000000000, by decide⟩, ⟨-90058872991, 1000000000000000, by decide⟩)),
   (6, (⟨645998010263, 200000000000000, by decide⟩, ⟨807497513829, 250000000000000, by decide⟩)),
   (6, (⟨1030018858733, 1000000000000000, by decide⟩, ⟨515009431367, 500000000000000, by decide⟩)),
   (6, (⟨-302120474829, 1000000000000000, by decide⟩, ⟨-75530117707, 250000000000000, by decide⟩)),
   (6, (⟨-58980294027, 250000000000000, by decide⟩, ⟨-235921172107, 1000000000000000, by decide⟩)),
   (6, (⟨24006364483, 1000000000000000, by decide⟩, ⟨6001592121, 250000000000000, by decide⟩)),
   (6, (⟨166015853, 1000000000000000, by decide⟩, ⟨83009927, 500000000000000, by decide⟩))]

theorem dhLag_104 : InIv (dhqN 36 dh36 104) (dhTq 104) :=
  dhq_lag 104 dhL_104 dhL_104_eq 132 111 0 ⟨44, 9, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_104 rfl ⟨dhC_104_0, dhC_104_1, dhC_104_2, dhC_104_3, dhC_104_4, dhC_104_5, dhC_104_6, dhC_104_7, dhC_104_8, dhC_104_9, dhC_104_10, dhC_104_11, dhC_104_12, dhC_104_13, dhC_104_14, dhC_104_15, dhC_104_16, dhC_104_17, dhC_104_18, dhC_104_19, dhC_104_20, dhC_104_21, trivial⟩ (by decide +kernel)

def dhL_105 : List (Q × Q) := [(⟨105, 36, by decide⟩, mq 3), (⟨141, 36, by decide⟩, -mq 2), (⟨69, 36, by decide⟩, -mq 2), (⟨177, 36, by decide⟩, invSucc 1), (⟨33, 36, by decide⟩, invSucc 1)]

theorem dhL_105_eq : cosL 36 dh36 105 = dhL_105 := rfl

theorem dhC_105_0 : InIv (dhPSseg dhL_105 0 6) (⟨118850439538021, 1000000000000000, by decide⟩, ⟨59425219771011, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_105_1 : InIv (dhPSseg dhL_105 6 6) (⟨1419682479229, 125000000000000, by decide⟩, ⟨11357459837833, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_105_2 : InIv (dhPSseg dhL_105 12 6) (⟨-12554367219769, 100000000000000, by decide⟩, ⟨-125543672193689, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_105_3 : InIv (dhPSseg dhL_105 18 6) (⟨-100046820852811, 1000000000000000, by decide⟩, ⟨-10004682084881, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_105_4 : InIv (dhPSseg dhL_105 24 6) (⟨68673658825489, 250000000000000, by decide⟩, ⟨274694635305957, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_105_5 : InIv (dhPSseg dhL_105 30 6) (⟨-99220303172359, 500000000000000, by decide⟩, ⟨-198440606340717, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_105_6 : InIv (dhPSseg dhL_105 36 6) (⟨-7067481768419, 62500000000000, by decide⟩, ⟨-113079708290703, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_105_7 : InIv (dhPSseg dhL_105 42 6) (⟨46647221879989, 250000000000000, by decide⟩, ⟨186588887523957, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_105_8 : InIv (dhPSseg dhL_105 48 6) (⟨-15661121411191, 200000000000000, by decide⟩, ⟨-39152803525977, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_105_9 : InIv (dhPSseg dhL_105 54 6) (⟨-22703150700347, 250000000000000, by decide⟩, ⟨-90812602797387, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_105_10 : InIv (dhPSseg dhL_105 60 6) (⟨71767370423497, 1000000000000000, by decide⟩, ⟨35883685213749, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_105_11 : InIv (dhPSseg dhL_105 66 6) (⟨1249652455117, 40000000000000, by decide⟩, ⟨15620655690963, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_105_12 : InIv (dhPSseg dhL_105 72 6) (⟨-27792171831341, 1000000000000000, by decide⟩, ⟨-1389608591367, 50000000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_105_13 : InIv (dhPSseg dhL_105 78 6) (⟨1508489607889, 500000000000000, by decide⟩, ⟨3016979219779, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 78 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_105_14 : InIv (dhPSseg dhL_105 84 6) (⟨146424261051, 40000000000000, by decide⟩, ⟨915151632569, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 84 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_105_15 : InIv (dhPSseg dhL_105 90 6) (⟨-255679634829, 1000000000000000, by decide⟩, ⟨-63919907707, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 90 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_105_16 : InIv (dhPSseg dhL_105 96 6) (⟨4209366784047, 1000000000000000, by decide⟩, ⟨263085424253, 62500000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 96 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_105_17 : InIv (dhPSseg dhL_105 102 6) (⟨1474191879499, 1000000000000000, by decide⟩, ⟨2948383767, 2000000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 102 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_105_18 : InIv (dhPSseg dhL_105 108 6) (⟨-84696927603, 200000000000000, by decide⟩, ⟨-211742317007, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 108 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_105_19 : InIv (dhPSseg dhL_105 114 6) (⟨-226504367561, 500000000000000, by decide⟩, ⟨-453008731121, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 114 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_105_20 : InIv (dhPSseg dhL_105 120 6) (⟨11072962337, 500000000000000, by decide⟩, ⟨885837147, 40000000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 120 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_105_21 : InIv (dhPSseg dhL_105 126 6) (⟨-530576883, 250000000000000, by decide⟩, ⟨-2122303531, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 126 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_105_22 : InIv (dhPSseg dhL_105 132 4) (⟨-9993303, 12500000000000, by decide⟩, ⟨-799460239, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_105 dhPIt dhUI 132 4 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_105 : List (Nat × (Q × Q)) :=
  [(6, (⟨118850439538021, 1000000000000000, by decide⟩, ⟨59425219771011, 500000000000000, by decide⟩)),
   (6, (⟨1419682479229, 125000000000000, by decide⟩, ⟨11357459837833, 1000000000000000, by decide⟩)),
   (6, (⟨-12554367219769, 100000000000000, by decide⟩, ⟨-125543672193689, 1000000000000000, by decide⟩)),
   (6, (⟨-100046820852811, 1000000000000000, by decide⟩, ⟨-10004682084881, 100000000000000, by decide⟩)),
   (6, (⟨68673658825489, 250000000000000, by decide⟩, ⟨274694635305957, 1000000000000000, by decide⟩)),
   (6, (⟨-99220303172359, 500000000000000, by decide⟩, ⟨-198440606340717, 1000000000000000, by decide⟩)),
   (6, (⟨-7067481768419, 62500000000000, by decide⟩, ⟨-113079708290703, 1000000000000000, by decide⟩)),
   (6, (⟨46647221879989, 250000000000000, by decide⟩, ⟨186588887523957, 1000000000000000, by decide⟩)),
   (6, (⟨-15661121411191, 200000000000000, by decide⟩, ⟨-39152803525977, 500000000000000, by decide⟩)),
   (6, (⟨-22703150700347, 250000000000000, by decide⟩, ⟨-90812602797387, 1000000000000000, by decide⟩)),
   (6, (⟨71767370423497, 1000000000000000, by decide⟩, ⟨35883685213749, 500000000000000, by decide⟩)),
   (6, (⟨1249652455117, 40000000000000, by decide⟩, ⟨15620655690963, 500000000000000, by decide⟩)),
   (6, (⟨-27792171831341, 1000000000000000, by decide⟩, ⟨-1389608591367, 50000000000000, by decide⟩)),
   (6, (⟨1508489607889, 500000000000000, by decide⟩, ⟨3016979219779, 1000000000000000, by decide⟩)),
   (6, (⟨146424261051, 40000000000000, by decide⟩, ⟨915151632569, 250000000000000, by decide⟩)),
   (6, (⟨-255679634829, 1000000000000000, by decide⟩, ⟨-63919907707, 250000000000000, by decide⟩)),
   (6, (⟨4209366784047, 1000000000000000, by decide⟩, ⟨263085424253, 62500000000000, by decide⟩)),
   (6, (⟨1474191879499, 1000000000000000, by decide⟩, ⟨2948383767, 2000000000000, by decide⟩)),
   (6, (⟨-84696927603, 200000000000000, by decide⟩, ⟨-211742317007, 500000000000000, by decide⟩)),
   (6, (⟨-226504367561, 500000000000000, by decide⟩, ⟨-453008731121, 1000000000000000, by decide⟩)),
   (6, (⟨11072962337, 500000000000000, by decide⟩, ⟨885837147, 40000000000000, by decide⟩)),
   (6, (⟨-530576883, 250000000000000, by decide⟩, ⟨-2122303531, 1000000000000000, by decide⟩)),
   (4, (⟨-9993303, 12500000000000, by decide⟩, ⟨-799460239, 1000000000000000, by decide⟩))]

theorem dhLag_105 : InIv (dhqN 36 dh36 105) (dhTq 105) :=
  dhq_lag 105 dhL_105 dhL_105_eq 136 107 0 ⟨59, 12, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_105 rfl ⟨dhC_105_0, dhC_105_1, dhC_105_2, dhC_105_3, dhC_105_4, dhC_105_5, dhC_105_6, dhC_105_7, dhC_105_8, dhC_105_9, dhC_105_10, dhC_105_11, dhC_105_12, dhC_105_13, dhC_105_14, dhC_105_15, dhC_105_16, dhC_105_17, dhC_105_18, dhC_105_19, dhC_105_20, dhC_105_21, dhC_105_22, trivial⟩ (by decide +kernel)

def dhL_106 : List (Q × Q) := [(⟨106, 36, by decide⟩, mq 3), (⟨142, 36, by decide⟩, -mq 2), (⟨70, 36, by decide⟩, -mq 2), (⟨178, 36, by decide⟩, invSucc 1), (⟨34, 36, by decide⟩, invSucc 1)]

theorem dhL_106_eq : cosL 36 dh36 106 = dhL_106 := rfl

theorem dhC_106_0 : InIv (dhPSseg dhL_106 0 6) (⟨109438055859223, 1000000000000000, by decide⟩, ⟨13679756982903, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_1 : InIv (dhPSseg dhL_106 6 6) (⟨13974960091061, 1000000000000000, by decide⟩, ⟨6987480047531, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_2 : InIv (dhPSseg dhL_106 12 6) (⟨-2243208725381, 20000000000000, by decide⟩, ⟨-112160436265049, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_3 : InIv (dhPSseg dhL_106 18 6) (⟨-3845677624299, 40000000000000, by decide⟩, ⟨-48070970301737, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_4 : InIv (dhPSseg dhL_106 24 6) (⟨11127199008021, 40000000000000, by decide⟩, ⟨139089987602263, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_5 : InIv (dhPSseg dhL_106 30 6) (⟨-13251221505369, 62500000000000, by decide⟩, ⟨-212019544081903, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_6 : InIv (dhPSseg dhL_106 36 6) (⟨-5996082340209, 50000000000000, by decide⟩, ⟨-119921646800179, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_7 : InIv (dhPSseg dhL_106 42 6) (⟨201379053036627, 1000000000000000, by decide⟩, ⟨50344763260157, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_8 : InIv (dhPSseg dhL_106 48 6) (⟨-21154129139877, 250000000000000, by decide⟩, ⟨-84616516555507, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_9 : InIv (dhPSseg dhL_106 54 6) (⟨-100079105253659, 1000000000000000, by decide⟩, ⟨-50039552624829, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_10 : InIv (dhPSseg dhL_106 60 6) (⟨79399199590571, 1000000000000000, by decide⟩, ⟨19849799898643, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_11 : InIv (dhPSseg dhL_106 66 6) (⟨35422233956301, 1000000000000000, by decide⟩, ⟨17711116980151, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_12 : InIv (dhPSseg dhL_106 72 6) (⟨-31521859073769, 1000000000000000, by decide⟩, ⟨-3940232383721, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_13 : InIv (dhPSseg dhL_106 78 6) (⟨3915072555703, 1000000000000000, by decide⟩, ⟨489384069963, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 78 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_14 : InIv (dhPSseg dhL_106 84 6) (⟨525205430159, 125000000000000, by decide⟩, ⟨4201643445273, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 84 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_15 : InIv (dhPSseg dhL_106 90 6) (⟨-46699534397, 100000000000000, by decide⟩, ⟨-466995339969, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 90 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_16 : InIv (dhPSseg dhL_106 96 6) (⟨671128320281, 125000000000000, by decide⟩, ⟨5369026566249, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 96 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_17 : InIv (dhPSseg dhL_106 102 6) (⟨1014821113071, 500000000000000, by decide⟩, ⟨2029642230143, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 102 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_18 : InIv (dhPSseg dhL_106 108 6) (⟨-572611924511, 1000000000000000, by decide⟩, ⟨-57261192051, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 108 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_19 : InIv (dhPSseg dhL_106 114 6) (⟨-30973365937, 40000000000000, by decide⟩, ⟨-96791768053, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 114 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_20 : InIv (dhPSseg dhL_106 120 6) (⟨-4125531661, 1000000000000000, by decide⟩, ⟨-206276383, 50000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 120 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_21 : InIv (dhPSseg dhL_106 126 6) (⟨-4138116581, 1000000000000000, by decide⟩, ⟨-206905629, 50000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 126 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_22 : InIv (dhPSseg dhL_106 132 6) (⟨-11626310379, 1000000000000000, by decide⟩, ⟨-5813153189, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 132 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_106_23 : InIv (dhPSseg dhL_106 138 2) (⟨-5430407, 50000000000000, by decide⟩, ⟨-108604139, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_106 dhPIt dhUI 138 2 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_106 : List (Nat × (Q × Q)) :=
  [(6, (⟨109438055859223, 1000000000000000, by decide⟩, ⟨13679756982903, 125000000000000, by decide⟩)),
   (6, (⟨13974960091061, 1000000000000000, by decide⟩, ⟨6987480047531, 500000000000000, by decide⟩)),
   (6, (⟨-2243208725381, 20000000000000, by decide⟩, ⟨-112160436265049, 1000000000000000, by decide⟩)),
   (6, (⟨-3845677624299, 40000000000000, by decide⟩, ⟨-48070970301737, 500000000000000, by decide⟩)),
   (6, (⟨11127199008021, 40000000000000, by decide⟩, ⟨139089987602263, 500000000000000, by decide⟩)),
   (6, (⟨-13251221505369, 62500000000000, by decide⟩, ⟨-212019544081903, 1000000000000000, by decide⟩)),
   (6, (⟨-5996082340209, 50000000000000, by decide⟩, ⟨-119921646800179, 1000000000000000, by decide⟩)),
   (6, (⟨201379053036627, 1000000000000000, by decide⟩, ⟨50344763260157, 250000000000000, by decide⟩)),
   (6, (⟨-21154129139877, 250000000000000, by decide⟩, ⟨-84616516555507, 1000000000000000, by decide⟩)),
   (6, (⟨-100079105253659, 1000000000000000, by decide⟩, ⟨-50039552624829, 500000000000000, by decide⟩)),
   (6, (⟨79399199590571, 1000000000000000, by decide⟩, ⟨19849799898643, 250000000000000, by decide⟩)),
   (6, (⟨35422233956301, 1000000000000000, by decide⟩, ⟨17711116980151, 500000000000000, by decide⟩)),
   (6, (⟨-31521859073769, 1000000000000000, by decide⟩, ⟨-3940232383721, 125000000000000, by decide⟩)),
   (6, (⟨3915072555703, 1000000000000000, by decide⟩, ⟨489384069963, 125000000000000, by decide⟩)),
   (6, (⟨525205430159, 125000000000000, by decide⟩, ⟨4201643445273, 1000000000000000, by decide⟩)),
   (6, (⟨-46699534397, 100000000000000, by decide⟩, ⟨-466995339969, 1000000000000000, by decide⟩)),
   (6, (⟨671128320281, 125000000000000, by decide⟩, ⟨5369026566249, 1000000000000000, by decide⟩)),
   (6, (⟨1014821113071, 500000000000000, by decide⟩, ⟨2029642230143, 1000000000000000, by decide⟩)),
   (6, (⟨-572611924511, 1000000000000000, by decide⟩, ⟨-57261192051, 100000000000000, by decide⟩)),
   (6, (⟨-30973365937, 40000000000000, by decide⟩, ⟨-96791768053, 125000000000000, by decide⟩)),
   (6, (⟨-4125531661, 1000000000000000, by decide⟩, ⟨-206276383, 50000000000000, by decide⟩)),
   (6, (⟨-4138116581, 1000000000000000, by decide⟩, ⟨-206905629, 50000000000000, by decide⟩)),
   (6, (⟨-11626310379, 1000000000000000, by decide⟩, ⟨-5813153189, 500000000000000, by decide⟩)),
   (2, (⟨-5430407, 50000000000000, by decide⟩, ⟨-108604139, 1000000000000000, by decide⟩))]

theorem dhLag_106 : InIv (dhqN 36 dh36 106) (dhTq 106) :=
  dhq_lag 106 dhL_106 dhL_106_eq 140 103 0 ⟨89, 18, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_106 rfl ⟨dhC_106_0, dhC_106_1, dhC_106_2, dhC_106_3, dhC_106_4, dhC_106_5, dhC_106_6, dhC_106_7, dhC_106_8, dhC_106_9, dhC_106_10, dhC_106_11, dhC_106_12, dhC_106_13, dhC_106_14, dhC_106_15, dhC_106_16, dhC_106_17, dhC_106_18, dhC_106_19, dhC_106_20, dhC_106_21, dhC_106_22, dhC_106_23, trivial⟩ (by decide +kernel)

def dhL_107 : List (Q × Q) := [(⟨107, 36, by decide⟩, mq 3), (⟨143, 36, by decide⟩, -mq 2), (⟨71, 36, by decide⟩, -mq 2), (⟨179, 36, by decide⟩, invSucc 1), (⟨35, 36, by decide⟩, invSucc 1)]

theorem dhL_107_eq : cosL 36 dh36 107 = dhL_107 := rfl

theorem dhC_107_0 : InIv (dhPSseg dhL_107 0 6) (⟨40167062653, 400000000000, by decide⟩, ⟨100417656636501, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_1 : InIv (dhPSseg dhL_107 6 6) (⟨16471557790981, 1000000000000000, by decide⟩, ⟨8235778897491, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_2 : InIv (dhPSseg dhL_107 12 6) (⟨-3095203306289, 31250000000000, by decide⟩, ⟨-99046505797247, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_3 : InIv (dhPSseg dhL_107 18 6) (⟨-11483675680687, 125000000000000, by decide⟩, ⟨-18373881088299, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_4 : InIv (dhPSseg dhL_107 24 6) (⟨140571395634121, 500000000000000, by decide⟩, ⟨281142791272243, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_5 : InIv (dhPSseg dhL_107 30 6) (⟨-225754198700647, 1000000000000000, by decide⟩, ⟨-112877099348323, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_6 : InIv (dhPSseg dhL_107 36 6) (⟨-25366300594791, 200000000000000, by decide⟩, ⟨-63415751484977, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_7 : InIv (dhPSseg dhL_107 42 6) (⟨21668840152807, 100000000000000, by decide⟩, ⟨216688401532071, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_8 : InIv (dhPSseg dhL_107 48 6) (⟨-91155085520127, 1000000000000000, by decide⟩, ⟨-45577542758063, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_9 : InIv (dhPSseg dhL_107 54 6) (⟨-4398225716237, 40000000000000, by decide⟩, ⟨-27488910725481, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_10 : InIv (dhPSseg dhL_107 60 6) (⟨437767033487, 5000000000000, by decide⟩, ⟨87553406701401, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_11 : InIv (dhPSseg dhL_107 66 6) (⟨39961232198061, 1000000000000000, by decide⟩, ⟨19980616101031, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_12 : InIv (dhPSseg dhL_107 72 6) (⟨-3556853711811, 100000000000000, by decide⟩, ⟨-35568537114109, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_13 : InIv (dhPSseg dhL_107 78 6) (⟨4948988274463, 1000000000000000, by decide⟩, ⟨77327941851, 15625000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 78 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_14 : InIv (dhPSseg dhL_107 84 6) (⟨1197042668257, 250000000000000, by decide⟩, ⟨4788170677029, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 84 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_15 : InIv (dhPSseg dhL_107 90 6) (⟨-728613306987, 1000000000000000, by decide⟩, ⟨-364306651493, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 90 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_16 : InIv (dhPSseg dhL_107 96 6) (⟨6724193343473, 1000000000000000, by decide⟩, ⟨3362096673737, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 96 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_17 : InIv (dhPSseg dhL_107 102 6) (⟨1354366024043, 500000000000000, by decide⟩, ⟨2708732052087, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 102 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_18 : InIv (dhPSseg dhL_107 108 6) (⟨-752248088113, 1000000000000000, by decide⟩, ⟨-47015505257, 62500000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 108 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_19 : InIv (dhPSseg dhL_107 114 6) (⟨-305097045823, 250000000000000, by decide⟩, ⟨-1220388179291, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 114 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_20 : InIv (dhPSseg dhL_107 120 6) (⟨-33470194419, 500000000000000, by decide⟩, ⟨-66940384837, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 120 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_21 : InIv (dhPSseg dhL_107 126 6) (⟨-2997579619, 1000000000000000, by decide⟩, ⟨-1498787809, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 126 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_22 : InIv (dhPSseg dhL_107 132 6) (⟨-20354822239, 500000000000000, by decide⟩, ⟨-40709640477, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 132 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_107_23 : InIv (dhPSseg dhL_107 138 6) (⟨-4371095833, 1000000000000000, by decide⟩, ⟨-546386479, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_107 dhPIt dhUI 138 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_107 : List (Nat × (Q × Q)) :=
  [(6, (⟨40167062653, 400000000000, by decide⟩, ⟨100417656636501, 1000000000000000, by decide⟩)),
   (6, (⟨16471557790981, 1000000000000000, by decide⟩, ⟨8235778897491, 500000000000000, by decide⟩)),
   (6, (⟨-3095203306289, 31250000000000, by decide⟩, ⟨-99046505797247, 1000000000000000, by decide⟩)),
   (6, (⟨-11483675680687, 125000000000000, by decide⟩, ⟨-18373881088299, 200000000000000, by decide⟩)),
   (6, (⟨140571395634121, 500000000000000, by decide⟩, ⟨281142791272243, 1000000000000000, by decide⟩)),
   (6, (⟨-225754198700647, 1000000000000000, by decide⟩, ⟨-112877099348323, 500000000000000, by decide⟩)),
   (6, (⟨-25366300594791, 200000000000000, by decide⟩, ⟨-63415751484977, 500000000000000, by decide⟩)),
   (6, (⟨21668840152807, 100000000000000, by decide⟩, ⟨216688401532071, 1000000000000000, by decide⟩)),
   (6, (⟨-91155085520127, 1000000000000000, by decide⟩, ⟨-45577542758063, 500000000000000, by decide⟩)),
   (6, (⟨-4398225716237, 40000000000000, by decide⟩, ⟨-27488910725481, 250000000000000, by decide⟩)),
   (6, (⟨437767033487, 5000000000000, by decide⟩, ⟨87553406701401, 1000000000000000, by decide⟩)),
   (6, (⟨39961232198061, 1000000000000000, by decide⟩, ⟨19980616101031, 500000000000000, by decide⟩)),
   (6, (⟨-3556853711811, 100000000000000, by decide⟩, ⟨-35568537114109, 1000000000000000, by decide⟩)),
   (6, (⟨4948988274463, 1000000000000000, by decide⟩, ⟨77327941851, 15625000000000, by decide⟩)),
   (6, (⟨1197042668257, 250000000000000, by decide⟩, ⟨4788170677029, 1000000000000000, by decide⟩)),
   (6, (⟨-728613306987, 1000000000000000, by decide⟩, ⟨-364306651493, 500000000000000, by decide⟩)),
   (6, (⟨6724193343473, 1000000000000000, by decide⟩, ⟨3362096673737, 500000000000000, by decide⟩)),
   (6, (⟨1354366024043, 500000000000000, by decide⟩, ⟨2708732052087, 1000000000000000, by decide⟩)),
   (6, (⟨-752248088113, 1000000000000000, by decide⟩, ⟨-47015505257, 62500000000000, by decide⟩)),
   (6, (⟨-305097045823, 250000000000000, by decide⟩, ⟨-1220388179291, 1000000000000000, by decide⟩)),
   (6, (⟨-33470194419, 500000000000000, by decide⟩, ⟨-66940384837, 1000000000000000, by decide⟩)),
   (6, (⟨-2997579619, 1000000000000000, by decide⟩, ⟨-1498787809, 500000000000000, by decide⟩)),
   (6, (⟨-20354822239, 500000000000000, by decide⟩, ⟨-40709640477, 1000000000000000, by decide⟩)),
   (6, (⟨-4371095833, 1000000000000000, by decide⟩, ⟨-546386479, 125000000000000, by decide⟩))]

theorem dhLag_107 : InIv (dhqN 36 dh36 107) (dhTq 107) :=
  dhq_lag 107 dhL_107 dhL_107_eq 144 99 0 ⟨179, 36, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_107 rfl ⟨dhC_107_0, dhC_107_1, dhC_107_2, dhC_107_3, dhC_107_4, dhC_107_5, dhC_107_6, dhC_107_7, dhC_107_8, dhC_107_9, dhC_107_10, dhC_107_11, dhC_107_12, dhC_107_13, dhC_107_14, dhC_107_15, dhC_107_16, dhC_107_17, dhC_107_18, dhC_107_19, dhC_107_20, dhC_107_21, dhC_107_22, dhC_107_23, trivial⟩ (by decide +kernel)

def dhL_108 : List (Q × Q) := [(⟨108, 36, by decide⟩, mq 3), (⟨144, 36, by decide⟩, -mq 2), (⟨72, 36, by decide⟩, -mq 2), (⟨180, 36, by decide⟩, invSucc 1), (⟨36, 36, by decide⟩, invSucc 1)]

theorem dhL_108_eq : cosL 36 dh36 108 = dhL_108 := rfl

theorem dhC_108_0 : InIv (dhPSseg dhL_108 0 6) (⟨91792971850863, 1000000000000000, by decide⟩, ⟨5737060740929, 62500000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 0 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_1 : InIv (dhPSseg dhL_108 6 6) (⟨18820076569411, 1000000000000000, by decide⟩, ⟨4705019143353, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 6 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_2 : InIv (dhPSseg dhL_108 12 6) (⟨-21555887100707, 250000000000000, by decide⟩, ⟨-86223548398827, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 12 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_3 : InIv (dhPSseg dhL_108 18 6) (⟨-4366709373257, 50000000000000, by decide⟩, ⟨-87334187461139, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 18 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_4 : InIv (dhPSseg dhL_108 24 6) (⟨141778728464747, 500000000000000, by decide⟩, ⟨56711491386699, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 24 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_5 : InIv (dhPSseg dhL_108 30 6) (⟨-23960038741743, 100000000000000, by decide⟩, ⟨-239600387413429, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 30 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_6 : InIv (dhPSseg dhL_108 36 6) (⟨-133785086480617, 1000000000000000, by decide⟩, ⟨-16723135809577, 125000000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 36 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_7 : InIv (dhPSseg dhL_108 42 6) (⟨232457057236601, 1000000000000000, by decide⟩, ⟨116228528620301, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 42 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_8 : InIv (dhPSseg dhL_108 48 6) (⟨-97910382572807, 1000000000000000, by decide⟩, ⟨-48955191284403, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 48 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_9 : InIv (dhPSseg dhL_108 54 6) (⟨-30115416917173, 250000000000000, by decide⟩, ⟨-120461667664691, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 54 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_10 : InIv (dhPSseg dhL_108 60 6) (⟨48123636045393, 500000000000000, by decide⟩, ⟨96247272094787, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 60 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_11 : InIv (dhPSseg dhL_108 66 6) (⟨44873044138011, 1000000000000000, by decide⟩, ⟨11218261035503, 250000000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 66 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_12 : InIv (dhPSseg dhL_108 72 6) (⟨-39945015738343, 1000000000000000, by decide⟩, ⟨-19972507867171, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 72 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_13 : InIv (dhPSseg dhL_108 78 6) (⟨6127577475391, 1000000000000000, by decide⟩, ⟨191486796231, 31250000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 78 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_14 : InIv (dhPSseg dhL_108 84 6) (⟨2710822892611, 500000000000000, by decide⟩, ⟨5421645789223, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 84 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_15 : InIv (dhPSseg dhL_108 90 6) (⟨-261285206613, 250000000000000, by decide⟩, ⟨-1045140822451, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 90 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_16 : InIv (dhPSseg dhL_108 96 6) (⟨8290091085277, 1000000000000000, by decide⟩, ⟨4145045544639, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 96 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_17 : InIv (dhPSseg dhL_108 102 6) (⟨3523823494753, 1000000000000000, by decide⟩, ⟨1761911749377, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 102 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_18 : InIv (dhPSseg dhL_108 108 6) (⟨-193027776523, 200000000000000, by decide⟩, ⟨-482569439307, 500000000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 108 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_19 : InIv (dhPSseg dhL_108 114 6) (⟨-1811661607, 1000000000000, by decide⟩, ⟨-1811661602999, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 114 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_20 : InIv (dhPSseg dhL_108 120 6) (⟨-178431031171, 1000000000000000, by decide⟩, ⟨-17843102717, 100000000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 120 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_21 : InIv (dhPSseg dhL_108 126 6) (⟨418313503, 100000000000000, by decide⟩, ⟨4183139031, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 126 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_22 : InIv (dhPSseg dhL_108 132 6) (⟨-23017815879, 250000000000000, by decide⟩, ⟨-18414251903, 200000000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 132 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_23 : InIv (dhPSseg dhL_108 138 6) (⟨-15407366097, 1000000000000000, by decide⟩, ⟨-962960131, 62500000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 138 6 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

theorem dhC_108_24 : InIv (dhPSseg dhL_108 144 4) (⟨30365031, 62500000000000, by decide⟩, ⟨485844497, 1000000000000000, by decide⟩) :=
  dhSeg_cert dhL_108 dhPIt dhUI 144 4 (fun k _ h2 => dhShared k (Nat.lt_of_lt_of_le h2 (by decide))) (by decide +kernel)

def dhCS_108 : List (Nat × (Q × Q)) :=
  [(6, (⟨91792971850863, 1000000000000000, by decide⟩, ⟨5737060740929, 62500000000000, by decide⟩)),
   (6, (⟨18820076569411, 1000000000000000, by decide⟩, ⟨4705019143353, 250000000000000, by decide⟩)),
   (6, (⟨-21555887100707, 250000000000000, by decide⟩, ⟨-86223548398827, 1000000000000000, by decide⟩)),
   (6, (⟨-4366709373257, 50000000000000, by decide⟩, ⟨-87334187461139, 1000000000000000, by decide⟩)),
   (6, (⟨141778728464747, 500000000000000, by decide⟩, ⟨56711491386699, 200000000000000, by decide⟩)),
   (6, (⟨-23960038741743, 100000000000000, by decide⟩, ⟨-239600387413429, 1000000000000000, by decide⟩)),
   (6, (⟨-133785086480617, 1000000000000000, by decide⟩, ⟨-16723135809577, 125000000000000, by decide⟩)),
   (6, (⟨232457057236601, 1000000000000000, by decide⟩, ⟨116228528620301, 500000000000000, by decide⟩)),
   (6, (⟨-97910382572807, 1000000000000000, by decide⟩, ⟨-48955191284403, 500000000000000, by decide⟩)),
   (6, (⟨-30115416917173, 250000000000000, by decide⟩, ⟨-120461667664691, 1000000000000000, by decide⟩)),
   (6, (⟨48123636045393, 500000000000000, by decide⟩, ⟨96247272094787, 1000000000000000, by decide⟩)),
   (6, (⟨44873044138011, 1000000000000000, by decide⟩, ⟨11218261035503, 250000000000000, by decide⟩)),
   (6, (⟨-39945015738343, 1000000000000000, by decide⟩, ⟨-19972507867171, 500000000000000, by decide⟩)),
   (6, (⟨6127577475391, 1000000000000000, by decide⟩, ⟨191486796231, 31250000000000, by decide⟩)),
   (6, (⟨2710822892611, 500000000000000, by decide⟩, ⟨5421645789223, 1000000000000000, by decide⟩)),
   (6, (⟨-261285206613, 250000000000000, by decide⟩, ⟨-1045140822451, 1000000000000000, by decide⟩)),
   (6, (⟨8290091085277, 1000000000000000, by decide⟩, ⟨4145045544639, 500000000000000, by decide⟩)),
   (6, (⟨3523823494753, 1000000000000000, by decide⟩, ⟨1761911749377, 500000000000000, by decide⟩)),
   (6, (⟨-193027776523, 200000000000000, by decide⟩, ⟨-482569439307, 500000000000000, by decide⟩)),
   (6, (⟨-1811661607, 1000000000000, by decide⟩, ⟨-1811661602999, 1000000000000000, by decide⟩)),
   (6, (⟨-178431031171, 1000000000000000, by decide⟩, ⟨-17843102717, 100000000000000, by decide⟩)),
   (6, (⟨418313503, 100000000000000, by decide⟩, ⟨4183139031, 1000000000000000, by decide⟩)),
   (6, (⟨-23017815879, 250000000000000, by decide⟩, ⟨-18414251903, 200000000000000, by decide⟩)),
   (6, (⟨-15407366097, 1000000000000000, by decide⟩, ⟨-962960131, 62500000000000, by decide⟩)),
   (4, (⟨30365031, 62500000000000, by decide⟩, ⟨485844497, 1000000000000000, by decide⟩))]

theorem dhLag_108 : InIv (dhqN 36 dh36 108) (dhTq 108) :=
  dhq_lag 108 dhL_108 dhL_108_eq 148 95 0 ⟨5, 1, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) dhCS_108 rfl ⟨dhC_108_0, dhC_108_1, dhC_108_2, dhC_108_3, dhC_108_4, dhC_108_5, dhC_108_6, dhC_108_7, dhC_108_8, dhC_108_9, dhC_108_10, dhC_108_11, dhC_108_12, dhC_108_13, dhC_108_14, dhC_108_15, dhC_108_16, dhC_108_17, dhC_108_18, dhC_108_19, dhC_108_20, dhC_108_21, dhC_108_22, dhC_108_23, dhC_108_24, trivial⟩ (by decide +kernel)

end Cx

end TDLean.Constructive
