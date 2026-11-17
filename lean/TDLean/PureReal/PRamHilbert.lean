/-
  TDLean.PureReal.PRamHilbert -- **H476: a worked interval certificate with entry-dependent radii, with no axioms at
  all** (move 10 of `docs/rh_status.md`: the shape of a Weil Gram-matrix certificate).

  The 4×4 Hilbert matrix `1/(i+j+1)` is known here only through 9-digit decimal intervals of radius
  `(i+j+1)·10⁻⁶` (`Ram.hilLo`, `Ram.hilHi`); its smallest eigenvalue is about `9.7·10⁻⁵`. The certificate (scale
  `D = 10⁹`, integer centre `Ram.hilK`, integer radii `Ram.hilRho` with row sums `≤ d = 22000`, Bareiss on `K − dI`)
  passes (`Ram.hil_cert`, one kernel call), so **`Ram.hil_box_psd`**: every real matrix with entries in these
  intervals is positive semidefinite on rational vectors, and **`Ram.hil_box_psd_realv`** on real vectors; in
  particular the exact Hilbert matrix (`Ram.hil4_psd`).
  Data written by `/home/dev/pureport/port308/ram/gen_hilbert.py`.

  Guards: `TDLean/Audit/PureRealWave576.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PRamIntervalV

set_option autoImplicit false

namespace TDLean.PureReal

namespace Ram

def hilLo : List (List Q) :=
  [[Q.frac (999999000) 999999999, Q.frac (499998000) 999999999, Q.frac (333330333) 999999999, Q.frac (249996000) 999999999],
    [Q.frac (499998000) 999999999, Q.frac (333330333) 999999999, Q.frac (249996000) 999999999, Q.frac (199995000) 999999999],
    [Q.frac (333330333) 999999999, Q.frac (249996000) 999999999, Q.frac (199995000) 999999999, Q.frac (166660667) 999999999],
    [Q.frac (249996000) 999999999, Q.frac (199995000) 999999999, Q.frac (166660667) 999999999, Q.frac (142850143) 999999999]]
def hilHi : List (List Q) :=
  [[Q.frac (1000001000) 999999999, Q.frac (500002000) 999999999, Q.frac (333336333) 999999999, Q.frac (250004000) 999999999],
    [Q.frac (500002000) 999999999, Q.frac (333336333) 999999999, Q.frac (250004000) 999999999, Q.frac (200005000) 999999999],
    [Q.frac (333336333) 999999999, Q.frac (250004000) 999999999, Q.frac (200005000) 999999999, Q.frac (166672667) 999999999],
    [Q.frac (250004000) 999999999, Q.frac (200005000) 999999999, Q.frac (166672667) 999999999, Q.frac (142864143) 999999999]]
def hilK : List (List Z) :=
  [[⟨1000000000,0⟩, ⟨500000000,0⟩, ⟨333333333,0⟩, ⟨250000000,0⟩],
    [⟨500000000,0⟩, ⟨333333333,0⟩, ⟨250000000,0⟩, ⟨200000000,0⟩],
    [⟨333333333,0⟩, ⟨250000000,0⟩, ⟨200000000,0⟩, ⟨166666667,0⟩],
    [⟨250000000,0⟩, ⟨200000000,0⟩, ⟨166666667,0⟩, ⟨142857143,0⟩]]
def hilRho : List (List Z) :=
  [[⟨1000,0⟩, ⟨2000,0⟩, ⟨3000,0⟩, ⟨4000,0⟩],
    [⟨2000,0⟩, ⟨3000,0⟩, ⟨4000,0⟩, ⟨5000,0⟩],
    [⟨3000,0⟩, ⟨4000,0⟩, ⟨5000,0⟩, ⟨6000,0⟩],
    [⟨4000,0⟩, ⟨5000,0⟩, ⟨6000,0⟩, ⟨7000,0⟩]]

theorem hil_cert : certG 4 1000000000 22000 hilK hilRho hilLo hilHi = true := by decide +kernel

/-- **Every real matrix in the Hilbert intervals is positive semidefinite** (on rational vectors). -/
theorem hil_box_psd (X : List (List R)) (hX : InBoxR hilLo hilHi X) (v : List Q) (hv : v.length = 4) :
    R.Le (R.ofQ 0) (qfRA X v v) := boxG_psd_real hil_cert X hX v hv

theorem hil_bound : boundChk 2 hilLo hilHi = true := by decide +kernel

/-- **Every real matrix in the Hilbert intervals is positive semidefinite on real vectors.** -/
theorem hil_box_psd_realv (X : List (List R)) (hX : InBoxR hilLo hilHi X) (v : List R) (hv : v.length = 4) :
    R.Le (R.ofQ 0) (qfRR X v v) := boxG_psd_realv hil_cert hil_bound X hX v hv

/-- The exact Hilbert matrix `1/(i+j+1)`, `0 ≤ i, j < 4`. -/
def hil4 : List (List Q) := [[Q.frac 1 0, Q.frac 1 1, Q.frac 1 2, Q.frac 1 3], [Q.frac 1 1, Q.frac 1 2, Q.frac 1 3, Q.frac 1 4],
  [Q.frac 1 2, Q.frac 1 3, Q.frac 1 4, Q.frac 1 5], [Q.frac 1 3, Q.frac 1 4, Q.frac 1 5, Q.frac 1 6]]

def inBoxB : List (List Q) → List (List Q) → List (List Q) → Bool
  | [], [], [] => true
  | l :: lo, h :: hi, x :: X => rowB l h x && inBoxB lo hi X
  | [], [], _ :: _ => false
  | [], _ :: _, _ => false
  | _ :: _, [], _ => false
  | _ :: _, _ :: _, [] => false
where
  rowB : List Q → List Q → List Q → Bool
    | [], [], [] => true
    | l :: lo, h :: hi, x :: xs => qleb l x && qleb x h && rowB lo hi xs
    | [], [], _ :: _ => false
    | [], _ :: _, _ => false
    | _ :: _, [], _ => false
    | _ :: _, _ :: _, [] => false

theorem inBoxB_sound : ∀ (lo hi X : List (List Q)), inBoxB lo hi X = true → InBox lo hi X
  | [], [], [], _ => trivial
  | l :: lo, h :: hi, x :: X, hb => ⟨rowS l h x (band hb).1, inBoxB_sound lo hi X (band hb).2⟩
  | [], [], _ :: _, hb => nomatch hb
  | [], _ :: _, _, hb => nomatch hb
  | _ :: _, [], _, hb => nomatch hb
  | _ :: _, _ :: _, [], hb => nomatch hb
where
  rowS : ∀ (lo hi x : List Q), inBoxB.rowB lo hi x = true → InBoxRow lo hi x
    | [], [], [], _ => trivial
    | l :: lo, h :: hi, x :: xs, hb =>
      ⟨qleb_sound (band (band hb).1).1, qleb_sound (band (band hb).1).2, rowS lo hi xs (band hb).2⟩
    | [], [], _ :: _, hb => nomatch hb
    | [], _ :: _, _, hb => nomatch hb
    | _ :: _, [], _, hb => nomatch hb
    | _ :: _, _ :: _, [], hb => nomatch hb

/-- **The 4×4 Hilbert matrix is positive semidefinite**, from its interval certificate. -/
theorem hil4_psd (v : List Q) (hv : v.length = 4) : Q.Le 0 (qfQA hil4 v v) :=
  boxG_psd hil_cert hil4 (inBoxB_sound _ _ _ (by decide +kernel)) v hv

end Ram

end TDLean.PureReal
