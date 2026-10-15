/-
  TDLean.Spectral.XiGseqSkolem

  ORACLE: spectral-theory/XiGseqSkolem.v

  WHAT THE ROCQ FILE PROVES. The cofactor of a peel list is unique, so the family of cofactors
  can be defined by description instead of chosen:
  * `IsCof l G` (`ξ = prodfac l · G`, `G` continuous and holomorphic on every disc);
    `XiPeel_IsCof`; `cof_unique` (two cofactors agree pointwise, `CFiniteCancel.prodfac_cancel`);
  * `cof_val_ex`, `cof_val_uniq`, the pointwise description `cofval l z`
    (`CDescription.C_definite_description`, `0` if `¬ XiPeel l`), `cofval_eq`
    (`cofval l = G` for every cofactor `G`), `cofval_spec` (`cofval l` is a cofactor);
  * `prodfac_app`, `takeN_split`, `cof_divides` (`cofval l₁ = prodfac l₂ · cofval (l₁ ++ l₂)`);
  * **`ZeroEnum_to_ZeroEnumG`**: every `ZeroEnum ρ` has a family `Gseq` with `ZeroEnumG ρ Gseq`
    (`Gseq N = cofval (takeN ρ N)`).
  All 11 results and the definitions `IsCof`, `cofval` are ported with their names; Rocq's
  `seq a n` is `List.range' a n`.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `IsCof_iff`: `IsCof l G ↔ ξ = prodfac l · G ∧ Differentiable ℂ G`; `XiPeel_iff_IsCof`.
  * `cofval_eq_div`: off the list, `cofval l z = ξ z / ∏_{ρ ∈ l} (z − ρ)` (the explicit
    value; on the list it is the continuous extension); `differentiable_cofval`.
  * `ZeroEnum_to_ZeroEnumG` is `XiHcof.zeroEnumG_of_zeroEnum` with an explicit family;
    `zeroEnumG_xiEnum`: the canonical enumeration `XiZeroEnum.xiEnum` with
    `Gseq N = cofval (takeN xiEnum N)` satisfies `ZeroEnumG`, with no hypothesis.

  FINDINGS. All true as stated, none vacuous (`zeroEnumG_xiEnum`). The header's point (the
  family needs description, not choice) is about Rocq's axiom budget; in Lean, `cofval` uses
  `Classical.propDecidable` (`prop_dec`) and the description is built from `sSup`. The
  header's "the whole Hadamard chain rests on ZeroEnum alone" is moot here: `ZeroEnum` is
  itself constructed (`XiZeroEnum.zeroEnum_exists`). Axioms: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.XiHcof
import TDLean.Spectral.CFiniteCancel
import TDLean.Spectral.CDescription
import TDLean.Spectral.CHoloCcontC

namespace TDLean.Spectral.XiGseqSkolem

open TDLean.Spectral.XiZeroEnum (ZeroEnum takeN)
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.CZeroListFactor (ptcont ptcont_iff disk_holo disk_holo_iff)
open TDLean.Spectral.XiZeroDensity (XiPeel prodfac_holo)
open TDLean.Spectral.XiHcof (ZeroEnumG)
open TDLean.Spectral.CDescription (prop_dec C_definite_description)

/-! ## Part A. Being a cofactor, and uniqueness -/

/-- ORACLE: spectral-theory/XiGseqSkolem.v : IsCof.
`ξ = prodfac l · G`, `G` continuous and holomorphic on every disc. -/
def IsCof (l : List ℂ) (G : ℂ → ℂ) : Prop :=
  (∀ z, XiC z = prodfac l z * G z) ∧ ptcont G ∧ ∀ R2, disk_holo G R2

/-- ORACLE: spectral-theory/XiGseqSkolem.v : XiPeel_IsCof. -/
theorem XiPeel_IsCof (l : List ℂ) (h : XiPeel l) : ∃ G, IsCof l G := h

/-- ORACLE: spectral-theory/XiGseqSkolem.v : cof_unique. -/
theorem cof_unique (l : List ℂ) (G1 G2 : ℂ → ℂ) (h1 : IsCof l G1) (h2 : IsCof l G2) (z : ℂ) :
    G1 z = G2 z :=
  CFiniteCancel.prodfac_cancel l G1 G2 h1.2.1 h2.2.1
    (fun z => by rw [← h1.1 z, ← h2.1 z]) z

/-! ## Part B. The cofactor, pointwise, by description -/

/-- ORACLE: spectral-theory/XiGseqSkolem.v : cof_val_ex. -/
theorem cof_val_ex (l : List ℂ) (z : ℂ) (hp : XiPeel l) :
    ∃ v : ℂ, ∀ G, IsCof l G → G z = v := by
  obtain ⟨G0, hG0⟩ := XiPeel_IsCof l hp
  exact ⟨G0 z, fun G hG => cof_unique l G G0 hG hG0 z⟩

/-- ORACLE: spectral-theory/XiGseqSkolem.v : cof_val_uniq. -/
theorem cof_val_uniq (l : List ℂ) (z : ℂ) (hp : XiPeel l) (v1 v2 : ℂ)
    (h1 : ∀ G, IsCof l G → G z = v1) (h2 : ∀ G, IsCof l G → G z = v2) : v1 = v2 := by
  obtain ⟨G0, hG0⟩ := XiPeel_IsCof l hp
  rw [← h1 G0 hG0, ← h2 G0 hG0]

/-- ORACLE: spectral-theory/XiGseqSkolem.v : cofval.
The common value at `z` of all cofactors of `l` (by description), `0` if `¬ XiPeel l`. -/
noncomputable def cofval (l : List ℂ) (z : ℂ) : ℂ :=
  match prop_dec (XiPeel l) with
  | isTrue H => (C_definite_description (fun v => ∀ G, IsCof l G → G z = v)
      (cof_val_ex l z H) (cof_val_uniq l z H)).1
  | isFalse _ => 0

/-- ORACLE: spectral-theory/XiGseqSkolem.v : cofval_eq. -/
theorem cofval_eq (l : List ℂ) (G : ℂ → ℂ) (hG : IsCof l G) (z : ℂ) : cofval l z = G z := by
  unfold cofval
  split
  · rename_i H _
    exact ((C_definite_description (fun v => ∀ G, IsCof l G → G z = v)
      (cof_val_ex l z H) (cof_val_uniq l z H)).2 G hG).symm
  · rename_i H _
    exact absurd ⟨G, hG⟩ H

/-- ORACLE: spectral-theory/XiGseqSkolem.v : cofval_spec. -/
theorem cofval_spec (l : List ℂ) (hp : XiPeel l) : IsCof l (cofval l) := by
  obtain ⟨G, hG⟩ := XiPeel_IsCof l hp
  have : cofval l = G := funext (cofval_eq l G hG)
  rw [this]; exact hG

/-! ## Part C. Longer prefixes keep the zero-freeness -/

/-- ORACLE: spectral-theory/XiGseqSkolem.v : prodfac_app. -/
theorem prodfac_app (l1 l2 : List ℂ) (z : ℂ) :
    prodfac (l1 ++ l2) z = prodfac l1 z * prodfac l2 z :=
  XiZeroEnum.prodfac_append l1 l2 z

/-- ORACLE: spectral-theory/XiGseqSkolem.v : takeN_split. Rocq's `seq a n` is `range' a n`. -/
theorem takeN_split (rho : ℕ → ℂ) (N0 N : ℕ) (h : N0 ≤ N) :
    takeN rho N = takeN rho N0 ++ (List.range' N0 (N - N0)).map rho := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [XiHcof.takeN_add, Nat.add_sub_cancel_left, List.range'_eq_map_range, List.map_map]
  rfl

/-- ORACLE: spectral-theory/XiGseqSkolem.v : cof_divides. -/
theorem cof_divides (l1 l2 : List ℂ) (hp1 : XiPeel l1) (hp12 : XiPeel (l1 ++ l2)) (z : ℂ) :
    cofval l1 z = prodfac l2 z * cofval (l1 ++ l2) z := by
  obtain ⟨hid1, hpc1, -⟩ := cofval_spec l1 hp1
  obtain ⟨hid12, -, hh12⟩ := cofval_spec (l1 ++ l2) hp12
  have hent : ∀ w, ∃ d, HasDerivAt (fun w => prodfac l2 w * cofval (l1 ++ l2) w) d w := by
    intro w
    obtain ⟨d1, hd1⟩ := prodfac_holo l2 w
    obtain ⟨d2, hd2⟩ := hh12 (‖w‖ + 1) w (by linarith)
    exact ⟨_, hd1.mul hd2⟩
  have hpc2 : ptcont (fun w => prodfac l2 w * cofval (l1 ++ l2) w) :=
    fun w => CHoloCcontC.holo_ptcont _ hent w
  refine CFiniteCancel.prodfac_cancel l1 (cofval l1) _ hpc1 hpc2 (fun w => ?_) z
  rw [← hid1 w, hid12 w, prodfac_app]; ring

/-! ## Part D. `ZeroEnumG` from `ZeroEnum` -/

/-- The explicit family: `N ↦ cofval (takeN ρ N)` satisfies `ZeroEnumG ρ`. -/
theorem zeroEnumG_cofval (rho : ℕ → ℂ) (Henum : ZeroEnum rho) :
    ZeroEnumG rho (fun N => cofval (takeN rho N)) := by
  obtain ⟨hne, hesc, hpre, hcomp⟩ := Henum
  refine ⟨hne, hesc, fun N => cofval_spec _ (hpre N), fun R hR => ?_⟩
  obtain ⟨N0, G, hid, hptc, hhol, hfree⟩ := hcomp R hR
  refine ⟨N0, fun N hN z hz => ?_⟩
  have hG0 : cofval (takeN rho N0) z ≠ 0 := by
    rw [cofval_eq _ G ⟨hid, hptc, hhol⟩ z]; exact hfree z hz
  have hsplit := takeN_split rho N0 N hN
  have hdiv := cof_divides (takeN rho N0) ((List.range' N0 (N - N0)).map rho) (hpre N0)
    (hsplit ▸ hpre N) z
  rw [← hsplit] at hdiv
  intro hc
  exact hG0 (by rw [hdiv, show cofval (takeN rho N) z = 0 from hc, mul_zero])

/-- ORACLE: spectral-theory/XiGseqSkolem.v : ZeroEnum_to_ZeroEnumG.
Every `ZeroEnum ρ` carries a cofactor family (`zeroEnumG_cofval`). -/
theorem ZeroEnum_to_ZeroEnumG (rho : ℕ → ℂ) (Henum : ZeroEnum rho) :
    ∃ Gseq, ZeroEnumG rho Gseq :=
  ⟨_, zeroEnumG_cofval rho Henum⟩

/-! ## Beyond Rocq: mathlib form and explicit value -/

/-- `IsCof` in mathlib's terms. -/
theorem IsCof_iff (l : List ℂ) (G : ℂ → ℂ) :
    IsCof l G ↔ (∀ z, XiC z = prodfac l z * G z) ∧ Differentiable ℂ G := by
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨h1, XiHcof.differentiable_of_disk_holo h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (ptcont_iff G).2 h2.continuous, fun R2 =>
      (disk_holo_iff G R2).2 h2.differentiableOn⟩

/-- `XiPeel` is the existence of a cofactor. -/
theorem XiPeel_iff_IsCof (l : List ℂ) : XiPeel l ↔ ∃ G, IsCof l G := Iff.rfl

/-- `cofval l` is entire when `l` peels. -/
theorem differentiable_cofval (l : List ℂ) (hp : XiPeel l) : Differentiable ℂ (cofval l) :=
  ((IsCof_iff l _).1 (cofval_spec l hp)).2

/-- **The explicit value**: off the list, `cofval l z = ξ z / ∏_{ρ ∈ l} (z − ρ)`. -/
theorem cofval_eq_div (l : List ℂ) (hp : XiPeel l) (z : ℂ) (hz : z ∉ l) :
    cofval l z = XiC z / prodfac l z := by
  have h0 : prodfac l z ≠ 0 := fun h0 => hz ((CZeroFree.prodfac_eq_zero_iff l z).1 h0)
  rw [(cofval_spec l hp).1 z, mul_div_cancel_left₀ _ h0]

/-- **`ZeroEnumG` holds for the canonical enumeration** `XiZeroEnum.xiEnum`, with the
described family, unconditionally. -/
theorem zeroEnumG_xiEnum :
    ZeroEnumG XiZeroEnum.xiEnum (fun N => cofval (takeN XiZeroEnum.xiEnum N)) :=
  zeroEnumG_cofval _ XiZeroEnum.zeroEnum_xiEnum

end TDLean.Spectral.XiGseqSkolem
