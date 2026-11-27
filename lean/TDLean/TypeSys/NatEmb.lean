/-
  TDLean.TypeSys.NatEmb -- **`λP2` with `nat` (small elimination) does not prove `0 = 1`**, through its embedding
  into the system with large elimination.

  * `emb`: the terms of `NatSyn.lean` inside those of `LargeSyn.lean`; it commutes with `lift` and `inst`
    (`emb_lift`, `emb_inst`), keeps βι-steps and conversion (`emb_step`, `emb_conv`), and **`emb_der`**: every
    derivation of `PN.Der sp` is one of `PL.Der` (with the same axioms and rules), so `lamPN` sits inside `lamPL`;
  * **`PN.zero_ne_one`**: no closed term of `lamPN` has type `zero = succ zero` (Leibniz), since its image would
    be one of `lamPL`, which proves `zero ≠ succ zero` and is consistent (`PL.zero_ne_one`).
  `lamPN` cannot prove `0 ≠ 1` itself; the theorem is about it, proved in Lean.
-/
import TDLean.TypeSys.NatInd
import TDLean.TypeSys.LargeInd

namespace TDLean.TypeSys.PN

/-- The embedding of terms. -/
def emb : Tm → PL.Tm
  | .srt s => .srt s
  | .var i => .var i
  | .pi A B => .pi (emb A) (emb B)
  | .lam A b => .lam (emb A) (emb b)
  | .app f a => .app (emb f) (emb a)
  | .nat => .nat
  | .zero => .zero
  | .succ n => .succ (emb n)
  | .nrec P a f n => .nrec (emb P) (emb a) (emb f) (emb n)

theorem emb_lift (d : Nat) : ∀ (c : Nat) (t : Tm), emb (Tm.lift d c t) = PL.Tm.lift d c (emb t)
  | _, .srt _ => rfl
  | c, .var i => by by_cases h : i < c <;> simp [Tm.lift, PL.Tm.lift, h, emb]
  | c, .pi A B => by simp only [Tm.lift, PL.Tm.lift, emb, emb_lift d c A, emb_lift d (c + 1) B]
  | c, .lam A B => by simp only [Tm.lift, PL.Tm.lift, emb, emb_lift d c A, emb_lift d (c + 1) B]
  | c, .app f a => by simp only [Tm.lift, PL.Tm.lift, emb, emb_lift d c f, emb_lift d c a]
  | _, .nat => rfl
  | _, .zero => rfl
  | c, .succ n => by simp only [Tm.lift, PL.Tm.lift, emb, emb_lift d c n]
  | c, .nrec P a f n => by
    simp only [Tm.lift, PL.Tm.lift, emb, emb_lift d c P, emb_lift d c a, emb_lift d c f, emb_lift d c n]

theorem emb_inst (s : Tm) : ∀ (j : Nat) (t : Tm), emb (Tm.inst j s t) = PL.Tm.inst j (emb s) (emb t)
  | _, .srt _ => rfl
  | j, .var i => by
    by_cases h1 : i < j
    · simp [Tm.inst, PL.Tm.inst, h1, emb]
    · by_cases h2 : i = j
      · subst h2; simp [Tm.inst, PL.Tm.inst, emb_lift, emb]
      · simp [Tm.inst, PL.Tm.inst, h1, h2, emb]
  | j, .pi A B => by simp only [Tm.inst, PL.Tm.inst, emb, emb_inst s j A, emb_inst s (j + 1) B]
  | j, .lam A B => by simp only [Tm.inst, PL.Tm.inst, emb, emb_inst s j A, emb_inst s (j + 1) B]
  | j, .app f a => by simp only [Tm.inst, PL.Tm.inst, emb, emb_inst s j f, emb_inst s j a]
  | _, .nat => rfl
  | _, .zero => rfl
  | j, .succ n => by simp only [Tm.inst, PL.Tm.inst, emb, emb_inst s j n]
  | j, .nrec P a f n => by
    simp only [Tm.inst, PL.Tm.inst, emb, emb_inst s j P, emb_inst s j a, emb_inst s j f, emb_inst s j n]

theorem emb_step {t u : Tm} (h : Step t u) : PL.Step (emb t) (emb u) := by
  induction h with
  | beta A b a => rw [emb_inst]; exact PL.Step.beta _ _ _
  | iz => exact PL.Step.iz _ _ _
  | is => exact PL.Step.is _ _ _ _
  | piL _ _ ih => exact PL.Step.piL _ ih
  | piR _ _ ih => exact PL.Step.piR _ ih
  | lamL _ _ ih => exact PL.Step.lamL _ ih
  | lamR _ _ ih => exact PL.Step.lamR _ ih
  | appL _ _ ih => exact PL.Step.appL _ ih
  | appR _ _ ih => exact PL.Step.appR _ ih
  | succ _ ih => exact PL.Step.succ ih
  | recP _ _ _ _ ih => exact PL.Step.recP _ _ _ ih
  | recA _ _ _ _ ih => exact PL.Step.recA _ _ _ ih
  | recF _ _ _ _ ih => exact PL.Step.recF _ _ _ ih
  | recN _ _ _ _ ih => exact PL.Step.recN _ _ _ ih

theorem emb_conv {t u : Tm} (h : Conv t u) : PL.Conv (emb t) (emb u) := by
  induction h with
  | refl => exact .refl _
  | step s => exact .step (emb_step s)
  | symm _ ih => exact .symm ih
  | trans _ _ i1 i2 => exact .trans i1 i2

/-- The same axioms and rules. -/
def embS (sp : Spec) : PL.Spec := ⟨sp.ax, sp.rl⟩

theorem emb_stepT (P : Tm) : emb (stepT P) = PL.stepT (emb P) := by
  simp only [stepT, PL.stepT, emb, emb_lift]

/-- **The embedding keeps derivations.** -/
theorem emb_der {sp : Spec} {Γ : List Tm} {t T : Tm} (d : Der sp Γ t T) :
    PL.Der (embS sp) (Γ.map emb) (emb t) (emb T) := by
  induction d with
  | ax h => exact PL.Der.ax h
  | start _ ih => rw [emb_lift]; exact PL.Der.start ih
  | weak _ _ ih1 ih2 => rw [emb_lift, emb_lift]; exact PL.Der.weak ih1 ih2
  | prod _ _ h ih1 ih2 => exact PL.Der.prod ih1 ih2 h
  | app _ _ ih1 ih2 => rw [emb_inst]; exact PL.Der.app ih1 ih2
  | abs _ _ ih1 ih2 => exact PL.Der.abs ih1 ih2
  | conv _ hc _ ih1 ih2 => exact PL.Der.conv ih1 (emb_conv hc) ih2
  | nat => exact PL.Der.nat
  | zero => exact PL.Der.zero
  | succ _ ih => exact PL.Der.succ ih
  | nrec _ _ _ _ ih1 ih2 ih3 ih4 => rw [emb_stepT] at ih3; exact PL.Der.nrec ih1 ih2 ih3 ih4

theorem embS_lamPN : embS lamPN = PL.lamPL := rfl

/-- **`λP2` with `nat` does not prove `0 = 1`.** -/
theorem zero_ne_one (p : Tm) : ¬ Der lamPN [] p ((Ni.Eq .zero (.succ .zero)).db []) := by
  intro d
  have h := emb_der d
  rw [embS_lamPN] at h
  exact PL.zero_ne_one (emb p) h

end TDLean.TypeSys.PN
