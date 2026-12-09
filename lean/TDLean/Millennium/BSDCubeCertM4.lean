/-
  TDLean.Millennium.BSDCubeCertM4 -- **a strict head pass for long heads** (choice-free).

  The kernel's head pass `sumGoM` of `BSDCubeCertM2` carries its accumulator `S + lo` unevaluated, so for heads
  of more than `~6500` terms the final evaluation of the nested sum overflows the stack. `sumGoF` is the same
  pass with every running value forced to a literal at each step (`frcM`: a match on the `Int` constructor), and

  * **`sumGoF_eq`**: `sumGoF = sumGoM`;
  * **`CCertM.hhead_of_F`**: the head condition `hheadM` from its strict form.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeCertM3

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.style.longLine false

/-- Force `x` to constructor form before continuing with `k`. -/
def frcM {α : Sort _} (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | .ofNat n => k (.ofNat n)
  | .negSucc n => k (.negSucc n)

theorem frcM_eq {α : Sort _} (x : ℤ) (k : ℤ → α) : frcM x k = k x := by
  cases x <;> rfl

section Pass

variable (rL rH XL XH : Q)

/-- **The strict head pass.** -/
def sumGoF : List ℤ → ℕ → ℤ → ℤ → ℤ → ℤ × ℤ
  | [], _, _, ph, S => (ph, S)
  | t :: l, m, pl, ph, S =>
    frcM (stLM rL pl) fun pl' => frcM (stHM rH ph) fun ph' =>
      frcM (S + loFM XL XH t m pl' ph') fun S' => sumGoF l (m + 1) pl' ph' S'

theorem sumGoF_eq : ∀ (l : List ℤ) (m : ℕ) (pl ph S : ℤ),
    sumGoF rL rH XL XH l m pl ph S = sumGoM rL rH XL XH l m pl ph S
  | [], _, _, _, _ => rfl
  | t :: l, m, pl, ph, S => by
    show frcM (stLM rL pl) (fun pl' => frcM (stHM rH ph) fun ph' =>
      frcM (S + loFM XL XH t m pl' ph') fun S' => sumGoF rL rH XL XH l (m + 1) pl' ph' S') = _
    rw [frcM_eq, frcM_eq, frcM_eq, sumGoF_eq l]
    rfl

end Pass

/-- The strict pass of a certificate. -/
def CCertM.finF {p : ℕ} (C : CCertM p) : ℤ × ℤ :=
  sumGoF C.rL C.rH (C.qEl * ilo17) (C.qEh * iq17) C.tbl 0 (C.ld + 1 : ℕ) (C.ld + 1 : ℕ) 0

theorem CCertM.finF_eq {p : ℕ} (C : CCertM p) : C.finF = C.fin := sumGoF_eq _ _ _ _ _ _ _ _ _

/-- **The head condition from the strict pass.** -/
theorem CCertM.hhead_of_F {p : ℕ} (C : CCertM p)
    (h : Q.Le (C.T + C.D * ⟨C.finF.1, C.ld + 1, Nat.succ_pos _⟩) ⟨C.finF.2, C.ld + 1, Nat.succ_pos _⟩) :
    Q.Le (C.T + C.D * ⟨C.fin.1, C.ld + 1, Nat.succ_pos _⟩) ⟨C.fin.2, C.ld + 1, Nat.succ_pos _⟩ := by
  rw [← C.finF_eq]; exact h

end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.sumGoF_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.sumGoF_eq

/-- info: 'TDLean.Millennium.BSD.SX.CS.CCertM.hhead_of_F' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.CCertM.hhead_of_F
