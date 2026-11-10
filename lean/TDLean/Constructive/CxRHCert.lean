/-
  TDLean.Constructive.CxRHCert -- **Certificate systems for the target.**

  `Cx.rhTest n k` decides instance `n` of the target by brute force. A **certificate system** (`Cx.CertSys`) is any
  other decidable check `chk n c` on certificates `c`, with a level `lvl n c`, that is sound for the test:
  `chk n c = true → rhTest n (lvl n c) = true`. Checking a certificate then decides the instance without running the
  test.

  * `Cx.CertSys.rh`: if every instance has a passing certificate, RH holds. Soundness is all this needs.
  * `Cx.CertSys.Complete`: RH gives a passing certificate for every instance; then `Cx.CertSys.iff`:
    `RH ↔ ∀ n, ∃ c, chk n c = true`.
  * `Cx.lvlSys`: the raw search (`C = ℕ`, `chk = rhTest`) is a complete system (`Cx.rh_iff_halts`).
  * `Cx.CertSys.sum`, `Cx.CertSys.ext`: systems add; a sum is complete if one summand is. So every sound system,
    extended by the raw search, is complete: **`Cx.CertSys.ext_iff`**. The extension is complete for a trivial reason;
    whether the fast certificates alone suffice, with bounded size, is the content of:
  * `Cx.CertSys.PolyB`: **Conjecture B in target form** for a system with a size: every instance `n` has a passing
    certificate of size `≤ a·(n+1)ᵇ`. `Cx.CertSys.polyB_rh : PolyB → RH`. The converse is open for every system built
    so far.
  * `Cx.CertSys.pi01`: with an enumeration of certificates and a bound `F`, the bounded search
    `∀ n, ∃ i ≤ F n, chk n (dec i) = true` is a Π⁰₁ sentence that implies RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHTarget

namespace TDLean.Constructive

open Q

namespace Cx

/-- **A certificate system for the target**: a decidable check, sound for `rhTest` at an explicit level. -/
structure CertSys where
  C : Type
  chk : Nat → C → Bool
  lvl : Nat → C → Nat
  sound : ∀ n c, chk n c = true → rhTest n (lvl n c) = true

namespace CertSys

/-- Instance `n` has a passing certificate. -/
def Passes (S : CertSys) (n : Nat) : Prop := ∃ c, S.chk n c = true

theorem halts (S : CertSys) {n : Nat} (h : S.Passes n) : ∃ k, rhTest n k = true :=
  h.elim fun c hc => ⟨S.lvl n c, S.sound n c hc⟩

/-- **Soundness**: certificates for every instance give RH. -/
theorem rh (S : CertSys) (h : ∀ n, S.Passes n) : RiemannHypothesis :=
  rh_iff_halts.2 fun n => S.halts (h n)

/-- **Completeness** of a system: RH gives a passing certificate for every instance. -/
def Complete (S : CertSys) : Prop := RiemannHypothesis → ∀ n, S.Passes n

theorem iff (S : CertSys) (hc : S.Complete) : RiemannHypothesis ↔ ∀ n, S.Passes n := ⟨hc, S.rh⟩

/-- **The sum of two systems.** -/
def sum (S T : CertSys) : CertSys where
  C := S.C ⊕ T.C
  chk := fun n c => match c with
    | .inl a => S.chk n a
    | .inr b => T.chk n b
  lvl := fun n c => match c with
    | .inl a => S.lvl n a
    | .inr b => T.lvl n b
  sound := fun n c => match c with
    | .inl a => S.sound n a
    | .inr b => T.sound n b

theorem passes_inl {S T : CertSys} {n : Nat} (h : S.Passes n) : (S.sum T).Passes n :=
  h.elim fun c hc => ⟨.inl c, hc⟩

theorem passes_inr {S T : CertSys} {n : Nat} (h : T.Passes n) : (S.sum T).Passes n :=
  h.elim fun c hc => ⟨.inr c, hc⟩

theorem sum_complete_left {S T : CertSys} (h : S.Complete) : (S.sum T).Complete :=
  fun hRH n => passes_inl (h hRH n)

theorem sum_complete_right {S T : CertSys} (h : T.Complete) : (S.sum T).Complete :=
  fun hRH n => passes_inr (h hRH n)

end CertSys

/-- **The raw search as a certificate system**: a certificate is a level. -/
def lvlSys : CertSys := CertSys.mk Nat rhTest (fun _ k => k) (fun _ _ h => h)

theorem CertSys.mk_chk (C : Type) (chk : Nat → C → Bool) (lvl : Nat → C → Nat)
    (sound : ∀ n c, chk n c = true → rhTest n (lvl n c) = true) (n : Nat) (c : C) :
    (CertSys.mk C chk lvl sound).chk n c = chk n c := rfl

theorem lvlSys_chk (n k : Nat) : lvlSys.chk n k = rhTest n k := CertSys.mk_chk Nat rhTest _ _ n k

theorem lvlSys_passes {n k : Nat} (h : rhTest n k = true) : lvlSys.Passes n :=
  Exists.intro (p := fun c => lvlSys.chk n c = true) k ((lvlSys_chk n k).trans h)

theorem lvlSys_complete : lvlSys.Complete := fun hRH n => (rh_iff_halts.1 hRH n).elim fun _ hk => lvlSys_passes hk

namespace CertSys

/-- **A system extended by the raw search.** -/
def ext (S : CertSys) : CertSys := S.sum lvlSys

theorem ext_complete (S : CertSys) : S.ext.Complete := sum_complete_right lvlSys_complete

/-- **Every sound system, extended by the raw search, characterises RH.** -/
theorem ext_iff (S : CertSys) : RiemannHypothesis ↔ ∀ n, S.ext.Passes n := S.ext.iff S.ext_complete

/-- **Conjecture B in target form**, for a system with a size: every instance has a passing certificate of size
  `≤ a·(n+1)ᵇ`. -/
def PolyB (S : CertSys) (size : S.C → Nat) : Prop :=
  ∃ a b, ∀ n, ∃ c, size c ≤ a * (n + 1) ^ b ∧ S.chk n c = true

/-- **Conjecture B in target form implies RH.** -/
theorem polyB_rh (S : CertSys) (size : S.C → Nat) (h : S.PolyB size) : RiemannHypothesis :=
  h.elim fun _ h => h.elim fun _ h => S.rh fun n => (h n).elim fun c hc => ⟨c, hc.2⟩

end CertSys

/-! ## Bounded search -/

/-- `p i` holds for some `i ≤ N`. -/
def cs_any (p : Nat → Bool) : Nat → Bool
  | 0 => p 0
  | N + 1 => cs_any p N || p (N + 1)

theorem cs_any_spec (p : Nat → Bool) : ∀ N, cs_any p N = true → ∃ i, i ≤ N ∧ p i = true
  | 0, h => ⟨0, Nat.le_refl 0, h⟩
  | N + 1, h => by
    cases hN : cs_any p N with
    | true => exact (cs_any_spec p N hN).elim fun i hi => ⟨i, Nat.le_succ_of_le hi.1, hi.2⟩
    | false =>
      have h' : (cs_any p N || p (N + 1)) = true := h
      rw [hN, Bool.false_or] at h'
      exact ⟨N + 1, Nat.le_refl _, h'⟩

theorem cs_any_of (p : Nat → Bool) : ∀ N i, i ≤ N → p i = true → cs_any p N = true
  | 0, i, hi, h => by
    have : i = 0 := Nat.le_zero.mp hi
    subst this; exact h
  | N + 1, i, hi, h => by
    show (cs_any p N || p (N + 1)) = true
    cases Nat.lt_or_ge i (N + 1) with
    | inl hlt => rw [cs_any_of p N i (Nat.le_of_lt_succ hlt) h, Bool.true_or]
    | inr hge =>
      have : i = N + 1 := Nat.le_antisymm hi hge
      subst this; rw [h, Bool.or_true]

namespace CertSys

/-- **The bounded certificate search as a Π⁰₁ sentence**: with an enumeration `dec` of certificates and a bound `F`,
  if every bounded search succeeds then RH holds. -/
theorem pi01 (S : CertSys) (dec : Nat → S.C) (F : Nat → Nat)
    (h : ∀ n, cs_any (fun i => S.chk n (dec i)) (F n) = true) : RiemannHypothesis :=
  S.rh fun n => (cs_any_spec _ _ (h n)).elim fun i hi => ⟨dec i, hi.2⟩

/-- The bounded search succeeds as soon as some certificate with index `≤ F n` passes. -/
theorem pi01_of (S : CertSys) (dec : Nat → S.C) (F : Nat → Nat) {n i : Nat} (hi : i ≤ F n)
    (h : S.chk n (dec i) = true) : cs_any (fun i => S.chk n (dec i)) (F n) = true :=
  cs_any_of _ _ i hi h

end CertSys

end Cx

end TDLean.Constructive
