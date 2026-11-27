/-
  TDLean.TypeSys.Library -- **a library grown by a sound kernel holds only true entries**, whoever proposes the
  terms.

  The search–verify setting of the theory of definition, in its smallest form:
  * `KSys T L`: terms `T`, labels `L`, the extension `ext l t` of each label, a Boolean kernel `K`, and the one
    property it needs, soundness `K t l = true → ext l t` (axiom K1);
  * `KSys.Reach`: the libraries reachable from the empty one by admitting `(t, l)` when `K t l = true`. The terms
    come from anywhere: nothing about the proposer appears;
  * **`KSys.lib_sound`**: every entry of a reachable library is in its label (Theorem 8.1);
    **`KSys.end_to_end`**: if the label is faithful to an intent `I` (`ext l ⊆ I`), the entry is in `I`
    (Theorem 8.3);
  * `ptsSys`: a PTS with the checker `checks` (`Pts.lean`) as kernel; **`pts_lib_sound`**: every entry of a
    library it admits has a derivation. With `lamStar` the kernel is still sound, the library still contains only
    derivable judgements, and one of them is `⊢ paradox : ⊥` (`lamStar_bot`): soundness of the kernel is about
    the rules, and consistency of the rules is a separate matter (`one_axiom`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.TypeSys.Defs

namespace TDLean.TypeSys

/-- A search–verify system: label extensions and a sound Boolean kernel. -/
structure KSys (T L : Type) where
  ext : L → T → Prop
  K : T → L → Bool
  sound : ∀ t l, K t l = true → ext l t

namespace KSys

variable {T L : Type} (S : KSys T L)

/-- The libraries reachable by admitting kernel-accepted pairs. -/
inductive Reach : List (T × L) → Prop where
  | nil : Reach []
  | admit {lib : List (T × L)} {t : T} {l : L} : Reach lib → S.K t l = true → Reach ((t, l) :: lib)

/-- **Library soundness** (Theorem 8.1): every entry of a reachable library is in the extension of its label. -/
theorem lib_sound {lib : List (T × L)} (h : S.Reach lib) : ∀ p ∈ lib, S.ext p.2 p.1 := by
  induction h with
  | nil => intro p hp; nomatch hp
  | admit _ hk ih =>
    intro p hp
    rcases List.mem_cons.mp hp with e | hp
    · subst e; exact S.sound _ _ hk
    · exact ih p hp

/-- **End-to-end correctness** (Theorem 8.3): kernel soundness and a faithful label put the entry in the intent. -/
theorem end_to_end {lib : List (T × L)} (h : S.Reach lib) {I : T → Prop} {t : T} {l : L} (hm : (t, l) ∈ lib)
    (hf : ∀ u, S.ext l u → I u) : I t :=
  hf t (S.lib_sound h _ hm)

end KSys

/-- A PTS with the fuel-bounded checker as its kernel; labels are types, extensions are derivations. -/
def ptsSys (sp : Spec) (n k : Nat) : KSys Tm Tm where
  ext T t := Der sp [] t T
  K t T := checks sp n k t T
  sound _ _ h := checks_sound h

/-- **Every judgement admitted by the checker is derivable.** -/
theorem pts_lib_sound {sp : Spec} {n k : Nat} {lib : List (Tm × Tm)} (h : (ptsSys sp n k).Reach lib) :
    ∀ p ∈ lib, Der sp [] p.1 p.2 :=
  (ptsSys sp n k).lib_sound h

/-- A sound kernel for an inconsistent system: the `lamStar` checker admits `⊢ paradox : ⊥`. -/
theorem lamStar_lib : (ptsSys lamStar 200 40).Reach [(hkT, botT)] :=
  .admit .nil hk_check

end TDLean.TypeSys
