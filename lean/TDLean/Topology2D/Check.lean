/-
  TDLean.Topology2D.Check -- Boolean checkers for closed connected surfaces, with soundness.

  `surfB S = true` certifies `Closed S ∧ Conn S` (`surfB_sound`).  The checkers are plain
  structural recursions, so `decide +kernel` evaluates them in the kernel (no `native_decide`).
  * `wfB`    : faces sorted, no duplicates;
  * `edge2B` : every pair of vertices lies on 0 or 2 faces;
  * `linkB`  : for every vertex `w`, a closure computation (`liter`) starting from one face at
               `w` reaches every face at `w` (soundness: each face in the closure is linked to
               the start in both directions);
  * `connB`  : the same closure for the 1-skeleton.
  Only soundness is proved (completeness is not needed for the examples).
-/
import TDLean.Topology2D.Sphere

namespace TDLean.Topology2D

open Relation

/-! ## Well-formedness -/

/-- Boolean duplicate-freeness. -/
def nodupB : List Face → Bool
  | [] => true
  | f :: L => !memB f L && nodupB L

theorem nodup_of_nodupB : ∀ {L : List Face}, nodupB L = true → L.Nodup
  | [], _ => List.nodup_nil
  | f :: L, h => by
    unfold nodupB at h
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨fun hm => ?_, nodup_of_nodupB h.2⟩
    rw [← memB_iff, h.1] at hm
    exact Bool.false_ne_true hm

def wfB (S : List Face) : Bool :=
  S.all (fun f => decide (f.1 < f.2.1) && decide (f.2.1 < f.2.2)) && nodupB S

theorem wf_of_wfB {S : List Face} (h : wfB S = true) : WF S := by
  unfold wfB at h
  rw [Bool.and_eq_true] at h
  refine ⟨fun f hf => ?_, nodup_of_nodupB h.2⟩
  have := List.all_eq_true.1 h.1 f hf
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
  exact this

/-! ## Edges -/

def edge2B (S : List Face) : Bool :=
  (VL S).all fun x => (VL S).all fun y =>
    decide (x = y) || decide (cnt S x y = 0) || decide (cnt S x y = 2)

theorem cnt_zero_of_not_VL {S : List Face} {x : Nat} (hx : x ∉ VL S) (y : Nat) : cnt S x y = 0 :=
  cnt_zero (fun f hf => by
    cases e : memF x f
    · rfl
    · exact absurd (mem_VL.2 ⟨f, hf, e⟩) hx)

theorem edge2_of_edge2B {S : List Face} (h : edge2B S = true) : Edge2 S := by
  intro x y hxy
  by_cases hx : x ∈ VL S
  · by_cases hy : y ∈ VL S
    · have := List.all_eq_true.1 (List.all_eq_true.1 h x hx) y hy
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with (h1 | h1) | h1
      · exact absurd h1 hxy
      · exact Or.inl h1
      · exact Or.inr h1
    · left; rw [cnt_comm]; exact cnt_zero_of_not_VL hy x
  · left; exact cnt_zero_of_not_VL hx y

/-! ## Link connectivity -/

def ladjB (w : Nat) (f g : Face) : Bool :=
  !decide (f = g) && (fv f).any (fun y => !decide (y = w) && memF y g)

def lstep (S : List Face) (w : Nat) (L : List Face) : List Face :=
  L ++ S.filter (fun g => memF w g && !memB g L && L.any (fun f => ladjB w f g))

def liter (S : List Face) (w : Nat) : Nat → List Face → List Face
  | 0, L => L
  | n + 1, L => liter S w n (lstep S w L)

def linkW (S : List Face) (w : Nat) : Bool :=
  match S.filter (memF w) with
  | [] => true
  | f0 :: _ => (S.filter (memF w)).all (fun g => memB g (liter S w S.length [f0]))

def linkB (S : List Face) : Bool := (VL S).all (linkW S)

section Link

variable {S : List Face} {w : Nat} {f0 : Face}

/-- Faces linked to `f0` around `w` in both directions. -/
def LGood (S : List Face) (w : Nat) (f0 x : Face) : Prop :=
  x ∈ S ∧ memF w x = true ∧ ReflTransGen (LAdj S w) f0 x ∧ ReflTransGen (LAdj S w) x f0

theorem lstep_good {L : List Face} (hL : ∀ x ∈ L, LGood S w f0 x) :
    ∀ x ∈ lstep S w L, LGood S w f0 x := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact hL x hx
  obtain ⟨hxS, hc⟩ := List.mem_filter.1 hx
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hwx, -⟩, hany⟩ := hc
  obtain ⟨f, hfL, hfx⟩ := List.any_eq_true.1 hany
  unfold ladjB at hfx
  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hfx
  obtain ⟨hne, hy⟩ := hfx
  obtain ⟨y, hyf, hyc⟩ := List.any_eq_true.1 hy
  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hyc
  obtain ⟨hyw, hyx⟩ := hyc
  have hyf' := (mem_fv y f).1 hyf
  obtain ⟨hfS, hwf, p1, p2⟩ := hL f hfL
  exact ⟨hxS, hwx, p1.tail ⟨hxS, hne, hwx, y, hyw, hyf', hyx⟩,
    ReflTransGen.head ⟨hfS, fun e => hne e.symm, hwf, y, hyw, hyx, hyf'⟩ p2⟩

theorem liter_good : ∀ (n : Nat) {L : List Face}, (∀ x ∈ L, LGood S w f0 x) →
    ∀ x ∈ liter S w n L, LGood S w f0 x
  | 0, _, hL => hL
  | n + 1, _, hL => liter_good n (lstep_good hL)

theorem linkW_sound (h : linkW S w = true) {f : Face} (hf : f ∈ S) (hwf : memF w f = true) :
    ∃ f0, ∀ g ∈ S, memF w g = true → ReflTransGen (LAdj S w) f0 g ∧
      ReflTransGen (LAdj S w) g f0 := by
  unfold linkW at h
  split at h
  · rename_i heq
    have : f ∈ S.filter (memF w) := List.mem_filter.2 ⟨hf, hwf⟩
    rw [heq] at this; exact absurd this List.not_mem_nil
  · rename_i f0 rest heq
    have hf0 : f0 ∈ S.filter (memF w) := by rw [heq]; exact List.mem_cons_self
    obtain ⟨hf0S, hwf0⟩ := List.mem_filter.1 hf0
    refine ⟨f0, fun g hg hwg => ?_⟩
    have hgF : g ∈ S.filter (memF w) := List.mem_filter.2 ⟨hg, hwg⟩
    have := List.all_eq_true.1 h g hgF
    rw [memB_iff] at this
    have hgood := liter_good (S := S) (w := w) (f0 := f0) S.length (L := [f0]) (fun x hx => by
      rw [List.mem_singleton] at hx; subst hx
      exact ⟨hf0S, hwf0, ReflTransGen.refl, ReflTransGen.refl⟩) g this
    exact ⟨hgood.2.2.1, hgood.2.2.2⟩

theorem linkConn_of_linkB (h : linkB S = true) : LinkConn S := by
  intro w f g hf hg hwf hwg
  have hw : w ∈ VL S := mem_VL.2 ⟨f, hf, hwf⟩
  obtain ⟨f0, hf0⟩ := linkW_sound (List.all_eq_true.1 h w hw) hf hwf
  exact (hf0 f hf hwf).2.trans (hf0 g hg hwg).1

end Link

/-! ## Connectivity of the 1-skeleton -/

def adjB (S : List Face) (x y : Nat) : Bool :=
  !decide (x = y) && S.any (fun f => memF x f && memF y f)

def vstep (S : List Face) (L : List Nat) : List Nat :=
  L ++ (VL S).filter (fun y => !memB y L && L.any (fun x => adjB S x y))

def viter (S : List Face) : Nat → List Nat → List Nat
  | 0, L => L
  | n + 1, L => viter S n (vstep S L)

def connB (S : List Face) : Bool :=
  match VL S with
  | [] => true
  | x0 :: _ => (VL S).all (fun y => memB y (viter S (VL S).length [x0]))

section ConnSec

variable {S : List Face} {x0 : Nat}

theorem adj_of_adjB {x y : Nat} (h : adjB S x y = true) : Adj S x y ∧ Adj S y x := by
  unfold adjB at h
  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨hne, hany⟩ := h
  obtain ⟨f, hf, hc⟩ := List.any_eq_true.1 hany
  rw [Bool.and_eq_true] at hc
  exact ⟨⟨hne, f, hf, hc.1, hc.2⟩, ⟨fun e => hne e.symm, f, hf, hc.2, hc.1⟩⟩

def VGood (S : List Face) (x0 x : Nat) : Prop :=
  ReflTransGen (Adj S) x0 x ∧ ReflTransGen (Adj S) x x0

theorem vstep_good {L : List Nat} (hL : ∀ x ∈ L, VGood S x0 x) :
    ∀ x ∈ vstep S L, VGood S x0 x := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact hL x hx
  obtain ⟨-, hc⟩ := List.mem_filter.1 hx
  rw [Bool.and_eq_true] at hc
  obtain ⟨y, hyL, hyx⟩ := List.any_eq_true.1 hc.2
  obtain ⟨a1, a2⟩ := adj_of_adjB hyx
  obtain ⟨p1, p2⟩ := hL y hyL
  exact ⟨p1.tail a1, ReflTransGen.head a2 p2⟩

theorem viter_good : ∀ (n : Nat) {L : List Nat}, (∀ x ∈ L, VGood S x0 x) →
    ∀ x ∈ viter S n L, VGood S x0 x
  | 0, _, hL => hL
  | n + 1, _, hL => viter_good n (vstep_good hL)

theorem conn_of_connB (h : connB S = true) : Conn S := by
  intro x y hx hy
  unfold connB at h
  split at h
  · rename_i heq
    rw [heq] at hx; exact absurd hx List.not_mem_nil
  · rename_i x0 rest heq
    have good : ∀ z ∈ VL S, VGood S x0 z := by
      intro z hz
      have := List.all_eq_true.1 h z hz
      rw [memB_iff] at this
      exact viter_good (S := S) (x0 := x0) _ (L := [x0]) (fun u hu => by
        rw [List.mem_singleton] at hu; subst hu
        exact ⟨ReflTransGen.refl, ReflTransGen.refl⟩) z this
    exact (good x hx).2.trans (good y hy).1

end ConnSec

/-! ## The combined checker -/

/-- A closed connected combinatorial surface, as a Boolean. -/
def surfB (S : List Face) : Bool :=
  wfB S && !S.isEmpty && edge2B S && linkB S && connB S

theorem surfB_sound {S : List Face} (h : surfB S = true) : Closed S ∧ Conn S := by
  unfold surfB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hw, hne⟩, he⟩, hl⟩, hc⟩ := h
  refine ⟨⟨wf_of_wfB hw, fun e => ?_, edge2_of_edge2B he, linkConn_of_linkB hl⟩,
    conn_of_connB hc⟩
  rw [e] at hne; exact Bool.false_ne_true hne

end TDLean.Topology2D
