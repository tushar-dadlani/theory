/-
  TDLean.Topology2D.Surface -- combinatorial closed surfaces, Euler characteristic, F₂ chains.

  ## Definitions (choices documented)

  * A 2-complex is a `List Face` (faces = sorted triples of natural-number labels).  Its vertex
    list `VL S` and edge list `EL S` are the deduplicated vertices / normalised edges of its faces;
    `chi S = |VL S| - |EL S| + |S|` (as an integer).
  * `Closed S` (closed combinatorial surface): faces well formed and pairwise distinct (`WF`),
    nonempty, every pair of vertices lies in `0` or `2` faces (`Edge2`: every edge in exactly two
    triangles), and the link of every vertex is connected (`LinkConn`: the triangles around a
    vertex `w` are connected through edges `wy`).  With `Edge2` the link of `w` is a 2-regular
    graph, so `LinkConn` says exactly that the link is a single cycle.
  * `Conn S`: the 1-skeleton is connected (edge paths between any two vertices).
  * F₂-chains: a set of faces is `K : Face → Bool`; its boundary `bd S K` is the F₂ 1-chain
    `p ↦ Σ_{f ∈ S, K f} [p ∈ edges f]`.  A 1-chain `z : Nat × Nat → Bool` is a cycle (`IsCyc`)
    if it is supported on edges and has even degree at every vertex.  `Acyc S` (`H₁(S; F₂) = 0`):
    every 1-cycle is a boundary.
  * Parity reformulations used by the induction: `PLink` (a face set whose boundary avoids all
    edges at `w` is constant on the star of `w`) and `PConn` (a face set with zero boundary is
    constant).  `Closed`/`Conn` imply them (`plink_of`, `pconn_of`); they are what the move lemmas
    transport, because they transfer by an explicit algebraic construction.
-/
import TDLean.Topology2D.Basic

namespace TDLean.Topology2D

/-! ## Vertices, edges, Euler characteristic -/

/-- The (deduplicated) vertices of a complex. -/
def VL (S : List Face) : List Nat := nub (S.flatMap fv)

/-- The (deduplicated, normalised) edges of a complex. -/
def EL (S : List Face) : List (Nat × Nat) := nub (S.flatMap fe)

/-- Euler characteristic `V - E + F`. -/
def chi (S : List Face) : Int := ((VL S).length : Int) - (EL S).length + S.length

theorem mem_VL {S : List Face} {x : Nat} : x ∈ VL S ↔ ∃ f ∈ S, memF x f = true := by
  unfold VL
  rw [mem_nub, List.mem_flatMap]
  constructor
  · rintro ⟨f, hf, hx⟩; exact ⟨f, hf, (mem_fv x f).1 hx⟩
  · rintro ⟨f, hf, hx⟩; exact ⟨f, hf, (mem_fv x f).2 hx⟩

theorem mem_EL {S : List Face} (hok : ∀ f ∈ S, okF f) {p : Nat × Nat} :
    p ∈ EL S ↔ ∃ f ∈ S, bv f p = true := by
  unfold EL
  rw [mem_nub, List.mem_flatMap]
  constructor
  · rintro ⟨f, hf, hp⟩; exact ⟨f, hf, (mem_fe (hok f hf) p).1 hp⟩
  · rintro ⟨f, hf, hp⟩; exact ⟨f, hf, (mem_fe (hok f hf) p).2 hp⟩

theorem nodup_VL (S : List Face) : (VL S).Nodup := nodup_nub _
theorem nodup_EL (S : List Face) : (EL S).Nodup := nodup_nub _

theorem EL_lt {S : List Face} (hok : ∀ f ∈ S, okF f) {p : Nat × Nat} (hp : p ∈ EL S) :
    p.1 < p.2 := by
  obtain ⟨f, _, h⟩ := (mem_EL hok).1 hp
  unfold bv at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

/-! ## Closed surfaces -/

/-- Well-formed: sorted faces, no repetitions. -/
def WF (S : List Face) : Prop := (∀ f ∈ S, okF f) ∧ S.Nodup

/-- Number of faces containing both `x` and `y`. -/
def cnt (S : List Face) (x y : Nat) : Nat := (S.filter (fun f => memF x f && memF y f)).length

/-- Every edge lies in exactly two triangles (pairs of vertices lie in 0 or 2 faces). -/
def Edge2 (S : List Face) : Prop := ∀ x y, x ≠ y → cnt S x y = 0 ∨ cnt S x y = 2

/-- Two faces around `w` sharing an edge `wy`. -/
def LAdj (S : List Face) (w : Nat) (f g : Face) : Prop :=
  g ∈ S ∧ f ≠ g ∧ memF w g = true ∧ ∃ y, y ≠ w ∧ memF y f = true ∧ memF y g = true

/-- The link of every vertex is connected. -/
def LinkConn (S : List Face) : Prop :=
  ∀ w f g, f ∈ S → g ∈ S → memF w f = true → memF w g = true → Relation.ReflTransGen (LAdj S w) f g

/-- A closed combinatorial surface. -/
def Closed (S : List Face) : Prop := WF S ∧ S ≠ [] ∧ Edge2 S ∧ LinkConn S

/-- Adjacency in the 1-skeleton. -/
def Adj (S : List Face) (x y : Nat) : Prop := x ≠ y ∧ ∃ f ∈ S, memF x f = true ∧ memF y f = true

/-- The 1-skeleton is connected. -/
def Conn (S : List Face) : Prop :=
  ∀ x y, x ∈ VL S → y ∈ VL S → Relation.ReflTransGen (Adj S) x y

/-! ## F₂ chains -/

/-- Boundary of the face set `K`. -/
def bd (S : List Face) (K : Face → Bool) (p : Nat × Nat) : Bool := sx S (fun f => K f && bv f p)

/-- Vertex boundary of a 1-chain, computed over the edge list `L`. -/
def d1 (L : List (Nat × Nat)) (z : Nat × Nat → Bool) (x : Nat) : Bool :=
  sx L (fun p => z p && (decide (p.1 = x) || decide (p.2 = x)))

/-- `z` is an F₂ 1-cycle of `S`. -/
def IsCyc (S : List Face) (z : Nat × Nat → Bool) : Prop :=
  (∀ p, z p = true → p ∈ EL S) ∧ ∀ x, d1 (EL S) z x = false

/-- `H₁(S; F₂) = 0`: every 1-cycle bounds. -/
def Acyc (S : List Face) : Prop := ∀ z, IsCyc S z → ∃ K : Face → Bool, ∀ p, bd S K p = z p

/-- Parity form of link connectivity. -/
def PLink (S : List Face) : Prop :=
  ∀ (w : Nat) (K : Face → Bool), (∀ p : Nat × Nat, (p.1 = w ∨ p.2 = w) → bd S K p = false) →
    ∀ f g, f ∈ S → g ∈ S → memF w f = true → memF w g = true → K f = K g

/-- Parity form of connectivity (`H₂(S; F₂) = F₂`). -/
def PConn (S : List Face) : Prop :=
  ∀ K : Face → Bool, (∀ p, bd S K p = false) → ∀ f g, f ∈ S → g ∈ S → K f = K g

/-- The invariant carried through the reduction. -/
structure Inv (S : List Face) : Prop where
  wf : WF S
  ne : S ≠ []
  e2 : Edge2 S
  pl : PLink S
  pc : PConn S
  ac : Acyc S

/-! ## Basic chain lemmas -/

theorem bd_np_filter (S : List Face) (K : Face → Bool) {x y : Nat} (h : x ≠ y) :
    bd S K (np x y) = sx (S.filter (fun f => memF x f && memF y f)) K := by
  unfold bd
  rw [← sx_and_filter]
  refine sx_congr _ _ _ (fun f _ => ?_)
  rw [bv_np f h]
  cases K f <;> cases memF x f <;> cases memF y f <;> rfl

theorem cnt_comm (S : List Face) (x y : Nat) : cnt S x y = cnt S y x := by
  unfold cnt
  congr 1
  exact List.filter_congr (fun f _ => by cases memF x f <;> cases memF y f <;> rfl)

theorem cnt_pos {S : List Face} {x y : Nat} {f : Face} (hf : f ∈ S) (hx : memF x f = true)
    (hy : memF y f = true) : cnt S x y ≠ 0 := by
  unfold cnt
  intro h
  have : f ∈ S.filter (fun f => memF x f && memF y f) := List.mem_filter.2 ⟨hf, by rw [hx, hy]; rfl⟩
  rw [List.length_eq_zero_iff] at h
  rw [h] at this
  exact List.not_mem_nil this

theorem cnt_two {S : List Face} (he : Edge2 S) {x y : Nat} (hxy : x ≠ y) {f : Face} (hf : f ∈ S)
    (hx : memF x f = true) (hy : memF y f = true) : cnt S x y = 2 := by
  rcases he x y hxy with h | h
  · exact absurd h (cnt_pos hf hx hy)
  · exact h

/-- The boundary at an edge lying in exactly the two faces `f, g`. -/
theorem bd_two {S : List Face} (hwf : WF S) {x y : Nat} (hxy : x ≠ y) (h2 : cnt S x y = 2)
    {f g : Face} (hf : f ∈ S) (hg : g ∈ S) (hfg : f ≠ g) (hfx : memF x f = true)
    (hfy : memF y f = true) (hgx : memF x g = true) (hgy : memF y g = true) :
    (∀ K, bd S K (np x y) = (K f ^^ K g)) ∧
      ∀ h ∈ S, memF x h = true → memF y h = true → h = f ∨ h = g := by
  have hn : (S.filter (fun f => memF x f && memF y f)).Nodup := hwf.2.filter _
  have hf' : f ∈ S.filter (fun f => memF x f && memF y f) :=
    List.mem_filter.2 ⟨hf, by rw [hfx, hfy]; rfl⟩
  have hg' : g ∈ S.filter (fun f => memF x f && memF y f) :=
    List.mem_filter.2 ⟨hg, by rw [hgx, hgy]; rfl⟩
  obtain ⟨h1, h2'⟩ := two_list hn h2 hf' hg' hfg
  refine ⟨fun K => by rw [bd_np_filter S K hxy, h1], fun h hh hx hy => h2' h ?_⟩
  exact List.mem_filter.2 ⟨hh, by rw [hx, hy]; rfl⟩

/-- `np x y` is incident to both endpoints. -/
theorem np_inc {x y : Nat} : ((np x y).1 = x ∨ (np x y).2 = x) ∧ ((np x y).1 = y ∨ (np x y).2 = y) := by
  unfold np; split
  · exact ⟨Or.inl rfl, Or.inr rfl⟩
  · exact ⟨Or.inr rfl, Or.inl rfl⟩

/-- Every pair `p` with `bv f p` is `np` of two distinct vertices of `f`. -/
theorem bv_true {f : Face} {p : Nat × Nat} (h : bv f p = true) :
    p.1 < p.2 ∧ memF p.1 f = true ∧ memF p.2 f = true := by
  unfold bv at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem np_of_lt {p : Nat × Nat} (h : p.1 < p.2) : np p.1 p.2 = p := by
  unfold np; rw [if_pos h]

/-! ## Link connectivity ⇒ parity link condition -/

theorem plink_of {S : List Face} (hwf : WF S) (he : Edge2 S) (hl : LinkConn S) : PLink S := by
  intro w K hK f g hf hg hwf' hwg
  have key : ∀ g, Relation.ReflTransGen (LAdj S w) f g →
      g ∈ S ∧ memF w g = true ∧ K f = K g := by
    intro g hr
    induction hr with
    | refl => exact ⟨hf, hwf', rfl⟩
    | @tail h g' _ hst ih =>
      obtain ⟨hh, hwh, hfh⟩ := ih
      obtain ⟨hg', hne, hwg', y, hyw, hyh, hyg⟩ := hst
      refine ⟨hg', hwg', ?_⟩
      have hwy : w ≠ y := Ne.symm hyw
      have h2 := cnt_two he hwy hh hwh hyh
      have := (bd_two hwf hwy h2 hh hg' hne hwh hyh hwg' hyg).1 K
      rw [hK _ np_inc.1] at this
      rw [hfh]
      cases hk1 : K h <;> cases hk2 : K g' <;> rw [hk1, hk2] at this <;> first | rfl | exact absurd this (by decide)
  exact (key g (hl w f g hf hg hwf' hwg)).2.2

/-! ## Parity link + 1-skeleton connectivity ⇒ parity connectivity -/

theorem pconn_of {S : List Face} (hpl : PLink S) (hc : Conn S) : PConn S := by
  intro K hK f g hf hg
  have hfx : memF f.1 f = true := by unfold memF; simp
  have hgy : memF g.1 g = true := by unfold memF; simp
  have key : ∀ y, Relation.ReflTransGen (Adj S) f.1 y → ∀ h ∈ S, memF y h = true → K h = K f := by
    intro y hr
    induction hr with
    | refl => exact fun h hh hxh => hpl f.1 K (fun p _ => hK p) h f hh hf hxh hfx
    | @tail y' z _ hst ih =>
      obtain ⟨_, h0, h0S, hy0, hz0⟩ := hst
      intro h hh hzh
      rw [← ih h0 h0S hy0]
      exact hpl z K (fun p _ => hK p) h h0 hh h0S hzh hz0
  exact (key g.1 (hc _ _ (mem_VL.2 ⟨f, hf, hfx⟩) (mem_VL.2 ⟨g, hg, hgy⟩)) g hg hgy).symm

/-! ## Invariance under reordering (same members, no duplicates) -/

section Same

variable {S S' : List Face} (hn : S.Nodup) (hn' : S'.Nodup) (hs : ∀ f, f ∈ S ↔ f ∈ S')
include hn hn' hs

theorem bd_same (K : Face → Bool) (p : Nat × Nat) : bd S K p = bd S' K p :=
  sx_same _ hn hn' hs

theorem cnt_same (x y : Nat) : cnt S x y = cnt S' x y := by
  unfold cnt
  refine length_same (hn.filter _) (hn'.filter _) (fun f => ?_)
  rw [List.mem_filter, List.mem_filter, hs]

omit hn hn' in
theorem EL_same (hok : ∀ f ∈ S, okF f) (p : Nat × Nat) : p ∈ EL S ↔ p ∈ EL S' := by
  have hok' : ∀ f ∈ S', okF f := fun f hf => hok f ((hs f).2 hf)
  rw [mem_EL hok, mem_EL hok']
  constructor
  · rintro ⟨f, hf, h⟩; exact ⟨f, (hs f).1 hf, h⟩
  · rintro ⟨f, hf, h⟩; exact ⟨f, (hs f).2 hf, h⟩

theorem inv_same (hi : Inv S) : Inv S' := by
  have hok := hi.wf.1
  have hok' : ∀ f ∈ S', okF f := fun f hf => hok f ((hs f).2 hf)
  refine ⟨⟨hok', hn'⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; apply hi.ne
    cases S with
    | nil => rfl
    | cons a t => exact absurd (h ▸ (hs a).1 List.mem_cons_self) List.not_mem_nil
  · intro x y hxy; rw [← cnt_same hn hn' hs]; exact hi.e2 x y hxy
  · intro w K hK f g hf hg
    refine hi.pl w K (fun p hp => ?_) f g ((hs f).2 hf) ((hs g).2 hg)
    rw [bd_same hn hn' hs]; exact hK p hp
  · intro K hK f g hf hg
    refine hi.pc K (fun p => ?_) f g ((hs f).2 hf) ((hs g).2 hg)
    rw [bd_same hn hn' hs]; exact hK p
  · intro z ⟨hz1, hz2⟩
    have hEL := EL_same hs hok
    have hc : IsCyc S z := by
      refine ⟨fun p hp => (hEL p).2 (hz1 p hp), fun x => ?_⟩
      rw [← hz2 x]
      unfold d1
      refine sx_support _ (nodup_EL S) (nodup_EL S') (fun p hp => ?_)
      exact hEL p
    obtain ⟨K, hK⟩ := hi.ac z hc
    exact ⟨K, fun p => by rw [← bd_same hn hn' hs]; exact hK p⟩

end Same

/-! ## d1 helpers -/

theorem d1_support {L L' : List (Nat × Nat)} (hn : L.Nodup) (hn' : L'.Nodup)
    (z : Nat × Nat → Bool) (h : ∀ p, z p = true → (p ∈ L ↔ p ∈ L')) (x : Nat) :
    d1 L z x = d1 L' z x := by
  unfold d1
  refine sx_support _ hn hn' (fun p hp => h p ?_)
  cases hz : z p
  · rw [hz, Bool.false_and] at hp; exact absurd hp Bool.false_ne_true
  · rfl

theorem d1_xor (L : List (Nat × Nat)) (z z' : Nat × Nat → Bool) (x : Nat) :
    d1 L (fun p => z p ^^ z' p) x = (d1 L z x ^^ d1 L z' x) := by
  unfold d1
  rw [← sx_xor]
  refine sx_congr _ _ _ (fun p _ => ?_)
  show ((z p ^^ z' p) && _) = _
  generalize (decide (p.1 = x) || decide (p.2 = x)) = t
  cases z p <;> cases z' p <;> cases t <;> rfl

theorem d1_and (L : List (Nat × Nat)) (k : Bool) (z : Nat × Nat → Bool) (x : Nat) :
    d1 L (fun p => k && z p) x = (k && d1 L z x) := by
  unfold d1
  rw [← sx_and_left]
  refine sx_congr _ _ _ (fun p _ => ?_)
  show ((k && z p) && _) = _
  generalize (decide (p.1 = x) || decide (p.2 = x)) = t
  cases k <;> cases z p <;> cases t <;> rfl

theorem d1_zero (L : List (Nat × Nat)) (z : Nat × Nat → Bool) (h : ∀ p, z p = false) (x : Nat) :
    d1 L z x = false :=
  sx_zero _ _ (fun p _ => by rw [h p]; rfl)

/-- The vertex boundary of a face boundary vanishes. -/
theorem d1_bv {L : List (Nat × Nat)} (hn : L.Nodup) {f : Face} (hf : okF f)
    (hsub : ∀ p, bv f p = true → p ∈ L) (x : Nat) : d1 L (bv f) x = false := by
  rw [d1_support hn (nodup_fe hf) (bv f) (fun p hp => ⟨fun _ => (mem_fe hf p).2 hp,
    fun _ => hsub p hp⟩)]
  obtain ⟨a, b, c⟩ := f
  unfold okF at hf
  simp only at hf
  have hab : (a, b) ∈ fe (a, b, c) := by simp [fe]
  have hac : (a, c) ∈ fe (a, b, c) := by simp [fe]
  have hbc : (b, c) ∈ fe (a, b, c) := by simp [fe]
  have e1 := (mem_fe (f := (a, b, c)) ⟨hf.1, hf.2⟩ _).1 hab
  have e2 := (mem_fe (f := (a, b, c)) ⟨hf.1, hf.2⟩ _).1 hac
  have e3 := (mem_fe (f := (a, b, c)) ⟨hf.1, hf.2⟩ _).1 hbc
  unfold d1
  simp only [fe, sx_cons, sx_nil]
  rw [e1, e2, e3]
  simp only [Bool.true_and, Bool.xor_false]
  have n1 : a ≠ b := by omega
  have n2 : a ≠ c := by omega
  have n3 : b ≠ c := by omega
  by_cases ha : a = x
  · subst ha; simp [Ne.symm n1, Ne.symm n2]
  · by_cases hb : b = x
    · subst hb; simp [ha, Ne.symm n3]
    · simp [ha, hb]

/-- The boundary of the whole surface vanishes (every edge in two faces). -/
theorem bd_all {S : List Face} (hwf : WF S) (he : Edge2 S) (p : Nat × Nat) :
    bd S (fun _ => true) p = false := by
  by_cases hp : p.1 < p.2
  · have hne : p.1 ≠ p.2 := Nat.ne_of_lt hp
    rw [← np_of_lt hp, bd_np_filter S _ hne]
    rcases he p.1 p.2 hne with h | h <;> unfold cnt at h
    · rw [List.length_eq_zero_iff] at h; rw [h]; rfl
    · match hl : S.filter (fun f => memF p.1 f && memF p.2 f), h with
      | [x, y], _ => rfl
  · unfold bd
    refine sx_zero _ _ (fun f _ => ?_)
    unfold bv; simp [hp]

end TDLean.Topology2D
