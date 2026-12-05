/-
  TDLean.Topology3D.Closed -- the decidable "closed combinatorial 3-manifold" check (M2).

  * `connectedOn`: connectivity of a graph by growing a tree (a deterministic Prim-style search on lists,
    no choice); soundness: every listed vertex is reachable by an edge path (`Reach`).
  * `closedSurface`, `sphere2`: a 2-complex is a closed surface (each edge in exactly two triangles, each
    vertex link a connected cycle, connected), and `sphere2` adds `χ = 2`.
  * `closed3`: pure 3-dimensional, every triangle in exactly two tetrahedra, every vertex link passes
    `sphere2`, connected.

  The vertex-link test is "closed connected surface with χ = 2". That this is the same as "the link is a
  combinatorial 2-sphere" is the 2-D classification theorem, which the 2-D pilot (M1,
  `TDLean/Topology2D/`, not merged yet) proves choice-free. Until it is connected, `sphere2` is the
  definition of the link condition.
-/
import TDLean.Topology3D.Complex

namespace TDLean.Topology3D

/-! ### Edge-path reachability and tree growth -/

/-- `b` is joined to `a` by an edge of `es` (in either orientation). -/
def Adj (es : List (List Nat)) (a b : Nat) : Prop := [a, b] ∈ es ∨ [b, a] ∈ es

/-- Reachability from `r` along edges of `es`. -/
inductive Reach (es : List (List Nat)) (r : Nat) : Nat → Prop
  | base : Reach es r r
  | step {a b : Nat} : Reach es r a → Adj es a b → Reach es r b

/-- First edge with exactly one endpoint visited, as `(old, new, edge)`. -/
def findCross (vis : List Nat) : List (List Nat) → Option (Nat × Nat × List Nat)
  | [] => none
  | e :: es =>
    match e with
    | [x, y] =>
      if memN x vis && !memN y vis then some (x, y, e)
      else if memN y vis && !memN x vis then some (y, x, e)
      else findCross vis es
    | _ => findCross vis es

theorem findCross_spec (vis : List Nat) :
    ∀ (es : List (List Nat)) (a b : Nat) (e : List Nat), findCross vis es = some (a, b, e) →
      a ∈ vis ∧ Adj es a b ∧ e ∈ es
  | [], _, _, _, h => by simp [findCross] at h
  | e₀ :: es, a, b, e, h => by
    unfold findCross at h
    split at h
    · rename_i x y
      by_cases h1 : (memN x vis && !memN y vis) = true
      · simp only [h1, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
        exact ⟨(memN_iff _ _).1 h1.1, Or.inl List.mem_cons_self, List.mem_cons_self⟩
      · simp only [h1, Bool.false_eq_true, ite_false] at h
        by_cases h2 : (memN y vis && !memN x vis) = true
        · simp only [h2, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
          exact ⟨(memN_iff _ _).1 h2.1, Or.inr List.mem_cons_self, List.mem_cons_self⟩
        · simp only [h2, Bool.false_eq_true, ite_false] at h
          obtain ⟨h3, h4, h5⟩ := findCross_spec vis es a b e h
          refine ⟨h3, ?_, List.mem_cons_of_mem _ h5⟩
          cases h4 with
          | inl h4 => exact Or.inl (List.mem_cons_of_mem _ h4)
          | inr h4 => exact Or.inr (List.mem_cons_of_mem _ h4)
    · obtain ⟨h3, h4, h5⟩ := findCross_spec vis es a b e h
      refine ⟨h3, ?_, List.mem_cons_of_mem _ h5⟩
      cases h4 with
      | inl h4 => exact Or.inl (List.mem_cons_of_mem _ h4)
      | inr h4 => exact Or.inr (List.mem_cons_of_mem _ h4)

/-- Grow a tree from the visited set `vis`, at most `fuel` steps. Returns the visited vertices and the
tree edges (in the order they were added). -/
def growTree (es : List (List Nat)) : Nat → List Nat → List (List Nat) → List Nat × List (List Nat)
  | 0, vis, tr => (vis, tr)
  | f + 1, vis, tr =>
    match findCross vis es with
    | none => (vis, tr)
    | some (_, b, e) => growTree es f (b :: vis) (tr ++ [e])

theorem growTree_reach (es : List (List Nat)) (r : Nat) :
    ∀ (f : Nat) (vis : List Nat) (tr : List (List Nat)), (∀ v ∈ vis, Reach es r v) →
      ∀ v ∈ (growTree es f vis tr).1, Reach es r v
  | 0, vis, tr, h => by simpa [growTree] using h
  | f + 1, vis, tr, h => by
    unfold growTree
    split
    · exact h
    · rename_i a b e hc
      apply growTree_reach es r f
      intro v hv
      simp only [List.mem_cons] at hv
      cases hv with
      | inl hv =>
        subst hv
        obtain ⟨ha, hab, _⟩ := findCross_spec vis es a v e hc
        exact Reach.step (h a ha) hab
      | inr hv => exact h v hv

theorem growTree_sub (es : List (List Nat)) :
    ∀ (f : Nat) (vis : List Nat) (tr : List (List Nat)), (∀ e ∈ tr, e ∈ es) →
      ∀ e ∈ (growTree es f vis tr).2, e ∈ es
  | 0, vis, tr, h => by simpa [growTree] using h
  | f + 1, vis, tr, h => by
    unfold growTree
    split
    · exact h
    · rename_i a b e hc
      apply growTree_sub es f
      intro e' he'
      simp only [List.mem_append, List.mem_singleton] at he'
      cases he' with
      | inl he' => exact h e' he'
      | inr he' => exact he' ▸ (findCross_spec vis es a b e hc).2.2

/-- Connectivity of the graph `(vs, es)`: grow a tree from the first vertex and check that every vertex
of `vs` was reached. -/
def connectedOn (es : List (List Nat)) (vs : List Nat) : Bool :=
  match vs with
  | [] => true
  | r :: _ => vs.all (fun v => memN v (growTree es vs.length [r] []).1)

theorem connectedOn_sound (es : List (List Nat)) (r : Nat) (vs : List Nat)
    (h : connectedOn es (r :: vs) = true) : ∀ v ∈ r :: vs, Reach es r v := by
  intro v hv
  simp only [connectedOn, List.all_eq_true, memN_iff] at h
  apply growTree_reach es r _ [r] [] _ v (h v hv)
  intro w hw
  simp only [List.mem_singleton] at hw
  exact hw ▸ Reach.base

/-! ### Closed surfaces and 2-spheres -/

/-- `K` (a 2-complex) is a closed connected combinatorial surface: facets are increasing triples without
repetition, every edge lies in exactly two triangles, the link of every vertex (a graph) is connected
(with the edge condition it is then a single cycle), and `K` is connected. -/
def closedSurface (K : Cx) : Bool :=
  K.facets.all (fun t => incr t && t.length == 3) &&
  (dedupL K.facets).length == K.facets.length &&
  K.edges.all (fun e => K.degree e == 2) &&
  K.verts.all (fun v => connectedOn (K.link v).facets (K.link v).verts) &&
  connectedOn K.edges K.verts

/-- Euler characteristic of a 2-complex, `V - E + F`. -/
def euler2 (K : Cx) : Int := (K.verts.length : Int) - K.edges.length + K.facets.length

/-- The 2-sphere test: a closed connected surface with `χ = 2` (`V + F = E + 2`). By the classification
of surfaces (the M1 pilot) this is exactly "combinatorial 2-sphere". -/
def sphere2 (K : Cx) : Bool :=
  closedSurface K && K.verts.length + K.facets.length == K.edges.length + 2

theorem sphere2_euler {K : Cx} (h : sphere2 K = true) : euler2 K = 2 := by
  simp only [sphere2, Bool.and_eq_true, beq_iff_eq] at h
  have h2 := h.2
  simp only [euler2]
  omega

/-- What `closedSurface` certifies, as a proposition. -/
structure ClosedSurfaceSpec (K : Cx) : Prop where
  facet_shape : ∀ t ∈ K.facets, incr t = true ∧ t.length = 3
  edge_deg : ∀ e ∈ K.edges, K.degree e = 2
  link_conn : ∀ v ∈ K.verts, ∀ w ∈ (K.link v).verts, ∃ r, Reach (K.link v).facets r w
  conn : ∀ v ∈ K.verts, ∀ w ∈ K.verts, ∃ r, Reach K.edges r v ∧ Reach K.edges r w

theorem connectedOn_pair (es : List (List Nat)) (vs : List Nat) (h : connectedOn es vs = true) :
    ∀ v ∈ vs, ∀ w ∈ vs, ∃ r, Reach es r v ∧ Reach es r w := by
  cases vs with
  | nil => intro v hv; simp at hv
  | cons r vs =>
    intro v hv w hw
    exact ⟨r, connectedOn_sound es r vs h v hv, connectedOn_sound es r vs h w hw⟩

theorem closedSurface_sound {K : Cx} (h : closedSurface K = true) : ClosedSurfaceSpec K := by
  simp only [closedSurface, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, _⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨fun t ht => ?_, h3, fun v hv w hw => ?_, connectedOn_pair _ _ h5⟩
  · have := h1 t ht
    simpa using this
  · obtain ⟨r, _, hr⟩ := connectedOn_pair _ _ (h4 v hv) w hw w hw
    exact ⟨r, hr⟩

/-! ### Closed combinatorial 3-manifolds -/

/-- `T` is a closed (connected) combinatorial 3-manifold on the vertex set `0, …, n-1`:
* `wellFormed T 3`: tetrahedra are increasing 4-tuples below `n`, no repetition;
* every triangle lies in exactly two tetrahedra;
* the link of every vertex `v < n` passes `sphere2` (in particular every vertex is used);
* the 1-skeleton is connected. -/
def closed3 (T : Cx) : Bool :=
  wellFormed T 3 &&
  T.triangles.all (fun f => T.degree f == 2) &&
  (rangeL T.n).all (fun v => sphere2 (T.link v)) &&
  connectedOn T.edges (rangeL T.n)

/-- The closed-3-manifold predicate. -/
def Closed3 (T : Cx) : Prop := closed3 T = true

instance (T : Cx) : Decidable (Closed3 T) := inferInstanceAs (Decidable (closed3 T = true))

/-- What `closed3` certifies, as a proposition. -/
structure Closed3Spec (T : Cx) : Prop where
  facet_shape : ∀ t ∈ T.facets, incr t = true ∧ t.length = 4 ∧ ∀ x ∈ t, x < T.n
  tri_deg : ∀ f ∈ T.triangles, T.degree f = 2
  link_sphere : ∀ v, v < T.n → ClosedSurfaceSpec (T.link v) ∧ euler2 (T.link v) = 2
  conn : ∀ v, v < T.n → Reach T.edges 0 v

theorem rangeL_succ_cons : ∀ m : Nat, ∃ l, rangeL (m + 1) = 0 :: l
  | 0 => ⟨[], rfl⟩
  | m + 1 => by
    obtain ⟨l, hl⟩ := rangeL_succ_cons m
    exact ⟨l ++ [m + 1], by rw [rangeL, hl]; rfl⟩

theorem closed3_sound {T : Cx} (h : Closed3 T) : Closed3Spec T := by
  have h0 := h
  simp only [Closed3, closed3, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h0
  obtain ⟨⟨⟨hw, h2⟩, h3⟩, h4⟩ := h0
  refine ⟨fun t ht => wellFormed_facet hw ht, h2, fun v hv => ?_, fun v hv => ?_⟩
  · have hs := h3 v ((mem_rangeL _ _).2 hv)
    refine ⟨closedSurface_sound ?_, sphere2_euler hs⟩
    simp only [sphere2, Bool.and_eq_true] at hs
    exact hs.1
  · cases hn : T.n with
    | zero => rw [hn] at hv; exact absurd hv (Nat.not_lt_zero _)
    | succ m =>
      obtain ⟨l, hl⟩ := rangeL_succ_cons m
      rw [hn, hl] at h4
      apply connectedOn_sound _ 0 _ h4
      rw [← hl, ← hn]
      exact (mem_rangeL _ _).2 hv

end TDLean.Topology3D
