/-
  TDLean.Topology3D.LinkSphere -- connecting the 3-D link condition to the 2-D classification (M1 + M2).

  * `toSurf K`: a list-coded 2-complex (`Cx`, facets = increasing triples `[a, b, c]`) as a Topology2D
    surface (`List Face`, faces = sorted triples `(a, b, c)`).
  * Data preservation (under the facet shape "increasing triples"): faces, vertex count, edge count and
    `χ` (`toSurf_length`, `VL_toSurf_length`, `EL_toSurf_length`, `chi_toSurf`).
  * `sphere2_sound`: the 3-D link test `sphere2` implies the 2-D hypotheses `Closed ∧ Conn ∧ χ = 2`.
    The two checkers use different (but equivalent here) formulations: Topology3D asks that the link of
    each vertex, as a graph, is connected (`connectedOn` on the edges `eraseN v t`); Topology2D asks
    that the triangles around each vertex are connected through shared edges (`LinkConn`). The bridge
    is "the line graph of a connected graph is connected" (`link_chain`). Similarly edge degree
    (`countP subN`) vs `cnt`, and `dedupL`/`dedupN` vs `nub`.
  * `link_sphere`: every vertex link of a closed combinatorial 3-manifold is move-equivalent to `∂Δ³`
    (via `Topology2D.sphere_of_chi`); `Closed3Spec'` adds this to `Closed3Spec`.
  * Kernel sanity checks for `∂Δ⁴` and `subdiv13`.

  Choice-free: everything depends on `[propext, Quot.sound]` at most (guards in
  `TDLean.Audit.Topology3DLinkGuards`).
-/
import TDLean.Topology2D.Check
import TDLean.Topology3D.Statement

set_option linter.style.longLine false
set_option linter.style.show false

namespace TDLean.Topology3D

/-! ### The conversion -/

/-- An increasing triple `[a, b, c]` as a Topology2D face. -/
def toFace : List Nat → Topology2D.Face
  | [a, b, c] => (a, b, c)
  | _ => (0, 0, 0)

/-- A 2-complex as a Topology2D surface. -/
def toSurf (K : Cx) : List Topology2D.Face := K.facets.map toFace

/-- A pair `[a, b]` as a Topology2D edge. -/
def toPair : List Nat → Nat × Nat
  | [a, b] => (a, b)
  | _ => (0, 0)

/-- Facet shape of a 2-complex: every facet is an increasing triple. -/
def Shape3 (K : Cx) : Prop := ∀ t ∈ K.facets, incr t = true ∧ t.length = 3

/-! ### List helpers -/

theorem tri_of {t : List Nat} (h1 : incr t = true) (h2 : t.length = 3) :
    ∃ a b c, t = [a, b, c] ∧ a < b ∧ b < c := by
  match t, h2 with
  | [a, b, c], _ =>
    simp only [incr, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨a, b, c, rfl, h1.1, h1.2⟩

theorem pair_of {e : List Nat} (h : e.length = 2) : ∃ u v, e = [u, v] := by
  match e, h with
  | [u, v], _ => exact ⟨u, v, rfl⟩

theorem mem3 {a b c x : Nat} : x ∈ [a, b, c] ↔ x = a ∨ x = b ∨ x = c := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]

theorem memF_tri (a b c x : Nat) : Topology2D.memF x (toFace [a, b, c]) = true ↔ x ∈ [a, b, c] := by
  rw [mem3, Topology2D.memF_iff]; exact Iff.rfl

theorem memF_toFace {K : Cx} (hs : Shape3 K) {t : List Nat} (ht : t ∈ K.facets) (x : Nat) :
    Topology2D.memF x (toFace t) = true ↔ x ∈ t := by
  obtain ⟨a, b, c, rfl, -, -⟩ := tri_of (hs t ht).1 (hs t ht).2
  exact memF_tri a b c x

theorem okF_toFace {K : Cx} (hs : Shape3 K) {t : List Nat} (ht : t ∈ K.facets) :
    Topology2D.okF (toFace t) := by
  obtain ⟨a, b, c, rfl, hab, hbc⟩ := tri_of (hs t ht).1 (hs t ht).2
  exact ⟨hab, hbc⟩

theorem toFace_inj {K : Cx} (hs : Shape3 K) {t t' : List Nat} (ht : t ∈ K.facets) (ht' : t' ∈ K.facets)
    (h : toFace t = toFace t') : t = t' := by
  obtain ⟨a, b, c, rfl, -, -⟩ := tri_of (hs t ht).1 (hs t ht).2
  obtain ⟨a', b', c', rfl, -, -⟩ := tri_of (hs t' ht').1 (hs t' ht').2
  have h' : (a, b, c) = (a', b', c') := h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl, rfl⟩ := h'
  rfl

theorem nodup_map_on {α β : Type} (f : α → β) :
    ∀ {l : List α}, (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hi, hn => by
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_on f (fun x hx y hy => hi x (List.mem_cons_of_mem a hx) y
      (List.mem_cons_of_mem a hy)) hn.2⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
    exact hn.1 ((hi b (List.mem_cons_of_mem a hb) a List.mem_cons_self he) ▸ hb)

theorem length_dedupL_le : ∀ l : List (List Nat), (dedupL l).length ≤ l.length
  | [] => Nat.le_refl _
  | s :: ss => by
    unfold dedupL
    split
    · exact Nat.le_succ_of_le (length_dedupL_le ss)
    · exact Nat.succ_le_succ (length_dedupL_le ss)

theorem nodup_of_dedupL_length : ∀ {l : List (List Nat)}, (dedupL l).length = l.length → l.Nodup
  | [], _ => List.nodup_nil
  | s :: ss, h => by
    unfold dedupL at h
    split at h
    · have h' := length_dedupL_le ss
      rw [h, List.length_cons] at h'
      exact absurd h' (Nat.not_succ_le_self _)
    · rename_i hm
      rw [List.length_cons, List.length_cons] at h
      exact List.nodup_cons.2 ⟨fun hs => hm ((memL_iff _ _).2 hs), nodup_of_dedupL_length (Nat.succ.inj h)⟩

theorem nodup_dedupL : ∀ l : List (List Nat), (dedupL l).Nodup
  | [] => List.nodup_nil
  | s :: ss => by
    unfold dedupL
    split
    · exact nodup_dedupL ss
    · rename_i hm
      exact List.nodup_cons.2 ⟨fun hs => hm ((memL_iff _ _).2 ((mem_dedupL _ _).1 hs)), nodup_dedupL ss⟩

theorem nodup_dedupN : ∀ l : List Nat, (dedupN l).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    unfold dedupN
    split
    · exact nodup_dedupN xs
    · rename_i hm
      exact List.nodup_cons.2 ⟨fun hs => hm ((memN_iff _ _).2 ((mem_dedupN _ _).1 hs)), nodup_dedupN xs⟩

theorem mem_eraseN (v x : Nat) : ∀ l : List Nat, x ∈ eraseN v l ↔ x ∈ l ∧ x ≠ v
  | [] => by simp only [eraseN, List.not_mem_nil, false_and]
  | y :: ys => by
    have ih := mem_eraseN v x ys
    unfold eraseN
    split
    · rename_i hy
      have hy' : y = v := beq_iff_eq.1 hy
      rw [ih, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (h1.trans hy') h2
        · exact ⟨h1, h2⟩
    · rename_i hy
      have hy' : y ≠ v := fun e => hy (beq_iff_eq.2 e)
      rw [List.mem_cons, ih, List.mem_cons]
      constructor
      · rintro (h1 | ⟨h1, h2⟩)
        · exact ⟨Or.inl h1, h1 ▸ hy'⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩

theorem countP_pos {α : Type} (p : α → Bool) :
    ∀ {l : List α}, countP p l ≠ 0 → ∃ t ∈ l, p t = true
  | [], h => absurd rfl h
  | t :: l, h => by
    cases hp : p t
    · have h' : countP p l ≠ 0 := by
        intro e; apply h; simp only [countP, hp, Bool.false_eq_true, ite_false, e]
      obtain ⟨s, hs, hps⟩ := countP_pos p h'
      exact ⟨s, List.mem_cons_of_mem t hs, hps⟩
    · exact ⟨t, List.mem_cons_self, hp⟩

/-! ### Edges of a triangle -/

theorem subs2_tri (a b c : Nat) : subs 2 [a, b, c] = [[a, b], [a, c], [b, c]] := rfl

theorem edge_of_tri3 {a b c x y : Nat} (hx : x ∈ [a, b, c]) (hy : y ∈ [a, b, c]) (hxy : x ≠ y) :
    [x, y] ∈ subs 2 [a, b, c] ∨ [y, x] ∈ subs 2 [a, b, c] := by
  rw [subs2_tri]
  rw [mem3] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact absurd rfl hxy | simp

theorem tri_of_edge {a b c u v : Nat} (hab : a < b) (hbc : b < c) (h : [u, v] ∈ subs 2 [a, b, c]) :
    u < v ∧ u ∈ [a, b, c] ∧ v ∈ [a, b, c] := by
  rw [subs2_tri] at h
  simp only [List.mem_cons, List.cons.injEq, List.not_mem_nil, or_false, and_true] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hab, by simp, by simp⟩
  · exact ⟨Nat.lt_trans hab hbc, by simp, by simp⟩
  · exact ⟨hbc, by simp, by simp⟩

theorem edge_shape {K : Cx} (hs : Shape3 K) {e : List Nat} (he : e ∈ K.edges) :
    ∃ t ∈ K.facets, ∃ u v, e = [u, v] ∧ u < v ∧ u ∈ t ∧ v ∈ t := by
  obtain ⟨t, ht, hts⟩ := (mem_faces K 2 e).1 he
  obtain ⟨a, b, c, rfl, hab, hbc⟩ := tri_of (hs t ht).1 (hs t ht).2
  obtain ⟨u, v, rfl⟩ := pair_of (length_of_mem_subs 2 _ _ hts)
  exact ⟨_, ht, u, v, rfl, tri_of_edge hab hbc hts⟩

/-! ### Data preservation -/

theorem toSurf_length (K : Cx) : (toSurf K).length = K.facets.length := List.length_map _

theorem mem_toSurf {K : Cx} {f : Topology2D.Face} : f ∈ toSurf K ↔ ∃ t ∈ K.facets, toFace t = f :=
  List.mem_map

theorem okF_toSurf {K : Cx} (hs : Shape3 K) : ∀ f ∈ toSurf K, Topology2D.okF f := by
  intro f hf
  obtain ⟨t, ht, rfl⟩ := mem_toSurf.1 hf
  exact okF_toFace hs ht

theorem mem_VL_toSurf {K : Cx} (hs : Shape3 K) (x : Nat) : x ∈ Topology2D.VL (toSurf K) ↔ x ∈ K.verts := by
  rw [Topology2D.mem_VL, mem_verts]
  constructor
  · rintro ⟨f, hf, hx⟩
    obtain ⟨t, ht, rfl⟩ := mem_toSurf.1 hf
    exact ⟨t, ht, (memF_toFace hs ht x).1 hx⟩
  · rintro ⟨t, ht, hx⟩
    exact ⟨toFace t, List.mem_map_of_mem ht, (memF_toFace hs ht x).2 hx⟩

/-- Vertex counts agree. -/
theorem VL_toSurf_length {K : Cx} (hs : Shape3 K) : (Topology2D.VL (toSurf K)).length = K.verts.length :=
  Topology2D.length_same (Topology2D.nodup_VL _) (nodup_dedupN _) (mem_VL_toSurf hs)

theorem mem_EL_toSurf {K : Cx} (hs : Shape3 K) (p : Nat × Nat) :
    p ∈ Topology2D.EL (toSurf K) ↔ p ∈ K.edges.map toPair := by
  rw [Topology2D.mem_EL (okF_toSurf hs), List.mem_map]
  constructor
  · rintro ⟨f, hf, hb⟩
    obtain ⟨t, ht, rfl⟩ := mem_toSurf.1 hf
    obtain ⟨hlt, h1, h2⟩ := Topology2D.bv_true hb
    rw [memF_toFace hs ht] at h1 h2
    obtain ⟨a, b, c, rfl, hab, hbc⟩ := tri_of (hs _ ht).1 (hs _ ht).2
    refine ⟨[p.1, p.2], (mem_faces K 2 _).2 ⟨_, ht, ?_⟩, rfl⟩
    rcases edge_of_tri3 h1 h2 (Nat.ne_of_lt hlt) with h | h
    · exact h
    · exact absurd (tri_of_edge hab hbc h).1 (Nat.lt_asymm hlt)
  · rintro ⟨e, he, rfl⟩
    obtain ⟨t, ht, u, v, rfl, huv, hu, hv⟩ := edge_shape hs he
    refine ⟨toFace t, List.mem_map_of_mem ht, ?_⟩
    show (decide (u < v) && Topology2D.memF u (toFace t) && Topology2D.memF v (toFace t)) = true
    rw [(memF_toFace hs ht u).2 hu, (memF_toFace hs ht v).2 hv, decide_eq_true huv]
    rfl

theorem nodup_edges_map {K : Cx} (hs : Shape3 K) : (K.edges.map toPair).Nodup := by
  refine nodup_map_on toPair (fun e he e' he' h => ?_) (nodup_dedupL _)
  obtain ⟨_, _, u, v, rfl, -⟩ := edge_shape hs he
  obtain ⟨_, _, u', v', rfl, -⟩ := edge_shape hs he'
  have h' : (u, v) = (u', v') := h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  rfl

/-- Edge counts agree. -/
theorem EL_toSurf_length {K : Cx} (hs : Shape3 K) : (Topology2D.EL (toSurf K)).length = K.edges.length := by
  rw [Topology2D.length_same (Topology2D.nodup_EL _) (nodup_edges_map hs) (mem_EL_toSurf hs), List.length_map]

/-- Euler characteristics agree. -/
theorem chi_toSurf {K : Cx} (hs : Shape3 K) : Topology2D.chi (toSurf K) = euler2 K := by
  unfold Topology2D.chi euler2
  rw [VL_toSurf_length hs, EL_toSurf_length hs, toSurf_length]

/-! ### Edge degrees -/

theorem pair_sub_iff {K : Cx} (hs : Shape3 K) {t : List Nat} (ht : t ∈ K.facets) (x y : Nat) :
    (Topology2D.memF x (toFace t) && Topology2D.memF y (toFace t)) = subN [x, y] t := by
  apply Bool.eq_iff_iff.2
  rw [Bool.and_eq_true, memF_toFace hs ht, memF_toFace hs ht, subN_iff]
  constructor
  · rintro ⟨hx, hy⟩ z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  · intro h
    exact ⟨h x List.mem_cons_self, h y (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem cnt_toFace {K : Cx} (hs : Shape3 K) (x y : Nat) :
    ∀ l : List (List Nat), (∀ t ∈ l, t ∈ K.facets) →
      Topology2D.cnt (l.map toFace) x y = countP (subN [x, y]) l
  | [], _ => rfl
  | t :: l, hl => by
    have ih := cnt_toFace hs x y l (fun s hs' => hl s (List.mem_cons_of_mem t hs'))
    unfold Topology2D.cnt at ih ⊢
    rw [List.map_cons, List.filter_cons, pair_sub_iff hs (hl t List.mem_cons_self)]
    cases hsub : subN [x, y] t
    · simp only [countP, hsub, Bool.false_eq_true, ite_false, Nat.zero_add]; exact ih
    · simp only [countP, hsub, ite_true, List.length_cons]; rw [ih]; exact Nat.add_comm _ _

theorem cnt_toSurf {K : Cx} (hs : Shape3 K) (x y : Nat) :
    Topology2D.cnt (toSurf K) x y = K.degree [x, y] :=
  cnt_toFace hs x y K.facets (fun _ h => h)

/-! ### Link connectivity: graph link ⇒ triangles around a vertex -/

section LinkChain

variable {K : Cx} (hs : Shape3 K) (w : Nat)
include hs

omit hs in
theorem share (S : List Topology2D.Face) {f g : Topology2D.Face} {y : Nat} (hf : f ∈ S) (hg : g ∈ S)
    (hwf : Topology2D.memF w f = true) (hwg : Topology2D.memF w g = true)
    (hyf : Topology2D.memF y f = true) (hyg : Topology2D.memF y g = true) (hyw : y ≠ w) :
    Relation.ReflTransGen (Topology2D.LAdj S w) f g ∧ Relation.ReflTransGen (Topology2D.LAdj S w) g f := by
  by_cases e : f = g
  · subst e; exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  · exact ⟨Relation.ReflTransGen.single ⟨hg, e, hwg, y, hyw, hyf, hyg⟩,
      Relation.ReflTransGen.single ⟨hf, fun e' => e e'.symm, hwf, y, hyw, hyg, hyf⟩⟩

omit hs in
theorem link_adj {a b : Nat} (h : Adj (K.link w).facets a b) :
    ∃ t ∈ K.facets, w ∈ t ∧ a ∈ t ∧ b ∈ t ∧ a ≠ w ∧ b ≠ w := by
  rcases h with h | h
  · obtain ⟨t, ht, hw, he⟩ := (mem_link K w _).1 h
    have ha := (mem_eraseN w a t).1 (he ▸ List.mem_cons_self)
    have hb := (mem_eraseN w b t).1 (he ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨t, ht, hw, ha.1, hb.1, ha.2, hb.2⟩
  · obtain ⟨t, ht, hw, he⟩ := (mem_link K w _).1 h
    have hb := (mem_eraseN w b t).1 (he ▸ List.mem_cons_self)
    have ha := (mem_eraseN w a t).1 (he ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨t, ht, hw, ha.1, hb.1, ha.2, hb.2⟩

omit hs in
theorem link_vert {u : Nat} (h : u ∈ (K.link w).verts) : ∃ t ∈ K.facets, w ∈ t ∧ u ∈ t ∧ u ≠ w := by
  obtain ⟨s, hs', hu⟩ := (mem_verts _ u).1 h
  obtain ⟨t, ht, hw, rfl⟩ := (mem_link K w _).1 hs'
  have := (mem_eraseN w u t).1 hu
  exact ⟨t, ht, hw, this.1, this.2⟩

/-- A path in the link graph of `w` gives a chain of triangles around `w` (both directions). -/
theorem link_chain {r u : Nat} (hr : r ≠ w) (hp : Reach (K.link w).facets r u) :
    ∀ f g, f ∈ toSurf K → g ∈ toSurf K → Topology2D.memF w f = true → Topology2D.memF w g = true →
      Topology2D.memF r f = true → Topology2D.memF u g = true →
      Relation.ReflTransGen (Topology2D.LAdj (toSurf K) w) f g ∧
        Relation.ReflTransGen (Topology2D.LAdj (toSurf K) w) g f := by
  induction hp with
  | base =>
    intro f g hf hg hwf hwg hrf hrg
    exact share w _ hf hg hwf hwg hrf hrg hr
  | @step a b _ hab ih =>
    intro f g hf hg hwf hwg hrf hbg
    obtain ⟨t, ht, hw, ha, hb, -, hbw⟩ := link_adj w hab
    have hh : toFace t ∈ toSurf K := List.mem_map_of_mem ht
    obtain ⟨p1, p2⟩ := ih f (toFace t) hf hh hwf ((memF_toFace hs ht w).2 hw) hrf
      ((memF_toFace hs ht a).2 ha)
    obtain ⟨q1, q2⟩ := share w _ hh hg ((memF_toFace hs ht w).2 hw) hwg ((memF_toFace hs ht b).2 hb)
      hbg hbw
    exact ⟨p1.trans q1, q2.trans p2⟩

omit hs in
/-- Some vertex of a triangle other than `w`. -/
theorem other_vert {t : List Nat} (h1 : incr t = true) (h2 : t.length = 3) : ∃ a ∈ t, a ≠ w := by
  obtain ⟨a, b, c, rfl, hab, -⟩ := tri_of h1 h2
  by_cases e : a = w
  · exact ⟨b, by simp, fun e' => Nat.ne_of_lt hab (e.trans e'.symm)⟩
  · exact ⟨a, List.mem_cons_self, e⟩

theorem linkConn_toSurf (h4 : ∀ v ∈ K.verts, connectedOn (K.link v).facets (K.link v).verts = true) :
    Topology2D.LinkConn (toSurf K) := by
  intro w f g hf hg hwf hwg
  obtain ⟨t, ht, rfl⟩ := mem_toSurf.1 hf
  obtain ⟨t', ht', rfl⟩ := mem_toSurf.1 hg
  have hwt := (memF_toFace hs ht w).1 hwf
  have hwt' := (memF_toFace hs ht' w).1 hwg
  obtain ⟨a, ha, haw⟩ := other_vert w (hs t ht).1 (hs t ht).2
  obtain ⟨c, hc, hcw⟩ := other_vert w (hs t' ht').1 (hs t' ht').2
  have hav : a ∈ (K.link w).verts := (mem_verts _ a).2 ⟨eraseN w t, (mem_link K w _).2 ⟨t, ht, hwt, rfl⟩,
    (mem_eraseN w a t).2 ⟨ha, haw⟩⟩
  have hcv : c ∈ (K.link w).verts := (mem_verts _ c).2 ⟨eraseN w t', (mem_link K w _).2 ⟨t', ht', hwt', rfl⟩,
    (mem_eraseN w c t').2 ⟨hc, hcw⟩⟩
  have hconn := h4 w ((mem_verts K w).2 ⟨t, ht, hwt⟩)
  revert hav hcv hconn
  cases hvs : (K.link w).verts with
  | nil => intro hav; exact absurd hav List.not_mem_nil
  | cons r rest =>
    intro hav hcv hconn
    have hrv : r ∈ (K.link w).verts := hvs ▸ List.mem_cons_self
    obtain ⟨t0, ht0, hw0, hr0, hrw⟩ := link_vert w hrv
    have h0 : toFace t0 ∈ toSurf K := List.mem_map_of_mem ht0
    have hsound := connectedOn_sound _ r rest hconn
    obtain ⟨-, p2⟩ := link_chain hs w hrw (hsound a hav) (toFace t0) (toFace t) h0 hf
      ((memF_toFace hs ht0 w).2 hw0) hwf ((memF_toFace hs ht0 r).2 hr0) ((memF_toFace hs ht a).2 ha)
    obtain ⟨q1, -⟩ := link_chain hs w hrw (hsound c hcv) (toFace t0) (toFace t') h0 hg
      ((memF_toFace hs ht0 w).2 hw0) hwg ((memF_toFace hs ht0 r).2 hr0) ((memF_toFace hs ht' c).2 hc)
    exact p2.trans q1

end LinkChain

/-! ### Connectivity of the 1-skeleton -/

theorem skel_chain {K : Cx} (hs : Shape3 K) {r u : Nat} (hp : Reach K.edges r u) :
    Relation.ReflTransGen (Topology2D.Adj (toSurf K)) r u ∧
      Relation.ReflTransGen (Topology2D.Adj (toSurf K)) u r := by
  induction hp with
  | base => exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | @step a b _ hab ih =>
    have key : ∀ x y, [x, y] ∈ K.edges →
        Topology2D.Adj (toSurf K) x y ∧ Topology2D.Adj (toSurf K) y x := by
      intro x y he
      obtain ⟨t, ht, u, v, huv, hlt, hu, hv⟩ := edge_shape hs he
      simp only [List.cons.injEq, and_true] at huv
      obtain ⟨rfl, rfl⟩ := huv
      have hx := (memF_toFace hs ht x).2 hu
      have hy := (memF_toFace hs ht y).2 hv
      have hm : toFace t ∈ toSurf K := List.mem_map_of_mem ht
      exact ⟨⟨Nat.ne_of_lt hlt, _, hm, hx, hy⟩, ⟨fun e => Nat.ne_of_lt hlt e.symm, _, hm, hy, hx⟩⟩
    rcases hab with h | h
    · obtain ⟨k1, k2⟩ := key a b h
      exact ⟨ih.1.tail k1, Relation.ReflTransGen.head k2 ih.2⟩
    · obtain ⟨k1, k2⟩ := key b a h
      exact ⟨ih.1.tail k2, Relation.ReflTransGen.head k1 ih.2⟩

theorem conn_toSurf {K : Cx} (hs : Shape3 K) (h5 : connectedOn K.edges K.verts = true) :
    Topology2D.Conn (toSurf K) := by
  intro x y hx hy
  rw [mem_VL_toSurf hs] at hx hy
  revert hx hy h5
  cases hvs : K.verts with
  | nil => intro _ hx; exact absurd hx List.not_mem_nil
  | cons r rest =>
    intro h5 hx hy
    have hsound := connectedOn_sound _ r rest h5
    exact (skel_chain hs (hsound x hx)).2.trans (skel_chain hs (hsound y hy)).1

/-! ### The bridge: `sphere2` ⇒ `Closed ∧ Conn ∧ χ = 2` -/

theorem edge2_toSurf {K : Cx} (hs : Shape3 K) (h3 : ∀ e ∈ K.edges, K.degree e = 2) :
    Topology2D.Edge2 (toSurf K) := by
  intro x y hxy
  rw [cnt_toSurf hs]
  cases hd : K.degree [x, y] with
  | zero => exact Or.inl rfl
  | succ m =>
    right
    have hne : countP (subN [x, y]) K.facets ≠ 0 := by
      show K.degree [x, y] ≠ 0
      rw [hd]; exact Nat.succ_ne_zero m
    obtain ⟨t, ht, hsub⟩ := countP_pos _ hne
    rw [subN_iff] at hsub
    have hx := hsub x List.mem_cons_self
    have hy := hsub y (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨a, b, c, rfl, -, -⟩ := tri_of (hs _ ht).1 (hs _ ht).2
    rw [← hd]
    rcases edge_of_tri3 hx hy hxy with h | h
    · exact h3 _ ((mem_faces K 2 _).2 ⟨_, ht, h⟩)
    · rw [← cnt_toSurf hs, Topology2D.cnt_comm, cnt_toSurf hs]
      exact h3 _ ((mem_faces K 2 _).2 ⟨_, ht, h⟩)

/-- **Bridge.** A closed connected surface in the sense of the Topology3D checker is closed and
connected in the sense of Topology2D, with the same Euler characteristic. -/
theorem closedSurface_toSurf {K : Cx} (h : closedSurface K = true) :
    Topology2D.WF (toSurf K) ∧ Topology2D.Edge2 (toSurf K) ∧ Topology2D.LinkConn (toSurf K) ∧
      Topology2D.Conn (toSurf K) ∧ Topology2D.chi (toSurf K) = euler2 K := by
  have hs : Shape3 K := (closedSurface_sound h).facet_shape
  simp only [closedSurface, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨-, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨⟨okF_toSurf hs, ?_⟩, edge2_toSurf hs h3, linkConn_toSurf hs h4, conn_toSurf hs h5, chi_toSurf hs⟩
  exact nodup_map_on toFace (fun x hx y hy => toFace_inj hs hx hy) (nodup_of_dedupL_length h2)

/-- **`sphere2_sound`.** The 3-D link test implies the hypotheses of the 2-D classification theorem. -/
theorem sphere2_sound {K : Cx} (h : sphere2 K = true) :
    Topology2D.Closed (toSurf K) ∧ Topology2D.Conn (toSurf K) ∧ Topology2D.chi (toSurf K) = 2 := by
  have he := sphere2_euler h
  simp only [sphere2, Bool.and_eq_true] at h
  obtain ⟨hwf, he2, hlc, hc, hchi⟩ := closedSurface_toSurf h.1
  rw [he] at hchi
  refine ⟨⟨hwf, fun hnil => ?_, he2, hlc⟩, hc, hchi⟩
  have hl : (toSurf K).length = 0 := by rw [hnil]; rfl
  rw [toSurf_length] at hl
  have hf : K.facets = [] := List.eq_nil_of_length_eq_zero hl
  have hv : K.verts = [] := by unfold Cx.verts; rw [hf]; rfl
  have he' := he
  unfold euler2 at he'
  rw [hv, hf] at he'
  simp only [List.length_nil] at he'
  exact (show False by omega)

/-- The link test as a 2-sphere: `sphere2 L` makes `toSurf L` move-equivalent to `∂Δ³`. -/
theorem sphere2_pequiv {K : Cx} (h : sphere2 K = true) : Topology2D.PEquiv (toSurf K) Topology2D.tet0 :=
  have h' := sphere2_sound h
  Topology2D.sphere_of_chi h'.1 h'.2.1 h'.2.2

/-! ### Vertex links of closed combinatorial 3-manifolds -/

theorem closed3_link_sphere2 {T : Cx} (h : Closed3 T) {v : Nat} (hv : v < T.n) : sphere2 (T.link v) = true := by
  have h0 := h
  simp only [Closed3, closed3, Bool.and_eq_true, List.all_eq_true] at h0
  exact h0.1.2 v ((mem_rangeL _ _).2 hv)

/-- Every vertex link of a closed combinatorial 3-manifold satisfies the 2-D hypotheses. -/
theorem link_surf {T : Cx} (h : Closed3 T) :
    ∀ v, v < T.n → Topology2D.Closed (toSurf (T.link v)) ∧ Topology2D.Conn (toSurf (T.link v)) ∧
      Topology2D.chi (toSurf (T.link v)) = 2 :=
  fun _ hv => sphere2_sound (closed3_link_sphere2 h hv)

/-- **Link theorem.** Every vertex link of a closed combinatorial 3-manifold is move-equivalent to `∂Δ³`. -/
theorem link_sphere {T : Cx} (h : Closed3 T) :
    ∀ v, v < T.n → Topology2D.PEquiv (toSurf (T.link v)) Topology2D.tet0 :=
  fun _ hv => sphere2_pequiv (closed3_link_sphere2 h hv)

/-- The same, quantified over the vertices that occur in a tetrahedron. -/
theorem link_sphere_verts {T : Cx} (h : Closed3 T) :
    ∀ v ∈ T.verts, Topology2D.PEquiv (toSurf (T.link v)) Topology2D.tet0 := by
  intro v hv
  obtain ⟨t, ht, hvt⟩ := (mem_verts T v).1 hv
  exact link_sphere h v (((closed3_sound h).facet_shape t ht).2.2 v hvt)

/-- `Closed3Spec` strengthened by the 2-D classification of the vertex links. -/
structure Closed3Spec' (T : Cx) : Prop extends Closed3Spec T where
  link_surf : ∀ v, v < T.n → Topology2D.Closed (toSurf (T.link v)) ∧ Topology2D.Conn (toSurf (T.link v)) ∧
    Topology2D.chi (toSurf (T.link v)) = 2
  link_pequiv : ∀ v, v < T.n → Topology2D.PEquiv (toSurf (T.link v)) Topology2D.tet0

theorem closed3_sound' {T : Cx} (h : Closed3 T) : Closed3Spec' T :=
  { closed3_sound h with link_surf := link_surf h, link_pequiv := link_sphere h }

/-! ### Kernel sanity checks -/

/-- The Topology2D checker, applied to every vertex link. -/
def linksSurfB (T : Cx) : Bool :=
  (rangeL T.n).all (fun v => Topology2D.surfB (toSurf (T.link v)) && decide (Topology2D.chi (toSurf (T.link v)) = 2))

theorem linksSurfB_sound {T : Cx} (h : linksSurfB T = true) :
    ∀ v, v < T.n → Topology2D.PEquiv (toSurf (T.link v)) Topology2D.tet0 := by
  intro v hv
  have h' := List.all_eq_true.1 h v ((mem_rangeL _ _).2 hv)
  rw [Bool.and_eq_true, decide_eq_true_eq] at h'
  have hs := Topology2D.surfB_sound h'.1
  exact Topology2D.sphere_of_chi hs.1 hs.2 h'.2

theorem bdry4simplex_link0 : toSurf (bdry4simplex.link 0) = [(1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4)] := by
  decide +kernel

theorem bdry4simplex_linksSurfB : linksSurfB bdry4simplex = true := by decide +kernel

theorem subdiv13_linksSurfB : linksSurfB subdiv13 = true := by decide +kernel

/-- Links of `∂Δ⁴` via the theorem. -/
theorem bdry4simplex_links : ∀ v, v < bdry4simplex.n → Topology2D.PEquiv (toSurf (bdry4simplex.link v)) Topology2D.tet0 :=
  link_sphere bdry4simplex_closed

/-- Links of `∂Δ⁴` via the independent Topology2D checker. -/
theorem bdry4simplex_links' : ∀ v, v < bdry4simplex.n → Topology2D.PEquiv (toSurf (bdry4simplex.link v)) Topology2D.tet0 :=
  linksSurfB_sound bdry4simplex_linksSurfB

/-- Links of the 13-tetrahedron subdivision via the theorem. -/
theorem subdiv13_links : ∀ v, v < subdiv13.n → Topology2D.PEquiv (toSurf (subdiv13.link v)) Topology2D.tet0 :=
  link_sphere subdiv13_closed

/-- Links of the 13-tetrahedron subdivision via the independent Topology2D checker. -/
theorem subdiv13_links' : ∀ v, v < subdiv13.n → Topology2D.PEquiv (toSurf (subdiv13.link v)) Topology2D.tet0 :=
  linksSurfB_sound subdiv13_linksSurfB

theorem subdiv13_closed3Spec' : Closed3Spec' subdiv13 := closed3_sound' subdiv13_closed

end TDLean.Topology3D
