/-
  TDLean.Topology2D.Sphere -- the 2-dimensional Poincaré theorem for combinatorial surfaces.

  Main results (all choice-free):
  * `sphere_of_acyc`  : a closed surface with connected 1-skeleton and `H₁(S; F₂) = 0` is
                        bistellar-equivalent to the boundary of the tetrahedron `tet0`;
  * `sphere_of_chi`   : **(T_A)** a closed connected surface with `χ = 2` is bistellar-equivalent
                        to `∂Δ³`;
  * `chi_of_acyc`     : **(T_B, homological form)** `H₁(S; F₂) = 0 ⇒ χ(S) = 2`;
  * `chi_le_two'`     : `χ ≤ 2` for every closed connected surface.

  ## Proof of the reduction (no Jordan curve theorem needed)
  Fix a vertex `v` and three consecutive triangles `v x₀ x₁, v x₁ x₂, v x₂ x₃` around it.
  * If `x₃ = x₀`, `v` has degree 3 (parity link condition).  Either `x₀x₁x₂` is a face, and then
    (parity connectivity) the surface is the tetrahedron, or the 3-1 move removes `v`.
  * Otherwise one of the flips `v x₁ → x₀ x₂` or `v x₂ → x₁ x₃` is legal and lowers `deg v`,
    unless both diagonals `x₀x₂` and `x₁x₃` are edges.  That case is impossible when
    `H₁(F₂) = 0` (`sep`): the cycle `∂(v x₀ x₂)` bounds a face set `K`; `K` is constant around the
    vertices `x₁` and `x₃` (they are off the cycle) but takes different values on the two faces at
    `v x₂`, while some face contains both `x₁` and `x₃`.
  Every move preserves `Inv` (`Moves.lean`); `χ = 2 ⇒ H₁ = 0` is `LinAlg.acyc_of_chi`.
-/
import TDLean.Topology2D.LinAlg
import TDLean.Topology2D.Moves

namespace TDLean.Topology2D

/-! ## Faces around a vertex -/

theorem mk_swap12 {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : mk a b c = mk b a c :=
  mk_eq_mk hab hac hbc hab.symm hbc hac (fun x => by
    cases decide (x = a) <;> cases decide (x = b) <;> cases decide (x = c) <;> rfl)

theorem mk_swap23 {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : mk a b c = mk a c b :=
  mk_eq_mk hab hac hbc hac hab hbc.symm (fun x => by
    cases decide (x = a) <;> cases decide (x = b) <;> cases decide (x = c) <;> rfl)

theorem mk_ne_of {f g : Face} {t : Nat} (h1 : memF t f = true) (h2 : memF t g = false) : f ≠ g :=
  fun e => by rw [e, h2] at h1; exact Bool.false_ne_true h1

/-- A well-formed face through `v` and `x` is `mk v x y` for its third vertex `y`. -/
theorem third {g : Face} (hg : okF g) {v x : Nat} (hv : memF v g = true) (hx : memF x g = true)
    (hvx : v ≠ x) : ∃ y, v ≠ y ∧ x ≠ y ∧ g = mk v x y := by
  obtain ⟨p, q, r⟩ := g
  unfold okF at hg
  simp only at hg
  obtain ⟨h1, h2⟩ := hg
  rw [memF_iff] at hv hx
  simp only at hv hx
  have key : ∀ y, v ≠ y → x ≠ y →
      (∀ t, memF t (p, q, r) = (decide (t = v) || decide (t = x) || decide (t = y))) →
      ∃ y, v ≠ y ∧ x ≠ y ∧ (p, q, r) = mk v x y :=
    fun y h1 h2 h => ⟨y, h1, h2, eq_mk ⟨by omega, by omega⟩ hvx h1 h2 h⟩
  unfold memF at key
  simp only at key
  rcases hv with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hvx
    | exact key r (by omega) (by omega) (fun t => by
        cases decide (t = v) <;> cases decide (t = x) <;> cases decide (t = r) <;> rfl)
    | exact key q (by omega) (by omega) (fun t => by
        cases decide (t = v) <;> cases decide (t = x) <;> cases decide (t = q) <;> rfl)
    | exact key p (by omega) (by omega) (fun t => by
        cases decide (t = v) <;> cases decide (t = x) <;> cases decide (t = p) <;> rfl)
    | skip
  all_goals first
    | exact key r (by omega) (by omega) (fun t => by
        cases decide (t = p) <;> cases decide (t = q) <;> cases decide (t = r) <;> rfl)
    | exact key q (by omega) (by omega) (fun t => by
        cases decide (t = p) <;> cases decide (t = q) <;> cases decide (t = r) <;> rfl)
    | exact key p (by omega) (by omega) (fun t => by
        cases decide (t = p) <;> cases decide (t = q) <;> cases decide (t = r) <;> rfl)

/-- A face through `v` is `mk v x₀ x₁`. -/
theorem face_at {f : Face} (hf : okF f) {v : Nat} (hv : memF v f = true) :
    ∃ x0 x1, v ≠ x0 ∧ v ≠ x1 ∧ x0 ≠ x1 ∧ f = mk v x0 x1 := by
  obtain ⟨p, q, r⟩ := f
  have hf' := hf
  unfold okF at hf'
  simp only at hf'
  rw [memF_iff] at hv
  simp only at hv
  have hx : ∃ x, v ≠ x ∧ memF x (p, q, r) = true := by
    rcases hv with rfl | rfl | rfl
    · exact ⟨q, by omega, by unfold memF; simp⟩
    · exact ⟨p, by omega, by unfold memF; simp⟩
    · exact ⟨p, by omega, by unfold memF; simp⟩
  obtain ⟨x, hvx, hxm⟩ := hx
  obtain ⟨y, hvy, hxy, e⟩ := third hf (by rw [memF_iff]; exact hv) hxm hvx
  exact ⟨x, y, hvx, hvy, hxy, e⟩

/-- The other face on an edge. -/
theorem other_face {S : List Face} (hwf : WF S) (he : Edge2 S) {f : Face} (hf : f ∈ S) {x y : Nat}
    (hxy : x ≠ y) (hx : memF x f = true) (hy : memF y f = true) :
    ∃ g ∈ S, g ≠ f ∧ memF x g = true ∧ memF y g = true := by
  have h2 := cnt_two he hxy hf hx hy
  have hf' : f ∈ S.filter (fun f => memF x f && memF y f) :=
    List.mem_filter.2 ⟨hf, by rw [hx, hy]; rfl⟩
  obtain ⟨g, hg, hgf⟩ := two_other (hwf.2.filter _) h2 hf'
  obtain ⟨hgS, hgxy⟩ := List.mem_filter.1 hg
  rw [Bool.and_eq_true] at hgxy
  exact ⟨g, hgS, hgf, hgxy.1, hgxy.2⟩

/-- Sums against the indicator of a sublist. -/
theorem sx_ind {S L : List Face} (hS : S.Nodup) (hL : L.Nodup) (hsub : ∀ f ∈ L, f ∈ S)
    (g : Face → Bool) : sx S (fun f => memB f L && g f) = sx L g := by
  rw [sx_and_filter]
  refine sx_same g (hS.filter _) hL (fun f => ?_)
  rw [List.mem_filter, memB_iff]
  exact ⟨fun h => h.2, fun h => ⟨hsub f h, h⟩⟩

/-! ## Degree -/

/-- The number of faces at `v`. -/
def deg (S : List Face) (v : Nat) : Nat := (S.filter (memF v)).length

theorem deg_cons (f : Face) (L : List Face) (v : Nat) : deg (f :: L) v = (memF v f).toNat + deg L v := by
  unfold deg
  rw [List.filter_cons]
  cases h : memF v f
  · simp only [Bool.toNat_false, Nat.zero_add]; rfl
  · simp only [if_true, List.length_cons, Bool.toNat_true]; omega

theorem deg_same {S S' : List Face} (hn : S.Nodup) (hn' : S'.Nodup) (hs : ∀ f, f ∈ S ↔ f ∈ S')
    (v : Nat) : deg S v = deg S' v := by
  unfold deg
  refine length_same (hn.filter _) (hn'.filter _) (fun f => ?_)
  rw [List.mem_filter, List.mem_filter, hs]

/-! ## Reordering helpers -/

/-- `S` minus some faces, as a filter. -/
def drop3 (S : List Face) (f1 f2 f3 : Face) : List Face :=
  S.filter (fun f => !(decide (f = f1) || decide (f = f2) || decide (f = f3)))

theorem mem_drop3 {S : List Face} {f1 f2 f3 f : Face} :
    f ∈ drop3 S f1 f2 f3 ↔ f ∈ S ∧ f ≠ f1 ∧ f ≠ f2 ∧ f ≠ f3 := by
  unfold drop3
  rw [List.mem_filter]
  by_cases h1 : f = f1 <;> by_cases h2 : f = f2 <;> by_cases h3 : f = f3 <;> simp [h1, h2, h3]

theorem split3 {S : List Face} (hn : S.Nodup) {f1 f2 f3 : Face} (h1 : f1 ∈ S) (h2 : f2 ∈ S)
    (h3 : f3 ∈ S) (h12 : f1 ≠ f2) (h13 : f1 ≠ f3) (h23 : f2 ≠ f3) :
    (f1 :: f2 :: f3 :: drop3 S f1 f2 f3).Nodup ∧
      ∀ f, f ∈ S ↔ f ∈ f1 :: f2 :: f3 :: drop3 S f1 f2 f3 := by
  refine ⟨?_, fun f => ?_⟩
  · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, hn.filter _⟩⟩⟩
    · intro h
      rcases List.mem_cons.1 h with h | h
      · exact h12 h
      rcases List.mem_cons.1 h with h | h
      · exact h13 h
      · exact (mem_drop3.1 h).2.1 rfl
    · intro h
      rcases List.mem_cons.1 h with h | h
      · exact h23 h
      · exact (mem_drop3.1 h).2.2.1 rfl
    · intro h; exact (mem_drop3.1 h).2.2.2 rfl
  · constructor
    · intro hf
      by_cases e1 : f = f1
      · rw [e1]; exact List.mem_cons_self
      by_cases e2 : f = f2
      · rw [e2]; simp
      by_cases e3 : f = f3
      · rw [e3]; simp
      simp only [List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (mem_drop3.2 ⟨hf, e1, e2, e3⟩)))
    · intro hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact h1
      rcases List.mem_cons.1 hf with rfl | hf
      · exact h2
      rcases List.mem_cons.1 hf with rfl | hf
      · exact h3
      · exact (mem_drop3.1 hf).1

/-- Removing two faces (the third slot repeats the second). -/
theorem split2 {S : List Face} (hn : S.Nodup) {f1 f2 : Face} (h1 : f1 ∈ S) (h2 : f2 ∈ S)
    (h12 : f1 ≠ f2) :
    (f1 :: f2 :: drop3 S f1 f2 f2).Nodup ∧ ∀ f, f ∈ S ↔ f ∈ f1 :: f2 :: drop3 S f1 f2 f2 := by
  refine ⟨?_, fun f => ?_⟩
  · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, hn.filter _⟩⟩
    · intro h
      rcases List.mem_cons.1 h with h | h
      · exact h12 h
      · exact (mem_drop3.1 h).2.1 rfl
    · intro h; exact (mem_drop3.1 h).2.2.1 rfl
  · constructor
    · intro hf
      by_cases e1 : f = f1
      · rw [e1]; exact List.mem_cons_self
      by_cases e2 : f = f2
      · rw [e2]; simp
      simp only [List.mem_cons]
      exact Or.inr (Or.inr (mem_drop3.2 ⟨hf, e1, e2, e2⟩))
    · intro hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact h1
      rcases List.mem_cons.1 hf with rfl | hf
      · exact h2
      · exact (mem_drop3.1 hf).1


theorem nodup_of_map {α β : Type} (g : α → β) {L : List α} (h : (L.map g).Nodup) : L.Nodup :=
  List.Pairwise.of_map g (fun _ _ h e => h (congrArg g e)) h

/-! ## The tetrahedron and relabelling -/

/-- The boundary of the tetrahedron on four labels. -/
def tetL (a b c d : Nat) : List Face := [mk a b c, mk a b d, mk a c d, mk b c d]

/-- The standard `∂Δ³` on the labels `0, 1, 2, 3`. -/
def tet0 : List Face := tetL 0 1 2 3

section Tet

variable {a b c d : Nat} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
  (hcd : c ≠ d)
include hab hac had hbc hbd hcd

theorem tetL_nodup : (tetL a b c d).Nodup := by
  apply nodup_of_map (fun f => (memF a f, memF b f, memF c f, memF d f))
  simp [tetL, memF_mk, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm,
    hbd.symm, hcd.symm]

/-- Transposition of the first two labels. -/
theorem tetL_swap12 : PEquiv (tetL a b c d) (tetL b a c d) := by
  refine PEquiv.step (Step.same (tetL_nodup hab hac had hbc hbd hcd)
    (tetL_nodup hab.symm hbc hbd hac had hcd) (fun f => ?_))
  unfold tetL
  rw [mk_swap12 hab hac hbc, mk_swap12 hab had hbd]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor <;> rintro (h | h | h | h) <;> simp [h]

theorem tetL_swap23 : PEquiv (tetL a b c d) (tetL a c b d) := by
  refine PEquiv.step (Step.same (tetL_nodup hab hac had hbc hbd hcd)
    (tetL_nodup hac hab had hbc.symm hcd hbd) (fun f => ?_))
  unfold tetL
  rw [mk_swap23 hab hac hbc, mk_swap12 hbc hbd hcd]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor <;> rintro (h | h | h | h) <;> simp [h]

theorem tetL_swap34 : PEquiv (tetL a b c d) (tetL a b d c) := by
  refine PEquiv.step (Step.same (tetL_nodup hab hac had hbc hbd hcd)
    (tetL_nodup hab had hac hbd hbc hcd.symm) (fun f => ?_))
  unfold tetL
  rw [mk_swap23 hab had hbd, mk_swap23 hac had hcd, mk_swap23 hbc hbd hcd]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor <;> rintro (h | h | h | h) <;> simp [h]

/-- Replacing the first label by a fresh one (a 1-3 move followed by a 3-1 move). -/
theorem tetL_repl1 {x : Nat} (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d) :
    PEquiv (tetL a b c d) (tetL x b c d) := by
  have s1 : Step (mk x b c :: mk x c d :: mk x b d :: [mk a b c, mk a b d, mk a c d])
      (mk b c d :: [mk a b c, mk a b d, mk a c d]) := by
    refine Step.rem hxb hxc hxd hbc hbd hcd (fun f hf => ?_) (fun h => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp [memF_mk, hxa, hxb, hxc, hxd]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h <;> have := congrArg (memF a) h <;>
        simp [memF_mk, hab, hac, had] at this
  have s2 : Step (mk a b c :: mk a c d :: mk a b d :: [mk x b c, mk x c d, mk x b d])
      (mk b c d :: [mk x b c, mk x c d, mk x b d]) := by
    refine Step.rem hab hac had hbc hbd hcd (fun f hf => ?_) (fun h => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp [memF_mk, hab, hac, had, hxa.symm]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h <;> have := congrArg (memF x) h <;>
        simp [memF_mk, hxb, hxc, hxd] at this
  have nd : ∀ L : List Face, (L.map (fun f => (memF a f, memF b f, memF c f, memF d f,
      memF x f))).Nodup → L.Nodup := fun L h => nodup_of_map _ h
  have e1 : PEquiv (tetL a b c d) (mk b c d :: [mk a b c, mk a b d, mk a c d]) := by
    refine PEquiv.step (Step.same (tetL_nodup hab hac had hbc hbd hcd) (nd _ ?_) (fun f => ?_))
    · simp [memF_mk, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm,
        hbd.symm, hcd.symm]
    · unfold tetL
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor <;> rintro (h | h | h | h) <;> simp [h]
  have e2 : PEquiv (mk x b c :: mk x c d :: mk x b d :: [mk a b c, mk a b d, mk a c d])
      (mk a b c :: mk a c d :: mk a b d :: [mk x b c, mk x c d, mk x b d]) := by
    refine PEquiv.step (Step.same (nd _ ?_) (nd _ ?_) (fun f => ?_))
    · simp [memF_mk, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm,
        hbd.symm, hcd.symm, hxa, hxb, hxc, hxd, hxa.symm, hxb.symm, hxc.symm, hxd.symm]
    · simp [memF_mk, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm,
        hbd.symm, hcd.symm, hxa, hxb, hxc, hxd, hxa.symm, hxb.symm, hxc.symm, hxd.symm]
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor <;> rintro (h | h | h | h | h | h) <;> simp [h]
  have e3 : PEquiv (mk b c d :: [mk x b c, mk x c d, mk x b d]) (tetL x b c d) := by
    refine PEquiv.step (Step.same (nd _ ?_) (tetL_nodup hxb hxc hxd hbc hbd hcd) (fun f => ?_))
    · simp [memF_mk, hbc, hbd, hcd, hbc.symm, hbd.symm, hcd.symm, hxb, hxc, hxd, hxb.symm,
        hxc.symm, hxd.symm]
    · unfold tetL
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor <;> rintro (h | h | h | h) <;> simp [h]
  exact e1.trans ((PEquiv.step s1).symm.trans (e2.trans ((PEquiv.step s2).trans e3)))

end Tet

section Relabel

variable {a b c d x : Nat}

theorem tetL_repl2 (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d) :
    PEquiv (tetL a b c d) (tetL a x c d) :=
  (tetL_swap12 hab hac had hbc hbd hcd).trans
    ((tetL_repl1 hab.symm hbc hbd hac had hcd hxb hxa hxc hxd).trans
      (tetL_swap12 hxa hxc hxd hac had hcd))

theorem tetL_repl3 (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d) :
    PEquiv (tetL a b c d) (tetL a b x d) :=
  (tetL_swap23 hab hac had hbc hbd hcd).trans
    ((tetL_repl2 hac hab had hbc.symm hcd hbd hxa hxc hxb hxd).trans
      (tetL_swap23 hxa.symm hab had hxb hxd hbd))

theorem tetL_repl4 (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d) :
    PEquiv (tetL a b c d) (tetL a b c x) :=
  (tetL_swap34 hab hac had hbc hbd hcd).trans
    ((tetL_repl3 hab had hac hbd hbc hcd.symm hxa hxb hxd hxc).trans
      (tetL_swap34 hab hxa.symm hac hxb.symm hbc hxc))

/-- Any tetrahedron boundary on four distinct labels is equivalent to `tet0`. -/
theorem tetL_tet0 (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : PEquiv (tetL a b c d) tet0 := by
  obtain ⟨M, hM⟩ : ∃ M, M = a + b + c + d + 4 := ⟨_, rfl⟩
  have e1 : PEquiv (tetL a b c d) (tetL M b c d) :=
    tetL_repl1 hab hac had hbc hbd hcd (by omega) (by omega) (by omega) (by omega)
  have e2 : PEquiv (tetL M b c d) (tetL M (M+1) c d) :=
    tetL_repl2 (by omega) (by omega) (by omega) hbc hbd hcd (by omega) (by omega) (by omega)
      (by omega)
  have e3 : PEquiv (tetL M (M+1) c d) (tetL M (M+1) (M+2) d) :=
    tetL_repl3 (by omega) (by omega) (by omega) (by omega) (by omega) hcd (by omega) (by omega)
      (by omega) (by omega)
  have e4 : PEquiv (tetL M (M+1) (M+2) d) (tetL M (M+1) (M+2) (M+3)) :=
    tetL_repl4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have e5 : PEquiv (tetL M (M+1) (M+2) (M+3)) (tetL 0 (M+1) (M+2) (M+3)) :=
    tetL_repl1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have e6 : PEquiv (tetL 0 (M+1) (M+2) (M+3)) (tetL 0 1 (M+2) (M+3)) :=
    tetL_repl2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have e7 : PEquiv (tetL 0 1 (M+2) (M+3)) (tetL 0 1 2 (M+3)) :=
    tetL_repl3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have e8 : PEquiv (tetL 0 1 2 (M+3)) (tetL 0 1 2 3) :=
    tetL_repl4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans e8))))))

end Relabel

/-! ## Local cases of the reduction -/

theorem bool_three : ∀ A B C D : Bool, ((A ^^ C) ^^ (B ^^ D)) = false → D = false →
    (A ^^ (B ^^ (C ^^ false))) = false := by decide

theorem bool_four : ∀ A B C D : Bool, ((A ^^ C) ^^ (B ^^ D)) = false →
    (A ^^ (B ^^ (C ^^ (D ^^ false)))) = false := by decide

/-- Both endpoints of a pair on a triangle whose three sides are edges lie on a common face. -/
theorem pair_face {S : List Face} {a b c y z : Nat} (hy : memF y (mk a b c) = true)
    (hz : memF z (mk a b c) = true) (hyz : y ≠ z)
    (Fab : ∃ e ∈ S, memF a e = true ∧ memF b e = true)
    (Fac : ∃ e ∈ S, memF a e = true ∧ memF c e = true)
    (Fbc : ∃ e ∈ S, memF b e = true ∧ memF c e = true) :
    ∃ e ∈ S, memF y e = true ∧ memF z e = true := by
  rw [memF_mk] at hy hz
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hy hz
  rcases hy with (rfl | rfl) | rfl <;> rcases hz with (rfl | rfl) | rfl
  all_goals first
    | exact absurd rfl hyz
    | exact Fab | exact Fac | exact Fbc
    | exact let ⟨e, he, h1, h2⟩ := Fab; ⟨e, he, h2, h1⟩
    | exact let ⟨e, he, h1, h2⟩ := Fac; ⟨e, he, h2, h1⟩
    | exact let ⟨e, he, h1, h2⟩ := Fbc; ⟨e, he, h2, h1⟩

/-- **Separation.**  With `H₁(F₂) = 0`, the configuration `v x₀ x₁, v x₁ x₂, v x₂ x₃` with both
diagonals `x₀x₂`, `x₁x₃` present (and `x₃ ≠ x₀`) cannot occur. -/
theorem sep {S : List Face} (hi : Inv S) {v x0 x1 x2 x3 : Nat} (hv0 : v ≠ x0) (hv1 : v ≠ x1)
    (hv2 : v ≠ x2) (hv3 : v ≠ x3) (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h12 : x1 ≠ x2)
    (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (hf : mk v x0 x1 ∈ S) (hg : mk v x1 x2 ∈ S) (hh : mk v x2 x3 ∈ S)
    (hA : ∃ e ∈ S, memF x0 e = true ∧ memF x2 e = true)
    (hB : ∃ e ∈ S, memF x1 e = true ∧ memF x3 e = true) : False := by
  obtain ⟨hwf, -, he, hpl, -, hac⟩ := hi
  have hok := hwf.1
  have mem3 : ∀ t p q r, t = p ∨ t = q ∨ t = r → memF t (mk p q r) = true := by
    intro t p q r h; rw [memF_mk]; rcases h with rfl | rfl | rfl <;> simp
  have hz : ∀ p, bv (mk v x0 x2) p = true → p ∈ EL S := by
    intro p hp
    obtain ⟨hlt, h1, h2⟩ := bv_true hp
    obtain ⟨e, he', e1, e2⟩ := pair_face h1 h2 (Nat.ne_of_lt hlt)
      ⟨_, hf, mem3 _ _ _ _ (Or.inl rfl), mem3 _ _ _ _ (Or.inr (Or.inl rfl))⟩
      ⟨_, hg, mem3 _ _ _ _ (Or.inl rfl), mem3 _ _ _ _ (Or.inr (Or.inr rfl))⟩ hA
    exact mem_EL_of hok he' (bv_of_mem hlt e1 e2)
  obtain ⟨K, hK⟩ := hac (bv (mk v x0 x2)) ⟨hz, d1_bv (nodup_EL S) (okF_mk hv0 hv2 h02) hz⟩
  have hgh : mk v x1 x2 ≠ mk v x2 x3 :=
    mk_ne_of (mem3 _ _ _ _ (Or.inr (Or.inl rfl))) (by rw [memF_mk]; simp [hv1.symm, h12, h13])
  have hxor : (K (mk v x1 x2) ^^ K (mk v x2 x3)) = true := by
    have h2 := cnt_two he hv2 hg (mem3 _ _ _ _ (Or.inl rfl)) (mem3 _ _ _ _ (Or.inr (Or.inr rfl)))
    rw [← (bd_two hwf hv2 h2 hg hh hgh (mem3 _ _ _ _ (Or.inl rfl))
      (mem3 _ _ _ _ (Or.inr (Or.inr rfl))) (mem3 _ _ _ _ (Or.inl rfl))
      (mem3 _ _ _ _ (Or.inr (Or.inl rfl)))).1 K, hK, bv_np _ hv2, memF_mk, memF_mk]
    simp
  have off : ∀ w, w ≠ v → w ≠ x0 → w ≠ x2 → ∀ p : Nat × Nat, (p.1 = w ∨ p.2 = w) →
      bd S K p = false := by
    intro w h1 h2 h3 p hp
    rw [hK]; exact bv_out hp (by rw [memF_mk]; simp [h1, h2, h3])
  obtain ⟨e, heS, he1, he3⟩ := hB
  have k1 := hpl x1 K (off x1 hv1.symm h01.symm h12) _ _ hg heS
    (mem3 _ _ _ _ (Or.inr (Or.inl rfl))) he1
  have k3 := hpl x3 K (off x3 hv3.symm h03.symm h23.symm) _ _ hh heS
    (mem3 _ _ _ _ (Or.inr (Or.inr rfl))) he3
  rw [k1, k3, bxor_self] at hxor
  exact Bool.false_ne_true hxor

/-- A legal flip lowering the degree of `v`: the faces `v b a`, `v b c` with `ac` not an edge. -/
theorem flip_case {S : List Face} (hi : Inv S) {v a b c : Nat} (hva : v ≠ a) (hvb : v ≠ b)
    (hvc : v ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h1 : mk v b a ∈ S)
    (h2 : mk v b c ∈ S) (hne : ∀ e ∈ S, ¬ (memF a e = true ∧ memF c e = true)) :
    ∃ S', PEquiv S S' ∧ Inv S' ∧ S'.length = S.length ∧ deg S' v < deg S v ∧
      ∃ f ∈ S', memF v f = true := by
  have h12 : mk v b a ≠ mk v b c :=
    mk_ne_of (t := a) (by rw [memF_mk]; simp) (by rw [memF_mk]; simp [hva.symm, hab, hac])
  obtain ⟨hnd, hs⟩ := split2 hi.wf.2 h1 h2 h12
  have hR : ∀ f ∈ drop3 S (mk v b a) (mk v b c) (mk v b c),
      ¬ (memF a f = true ∧ memF c f = true) := fun f hf => hne f (mem_drop3.1 hf).1
  have st := Step.flip hvb hva hvc hab.symm hbc hac hR
  have hi' := inv_flip hvb hva hvc hab.symm hbc hac (inv_same hi.wf.2 hnd hs hi) hR
  refine ⟨_, (PEquiv.step (Step.same hi.wf.2 hnd hs)).trans (PEquiv.step st), hi', ?_, ?_,
    ⟨_, List.mem_cons_self, by rw [memF_mk]; simp⟩⟩
  · rw [length_same hi.wf.2 hnd hs]; rfl
  · rw [deg_same hi.wf.2 hnd hs, deg_cons, deg_cons, deg_cons, deg_cons, memF_mk, memF_mk,
      memF_mk, memF_mk]
    simp [hva.symm, hvb.symm, hvc.symm, hva, hvb, hvc]

/-- `v` has degree 3: either the surface is a tetrahedron, or the 3-1 move removes `v`. -/
theorem deg3_case {S : List Face} (hi : Inv S) {v x0 x1 x2 : Nat} (hv0 : v ≠ x0) (hv1 : v ≠ x1)
    (hv2 : v ≠ x2) (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2) (hf : mk v x0 x1 ∈ S)
    (hg : mk v x1 x2 ∈ S) (hh : mk v x0 x2 ∈ S) :
    PEquiv S tet0 ∨ ∃ S', PEquiv S S' ∧ Inv S' ∧ S'.length < S.length := by
  have hnS := hi.wf.2
  have htet := tet_bv hv0 hv1 hv2 h01 h02 h12
  have nd3 : [mk v x0 x1, mk v x1 x2, mk v x0 x2].Nodup := by
    apply nodup_of_map (fun f => (memF v f, memF x0 f, memF x1 f, memF x2 f))
    simp [memF_mk, hv0, hv1, hv2, h01, h02, h12, hv0.symm, hv1.symm, hv2.symm, h01.symm,
      h02.symm, h12.symm]
  have sub3 : ∀ f ∈ [mk v x0 x1, mk v x1 x2, mk v x0 x2], f ∈ S := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> assumption
  have hvt : memF v (mk x0 x1 x2) = false := by rw [memF_mk]; simp [hv0, hv1, hv2]
  -- the three faces are all the faces at `v`
  have hall : ∀ e ∈ S, memF v e = true → e ∈ [mk v x0 x1, mk v x1 x2, mk v x0 x2] := by
    intro e he hve
    have hk := hi.pl v (fun f => memB f [mk v x0 x1, mk v x1 x2, mk v x0 x2]) (fun p hp => by
      show sx S (fun f => memB f _ && bv f p) = false
      rw [sx_ind hnS nd3 sub3]
      exact bool_three _ _ _ _ (htet p) (bv_out hp hvt)) e _ he hf hve
      (by rw [memF_mk]; simp)
    dsimp only at hk
    rw [← memB_iff, hk, memB_iff]; exact List.mem_cons_self
  have h12' : mk v x0 x1 ≠ mk v x1 x2 :=
    mk_ne_of (t := x0) (by rw [memF_mk]; simp) (by rw [memF_mk]; simp [hv0.symm, h01, h02])
  have h13' : mk v x0 x1 ≠ mk v x0 x2 :=
    mk_ne_of (t := x1) (by rw [memF_mk]; simp) (by rw [memF_mk]; simp [hv1.symm, h01.symm, h12])
  have h23' : mk v x1 x2 ≠ mk v x0 x2 :=
    mk_ne_of (t := x1) (by rw [memF_mk]; simp) (by rw [memF_mk]; simp [hv1.symm, h01.symm, h12])
  obtain ⟨hnd, hs⟩ := split3 hnS hf hg hh h12' h13' h23'
  have hRv : ∀ e ∈ drop3 S (mk v x0 x1) (mk v x1 x2) (mk v x0 x2), memF v e = false := by
    intro e he
    obtain ⟨heS, n1, n2, n3⟩ := mem_drop3.1 he
    cases hve : memF v e
    · rfl
    · exfalso
      have := hall e heS hve
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with h | h | h
      · exact n1 h
      · exact n2 h
      · exact n3 h
  by_cases ht : mk x0 x1 x2 ∈ S
  · left
    have nd4 : [mk v x0 x1, mk v x1 x2, mk v x0 x2, mk x0 x1 x2].Nodup := by
      apply nodup_of_map (fun f => (memF v f, memF x0 f, memF x1 f, memF x2 f))
      simp [memF_mk, hv0, hv1, hv2, h01, h02, h12, hv0.symm, hv1.symm, hv2.symm, h01.symm,
        h02.symm, h12.symm]
    have sub4 : ∀ f ∈ [mk v x0 x1, mk v x1 x2, mk v x0 x2, mk x0 x1 x2], f ∈ S := by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> assumption
    have hall4 : ∀ e ∈ S, e ∈ [mk v x0 x1, mk v x1 x2, mk v x0 x2, mk x0 x1 x2] := by
      intro e he
      have hk := hi.pc (fun f => memB f [mk v x0 x1, mk v x1 x2, mk v x0 x2, mk x0 x1 x2])
        (fun p => by
          show sx S (fun f => memB f _ && bv f p) = false
          rw [sx_ind hnS nd4 sub4]
          exact bool_four _ _ _ _ (htet p)) e _ he hf
      dsimp only at hk
      rw [← memB_iff, hk, memB_iff]; exact List.mem_cons_self
    refine (PEquiv.step (Step.same hnS (tetL_nodup hv0 hv1 hv2 h01 h02 h12) (fun e => ?_))).trans
      (tetL_tet0 hv0 hv1 hv2 h01 h02 h12)
    constructor
    · intro he
      have := hall4 e he
      unfold tetL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      rcases this with h | h | h | h <;> simp [h]
    · intro he
      unfold tetL at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> assumption
  · right
    have h4 : mk x0 x1 x2 ∉ drop3 S (mk v x0 x1) (mk v x1 x2) (mk v x0 x2) :=
      fun h => ht (mem_drop3.1 h).1
    have st := Step.rem hv0 hv1 hv2 h01 h02 h12 hRv h4
    have hi' := inv_rem hv0 hv1 hv2 h01 h02 h12 (inv_same hnS hnd hs hi) hRv h4
    refine ⟨_, (PEquiv.step (Step.same hnS hnd hs)).trans (PEquiv.step st), hi', ?_⟩
    rw [length_same hnS hnd hs]
    simp only [List.length_cons]
    omega

/-- One reduction step at a vertex `v`. -/
theorem reduce_step {S : List Face} (hi : Inv S) {v : Nat} {f : Face} (hf : f ∈ S)
    (hvf : memF v f = true) :
    PEquiv S tet0 ∨ (∃ S', PEquiv S S' ∧ Inv S' ∧ S'.length < S.length) ∨
      (∃ S', PEquiv S S' ∧ Inv S' ∧ S'.length = S.length ∧ deg S' v < deg S v ∧
        ∃ f ∈ S', memF v f = true) := by
  have hwf := hi.wf
  have mem3 : ∀ t p q r, t = p ∨ t = q ∨ t = r → memF t (mk p q r) = true := by
    intro t p q r h; rw [memF_mk]; rcases h with rfl | rfl | rfl <;> simp
  obtain ⟨x0, x1, hv0, hv1, h01, rfl⟩ := face_at (hwf.1 f hf) hvf
  obtain ⟨g, hg, hgf, hvg, hx1g⟩ := other_face hwf hi.e2 hf hv1 hvf
    (mem3 _ _ _ _ (Or.inr (Or.inr rfl)))
  obtain ⟨x2, hv2, h12, rfl⟩ := third (hwf.1 g hg) hvg hx1g hv1
  have h02 : x0 ≠ x2 := by
    rintro rfl; exact hgf (mk_swap23 hv1 hv0 h01.symm)
  obtain ⟨h, hh, hhg, hvh, hx2h⟩ := other_face hwf hi.e2 hg hv2 hvg
    (mem3 _ _ _ _ (Or.inr (Or.inr rfl)))
  obtain ⟨x3, hv3, h23, rfl⟩ := third (hwf.1 h hh) hvh hx2h hv2
  have h13 : x1 ≠ x3 := by
    rintro rfl; exact hhg (mk_swap23 hv2 hv1 h12.symm)
  by_cases h03 : x0 = x3
  · subst h03
    have hh' : mk v x0 x2 ∈ S := by rwa [mk_swap23 hv0 hv2 h02]
    rcases deg3_case hi hv0 hv1 hv2 h01 h02 h12 hf hg hh' with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · right; right
    by_cases hA : ∃ e ∈ S, memF x0 e = true ∧ memF x2 e = true
    · by_cases hB : ∃ e ∈ S, memF x1 e = true ∧ memF x3 e = true
      · exact (sep hi hv0 hv1 hv2 hv3 h01 h02 h03 h12 h13 h23 hf hg hh hA hB).elim
      · refine flip_case hi hv1 hv2 hv3 h12 h13 h23 ?_ hh (fun e he hc => hB ⟨e, he, hc⟩)
        rwa [← mk_swap23 hv1 hv2 h12]
    · refine flip_case hi hv0 hv1 hv2 h01 h02 h12 ?_ hg (fun e he hc => hA ⟨e, he, hc⟩)
      rwa [← mk_swap23 hv0 hv1 h01]

/-! ## The main theorems -/

/-- Every surface satisfying the invariant reduces to `∂Δ³`. -/
theorem reduce : ∀ n (S : List Face), S.length < n → Inv S → PEquiv S tet0 := by
  intro n
  induction n with
  | zero => intro S h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro S hl hi
    obtain ⟨f, hf⟩ : ∃ f, f ∈ S := by
      cases S with
      | nil => exact absurd rfl hi.ne
      | cons f L => exact ⟨f, List.mem_cons_self⟩
    have hv : memF f.1 f = true := by unfold memF; simp
    have inner : ∀ k (S' : List Face), S'.length = S.length → deg S' f.1 < k →
        (∃ f' ∈ S', memF f.1 f' = true) → Inv S' → PEquiv S' tet0 := by
      intro k
      induction k with
      | zero => intro S' _ h; exact absurd h (Nat.not_lt_zero _)
      | succ k ihk =>
        intro S' hlen hdeg ⟨f', hf', hvf'⟩ hi'
        rcases reduce_step hi' hf' hvf' with h | ⟨S'', he, hi'', hlt⟩ |
            ⟨S'', he, hi'', hleq, hd, hex⟩
        · exact h
        · exact he.trans (ih S'' (by omega) hi'')
        · exact he.trans (ihk S'' (by omega) (by omega) hex hi'')
    exact inner (deg S f.1 + 1) S rfl (Nat.lt_succ_self _) ⟨f, hf, hv⟩ hi

/-- A closed surface with connected 1-skeleton and `H₁(S; F₂) = 0` is bistellar-equivalent to
the boundary of the tetrahedron. -/
theorem sphere_of_acyc {S : List Face} (hS : Closed S) (hc : Conn S) (hac : Acyc S) :
    PEquiv S tet0 :=
  reduce (S.length + 1) S (Nat.lt_succ_self _)
    ⟨hS.1, hS.2.1, hS.2.2.1, plink_of hS.1 hS.2.2.1 hS.2.2.2,
      pconn_of (plink_of hS.1 hS.2.2.1 hS.2.2.2) hc, hac⟩

/-- **(T_A) 2-dimensional Poincaré theorem, Euler characteristic form.**  A closed connected
combinatorial surface with `χ = 2` is bistellar-equivalent to `∂Δ³`. -/
theorem sphere_of_chi {S : List Face} (hS : Closed S) (hc : Conn S) (hχ : chi S = 2) :
    PEquiv S tet0 :=
  sphere_of_acyc hS hc (acyc_of_chi hS hc (by omega))

/-- **(T_B, homological form)** `H₁(S; F₂) = 0` forces `χ(S) = 2`. -/
theorem chi_of_acyc {S : List Face} (hS : Closed S) (hc : Conn S) (hac : Acyc S) : chi S = 2 :=
  (acyc_iff_chi hS hc).1 hac

/-- `χ ≤ 2` for every closed connected surface. -/
theorem chi_le_two' {S : List Face} (hS : Closed S) (hc : Conn S) : chi S ≤ 2 :=
  chi_le_two hS hc

/-- For closed connected surfaces, `χ = 2 ↔ H₁(S; F₂) = 0`. -/
theorem sphere_iff_chi {S : List Face} (hS : Closed S) (hc : Conn S) :
    chi S = 2 ↔ Acyc S :=
  (acyc_iff_chi hS hc).symm

end TDLean.Topology2D
