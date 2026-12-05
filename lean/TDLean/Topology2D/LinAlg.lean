/-
  TDLean.Topology2D.LinAlg -- choice-free F₂ linear algebra for combinatorial surfaces.

  * `exch`: Steinitz exchange over F₂ in constructive form: `l.length > m.length` vectors lying in
    the span of `m` admit a nontrivial vanishing combination.  (Coefficients are explicit
    functions; no `Classical.choice`, no mathlib `Module`/`finrank`.)
  * For a closed surface `S` with connected 1-skeleton (`b₀ = 1`, and `PConn` gives `b₂ = 1`):
      - `chi_le_two`     : `χ(S) ≤ 2`;
      - `acyc_of_chi`    : `χ(S) ≥ 2 → H₁(S; F₂) = 0`;
      - `chi_of_acyc`    : `H₁(S; F₂) = 0 → χ(S) = 2`;
      - `acyc_iff_chi`   : `H₁(S; F₂) = 0 ↔ χ(S) = 2`.
    All by counting vectors in `C₁ = F₂^E`: the `F - 1` face boundaries other than a fixed face
    `f₀`, plus `V - 1` edge paths from a base vertex `v₀`, are independent (apply `∂₁`, then use
    `PConn`); and when `H₁ = 0` they span `C₁`.
-/
import TDLean.Topology2D.Surface

namespace TDLean.Topology2D

/-! ## Linear combinations and the exchange lemma -/

/-- The F₂ linear combination `Σ_{a ∈ l} c a · φ a`, evaluated at the coordinate `i`. -/
def lc {α ι : Type} (l : List α) (c : α → Bool) (φ : α → ι → Bool) (i : ι) : Bool :=
  sx l (fun a => c a && φ a i)

theorem lc_comb {β ι : Type} (m : List β) (d₁ d₂ : β → Bool) (k : Bool) (ψ : β → ι → Bool)
    (i : ι) : lc m (fun b => d₁ b ^^ (k && d₂ b)) ψ i = (lc m d₁ ψ i ^^ (k && lc m d₂ ψ i)) := by
  unfold lc
  rw [← sx_and_left, ← sx_xor]
  refine sx_congr _ _ _ (fun b _ => ?_)
  dsimp only
  cases d₁ b <;> cases k <;> cases d₂ b <;> cases ψ b i <;> rfl

theorem lc_xor_coef {β ι : Type} (m : List β) (d₁ d₂ : β → Bool) (ψ : β → ι → Bool) (i : ι) :
    lc m (fun b => d₁ b ^^ d₂ b) ψ i = (lc m d₁ ψ i ^^ lc m d₂ ψ i) := by
  unfold lc
  rw [← sx_xor]
  refine sx_congr _ _ _ (fun b _ => ?_)
  dsimp only
  cases d₁ b <;> cases d₂ b <;> cases ψ b i <;> rfl

/-- Steinitz exchange over F₂: more vectors than spanning vectors forces a relation. -/
theorem exch {α β ι : Type} [DecidableEq α] (ψ : β → ι → Bool) :
    ∀ (m : List β) (l : List α) (φ : α → ι → Bool) (D : α → β → Bool), l.Nodup →
      m.length < l.length → (∀ a ∈ l, ∀ i, φ a i = lc m (D a) ψ i) →
      ∃ c : α → Bool, (∃ a ∈ l, c a = true) ∧ ∀ i, lc l c φ i = false
  | [], l, φ, D, _, hlen, hD => by
    match l, hlen with
    | a :: t, _ =>
      refine ⟨fun _ => true, ⟨a, List.mem_cons_self, rfl⟩, fun i => ?_⟩
      unfold lc
      exact sx_zero _ _ (fun b hb => by rw [hD b hb i]; rfl)
  | b :: m, l, φ, D, hn, hlen, hD => by
    rw [List.length_cons] at hlen
    cases hany : l.any (fun a => D a b)
    · have hall : ∀ a ∈ l, D a b = false := by
        intro a ha
        cases h : D a b
        · rfl
        · have : l.any (fun a => D a b) = true := List.any_eq_true.2 ⟨a, ha, h⟩
          rw [hany] at this; exact absurd this Bool.false_ne_true
      refine exch ψ m l φ D hn (Nat.lt_of_succ_lt hlen) (fun a ha i => ?_)
      rw [hD a ha i]
      show ((D a b && ψ b i) ^^ lc m (D a) ψ i) = lc m (D a) ψ i
      rw [hall a ha, Bool.false_and, Bool.false_xor]
    · obtain ⟨a0, ha0, hDa0⟩ := List.any_eq_true.1 hany
      have hlen' : m.length < (rem a0 l).length := by
        have := length_rem hn ha0; omega
      have hD' : ∀ a ∈ rem a0 l, ∀ i, (φ a i ^^ (D a b && φ a0 i)) =
          lc m (fun b' => D a b' ^^ (D a b && D a0 b')) ψ i := by
        intro a ha i
        have ha' := (mem_rem.1 ha).1
        rw [lc_comb, hD a ha' i, hD a0 ha0 i]
        show (((D a b && ψ b i) ^^ lc m (D a) ψ i) ^^
          (D a b && ((D a0 b && ψ b i) ^^ lc m (D a0) ψ i))) = _
        rw [hDa0]
        cases D a b <;> cases ψ b i <;> cases lc m (D a) ψ i <;> cases lc m (D a0) ψ i <;> rfl
      obtain ⟨c', ⟨a1, ha1, hc1⟩, hrel⟩ := exch ψ m (rem a0 l)
        (fun a i => φ a i ^^ (D a b && φ a0 i)) (fun a b' => D a b' ^^ (D a b && D a0 b'))
        (nodup_rem a0 hn) hlen' hD'
      refine ⟨fun a => if a = a0 then sx (rem a0 l) (fun a => c' a && D a b) else c' a,
        ⟨a1, (mem_rem.1 ha1).1, ?_⟩, fun i => ?_⟩
      · show (if a1 = a0 then _ else c' a1) = true
        rw [if_neg (mem_rem.1 ha1).2]; exact hc1
      · unfold lc
        rw [sx_rem _ hn ha0]
        dsimp only
        rw [if_pos rfl]
        have h1 : sx (rem a0 l) (fun a => (if a = a0 then sx (rem a0 l) (fun a => c' a && D a b)
            else c' a) && φ a i) = sx (rem a0 l) (fun a => (c' a && (φ a i ^^ (D a b && φ a0 i))) ^^
            ((c' a && D a b) && φ a0 i)) := by
          refine sx_congr _ _ _ (fun a ha => ?_)
          rw [if_neg (mem_rem.1 ha).2]
          cases c' a <;> cases φ a i <;> cases D a b <;> cases φ a0 i <;> rfl
        rw [h1, sx_xor, sx_and_right]
        have h2 := hrel i
        unfold lc at h2
        rw [h2]
        generalize sx (rem a0 l) (fun a => c' a && D a b) = s
        cases s <;> cases φ a0 i <;> rfl

/-- Independent vectors in the span of `m` are at most `|m|` many. -/
theorem indep_le {α β ι : Type} [DecidableEq α] (ψ : β → ι → Bool) (m : List β) (l : List α)
    (φ : α → ι → Bool) (D : α → β → Bool) (hn : l.Nodup)
    (hD : ∀ a ∈ l, ∀ i, φ a i = lc m (D a) ψ i)
    (hind : ∀ c : α → Bool, (∀ i, lc l c φ i = false) → ∀ a ∈ l, c a = false) :
    l.length ≤ m.length := by
  rcases Nat.lt_or_ge m.length l.length with h | h
  · obtain ⟨c, ⟨a, ha, hca⟩, hrel⟩ := exch ψ m l φ D hn h hD
    rw [hind c hrel a ha] at hca; exact absurd hca Bool.false_ne_true
  · exact h

/-! ## Generic helpers -/

theorem sx_map {α β : Type} (l : List α) (f : α → β) (g : β → Bool) :
    sx (l.map f) g = sx l (fun a => g (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => show (g (f a) ^^ sx (l.map f) g) = (g (f a) ^^ sx l _); rw [ih]

theorem sx_true {α : Type} {l : List α} {g : α → Bool} (h : sx l g = true) : ∃ a ∈ l, g a = true := by
  induction l with
  | nil => exact absurd h Bool.false_ne_true
  | cons a l ih =>
    cases hg : g a
    · rw [sx_cons, hg, Bool.false_xor] at h
      obtain ⟨b, hb, hgb⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem a hb, hgb⟩
    · exact ⟨a, List.mem_cons_self, hg⟩

theorem sx_pick' {α : Type} [DecidableEq α] (g : α → Bool) (b : α) {l : List α}
    (hn : l.Nodup) (hb : b ∈ l) : sx l (fun a => g a && decide (a = b)) = g b := by
  rw [← sx_pick g b hn hb]
  refine sx_congr _ _ _ (fun a _ => ?_)
  by_cases h : a = b
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- Unit vector of the coordinate `e`. -/
def un (e : Nat × Nat) (i : Nat × Nat) : Bool := decide (e = i)

theorem unit_dec {L : List (Nat × Nat)} (hn : L.Nodup) (w : Nat × Nat → Bool)
    (hw : ∀ p, w p = true → p ∈ L) (i : Nat × Nat) : w i = lc L w un i := by
  unfold lc un
  by_cases hi : i ∈ L
  · rw [sx_congr L _ (fun a => w a && decide (i = a)) (fun a _ => by
      by_cases h : a = i
      · subst h; rfl
      · simp [h, Ne.symm h])]
    exact (sx_pick w i hn hi).symm
  · rw [sx_zero L _ (fun a ha => by
      have : a ≠ i := fun e => hi (e ▸ ha)
      simp [this])]
    cases h : w i
    · rfl
    · exact absurd (hw i h) hi

theorem d1_lc {α : Type} (L : List (Nat × Nat)) (l : List α) (c : α → Bool)
    (φ : α → Nat × Nat → Bool) (t : Nat) :
    d1 L (lc l c φ) t = sx l (fun a => c a && d1 L (φ a) t) := by
  unfold d1 lc
  rw [sx_congr L _ (fun p => sx l (fun a => c a && φ a p && (decide (p.1 = t) || decide (p.2 = t))))
    (fun p _ => (sx_and_right _ _ _).symm), sx_swap]
  refine sx_congr _ _ _ (fun a _ => ?_)
  rw [← sx_and_left]
  refine sx_congr _ _ _ (fun p _ => ?_)
  cases c a <;> rfl

theorem d1_unit {L : List (Nat × Nat)} (hn : L.Nodup) {e : Nat × Nat} (he : e ∈ L) (t : Nat) :
    d1 L (un e) t = (decide (e.1 = t) || decide (e.2 = t)) := by
  unfold d1 un
  rw [sx_congr L _ (fun p => (decide (p.1 = t) || decide (p.2 = t)) && decide (e = p)) (fun p _ => by
    dsimp only; cases decide (e = p) <;> cases (decide (p.1 = t) || decide (p.2 = t)) <;> rfl)]
  exact sx_pick _ e hn he

/-! ## Edge paths -/

theorem path_chain {S : List Face} (hok : ∀ f ∈ S, okF f) {x y : Nat}
    (h : Relation.ReflTransGen (Adj S) x y) :
    ∃ w : Nat × Nat → Bool, (∀ p, w p = true → p ∈ EL S) ∧
      ∀ t, d1 (EL S) w t = (decide (t = x) ^^ decide (t = y)) := by
  induction h with
  | refl =>
    exact ⟨fun _ => false, fun _ h => absurd h Bool.false_ne_true,
      fun t => by rw [d1_zero _ _ (fun _ => rfl), bxor_self]⟩
  | @tail y z _ hyz ih =>
    obtain ⟨w, hw1, hw2⟩ := ih
    obtain ⟨hne, f, hf, hyf, hzf⟩ := hyz
    have he : np y z ∈ EL S := (mem_EL hok).2 ⟨f, hf, by rw [bv_np f hne, hyf, hzf]; rfl⟩
    refine ⟨fun p => w p ^^ un (np y z) p, fun p hp => ?_, fun t => ?_⟩
    · dsimp only at hp
      cases h1 : w p
      · rw [h1, Bool.false_xor] at hp
        unfold un at hp
        rw [decide_eq_true_eq] at hp
        rw [← hp]; exact he
      · exact hw1 p h1
    · rw [d1_xor, hw2, d1_unit (nodup_EL S) he]
      have hnp : (decide ((np y z).1 = t) || decide ((np y z).2 = t)) =
          (decide (t = y) ^^ decide (t = z)) := by
        unfold np
        by_cases hty : t = y
        · subst hty; split <;> simp [hne]
        · by_cases htz : t = z
          · subst htz; split <;> simp [hty, Ne.symm hty]
          · split <;> simp [hty, htz, Ne.symm hty, Ne.symm htz]
      rw [hnp]
      cases decide (t = x) <;> cases decide (t = y) <;> cases decide (t = z) <;> rfl

/-! ## The three counting theorems -/

section Count

variable {S : List Face} (hS : Closed S) (hc : Conn S)

/-- The base face. -/
def f0 (S : List Face) (h : S ≠ []) : Face := S.head h

theorem f0_mem (h : S ≠ []) : f0 S h ∈ S := List.head_mem h

theorem v0_mem (h : S ≠ []) : (f0 S h).1 ∈ VL S :=
  mem_VL.2 ⟨f0 S h, f0_mem h, by unfold memF; simp⟩

/-- Vertex paths from the base vertex. -/
theorem paths_exist (hok : ∀ f ∈ S, okF f) (hc : Conn S) (v0 : Nat) (hv0 : v0 ∈ VL S) :
    ∃ P : Nat → Nat × Nat → Bool, ∀ v ∈ rem v0 (VL S),
      (∀ p, P v p = true → p ∈ EL S) ∧ ∀ t, d1 (EL S) (P v) t = (decide (t = v0) ^^ decide (t = v)) :=
  fin_choice _ _ (fun v hv => path_chain hok (hc v0 v hv0 (mem_rem.1 hv).1))

/-- The boundary of a face set avoiding `f0` is a combination of the other face boundaries. -/
theorem bd_rem_f0 {S : List Face} (hn : S.Nodup) {f₀ : Face} (h0 : f₀ ∈ S) (c : Face → Bool)
    (i : Nat × Nat) :
    bd S (fun f => if f = f₀ then false else c f) i = lc (rem f₀ S) c bv i := by
  unfold bd lc
  dsimp only
  rw [sx_rem _ hn h0, if_pos rfl, Bool.false_and, Bool.false_xor]
  exact sx_congr _ _ _ (fun f hf => by rw [if_neg (mem_rem.1 hf).2])

/-- Applying `∂₁` to a relation kills the path coefficients; `PConn` then kills the face
coefficients. -/
theorem key_rel {S : List Face} (hwf : WF S) (hpc : PConn S) {f₀ : Face} (h0 : f₀ ∈ S)
    {v0 : Nat} (P : Nat → Nat × Nat → Bool)
    (hP : ∀ v ∈ rem v0 (VL S), (∀ p, P v p = true → p ∈ EL S) ∧
      ∀ t, d1 (EL S) (P v) t = (decide (t = v0) ^^ decide (t = v)))
    (c : Face → Bool) (cv : Nat → Bool) (cz : Bool) (z : Nat × Nat → Bool)
    (hz : ∀ t, d1 (EL S) z t = false)
    (hrel : ∀ i, ((lc (rem f₀ S) c bv i ^^ lc (rem v0 (VL S)) cv P i) ^^ (cz && z i)) = false) :
    (∀ v ∈ rem v0 (VL S), cv v = false) ∧ (cz = false → ∀ f ∈ rem f₀ S, c f = false) := by
  have hcv : ∀ v ∈ rem v0 (VL S), cv v = false := by
    intro t ht
    have hd := d1_zero (EL S) _ hrel t
    rw [d1_xor, d1_xor, d1_and, hz, d1_lc, d1_lc] at hd
    rw [sx_zero _ _ (fun f hf => by
      rw [d1_bv (nodup_EL S) (hwf.1 f (mem_rem.1 hf).1)
        (fun p hp => (mem_EL hwf.1).2 ⟨f, (mem_rem.1 hf).1, hp⟩)]; cases c f <;> rfl)] at hd
    rw [sx_congr _ _ (fun v => cv v && decide (t = v)) (fun v hv => by
      rw [(hP v hv).2 t, decide_eq_false (mem_rem.1 ht).2, Bool.false_xor])] at hd
    rw [sx_pick cv t (nodup_rem _ (nodup_VL S)) ht] at hd
    simpa using hd
  refine ⟨hcv, fun hcz f hf => ?_⟩
  have hzero : ∀ i, lc (rem f₀ S) c bv i = false := by
    intro i
    have h := hrel i
    rw [hcz, Bool.false_and, Bool.xor_false] at h
    have hv : lc (rem v0 (VL S)) cv P i = false :=
      sx_zero _ _ (fun v hv => by rw [hcv v hv]; rfl)
    rw [hv, Bool.xor_false] at h
    exact h
  have hK := hpc (fun f => if f = f₀ then false else c f)
    (fun i => by rw [bd_rem_f0 hwf.2 h0]; exact hzero i) f f₀ (mem_rem.1 hf).1 h0
  simp only [if_neg (mem_rem.1 hf).2] at hK
  exact hK

theorem lc_split {α β ι : Type} (l₁ : List α) (l₂ : List β) (c : α ⊕ β → Bool)
    (φ : α ⊕ β → ι → Bool) (i : ι) :
    lc (l₁.map Sum.inl ++ l₂.map Sum.inr) c φ i =
      (lc l₁ (fun a => c (Sum.inl a)) (fun a => φ (Sum.inl a)) i ^^
        lc l₂ (fun b => c (Sum.inr b)) (fun b => φ (Sum.inr b)) i) := by
  unfold lc; rw [sx_append, sx_map, sx_map]

theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) {l : List α}
    (h : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun a b hab e => hab (hf a b e)) h

theorem bool3 {A B C : Bool} (h : (A ^^ (B ^^ (C ^^ false))) = false) : ((A ^^ B) ^^ C) = false := by
  revert h; cases A <;> cases B <;> cases C <;> decide

theorem nodup_split {α β : Type} {l₁ : List α} {l₂ : List β} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) :
    (l₁.map Sum.inl ++ l₂.map Sum.inr).Nodup := by
  rw [List.nodup_append]
  refine ⟨nodup_map_inj (fun _ _ e => Sum.inl.inj e) h₁,
    nodup_map_inj (fun _ _ e => Sum.inr.inj e) h₂, ?_⟩
  intro a ha b hb
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
  obtain ⟨y, _, rfl⟩ := List.mem_map.1 hb
  exact Sum.inl_ne_inr

include hS hc in
/-- **`χ ≤ 2`** for every closed combinatorial surface with connected 1-skeleton. -/
theorem chi_le_two : chi S ≤ 2 := by
  obtain ⟨hwf, hne, he, hl⟩ := hS
  have hpc := pconn_of (plink_of hwf he hl) hc
  have h0 := f0_mem hne
  have hv0 := v0_mem hne
  obtain ⟨P, hP⟩ := paths_exist hwf.1 hc _ hv0
  let φ : Face ⊕ Nat → Nat × Nat → Bool := fun a => Sum.elim bv P a
  have hle := indep_le un (EL S) ((rem (f0 S hne) S).map Sum.inl ++ (rem (f0 S hne).1 (VL S)).map Sum.inr)
    φ φ (nodup_split (nodup_rem _ hwf.2) (nodup_rem _ (nodup_VL S)))
    (fun a ha i => by
      refine unit_dec (nodup_EL S) (φ a) (fun p hp => ?_) i
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
        exact (mem_EL hwf.1).2 ⟨f, (mem_rem.1 hf).1, hp⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
        exact (hP v hv).1 p hp)
    (fun c hrel a ha => by
      have hk := key_rel hwf hpc h0 P hP (fun f => c (Sum.inl f)) (fun v => c (Sum.inr v)) false
        (fun _ => false) (fun t => d1_zero _ _ (fun _ => rfl) t)
        (fun i => by
          rw [Bool.false_and, Bool.xor_false]
          have h := hrel i
          unfold lc at h ⊢
          rw [sx_append, sx_map, sx_map] at h
          exact h)
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
        exact hk.2 rfl f hf
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
        exact hk.1 v hv)
  rw [List.length_append, List.length_map, List.length_map] at hle
  have hF := length_rem hwf.2 h0
  have hV := length_rem (nodup_VL S) hv0
  unfold chi
  omega

include hS hc in
/-- **`χ ≥ 2 ⇒ H₁(S; F₂) = 0`**. -/
theorem acyc_of_chi (h2 : 2 ≤ chi S) : Acyc S := by
  obtain ⟨hwf, hne, he, hl⟩ := hS
  have hpc := pconn_of (plink_of hwf he hl) hc
  have h0 := f0_mem hne
  have hv0 := v0_mem hne
  obtain ⟨P, hP⟩ := paths_exist hwf.1 hc _ hv0
  intro z ⟨hz1, hz2⟩
  let φ : Face ⊕ (Nat ⊕ Unit) → Nat × Nat → Bool := fun a => Sum.elim bv (Sum.elim P (fun _ => z)) a
  let L₂ : List (Face ⊕ (Nat ⊕ Unit)) :=
    (rem (f0 S hne).1 (VL S)).map (fun v => Sum.inr (Sum.inl v)) ++ [Sum.inr (Sum.inr ())]
  have hn₂ : L₂.Nodup := by
    rw [List.nodup_append]
    refine ⟨nodup_map_inj (fun _ _ e => by injection e with e; injection e)
      (nodup_rem _ (nodup_VL S)), List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_singleton] at hb; subst hb
    intro e; injection e with e; injection e
  have hF := length_rem hwf.2 h0
  have hV := length_rem (nodup_VL S) hv0
  have hlen : (EL S).length < ((rem (f0 S hne) S).map Sum.inl ++ L₂).length := by
    rw [List.length_append, List.length_map, List.length_append, List.length_map]
    unfold chi at h2
    simp only [List.length_singleton]
    omega
  have hnl : ((rem (f0 S hne) S).map Sum.inl ++ L₂).Nodup := by
    rw [List.nodup_append]
    refine ⟨nodup_map_inj (fun _ _ e => Sum.inl.inj e) (nodup_rem _ hwf.2), hn₂, ?_⟩
    intro a ha b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨y, _, rfl⟩ := List.mem_map.1 hb
      exact Sum.inl_ne_inr
    · rw [List.mem_singleton] at hb; subst hb; exact Sum.inl_ne_inr
  obtain ⟨c, ⟨a, ha, hca⟩, hrel⟩ := exch un (EL S) _ φ φ hnl hlen
    (fun a ha i => by
      refine unit_dec (nodup_EL S) (φ a) (fun p hp => ?_) i
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
        exact (mem_EL hwf.1).2 ⟨f, (mem_rem.1 hf).1, hp⟩
      · rcases List.mem_append.1 ha with hb | hb
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hb
          exact (hP v hv).1 p hp
        · rw [List.mem_singleton] at hb; subst hb
          exact hz1 p hp)
  have hrel' : ∀ i, ((lc (rem (f0 S hne) S) (fun f => c (Sum.inl f)) bv i ^^
      lc (rem (f0 S hne).1 (VL S)) (fun v => c (Sum.inr (Sum.inl v))) P i) ^^
      (c (Sum.inr (Sum.inr ())) && z i)) = false := by
    intro i
    have h := hrel i
    unfold lc at h ⊢
    rw [sx_append, sx_map, sx_append, sx_map] at h
    exact bool3 h
  have hk := key_rel hwf hpc h0 P hP _ _ _ z hz2 hrel'
  cases hcz : c (Sum.inr (Sum.inr ()))
  · exfalso
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
      rw [hk.2 hcz f hf] at hca; exact Bool.false_ne_true hca
    · rcases List.mem_append.1 ha with hb | hb
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hb
        rw [hk.1 v hv] at hca; exact Bool.false_ne_true hca
      · rw [List.mem_singleton] at hb; subst hb
        rw [hcz] at hca; exact Bool.false_ne_true hca
  · refine ⟨fun f => if f = f0 S hne then false else c (Sum.inl f), fun i => ?_⟩
    rw [bd_rem_f0 hwf.2 h0]
    have h := hrel' i
    have hv : lc (rem (f0 S hne).1 (VL S)) (fun v => c (Sum.inr (Sum.inl v))) P i = false :=
      sx_zero _ _ (fun v hv => by (try dsimp only); rw [hk.1 v hv]; rfl)
    rw [hv, hcz, Bool.true_and, Bool.xor_false] at h
    cases h1 : lc (rem (f0 S hne) S) (fun f => c (Sum.inl f)) bv i <;>
      cases h2 : z i <;> rw [h1, h2] at h <;> first | rfl | exact absurd h (by decide)

include hS hc in
/-- **`H₁(S; F₂) = 0 ⇒ χ ≥ 2`**. -/
theorem chi_ge_of_acyc (hac : Acyc S) : 2 ≤ chi S := by
  obtain ⟨hwf, hne, he, hl⟩ := hS
  have h0 := f0_mem hne
  have hv0 := v0_mem hne
  obtain ⟨P, hP⟩ := paths_exist hwf.1 hc _ hv0
  generalize f0 S hne = f₀ at h0 hP hv0
  generalize f₀.1 = v0 at hP hv0
  let Vv := rem v0 (VL S)
  let ψ : Face ⊕ Nat → Nat × Nat → Bool := fun a => Sum.elim bv P a
  let m := (rem f₀ S).map Sum.inl ++ Vv.map Sum.inr
  -- `Q v` is the path to `v` (zero for `v = v0`)
  have hQ : ∀ v ∈ VL S, ∀ t, d1 (EL S) (lc Vv (fun u => decide (v = u)) P) t =
      (decide (t = v0) ^^ decide (t = v)) := by
    intro v hv t
    rw [d1_lc]
    by_cases hvv : v ∈ Vv
    · rw [sx_congr _ _ (fun u => ((decide (t = v0) ^^ decide (t = u))) && decide (v = u))
        (fun u hu => by dsimp only; rw [(hP u hu).2 t]; cases decide (v = u) <;>
          cases (decide (t = v0) ^^ decide (t = u)) <;> rfl)]
      exact sx_pick _ v (nodup_rem _ (nodup_VL S)) hvv
    · have hvv0 : v = v0 := by
        by_cases e : v = v0
        · exact e
        · exact absurd (mem_rem.2 ⟨hv, e⟩) hvv
      rw [sx_zero _ _ (fun u hu => by
        have : v ≠ u := fun e => hvv (e ▸ hu)
        simp [this]), hvv0, bxor_self]
  have hQs : ∀ v p, lc Vv (fun u => decide (v = u)) P p = true → p ∈ EL S := by
    intro v p hp
    obtain ⟨u, hu, hpu⟩ := sx_true hp
    rw [Bool.and_eq_true] at hpu
    exact (hP u hu).1 p hpu.2
  have hD : ∀ e ∈ EL S, ∃ d : Face ⊕ Nat → Bool, ∀ i, un e i = lc m d ψ i := by
    intro e he'
    obtain ⟨f, hf, hfe⟩ := (mem_EL hwf.1).1 he'
    obtain ⟨hlt, hfa, hfb⟩ := bv_true hfe
    have ha : e.1 ∈ VL S := mem_VL.2 ⟨f, hf, hfa⟩
    have hb : e.2 ∈ VL S := mem_VL.2 ⟨f, hf, hfb⟩
    obtain ⟨w, hw⟩ : ∃ w : Nat × Nat → Bool, ∀ i, w i = (un e i ^^
        lc Vv (fun u => decide (e.1 = u) ^^ decide (e.2 = u)) P i) := ⟨_, fun _ => rfl⟩
    have hcyc : IsCyc S w := by
      refine ⟨fun p hp => ?_, fun t => ?_⟩
      · rw [hw] at hp
        cases h1 : un e p
        · rw [h1, Bool.false_xor, lc_xor_coef] at hp
          cases h2 : lc Vv (fun u => decide (e.1 = u)) P p
          · rw [h2, Bool.false_xor] at hp; exact hQs _ _ hp
          · exact hQs _ _ h2
        · unfold un at h1; rw [decide_eq_true_eq] at h1; rw [← h1]; exact he'
      · have : d1 (EL S) w t = (d1 (EL S) (un e) t ^^
            (d1 (EL S) (lc Vv (fun u => decide (e.1 = u)) P) t ^^
              d1 (EL S) (lc Vv (fun u => decide (e.2 = u)) P) t)) := by
          rw [← d1_xor, ← d1_xor]
          unfold d1
          refine sx_congr _ _ _ (fun p _ => ?_)
          dsimp only
          rw [hw, lc_xor_coef]
        rw [this, d1_unit (nodup_EL S) he', hQ _ ha, hQ _ hb]
        have hab : e.1 ≠ e.2 := Nat.ne_of_lt hlt
        by_cases h1 : t = e.1
        · subst h1; simp [hab]
        · by_cases h2 : t = e.2
          · subst h2; simp [h1, Ne.symm h1]
          · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    obtain ⟨K, hK⟩ := hac w hcyc
    refine ⟨fun a => Sum.elim (fun f => K f ^^ K f₀) (fun u => decide (e.1 = u) ^^ decide (e.2 = u)) a,
      fun i => ?_⟩
    rw [lc_split]
    show un e i = (lc (rem f₀ S) (fun f => K f ^^ K f₀) bv i ^^
      lc Vv (fun u => decide (e.1 = u) ^^ decide (e.2 = u)) P i)
    have hK' : lc (rem f₀ S) (fun f => K f ^^ K f₀) bv i = w i := by
      rw [← hK i]
      have := bd_rem_f0 hwf.2 h0 (fun f => K f ^^ K f₀) i
      rw [← this]
      unfold bd
      have hall := bd_all hwf he i
      unfold bd at hall
      dsimp only at hall
      rw [sx_congr S _ (fun f => (K f && bv f i) ^^ (K f₀ && (true && bv f i))) (fun f _ => by
        dsimp only
        by_cases h : f = f₀
        · subst h; rw [if_pos rfl]; cases K f <;> cases bv f i <;> rfl
        · rw [if_neg h]; cases K f <;> cases K f₀ <;> cases bv f i <;> rfl), sx_xor, sx_and_left,
        hall, Bool.and_false, Bool.xor_false]
    rw [hK', hw]
    cases un e i <;> cases lc Vv (fun u => decide (e.1 = u) ^^ decide (e.2 = u)) P i <;> rfl
  obtain ⟨D, hD'⟩ := fin_choice _ _ hD
  have hle := indep_le ψ m (EL S) un D (nodup_EL S) (fun e he' i => hD' e he' i)
    (fun c hrel e he' => by
      have h := hrel e
      unfold lc un at h
      rwa [sx_pick' c e (nodup_EL S) he'] at h)
  rw [List.length_append, List.length_map, List.length_map] at hle
  have hF := length_rem hwf.2 h0
  have hV : Vv.length + 1 = (VL S).length := length_rem (nodup_VL S) hv0
  unfold chi
  omega

include hS hc in
/-- **`H₁(S; F₂) = 0 ⇔ χ(S) = 2`** for closed surfaces with connected 1-skeleton. -/
theorem acyc_iff_chi : Acyc S ↔ chi S = 2 := by
  constructor
  · intro h
    have h1 := chi_le_two hS hc
    have h2 := chi_ge_of_acyc hS hc h
    omega
  · intro h
    exact acyc_of_chi hS hc (by omega)

end Count

end TDLean.Topology2D
