/-
  TDLean.Topology3D.Homology -- first homology with `ℤ/2` coefficients, by Gaussian elimination over
  `Bool` (M2). No `ZMod`, no `Fintype`: vectors are `List Bool`, addition is `xor`.

  * `par φ w`: the mod-2 exponent pairing of a word with a vector `φ ∈ (ℤ/2)^gens`; it is a
    homomorphism from words that is invariant under free reduction, so it descends to the group.
  * `H1Z2Nonzero P`: there is a nonzero `φ` killing every relator, i.e. a nonzero homomorphism
    `⟨gens | R⟩ → ℤ/2`, i.e. `H¹(P; ℤ/2) ≠ 0`, i.e. `H₁(P; ℤ/2) = (P^ab ⊗ ℤ/2) ≠ 0`.
  * `hasNZ`: column-by-column elimination deciding whether a Bool matrix has a nonzero null vector;
    `hasNZ_iff` proves it correct in both directions.
  * `h1z2Zero P` decides `¬ H1Z2Nonzero P` (`h1z2Zero_iff`), and `SC_h1z2Zero`: an SC witness forces
    `h1z2Zero = true` (abelianisation mod 2 trivial).
  * `betti1Z2`: the simplicial `dim H₁(T; ℤ/2) = E − rank ∂₁ − rank ∂₂`, computed (not linked to the
    presentation by a proof here; for the examples the two agree by `decide +kernel`).
-/
import TDLean.Topology3D.SC

namespace TDLean.Topology3D

/-! ### Bool vectors -/

/-- Dot product over `ℤ/2` (truncating). -/
def dot : List Bool → List Bool → Bool
  | a :: r, x :: φ => xor (a && x) (dot r φ)
  | _, _ => false

/-- Coordinatewise `xor`. -/
def xorV : List Bool → List Bool → List Bool
  | a :: r, b :: s => xor a b :: xorV r s
  | _, _ => []

/-- Flip coordinate `i`. -/
def toggle : Nat → List Bool → List Bool
  | _, [] => []
  | 0, a :: r => (!a) :: r
  | i + 1, a :: r => a :: toggle i r

/-- The zero vector. -/
def zeros : Nat → List Bool
  | 0 => []
  | k + 1 => false :: zeros k

theorem length_xorV : ∀ (a b : List Bool), a.length = b.length → (xorV a b).length = a.length
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: r, _ :: s, h => by simp only [xorV, List.length_cons] at h ⊢; rw [length_xorV r s (by omega)]

theorem length_toggle : ∀ (i : Nat) (v : List Bool), (toggle i v).length = v.length
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | i + 1, _ :: r => by simp only [toggle, List.length_cons, length_toggle i r]

theorem length_zeros : ∀ k, (zeros k).length = k
  | 0 => rfl
  | k + 1 => by simp only [zeros, List.length_cons, length_zeros k]

theorem dot_xorV : ∀ (a b φ : List Bool), a.length = b.length →
    dot (xorV a b) φ = xor (dot a φ) (dot b φ)
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => Nat.noConfusion h
  | _ :: _, [], _, h => Nat.noConfusion h
  | _ :: _, _ :: _, [], _ => rfl
  | x :: r, y :: s, z :: φ, h => by
    simp only [xorV, dot]
    rw [dot_xorV r s φ (Nat.succ.inj h)]
    cases x <;> cases y <;> cases z <;> cases dot r φ <;> cases dot s φ <;> rfl

theorem dot_zeros : ∀ (k : Nat) (φ : List Bool), dot (zeros k) φ = false
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: φ => by simp only [zeros, dot, Bool.false_and, dot_zeros k φ]; rfl

/-- `φ` is nonzero. -/
def nz (φ : List Bool) : Bool := φ.any id

theorem dot_of_nz_false : ∀ (v φ : List Bool), nz φ = false → dot v φ = false
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: r, x :: φ, h => by
    simp only [nz, List.any_cons, id, Bool.or_eq_false_iff] at h
    simp only [dot, h.1, Bool.and_false]
    rw [dot_of_nz_false r φ (by simpa [nz] using h.2)]; rfl

theorem dot_toggle : ∀ (i : Nat) (v φ : List Bool), v.length = φ.length →
    dot (toggle i v) φ = xor (dot v φ) (getDL φ i false)
  | 0, [], [], _ => rfl
  | _ + 1, [], [], _ => rfl
  | _, [], _ :: _, h => Nat.noConfusion h
  | _, _ :: _, [], h => Nat.noConfusion h
  | 0, a :: r, x :: φ, _ => by
    simp only [toggle, dot, getDL]; cases a <;> cases x <;> cases dot r φ <;> rfl
  | i + 1, a :: r, x :: φ, h => by
    simp only [toggle, dot, getDL]
    rw [dot_toggle i r φ (Nat.succ.inj h)]
    cases a <;> cases x <;> cases dot r φ <;> cases getDL φ i false <;> rfl

/-! ### The mod-2 pairing of words -/

/-- Mod-2 value of one letter under `φ`. -/
def letterPar (φ : List Bool) (x : Int) : Bool := if x = 0 then false else getDL φ (x.natAbs - 1) false

/-- Mod-2 exponent pairing of a word with `φ`. -/
def par (φ : List Bool) : Word → Bool
  | [] => false
  | x :: w => xor (letterPar φ x) (par φ w)

theorem par_append (φ : List Bool) (u v : Word) : par φ (u ++ v) = xor (par φ u) (par φ v) := by
  induction u with
  | nil => simp [par]
  | cons x u ih =>
    simp only [List.cons_append, par, ih]
    cases letterPar φ x <;> cases par φ u <;> cases par φ v <;> rfl

theorem letterPar_neg (φ : List Bool) (x : Int) : letterPar φ (-x) = letterPar φ x := by
  unfold letterPar
  rw [Int.natAbs_neg]
  by_cases h : x = 0
  · simp [h]
  · have h' : ¬ -x = 0 := fun e => h (by simpa using e)
    simp only [h, h', ite_false]

/-- `φ` kills every relator. -/
def cocycle (φ : List Bool) (R : List Word) : Bool := R.all (fun r => par φ r == false)

theorem par_equiv (φ : List Bool) (R : List Word) (hc : cocycle φ R = true) {u v : Word}
    (h : Equiv R u v) : par φ u = par φ v := by
  induction h with
  | refl => rfl
  | step s =>
    cases s with
    | red u v x =>
      rw [par_append, par_append]
      simp only [par, letterPar_neg]
      cases letterPar φ x <;> cases par φ v <;> rfl
    | rel u v r hr =>
      simp only [cocycle, List.all_eq_true, beq_iff_eq] at hc
      rw [par_append, par_append, par_append, hc r hr]
      cases par φ u <;> cases par φ v <;> rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **`H₁(P; ℤ/2) ≠ 0`**: a nonzero homomorphism to `ℤ/2`, as a vector of length `ngen`. -/
def H1Z2Nonzero (P : Pres) : Prop :=
  ∃ φ : List Bool, φ.length = P.ngen ∧ nz φ = true ∧ cocycle φ P.rels = true

theorem exists_getDL_of_nz : ∀ (φ : List Bool), nz φ = true → ∃ i, i < φ.length ∧ getDL φ i false = true
  | [], h => by simp [nz] at h
  | x :: φ, h => by
    cases x with
    | true => exact ⟨0, by simp, rfl⟩
    | false =>
      obtain ⟨i, hi, he⟩ := exists_getDL_of_nz φ (by simpa [nz] using h)
      exact ⟨i + 1, by simp; omega, he⟩

/-- **SC ⇒ abelianisation mod 2 trivial.** -/
theorem SCsem_not_H1Z2Nonzero (P : Pres) (h : SCsem P) : ¬ H1Z2Nonzero P := by
  rintro ⟨φ, hl, hnz, hc⟩
  obtain ⟨i, hi, he⟩ := exists_getDL_of_nz φ hnz
  have := par_equiv φ P.rels hc (h i (hl ▸ hi))
  simp only [par, gen, letterPar] at this
  have hx : ((i : Int) + 1 = 0) = False := by
    apply propext; constructor
    · intro e; omega
    · intro e; exact e.elim
  have ha : ((i : Int) + 1).natAbs - 1 = i := by omega
  simp only [hx, ite_false, ha, he] at this
  exact Bool.noConfusion this

/-! ### Deciding the existence of a nonzero null vector -/

/-- Split off the first row with leading `true`. -/
def pickPivot : List (List Bool) → Option (List Bool × List (List Bool))
  | [] => none
  | r :: rs =>
    match r with
    | true :: _ => some (r, rs)
    | _ => (pickPivot rs).map (fun pr => (pr.1, r :: pr.2))

theorem pickPivot_spec : ∀ (rows : List (List Bool)) (p : List Bool) (rest : List (List Bool)),
    pickPivot rows = some (p, rest) →
      (∃ p', p = true :: p') ∧ p ∈ rows ∧ (∀ r ∈ rest, r ∈ rows) ∧ (∀ r ∈ rows, r = p ∨ r ∈ rest)
  | [], _, _, h => by simp [pickPivot] at h
  | r :: rs, p, rest, h => by
    unfold pickPivot at h
    split at h
    · rename_i p'
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨p', rfl⟩, List.mem_cons_self, fun r hr => List.mem_cons_of_mem _ hr, fun r hr => ?_⟩
      simpa using hr
    · simp only [Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨a, b, hab, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨h1, h2, h3, h4⟩ := pickPivot_spec rs a b hab
      refine ⟨h1, List.mem_cons_of_mem _ h2, fun x hx => ?_, fun x hx => ?_⟩
      · simp only [List.mem_cons] at hx ⊢
        cases hx with
        | inl e => exact Or.inl e
        | inr e => exact Or.inr (h3 x e)
      · simp only [List.mem_cons] at hx ⊢
        cases hx with
        | inl e => exact Or.inr (Or.inl e)
        | inr e => cases h4 x e with
          | inl e' => exact Or.inl e'
          | inr e' => exact Or.inr (Or.inr e')

theorem pickPivot_none : ∀ (rows : List (List Bool)), pickPivot rows = none →
    ∀ r ∈ rows, ∀ r', r ≠ true :: r'
  | [], _, _, h => by simp at h
  | r :: rs, h, x, hx => by
    unfold pickPivot at h
    split at h
    · simp at h
    · rename_i hne
      simp only [Option.map_eq_none_iff] at h
      simp only [List.mem_cons] at hx
      cases hx with
      | inl e => subst e; intro r' hr'; exact hne r' hr'
      | inr e => exact pickPivot_none rs h x e

/-- Eliminate the leading column using the pivot row `p = true :: p'`. -/
def elimRow (p' : List Bool) (r : List Bool) : List Bool :=
  match r with
  | true :: r' => xorV r' p'
  | _ :: r' => r'
  | [] => []

/-- `hasNZ k rows`: does the system `rows · φ = 0` (rows of length `k`) have a nonzero solution? -/
def hasNZ : Nat → List (List Bool) → Bool
  | 0, _ => false
  | k + 1, rows =>
    match pickPivot rows with
    | none => true
    | some (p, rest) => hasNZ k (rest.map (elimRow p.tail))

/-- Nonzero null vectors of a Bool matrix. -/
def NZSol (k : Nat) (rows : List (List Bool)) : Prop :=
  ∃ φ : List Bool, φ.length = k ∧ nz φ = true ∧ ∀ r ∈ rows, dot r φ = false

theorem hasNZ_iff : ∀ (k : Nat) (rows : List (List Bool)), (∀ r ∈ rows, r.length = k) →
    (hasNZ k rows = true ↔ NZSol k rows)
  | 0, rows, _ => by
    simp only [hasNZ, Bool.false_eq_true, false_iff]
    rintro ⟨φ, hl, hnz, _⟩
    cases φ with
    | nil => simp [nz] at hnz
    | cons _ _ => simp at hl
  | k + 1, rows, hlen => by
    unfold hasNZ
    split
    · rename_i hn
      simp only [true_iff]
      refine ⟨true :: zeros k, by simp [length_zeros], rfl, fun r hr => ?_⟩
      have hl := hlen r hr
      match r, hl, pickPivot_none rows hn r hr with
      | a :: r', _, hne =>
        cases a with
        | true => exact absurd rfl (hne r')
        | false => simp only [dot, Bool.false_and]; rw [dot_comm_zeros r' k]; rfl
    · rename_i p rest hp
      obtain ⟨⟨p', rfl⟩, hpm, hrest, hcover⟩ := pickPivot_spec rows _ rest hp
      have hp'l : p'.length = k := by have := hlen _ hpm; simpa using this
      have hred : ∀ r ∈ rest.map (elimRow (true :: p').tail), r.length = k := by
        intro r hr
        simp only [List.mem_map, List.tail_cons] at hr
        obtain ⟨s, hs, rfl⟩ := hr
        have hsl := hlen s (hrest s hs)
        match s, hsl with
        | true :: s', hsl => simp only [elimRow]; rw [length_xorV _ _ ((Nat.succ.inj hsl).trans hp'l.symm)]; exact Nat.succ.inj hsl
        | false :: s', hsl => simpa [elimRow] using hsl
      rw [hasNZ_iff k _ hred]
      simp only [List.tail_cons]
      constructor
      · rintro ⟨φ', hl', hnz', hk'⟩
        refine ⟨dot p' φ' :: φ', by simp [hl'], ?_, fun r hr => ?_⟩
        · simp only [nz, List.any_cons, id] at hnz' ⊢; simp [hnz']
        · cases hcover r hr with
          | inl e => subst e; simp only [dot, Bool.true_and]; cases dot p' φ' <;> rfl
          | inr e =>
            have hsl := hlen r (hrest r e)
            have hk := hk' (elimRow p' r) (List.mem_map_of_mem e)
            match r, hsl with
            | true :: s', hsl =>
              simp only [elimRow] at hk
              rw [dot_xorV _ _ _ ((Nat.succ.inj hsl).trans hp'l.symm)] at hk
              simp only [dot, Bool.true_and]
              revert hk; cases dot s' φ' <;> cases dot p' φ' <;> simp
            | false :: s', _ =>
              simp only [elimRow] at hk
              simp only [dot, Bool.false_and, hk]; rfl
      · rintro ⟨φ, hl, hnz, hk⟩
        match φ, hl with
        | x :: φ', hl =>
          have hpz := hk _ hpm
          simp only [dot, Bool.true_and] at hpz
          have hx : dot p' φ' = x := by revert hpz; cases x <;> cases dot p' φ' <;> simp
          refine ⟨φ', by simpa using hl, ?_, fun r hr => ?_⟩
          · cases h' : nz φ' with
            | true => rfl
            | false =>
              have := dot_of_nz_false p' φ' h'
              rw [this] at hx
              subst hx
              simp only [nz, List.any_cons, id, Bool.false_or] at hnz
              exact absurd hnz (by simpa [nz] using h')
          · simp only [List.mem_map] at hr
            obtain ⟨s, hs, rfl⟩ := hr
            have hsl := hlen s (hrest s hs)
            have hsz := hk s (hrest s hs)
            match s, hsl with
            | true :: s', hsl =>
              simp only [elimRow]
              rw [dot_xorV _ _ _ ((Nat.succ.inj hsl).trans hp'l.symm), hx]
              simp only [dot, Bool.true_and] at hsz
              revert hsz; cases dot s' φ' <;> cases x <;> simp
            | false :: s', _ =>
              simp only [elimRow]
              simpa [dot] using hsz
where
  dot_comm_zeros : ∀ (r : List Bool) (k : Nat), dot r (zeros k) = false
    | [], _ => rfl
    | _ :: _, 0 => rfl
    | _ :: r, k + 1 => by simp only [zeros, dot, Bool.and_false]; rw [dot_comm_zeros r k]; rfl

/-! ### Relator vectors and the decision of `H₁(P; ℤ/2) = 0` -/

/-- Mod-2 exponent-sum vector of a word, length `k`. -/
def vecOf (k : Nat) : Word → List Bool
  | [] => zeros k
  | x :: w => if x = 0 then vecOf k w else toggle (x.natAbs - 1) (vecOf k w)

theorem length_vecOf (k : Nat) : ∀ w : Word, (vecOf k w).length = k
  | [] => length_zeros k
  | x :: w => by
    unfold vecOf
    split
    · exact length_vecOf k w
    · rw [length_toggle, length_vecOf k w]

theorem dot_vecOf (k : Nat) (φ : List Bool) (hφ : φ.length = k) : ∀ w : Word, dot (vecOf k w) φ = par φ w
  | [] => by simp only [vecOf, par]; exact dot_zeros k φ
  | x :: w => by
    unfold vecOf
    simp only [par, letterPar]
    split
    · rw [dot_vecOf k φ hφ w]; cases par φ w <;> rfl
    · rw [dot_toggle _ _ _ (by rw [length_vecOf, hφ]), dot_vecOf k φ hφ w]
      cases par φ w <;> cases getDL φ (x.natAbs - 1) false <;> rfl

/-- **Decides `H₁(P; ℤ/2) = 0`.** -/
def h1z2Zero (P : Pres) : Bool := !hasNZ P.ngen (P.rels.map (vecOf P.ngen))

theorem h1z2Zero_iff (P : Pres) : h1z2Zero P = false ↔ H1Z2Nonzero P := by
  have hl : ∀ r ∈ P.rels.map (vecOf P.ngen), r.length = P.ngen := by
    intro r hr
    simp only [List.mem_map] at hr
    obtain ⟨w, _, rfl⟩ := hr
    exact length_vecOf _ w
  have := hasNZ_iff P.ngen _ hl
  simp only [h1z2Zero, Bool.not_eq_false']
  rw [this]
  constructor
  · rintro ⟨φ, h1, h2, h3⟩
    refine ⟨φ, h1, h2, ?_⟩
    simp only [cocycle, List.all_eq_true, beq_iff_eq]
    intro r hr
    rw [← dot_vecOf P.ngen φ h1 r]
    exact h3 _ (List.mem_map_of_mem hr)
  · rintro ⟨φ, h1, h2, h3⟩
    refine ⟨φ, h1, h2, ?_⟩
    simp only [cocycle, List.all_eq_true, beq_iff_eq] at h3
    intro r hr
    simp only [List.mem_map] at hr
    obtain ⟨w, hw, rfl⟩ := hr
    rw [dot_vecOf P.ngen φ h1 w]
    exact h3 w hw

theorem h1z2Zero_of_SCsem (P : Pres) (h : SCsem P) : h1z2Zero P = true := by
  cases e : h1z2Zero P with
  | true => rfl
  | false => exact absurd ((h1z2Zero_iff P).1 e) (SCsem_not_H1Z2Nonzero P h)

/-- **SC ⇒ `H₁(T; ℤ/2) = 0`** (for the edge-path presentation). -/
theorem SC_h1z2Zero (T : Cx) (h : SC T) : h1z2Zero T.pres = true := h1z2Zero_of_SCsem T.pres h.sem

/-- **`H₁(T; ℤ/2) ≠ 0` ⇒ ¬SC.** -/
theorem not_SC_of_h1z2 (T : Cx) (h : h1z2Zero T.pres = false) : ¬ SC T :=
  fun hs => Bool.noConfusion ((SC_h1z2Zero T hs).symm.trans h)

/-! ### Ranks and the simplicial Betti number (computational) -/

/-- Rank over `ℤ/2` of a matrix with rows of length `k`. -/
def rankZ2 : Nat → List (List Bool) → Nat
  | 0, _ => 0
  | k + 1, rows =>
    match pickPivot rows with
    | none => rankZ2 k (rows.map List.tail)
    | some (p, rest) => rankZ2 k (rest.map (elimRow p.tail)) + 1

/-- Indicator vector of a list of positions. -/
def indicator (k : Nat) (pos : List Nat) : List Bool := pos.foldr toggle (zeros k)

/-- Positions of the faces of `s` (drop one vertex) in the list `fs`. -/
def facePositions (fs : List (List Nat)) (s : List Nat) : List Nat :=
  (subs (s.length - 1) s).filterMap (fun f => idxL f fs)

/-- Boundary matrix `∂ : C_d → C_{d-1}` over `ℤ/2`, rows = `d`-simplices. -/
def bdryRows (lower upper : List (List Nat)) : List (List Bool) :=
  upper.map (fun s => indicator lower.length (facePositions lower s))

/-- `dim H₁(T; ℤ/2) = E − rank ∂₁ − rank ∂₂` for the simplicial chain complex. -/
def betti1Z2 (T : Cx) : Nat :=
  let V := (rangeL T.n).map (fun v => [v])
  let E := T.edges
  let F := T.triangles
  E.length - rankZ2 V.length (bdryRows V E) - rankZ2 E.length (bdryRows E F)

/-- `dim H₁(P; ℤ/2) = ngen − rank(relator matrix)` for a presentation. -/
def presBetti1Z2 (P : Pres) : Nat := P.ngen - rankZ2 P.ngen (P.rels.map (vecOf P.ngen))

/-! ### Extracting a `ℤ/2` quotient (computational; its output is checked by `PermRep.check`) -/

/-- A nonzero null vector found by the same elimination as `hasNZ`. -/
def nullVec : Nat → List (List Bool) → Option (List Bool)
  | 0, _ => none
  | k + 1, rows =>
    match pickPivot rows with
    | none => some (true :: zeros k)
    | some (p, rest) => (nullVec k (rest.map (elimRow p.tail))).map (fun φ' => dot p.tail φ' :: φ')

/-- The permutation representation on `{0, 1}` of a vector `φ ∈ (ℤ/2)^gens`. -/
def z2Rep (φ : List Bool) : PermRep :=
  let perms := φ.map (fun b => if b then [1, 0] else [0, 1])
  ⟨2, perms, perms⟩

/-- The `ℤ/2` quotient of a presentation with `H₁(P; ℤ/2) ≠ 0`, as a `¬SC` certificate. -/
def z2Cert (P : Pres) : PermRep := z2Rep ((nullVec P.ngen (P.rels.map (vecOf P.ngen))).getD [])

end TDLean.Topology3D
