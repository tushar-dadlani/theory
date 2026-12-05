/-
  TDLean.Topology3D.SC -- simple connectivity as a Σ⁰₁ witness, and finite-quotient obstructions (M2).

  * `SCWitness`: for each generator `gᵢ`, a list of conjugated relators `(w, j, ε)` whose product
    `Π w r_j^{±1} w⁻¹` freely reduces to `gᵢ`. `checkSC` checks this by free reduction.
  * `checkSC_sound`: a checked witness gives `Equiv R (gen i) []` for every generator, in the inductive
    word-problem semantics of `EdgePath`. `SC T := ∃ W, checkSC T W = true`.
  * `PermRep`: a homomorphism to a finite permutation group (each generator gets a permutation of
    `0 … m-1` and its claimed inverse, all relators act trivially, some generator acts nontrivially).
    `permRep_not_SC`: such a certificate refutes `SC`. This is the `¬SC` certificate format M3 needs
    (`ℤ/k` quotients, `A₅` for the Poincaré homology sphere, …).
-/
import TDLean.Topology3D.EdgePath

namespace TDLean.Topology3D

/-! ### List access with a default -/

/-- `l[i]`, or `d` out of range (structural). -/
def getDL {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, i + 1, d => getDL xs i d

/-- `l[i]?` (structural). -/
def nthL {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => nthL xs i

theorem nthL_mem {α : Type} : ∀ (l : List α) (i : Nat) (x : α), nthL l i = some x → x ∈ l
  | [], _, _, h => by simp [nthL] at h
  | y :: ys, 0, x, h => by simp only [nthL, Option.some.injEq] at h; exact h ▸ List.mem_cons_self
  | _ :: ys, i + 1, x, h => List.mem_cons_of_mem _ (nthL_mem ys i x h)

theorem getDL_of_length_le {α : Type} : ∀ (l : List α) (i : Nat) (d : α), l.length ≤ i → getDL l i d = d
  | [], _, _, _ => rfl
  | _ :: _, 0, _, h => absurd h (by simp)
  | _ :: xs, i + 1, d, h => getDL_of_length_le xs i d (by simp at h; omega)

/-! ### Simple-connectivity witnesses -/

/-- A conjugated relator `w r_j^{ε} w⁻¹`: `(w, j, ε)` with `ε = true` meaning `r_j⁻¹`. -/
abbrev ConjRel := Word × Nat × Bool

/-- The certificate for one generator: a product of conjugated relators. -/
abbrev ConjCert := List ConjRel

/-- A simple-connectivity witness: one certificate per generator. -/
abbrev SCWitness := List ConjCert

/-- The word of a conjugated relator (`none` if the relator index is out of range). -/
def conjWord (R : List Word) (c : ConjRel) : Option Word :=
  (nthL R c.2.1).map (fun r => c.1 ++ (if c.2.2 then invW r else r) ++ invW c.1)

/-- The product of a certificate. -/
def prodCert (R : List Word) : ConjCert → Option Word
  | [] => some []
  | c :: cs =>
    match conjWord R c, prodCert R cs with
    | some u, some v => some (u ++ v)
    | _, _ => none

theorem conjWord_equiv (R : List Word) (c : ConjRel) (p : Word) (h : conjWord R c = some p) :
    Equiv R p [] := by
  obtain ⟨w, j, e⟩ := c
  simp only [conjWord, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  have hmem := nthL_mem R j r hr
  cases e with
  | true => exact Equiv.conj_relInv w r hmem
  | false => exact Equiv.conj_rel w r hmem

theorem prodCert_equiv (R : List Word) : ∀ (cs : ConjCert) (p : Word), prodCert R cs = some p →
    Equiv R p []
  | [], p, h => by simp only [prodCert, Option.some.injEq] at h; subst h; exact Equiv.refl _
  | c :: cs, p, h => by
    simp only [prodCert] at h
    split at h
    · rename_i u v hu hv
      simp only [Option.some.injEq] at h
      subst h
      have h1 := Equiv.mul (conjWord_equiv R c u hu) (prodCert_equiv R cs v hv)
      simpa using h1
    · simp at h

/-- Check one generator's certificate: the product freely reduces to `gᵢ`. -/
def checkGen (R : List Word) (i : Nat) (c : ConjCert) : Bool :=
  match prodCert R c with
  | some p => freeRed p == gen i
  | none => false

theorem checkGen_sound (R : List Word) (i : Nat) (c : ConjCert) (h : checkGen R i c = true) :
    Equiv R (gen i) [] := by
  unfold checkGen at h
  split at h
  · rename_i p hp
    have he : freeRed p = gen i := by simpa using h
    exact Equiv.trans (Equiv.symm (he ▸ freeRed_equiv R p)) (prodCert_equiv R c p hp)
  · simp at h

/-- Check the certificates for generators `i, i+1, …`. -/
def checkFrom (R : List Word) : Nat → SCWitness → Bool
  | _, [] => true
  | i, c :: cs => checkGen R i c && checkFrom R (i + 1) cs

theorem checkFrom_sound (R : List Word) : ∀ (i : Nat) (W : SCWitness), checkFrom R i W = true →
    ∀ k, k < W.length → Equiv R (gen (i + k)) []
  | _, [], _, k, hk => absurd hk (Nat.not_lt_zero k)
  | i, c :: cs, h, k, hk => by
    simp only [checkFrom, Bool.and_eq_true] at h
    cases k with
    | zero => exact checkGen_sound R i c h.1
    | succ k =>
      have := checkFrom_sound R (i + 1) cs h.2 k (by simp at hk; omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 k] at this

/-- The simple-connectivity checker for a presentation. -/
def checkSCPres (P : Pres) (W : SCWitness) : Bool := W.length == P.ngen && checkFrom P.rels 0 W

/-- The presentation is trivial in the word-problem semantics: every generator equals `1`. -/
def SCsem (P : Pres) : Prop := ∀ i, i < P.ngen → Equiv P.rels (gen i) []

/-- **Soundness of the SC checker.** -/
theorem checkSCPres_sound (P : Pres) (W : SCWitness) (h : checkSCPres P W = true) : SCsem P := by
  simp only [checkSCPres, Bool.and_eq_true, beq_iff_eq] at h
  intro i hi
  have := checkFrom_sound P.rels 0 W h.2 i (h.1 ▸ hi)
  rwa [Nat.zero_add] at this

/-- The SC checker for a complex: a witness for its edge-path presentation. -/
def checkSC (T : Cx) (W : SCWitness) : Bool := checkSCPres T.pres W

/-- **Simple connectivity**, as a Σ⁰₁ statement: there is a checked witness. -/
def SC (T : Cx) : Prop := ∃ W : SCWitness, checkSC T W = true

theorem checkSC_sound (T : Cx) (W : SCWitness) (h : checkSC T W = true) : SCsem T.pres :=
  checkSCPres_sound T.pres W h

theorem SC.sem {T : Cx} (h : SC T) : SCsem T.pres := let ⟨W, hW⟩ := h; checkSC_sound T W hW

/-- A naive witness search: generator `gᵢ` is (the inverse of) a single relator up to free reduction.
Enough for `∂Δ⁴`; general witnesses are produced offline. -/
def naiveCert (R : List Word) (i : Nat) : ConjCert :=
  let rec go : Nat → List Word → ConjCert
    | _, [] => []
    | j, r :: rs =>
      if freeRed r == gen i then [([], j, false)]
      else if freeRed (invW r) == gen i then [([], j, true)]
      else go (j + 1) rs
  go 0 R

/-- The naive witness for a presentation. -/
def naiveWitness (P : Pres) : SCWitness := (rangeL P.ngen).map (naiveCert P.rels)

/-! ### A greedy witness search (computational; its output is checked by `checkSC`) -/

/-- Inverse of a product of conjugated relators. -/
def invCert (c : ConjCert) : ConjCert := (c.map (fun x => (x.1, x.2.1, !x.2.2))).reverse

/-- Certificate of a word all of whose letters have known certificates. -/
def certOfWord (known : List (Option ConjCert)) : Word → Option ConjCert
  | [] => some []
  | x :: w =>
    match getDL known (x.natAbs - 1) none, certOfWord known w with
    | some c, some cs => some ((if 0 < x then c else invCert c) ++ cs)
    | _, _ => none

/-- Is the letter's generator still unknown? -/
def unknownLetter (known : List (Option ConjCert)) (x : Int) : Bool :=
  (getDL known (x.natAbs - 1) none).isNone

/-- Split a word at its first letter satisfying `p`. -/
def splitFirst (p : Int → Bool) : Word → Option (Word × Int × Word)
  | [] => none
  | x :: w =>
    if p x then some ([], x, w)
    else (splitFirst p w).map (fun t => (x :: t.1, t.2.1, t.2.2))

/-- Set entry `i` of a list (structural). -/
def setL {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, a => a :: xs
  | x :: xs, i + 1, a => x :: setL xs i a

/-- If relator `r = u x v` (index `j`) has exactly one unknown letter `x`, then
`x = (u⁻¹ r u) · u⁻¹ v⁻¹`: record a certificate for its generator. -/
def solveRel (known : List (Option ConjCert)) (j : Nat) (r : Word) : List (Option ConjCert) :=
  if countP (unknownLetter known) r == 1 then
    match splitFirst (unknownLetter known) r with
    | some (u, x, v) =>
      match certOfWord known (invW u ++ invW v) with
      | some c =>
        let c' := (invW u, j, false) :: c
        setL known (x.natAbs - 1) (some (if 0 < x then c' else invCert c'))
      | none => known
    | none => known
  else known

/-- One pass over the relators. -/
def greedyPass (known : List (Option ConjCert)) : Nat → List Word → List (Option ConjCert)
  | _, [] => known
  | j, r :: rs => greedyPass (solveRel known j r) (j + 1) rs

/-- Iterate passes. -/
def greedyIter (R : List Word) : Nat → List (Option ConjCert) → List (Option ConjCert)
  | 0, known => known
  | f + 1, known => greedyIter R f (greedyPass known 0 R)

/-- The greedy witness: generators solved one relator at a time. Succeeds on presentations that can be
triangulated this way (e.g. small subdivisions of `∂Δ⁴`); its output is verified by `checkSC`. -/
def greedyWitness (P : Pres) : SCWitness :=
  (greedyIter P.rels P.ngen ((rangeL P.ngen).map (fun _ => none))).map (fun o => o.getD [])

/-! ### Finite permutation representations: certificates of `¬ SC` -/

/-- A permutation of `0 … m-1` acting on `ℕ` (identity outside the list). -/
def act (p : List Nat) (k : Nat) : Nat := getDL p k k

theorem act_of_length_le (p : List Nat) (k : Nat) (h : p.length ≤ k) : act p k = k :=
  getDL_of_length_le p k k h

/-- A representation of the free group on `sig.length` generators in permutations of `0 … m-1`:
`sig[i]` is the image of `gᵢ`, `tau[i]` its claimed inverse. -/
structure PermRep where
  m : Nat
  sig : List (List Nat)
  tau : List (List Nat)

namespace PermRep

/-- Action of one letter (letter `0` acts trivially). -/
def letter (ρ : PermRep) (x : Int) (k : Nat) : Nat :=
  if x = 0 then k
  else if 0 < x then act (getDL ρ.sig (x.natAbs - 1) []) k
  else act (getDL ρ.tau (x.natAbs - 1) []) k

/-- Action of a word (rightmost letter first). -/
def eval (ρ : PermRep) : Word → Nat → Nat
  | [], k => k
  | x :: w, k => ρ.letter x (ρ.eval w k)

theorem eval_append (ρ : PermRep) (u v : Word) (k : Nat) : ρ.eval (u ++ v) k = ρ.eval u (ρ.eval v k) := by
  induction u with
  | nil => rfl
  | cons x u ih => simp only [List.cons_append, eval, ih]

/-- Each listed permutation has length `m`, and `sig[i] ∘ tau[i]`, `tau[i] ∘ sig[i]` are the identity on
`0 … m-1`. -/
def invOK (ρ : PermRep) : Bool :=
  ρ.sig.length == ρ.tau.length &&
  ρ.sig.all (fun p => p.length == ρ.m) && ρ.tau.all (fun p => p.length == ρ.m) &&
  (rangeL ρ.sig.length).all (fun i => (rangeL ρ.m).all (fun k =>
    act (getDL ρ.sig i []) (act (getDL ρ.tau i []) k) == k &&
    act (getDL ρ.tau i []) (act (getDL ρ.sig i []) k) == k))

/-- Every relator acts trivially on `0 … m-1`. -/
def relOK (ρ : PermRep) (R : List Word) : Bool :=
  R.all (fun r => (rangeL ρ.m).all (fun k => ρ.eval r k == k))

/-- Some generator `gᵢ`, `i < ngen`, acts nontrivially. -/
def nontriv (ρ : PermRep) (ngen : Nat) : Bool :=
  (rangeL ngen).any (fun i => (rangeL ρ.m).any (fun k => act (getDL ρ.sig i []) k != k))

/-- The full check of a `¬SC` certificate for a presentation. -/
def check (ρ : PermRep) (P : Pres) : Bool := ρ.invOK && ρ.relOK P.rels && ρ.nontriv P.ngen

theorem getDL_mem_or {α : Type} : ∀ (l : List α) (i : Nat) (d : α), getDL l i d ∈ l ∨ getDL l i d = d
  | [], _, _ => Or.inr rfl
  | _ :: _, 0, _ => Or.inl List.mem_cons_self
  | _ :: xs, i + 1, d => (getDL_mem_or xs i d).elim (fun h => Or.inl (List.mem_cons_of_mem _ h)) Or.inr

/-- Under `invOK`, the listed permutations fix every `k ≥ m`. -/
theorem act_sig_out (ρ : PermRep) (h : ρ.invOK = true) (i k : Nat) (hk : ρ.m ≤ k) :
    act (getDL ρ.sig i []) k = k ∧ act (getDL ρ.tau i []) k = k := by
  simp only [invOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨_, hs⟩, ht⟩, _⟩ := h
  constructor
  · apply act_of_length_le
    cases getDL_mem_or ρ.sig i [] with
    | inl hm => rw [hs _ hm]; exact hk
    | inr he => rw [he]; exact Nat.zero_le _
  · apply act_of_length_le
    cases getDL_mem_or ρ.tau i [] with
    | inl hm => rw [ht _ hm]; exact hk
    | inr he => rw [he]; exact Nat.zero_le _

theorem inv_all (ρ : PermRep) (h : ρ.invOK = true) (i k : Nat) :
    act (getDL ρ.sig i []) (act (getDL ρ.tau i []) k) = k ∧
    act (getDL ρ.tau i []) (act (getDL ρ.sig i []) k) = k := by
  cases Nat.lt_or_ge k ρ.m with
  | inr hk =>
    obtain ⟨h1, h2⟩ := act_sig_out ρ h i k hk
    exact ⟨by rw [h2, h1], by rw [h1, h2]⟩
  | inl hk =>
    have h0 := h
    simp only [invOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h0
    obtain ⟨⟨⟨hl, _⟩, _⟩, hinv⟩ := h0
    cases Nat.lt_or_ge i ρ.sig.length with
    | inl hi => exact hinv i ((mem_rangeL _ _).2 hi) k ((mem_rangeL _ _).2 hk)
    | inr hi =>
      have e1 : getDL ρ.sig i [] = [] := getDL_of_length_le _ _ _ hi
      have e2 : getDL ρ.tau i [] = [] := getDL_of_length_le _ _ _ (hl ▸ hi)
      rw [e1, e2]; simp [act, getDL]

theorem letter_inv (ρ : PermRep) (h : ρ.invOK = true) (x : Int) (k : Nat) :
    ρ.letter x (ρ.letter (-x) k) = k := by
  have hn : (-x).natAbs = x.natAbs := Int.natAbs_neg x
  unfold letter
  rw [hn]
  by_cases h0 : x = 0
  · subst h0; simp
  · have h0' : ¬ -x = 0 := fun e => h0 (by simpa using e)
    simp only [h0, h0', ite_false]
    by_cases hp : 0 < x
    · have hp' : ¬ 0 < -x := by simp only [Int.neg_pos]; exact Int.not_lt.2 (Int.le_of_lt hp)
      simp only [hp, hp', ite_true, ite_false]
      exact (inv_all ρ h _ k).1
    · have hp' : 0 < -x := by
        simp only [Int.neg_pos]
        rcases Int.lt_trichotomy x 0 with h1 | h1 | h1
        · exact h1
        · exact absurd h1 h0
        · exact absurd h1 hp
      simp only [hp, hp', ite_true, ite_false]
      exact (inv_all ρ h _ k).2

theorem letter_out (ρ : PermRep) (h : ρ.invOK = true) (x : Int) (k : Nat) (hk : ρ.m ≤ k) :
    ρ.letter x k = k := by
  unfold letter
  by_cases h0 : x = 0
  · simp [h0]
  · simp only [h0, ite_false]
    by_cases hp : 0 < x
    · simp only [hp, ite_true]; exact (act_sig_out ρ h _ k hk).1
    · simp only [hp, ite_false]; exact (act_sig_out ρ h _ k hk).2

theorem eval_out (ρ : PermRep) (h : ρ.invOK = true) (w : Word) (k : Nat) (hk : ρ.m ≤ k) :
    ρ.eval w k = k := by
  induction w with
  | nil => rfl
  | cons x w ih => simp only [eval, ih]; exact letter_out ρ h x k hk

/-- `Equiv` is respected by a valid representation. -/
theorem eval_equiv (ρ : PermRep) (R : List Word) (h : ρ.invOK = true) (hr : ρ.relOK R = true)
    {u v : Word} (huv : Equiv R u v) : ∀ k, ρ.eval u k = ρ.eval v k := by
  induction huv with
  | refl => intro k; rfl
  | step s =>
    intro k
    cases s with
    | red u v x =>
      rw [eval_append, eval_append]
      simp only [eval]
      rw [letter_inv ρ h x]
    | rel u v r hmem =>
      rw [eval_append, eval_append, eval_append]
      congr 1
      cases Nat.lt_or_ge (ρ.eval v k) ρ.m with
      | inl hl =>
        simp only [relOK, List.all_eq_true, beq_iff_eq] at hr
        exact (hr r hmem _ ((mem_rangeL _ _).2 hl)).symm
      | inr hl => exact (eval_out ρ h r _ hl).symm
  | symm _ ih => intro k; exact (ih k).symm
  | trans _ _ ih1 ih2 => intro k; exact (ih1 k).trans (ih2 k)

/-- **A finite permutation quotient refutes triviality.** -/
theorem not_SCsem (ρ : PermRep) (P : Pres) (h : ρ.check P = true) : ¬ SCsem P := by
  intro hsc
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨hinv, hrel⟩, hnt⟩ := h
  simp only [nontriv, List.any_eq_true, bne_iff_ne, ne_eq, mem_rangeL] at hnt
  obtain ⟨i, hi, k, _, hk⟩ := hnt
  have := eval_equiv ρ P.rels hinv hrel (hsc i hi) k
  simp only [eval, letter, gen] at this
  have hx : ((i : Int) + 1 = 0) = False := by
    apply propext; constructor
    · intro e; omega
    · intro e; exact e.elim
  have hp : (0 < (i : Int) + 1) = True := by
    apply propext; constructor
    · intro _; trivial
    · intro _; omega
  have ha : ((i : Int) + 1).natAbs - 1 = i := by omega
  simp only [hx, hp, ite_false, ite_true, ha] at this
  exact hk this

end PermRep

/-- **`¬SC` from a permutation quotient.** -/
theorem permRep_not_SC (T : Cx) (ρ : PermRep) (h : ρ.check T.pres = true) : ¬ SC T :=
  fun hsc => ρ.not_SCsem T.pres h hsc.sem

end TDLean.Topology3D
