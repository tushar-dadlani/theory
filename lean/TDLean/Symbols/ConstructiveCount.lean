import TDLean.Symbols.CoqCover11
import TDLean.Symbols.CoqCover40
import TDLean.Symbols.CoqCover62
import TDLean.NumberTheory.ZModEnumeration
import TDLean.NumberTheory.CRTChoiceFree
import TDLean.Core.FiniteBridge

/-!
# Symbols: constructive counterparts of the fibre counts, tables and CRT (step 4)

* `Square.prism_fiber_card`, `CoqCover10.fiber_counts`/`half_ray_counts`/
  `half_ray_cone_equation`, `CoqCover11.set4_is_square`/`fano_square_counts`/
  `fourth_face_is_degenerate`: counts over `𝔽₂³` and `Fintype.card` of finite inductives
  (`ZMod.fintype`, derived `Fintype`, choice). Counterparts: the core count over the
  enumeration of `ZMod 2` (`TDLean.NumberTheory.ZModEnumeration`), `fwdCountC`, `infCountC`,
  and core `Enumeration` instances for the symbol types.
* `HigherCounts.base_dist_fibres`: a count over `Fin 3 → Bool` (`Pi.instFintype`).
* `HigherTables.sum_image_involution`, `energy_balanced`: `Finset.image` sums; counterparts over
  lists (and the core `sum` over `TSym7`).
* `CoqCover62.pyramid_tables`: `(Finset.univ : Finset FanoPoint).card = 7`.
* `Triangle.Composition.crt_correctness`/`COMPOSITION_IS_CRT`, `CoqCover40.composition_conjuncts`/
  `axis_projection_invertible`: `reconstruct` is `Nat.chineseRemainder` (choice). The
  counterparts use `reconstructC`, a bounded search (`TDLean.Core.FiniteRange.findBelow`) proved
  correct by `CRTChoiceFree.exists_crt`.

All `…_constructive` results are within `[propext, Quot.sound]`; the bridges and
`…_of_constructive` lemmas use choice, as the originals do.
-/

namespace TDLean.Symbols.ConstructiveCount

open TDLean.Core.Finite TDLean.NumberTheory.ZModEnumeration

/-! ## Enumerations of the symbol types -/

instance : Enumeration CoqCover10.Sym :=
  .ofList [.I_s, .N_s, .F_s] (by decide) (fun x => by cases x <;> decide)

instance : Enumeration CoqCover11.Cell :=
  .ofList [.ZERO, .REAL, .IMAG, .DIAG] (by decide) (fun x => by cases x <;> decide)

instance : Enumeration CoqCover11.Face :=
  .ofList [.FI, .FN, .IN, .Base] (by decide) (fun x => by cases x <;> decide)

instance : Enumeration HigherTables.FanoPoint :=
  .ofList [.Iin, .Nin, .Fin, .Map, .Iout, .Nout, .Fout] (by decide)
    (fun x => by cases x <;> decide)

instance : Enumeration CoqCover62.PyramidFace :=
  .ofList [.FI, .FN, .IN, .Base] (by decide) (fun x => by cases x <;> decide)

instance : Enumeration TDLean.Packages.GHS.Sym3 :=
  .ofList [.I, .N, .F] (by decide) (fun x => by cases x <;> decide)

instance : Enumeration HigherTables.TSym7 :=
  .ofList [.Yi, .Mi, .Oi, .Hi, .Xi, .Mf, .Sl] (by decide) (fun x => by cases x <;> decide)

section Counts

attribute [local instance high] TDLean.Core.Finite.decForall TDLean.Core.Finite.decExists

open TDLean.Symbols.Square (V3 Cell proj)

/-! ## `Square` and `CoqCover10`: fibre counts over `𝔽₂³` -/

theorem prism_fiber_card_constructive (c : Cell) :
    count (fun v : V3 => v ≠ 0 ∧ proj v = c) = if c = 0 then 1 else 2 := by
  revert c; decide

/-- `CoqCover10.fwdCount` with the core count. -/
def fwdCountC (c : Cell) : ℕ := count fun v : V3 => v ≠ 0 ∧ proj v = c

/-- `CoqCover10.infCount` with the core count. -/
def infCountC (c : Cell) : ℕ := count fun v : V3 => v ≠ 0 ∧ proj (v + (1, 1, 1)) = c

theorem fiber_counts_constructive :
    fwdCountC (0, 0) = 1 ∧ fwdCountC (1, 0) = 2 ∧ fwdCountC (0, 1) = 2 ∧ fwdCountC (1, 1) = 2 ∧
      infCountC (0, 0) = 2 ∧ infCountC (1, 0) = 2 ∧ infCountC (0, 1) = 2 ∧
      infCountC (1, 1) = 1 := by
  decide

theorem half_ray_counts_constructive :
    (fwdCountC (1, 1) = 2 ∧ infCountC (1, 1) = 1 ∧ fwdCountC (1, 1) = 2 * infCountC (1, 1)) ∧
    (fwdCountC (0, 0) = 1 ∧ infCountC (0, 0) = 2 ∧ infCountC (0, 0) = 2 * fwdCountC (0, 0)) ∧
    (fwdCountC (1, 0) = infCountC (1, 0) ∧ fwdCountC (0, 1) = infCountC (0, 1)) ∧
    fwdCountC (1, 1) + infCountC (1, 1) = 3 ∧
    (fwdCountC (1, 1) * 3 = 2 * (fwdCountC (1, 1) + infCountC (1, 1)) ∧
      infCountC (1, 1) * 3 = 1 * (fwdCountC (1, 1) + infCountC (1, 1))) ∧
    (∀ N : ℕ, N ≥ 1 → 2 * (fwdCountC (1, 1) - 1) = 2 * infCountC (1, 1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := fiber_counts_constructive
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact ⟨by decide, by decide, by decide, by decide, by decide, fun _ _ => rfl⟩

open TDLean.Symbols.Refutations (pFwd v2xor) in
theorem half_ray_cone_equation_constructive :
    (CoqCover10.v3xor (0, 0, 1) (1, 1, 0) = (1, 1, 1) ∧
      CoqCover10.v3xor (1, 0, 0) (0, 1, 1) = (1, 1, 1) ∧
      CoqCover10.v3xor (0, 1, 0) (1, 0, 1) = (1, 1, 1)) ∧
    (v2xor (pFwd (0, 0, 1)) (pFwd (1, 1, 0)) = (1, 1) ∧
      v2xor (pFwd (1, 0, 0)) (pFwd (0, 1, 1)) = (1, 1) ∧
      v2xor (pFwd (0, 1, 0)) (pFwd (1, 0, 1)) = (1, 1)) ∧
    (fwdCountC (1, 1) = 2 ∧ infCountC (1, 1) = 1 ∧ fwdCountC (1, 1) = 2 * infCountC (1, 1)) ∧
    (fwdCountC (0, 0) = 1 ∧ infCountC (0, 0) = 2 ∧ infCountC (0, 0) = 2 * fwdCountC (0, 0)) ∧
    (fwdCountC (1, 0) = infCountC (1, 0) ∧ fwdCountC (0, 1) = infCountC (0, 1)) ∧
    fwdCountC (1, 1) + infCountC (1, 1) = 3 ∧ (6 + 1 = 7) ∧ (6 = 6) ∧
    ((0 : ℕ) < 45 ∧ (45 : ℕ) < 180 ∧ (45 : ℕ) = (0 + 90) / 2) ∧ (3 * 2 = 6) := by
  obtain ⟨c1, c2, c3, c4, _⟩ := half_ray_counts_constructive
  exact ⟨by decide, by decide, c1, c2, c3, c4, by decide, rfl, by decide, rfl⟩

/-! ## `CoqCover11` -/

open CoqCover10.Sym in
theorem set4_is_square_constructive :
    (CoqCover11.Sym4.S_F ≠ .S_I ∧ CoqCover11.Sym4.S_I ≠ .S_N ∧ CoqCover11.Sym4.S_F ≠ .S_N ∧
      CoqCover11.Sym4.S_F ≠ .S_Div ∧ CoqCover11.Sym4.S_I ≠ .S_Div ∧
      CoqCover11.Sym4.S_N ≠ .S_Div) ∧
    (∀ p : ℕ × ℕ, p.swap.swap = p) ∧ (∀ p : ℕ × ℕ, p.swap = p ↔ p.1 = p.2) ∧
    [CoqCover11.Cell.ZERO, .REAL, .IMAG, .DIAG].length = 4 ∧
    CoqCover11.Cell.DIAG.toPt.1 = CoqCover11.Cell.DIAG.toPt.2 ∧
    (CoqCover11.Cell.REAL.toPt.1 ≠ CoqCover11.Cell.REAL.toPt.2 ∧
      CoqCover11.Cell.IMAG.toPt.1 ≠ CoqCover11.Cell.IMAG.toPt.2) ∧
    (∀ c : CoqCover11.Cell, c.swap.swap = c) ∧
    (CoqCover11.Cell.prism (1, 1, 1) = .DIAG ∧ CoqCover11.Cell.prism (0, 0, 1) = .ZERO) ∧
    (CoqCover11.Cell.xor (CoqCover11.Cell.prism (1, 1, 1)) (CoqCover11.Cell.pInf (1, 1, 1)) =
        .DIAG ∧
      CoqCover11.Cell.xor (CoqCover11.Cell.prism (0, 0, 1)) (CoqCover11.Cell.pInf (0, 0, 1)) =
        .DIAG) ∧
    (fwdCountC (1, 1) > infCountC (1, 1) ∧ fwdCountC (0, 0) < infCountC (0, 0) ∧
      fwdCountC (1, 1) - infCountC (1, 1) = infCountC (0, 0) - fwdCountC (0, 0)) ∧
    (1 * 7 = 7 * 1) := by
  obtain ⟨h0, -, -, h3, h4, -, -, h7⟩ := fiber_counts_constructive
  rw [h0, h3, h4, h7]
  refine ⟨by decide, fun _ => rfl, fun p => ⟨fun h => ?_, fun h => ?_⟩, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, rfl⟩
  · exact (congrArg Prod.fst h).symm
  · obtain ⟨a, b⟩ := p
    change a = b at h
    subst h; rfl

theorem fano_square_counts_constructive :
    count (fun v : Square.V3 => v ≠ 0) = 7 ∧ card CoqCover11.Cell = 4 ∧
      card CoqCover11.Cell ≠ count (fun v : Square.V3 => v ≠ 0) ∧
      count (fun v : Square.V3 => v ≠ 0) - card CoqCover11.Cell = 3 ∧
      card CoqCover11.Cell + (count (fun v : Square.V3 => v ≠ 0) - card CoqCover11.Cell) =
        count (fun v : Square.V3 => v ≠ 0) := by
  decide

open CoqCover10.Sym in
theorem fourth_face_is_degenerate_constructive :
    CoqCover11.Face.Base = .Base ∧ (∀ f : CoqCover11.Face, f = .Base → f = .Base) ∧
    CoqCover11.faceSymbol .Base = none ∧
    (∀ f : CoqCover11.Face, f ≠ .Base → CoqCover11.faceSymbol f ≠ none) ∧ op F_s F_s = F_s ∧
    (∀ a b, op F_s a = op F_s b) ∧
    card CoqCover11.Cell ≠ count (fun v : Square.V3 => v ≠ 0) ∧
    card CoqCover11.Cell + 3 = count (fun v : Square.V3 => v ≠ 0) := by
  decide

/-! ## `HigherCounts`, `CoqCover62` -/

attribute [local instance high] TDLean.Core.Finite.decEqPi in
theorem base_dist_fibres_constructive (w : Fin 2 → Bool) :
    count (fun v : Fin 3 → Bool =>
        v ≠ (fun _ => false) ∧ (fun i : Fin 2 => v i.castSucc) = w) =
      if w = (fun _ => false) then 1 else 2 := by
  revert w; decide

theorem pyramid_tables_constructive :
    (∀ p : HigherTables.FanoPoint, p = .Iin ∨ p = .Nin ∨ p = .Fin ∨ p = .Map ∨ p = .Iout ∨
      p = .Nout ∨ p = .Fout) ∧
    (∀ p, HigherTables.faceMap p = p ↔ p = .Map) ∧
    (∀ pp, CoqCover62.pyramidMap (CoqCover62.pyramidMap pp) = pp) ∧
    (∀ pp, CoqCover62.pyramidMap pp = pp ↔ CoqCover62.isApex pp = true) ∧
    (∀ f, CoqCover62.isApex (f, .Map) = true) ∧
    (∀ s, TDLean.Packages.GHS.gForward .F s = .F) ∧
    card HigherTables.FanoPoint = 7 ∧ HigherTables.fanoLines.length = 7 ∧
    (HigherTables.fanoLines.filter (fun l => HigherTables.FanoPoint.Map ∈ l)).length = 3 ∧
    CoqCover62.onDiagonal (1, 1) ∧ ¬ CoqCover62.onDiagonal (1, 0) ∧
    ¬ CoqCover62.onDiagonal (0, 1) := by
  decide

end Counts

/-! ## `HigherTables`: sums over an involution's image -/

/-- `sum_image_involution` over lists: the image of a duplicate-free list under an involution is
  duplicate-free, and an invariant `f` has the same sum over it. -/
theorem sum_image_involution_constructive {α M : Type} [Add M] [Zero M] {σ : α → α}
    (hσ : ∀ x, σ (σ x) = x) (f : α → M) (hf : ∀ x, f (σ x) = f x) (D : List α) :
    (D.Nodup → (D.map σ).Nodup) ∧ ((D.map σ).map f).sum = (D.map f).sum := by
  refine ⟨nodup_map fun a _ b _ e => by rw [← hσ a, e, hσ b], ?_⟩
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x _ => hf x)

theorem energy_balanced_constructive :
    ((([.Yi, .Xi, .Mi] : List HigherTables.TSym7).map HigherTables.phi).map
        HigherTables.energy).sum =
      (([.Yi, .Xi, .Mi] : List HigherTables.TSym7).map HigherTables.energy).sum ∧
    sum HigherTables.energy = 9 :=
  ⟨(sum_image_involution_constructive (fun x => by cases x <;> rfl) HigherTables.energy
    (fun x => by cases x <;> rfl) _).2, by decide⟩

/-! ## CRT without `Nat.chineseRemainder` -/

section CRT

open TDLean.Symbols.Triangle.Composition

/-- The least `t < Ma · Mb` with `t ≡ ra (mod Ma)` and `t ≡ rb (mod Mb)`, by bounded search. -/
def reconstructC (Ma Mb ra rb : ℕ) : ℕ :=
  (findBelow (fun t => decide (t % Ma = ra % Ma ∧ t % Mb = rb % Mb)) (Ma * Mb)).getD 0

theorem reconstructC_spec {Ma Mb : ℕ} (ra rb : ℕ) (hc : Nat.Coprime Ma Mb) (ha : 0 < Ma)
    (hb : 0 < Mb) : reconstructC Ma Mb ra rb % Ma = ra % Ma ∧
      reconstructC Ma Mb ra rb % Mb = rb % Mb ∧ reconstructC Ma Mb ra rb < Ma * Mb := by
  obtain ⟨t, ht, h1, h2⟩ := NumberTheory.CRTChoiceFree.exists_crt hc (Nat.pos_iff_ne_zero.1 ha)
    (Nat.pos_iff_ne_zero.1 hb) ra rb
  obtain ⟨j, hj⟩ := findBelow_isSome (fun t => decide (t % Ma = ra % Ma ∧ t % Mb = rb % Mb)) ht
    (decide_eq_true ⟨h1, h2⟩)
  have hs := findBelow_spec _ hj
  unfold reconstructC
  rw [hj]
  have := of_decide_eq_true hs.2
  exact ⟨this.1, this.2, hs.1⟩

/-- `Composition.gcd` is `Nat.gcd`, re-proved by well-founded recursion on the second
  argument. -/
theorem gcd_eq' : ∀ (b a : ℕ), TDLean.Symbols.Triangle.Composition.gcd a b = Nat.gcd a b
  | 0, a => by rw [TDLean.Symbols.Triangle.Composition.gcd, Nat.gcd_zero_right]
  | b + 1, a => by
    rw [TDLean.Symbols.Triangle.Composition.gcd, gcd_eq' (a % (b + 1)) (b + 1), Nat.gcd_comm, ← Nat.gcd_rec,
      Nat.gcd_comm]
termination_by b => b
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos _)

theorem coprime_iff' (m n : ℕ) : coprime m n ↔ Nat.Coprime m n := by
  rw [coprime, gcd_eq'] <;> exact Iff.rfl

/-- `crt_correctness`, constructively (with `reconstructC`). -/
theorem crt_correctness_constructive (Ma Mb ra rb : ℕ) (hc : coprime Ma Mb) (ha : ra < Ma)
    (hb : rb < Mb) :
    reconstructC Ma Mb ra rb % Ma = ra ∧ reconstructC Ma Mb ra rb % Mb = rb ∧
      reconstructC Ma Mb ra rb < Ma * Mb := by
  obtain ⟨h1, h2, h3⟩ := reconstructC_spec ra rb ((coprime_iff' _ _).1 hc)
    (Nat.lt_of_le_of_lt (Nat.zero_le _) ha) (Nat.lt_of_le_of_lt (Nat.zero_le _) hb)
  rw [Nat.mod_eq_of_lt ha] at h1
  rw [Nat.mod_eq_of_lt hb] at h2
  exact ⟨h1, h2, h3⟩

/-- `composeLearners` with `reconstructC`. -/
def composeLearnersC (Ma Mb : ℕ) (A : Learner Ma) (B : Learner Mb) (x : ℕ) : ℕ :=
  reconstructC Ma Mb (A x % Ma) (B x % Mb)

theorem COMPOSITION_IS_CRT_constructive :
    (∀ Ma Mb (A : Learner Ma) (B : Learner Mb) x, coprime Ma Mb → 0 < Ma → 0 < Mb →
      composeLearnersC Ma Mb A B x % Ma = A x % Ma) ∧
    (∀ Ma Mb (A : Learner Ma) (B : Learner Mb) x, coprime Ma Mb → 0 < Ma → 0 < Mb →
      composeLearnersC Ma Mb A B x % Mb = B x % Mb) ∧
    (∀ Ma Mb (A : Learner Ma) (B : Learner Mb) x, coprime Ma Mb → 0 < Ma → 0 < Mb →
      composeLearnersC Ma Mb A B x < Ma * Mb) ∧
    (∀ Ma Mb (A : Learner Ma) (B : Learner Mb) x, coprime Ma Mb → 0 < Ma → 0 < Mb →
      composeLearnersC Ma Mb A B x % (Ma * Mb) = composeLearnersC Ma Mb A B x) ∧
    (∀ Ma Mb (A : Learner Ma) (B : Learner Mb) x, coprime Ma Mb → 0 < Ma → 0 < Mb →
      let xab := composeLearnersC Ma Mb A B x
      xab % Ma = A x % Ma ∧ xab % Mb = B x % Mb ∧ xab < Ma * Mb) := by
  have key : ∀ Ma Mb (A : Learner Ma) (B : Learner Mb) x, coprime Ma Mb → 0 < Ma → 0 < Mb →
      composeLearnersC Ma Mb A B x % Ma = A x % Ma ∧
      composeLearnersC Ma Mb A B x % Mb = B x % Mb ∧
      composeLearnersC Ma Mb A B x < Ma * Mb := fun Ma Mb A B x hc ha hb =>
    crt_correctness_constructive Ma Mb _ _ hc (Nat.mod_lt _ ha) (Nat.mod_lt _ hb)
  exact ⟨fun _ _ _ _ _ hc ha hb => (key _ _ _ _ _ hc ha hb).1,
    fun _ _ _ _ _ hc ha hb => (key _ _ _ _ _ hc ha hb).2.1,
    fun _ _ _ _ _ hc ha hb => (key _ _ _ _ _ hc ha hb).2.2,
    fun _ _ _ _ _ hc ha hb => Nat.mod_eq_of_lt (key _ _ _ _ _ hc ha hb).2.2,
    fun _ _ _ _ _ hc ha hb => key _ _ _ _ _ hc ha hb⟩

/-- `CoqCover40.composition_conjuncts`, constructively. -/
theorem composition_conjuncts_constructive (Ma Mb : ℕ) (A : Learner Ma) (B : Learner Mb)
    (x : ℕ) (hc : coprime Ma Mb) (ha : 0 < Ma) (hb : 0 < Mb) :
    composeLearnersC Ma Mb A B x % Ma = A x % Ma ∧
    composeLearnersC Ma Mb A B x % Mb = B x % Mb ∧
    composeLearnersC Ma Mb A B x < Ma * Mb ∧
    composeLearnersC Ma Mb A B x % (Ma * Mb) = composeLearnersC Ma Mb A B x ∧
    (composeLearnersC Ma Mb A B x % Ma = A x % Ma ∧
      composeLearnersC Ma Mb A B x % Mb = B x % Mb ∧ composeLearnersC Ma Mb A B x < Ma * Mb) :=
  ⟨COMPOSITION_IS_CRT_constructive.1 Ma Mb A B x hc ha hb,
   COMPOSITION_IS_CRT_constructive.2.1 Ma Mb A B x hc ha hb,
   COMPOSITION_IS_CRT_constructive.2.2.1 Ma Mb A B x hc ha hb,
   COMPOSITION_IS_CRT_constructive.2.2.2.1 Ma Mb A B x hc ha hb,
   COMPOSITION_IS_CRT_constructive.2.2.2.2 Ma Mb A B x hc ha hb⟩

/-- `CoqCover40.axis_projection_invertible`, constructively. -/
theorem axis_projection_invertible_constructive (Ma Mb ra rb : ℕ) (hc : coprime Ma Mb)
    (ha : ra < Ma) (hb : rb < Mb) :
    reconstructC Ma Mb ra rb % Ma = ra ∧ reconstructC Ma Mb ra rb % Mb = rb ∧
      reconstructC Ma Mb ra rb < Ma * Mb :=
  crt_correctness_constructive Ma Mb ra rb hc ha hb

end CRT

/-! ## Bridges (classical, as the originals) -/

section Bridges

open TDLean.Symbols.Square (V3 Cell proj)

theorem prism_fiber_card_of_constructive (c : Cell) :
    (Finset.univ.filter fun v : V3 => v ≠ 0 ∧ proj v = c).card = if c = 0 then 1 else 2 := by
  exact (card_filter_eq_count _).trans (prism_fiber_card_constructive c)

theorem fwdCount_eq_fwdCountC (c : Cell) : CoqCover10.fwdCount c = fwdCountC c := by
  rw [CoqCover10.fwdCount, fwdCountC, count_eq_card_filter]

theorem infCount_eq_infCountC (c : Cell) : CoqCover10.infCount c = infCountC c := by
  rw [CoqCover10.infCount, infCountC, count_eq_card_filter]

theorem fiber_counts_of_constructive :
    CoqCover10.fwdCount (0, 0) = 1 ∧ CoqCover10.fwdCount (1, 0) = 2 ∧
      CoqCover10.fwdCount (0, 1) = 2 ∧ CoqCover10.fwdCount (1, 1) = 2 ∧
      CoqCover10.infCount (0, 0) = 2 ∧ CoqCover10.infCount (1, 0) = 2 ∧
      CoqCover10.infCount (0, 1) = 2 ∧ CoqCover10.infCount (1, 1) = 1 := by
  rw [show CoqCover10.fwdCount = fwdCountC from funext fwdCount_eq_fwdCountC,
    show CoqCover10.infCount = infCountC from funext infCount_eq_infCountC]
  exact fiber_counts_constructive

theorem half_ray_counts_of_constructive :
    (CoqCover10.fwdCount (1, 1) = 2 ∧ CoqCover10.infCount (1, 1) = 1 ∧
      CoqCover10.fwdCount (1, 1) = 2 * CoqCover10.infCount (1, 1)) ∧
    (CoqCover10.fwdCount (0, 0) = 1 ∧ CoqCover10.infCount (0, 0) = 2 ∧
      CoqCover10.infCount (0, 0) = 2 * CoqCover10.fwdCount (0, 0)) ∧
    (CoqCover10.fwdCount (1, 0) = CoqCover10.infCount (1, 0) ∧
      CoqCover10.fwdCount (0, 1) = CoqCover10.infCount (0, 1)) ∧
    CoqCover10.fwdCount (1, 1) + CoqCover10.infCount (1, 1) = 3 ∧
    (CoqCover10.fwdCount (1, 1) * 3 = 2 * (CoqCover10.fwdCount (1, 1) +
        CoqCover10.infCount (1, 1)) ∧
      CoqCover10.infCount (1, 1) * 3 = 1 * (CoqCover10.fwdCount (1, 1) +
        CoqCover10.infCount (1, 1))) ∧
    (∀ N : ℕ, N ≥ 1 →
      2 * (CoqCover10.fwdCount (1, 1) - 1) = 2 * CoqCover10.infCount (1, 1)) := by
  rw [show CoqCover10.fwdCount = fwdCountC from funext fwdCount_eq_fwdCountC,
    show CoqCover10.infCount = infCountC from funext infCount_eq_infCountC]
  exact half_ray_counts_constructive

open TDLean.Symbols.Refutations (pFwd v2xor) in
theorem half_ray_cone_equation_of_constructive :
    (CoqCover10.v3xor (0, 0, 1) (1, 1, 0) = (1, 1, 1) ∧
      CoqCover10.v3xor (1, 0, 0) (0, 1, 1) = (1, 1, 1) ∧
      CoqCover10.v3xor (0, 1, 0) (1, 0, 1) = (1, 1, 1)) ∧
    (v2xor (pFwd (0, 0, 1)) (pFwd (1, 1, 0)) = (1, 1) ∧
      v2xor (pFwd (1, 0, 0)) (pFwd (0, 1, 1)) = (1, 1) ∧
      v2xor (pFwd (0, 1, 0)) (pFwd (1, 0, 1)) = (1, 1)) ∧
    (CoqCover10.fwdCount (1, 1) = 2 ∧ CoqCover10.infCount (1, 1) = 1 ∧
      CoqCover10.fwdCount (1, 1) = 2 * CoqCover10.infCount (1, 1)) ∧
    (CoqCover10.fwdCount (0, 0) = 1 ∧ CoqCover10.infCount (0, 0) = 2 ∧
      CoqCover10.infCount (0, 0) = 2 * CoqCover10.fwdCount (0, 0)) ∧
    (CoqCover10.fwdCount (1, 0) = CoqCover10.infCount (1, 0) ∧
      CoqCover10.fwdCount (0, 1) = CoqCover10.infCount (0, 1)) ∧
    CoqCover10.fwdCount (1, 1) + CoqCover10.infCount (1, 1) = 3 ∧ (6 + 1 = 7) ∧ (6 = 6) ∧
    ((0 : ℕ) < 45 ∧ (45 : ℕ) < 180 ∧ (45 : ℕ) = (0 + 90) / 2) ∧ (3 * 2 = 6) := by
  rw [show CoqCover10.fwdCount = fwdCountC from funext fwdCount_eq_fwdCountC,
    show CoqCover10.infCount = infCountC from funext infCount_eq_infCountC]
  exact half_ray_cone_equation_constructive

theorem card_cell11 : Fintype.card CoqCover11.Cell = card CoqCover11.Cell :=
  (card_eq_fintype_card).symm

theorem card_fano7 : (Finset.univ.filter fun v : Square.V3 => v ≠ 0).card =
    count (fun v : Square.V3 => v ≠ 0) :=
  (count_eq_card_filter _).symm

theorem fano_square_counts_of_constructive :
    (Finset.univ.filter fun v : Square.V3 => v ≠ 0).card = 7 ∧
      Fintype.card CoqCover11.Cell = 4 ∧
      Fintype.card CoqCover11.Cell ≠ (Finset.univ.filter fun v : Square.V3 => v ≠ 0).card ∧
      (Finset.univ.filter fun v : Square.V3 => v ≠ 0).card - Fintype.card CoqCover11.Cell = 3 ∧
      Fintype.card CoqCover11.Cell + ((Finset.univ.filter fun v : Square.V3 => v ≠ 0).card -
        Fintype.card CoqCover11.Cell) = (Finset.univ.filter fun v : Square.V3 => v ≠ 0).card := by
  rw [card_cell11, card_fano7]
  exact fano_square_counts_constructive

open CoqCover10.Sym in
theorem fourth_face_is_degenerate_of_constructive :
    CoqCover11.Face.Base = .Base ∧ (∀ f : CoqCover11.Face, f = .Base → f = .Base) ∧
    CoqCover11.faceSymbol .Base = none ∧
    (∀ f : CoqCover11.Face, f ≠ .Base → CoqCover11.faceSymbol f ≠ none) ∧ op F_s F_s = F_s ∧
    (∀ a b, op F_s a = op F_s b) ∧
    Fintype.card CoqCover11.Cell ≠ (Finset.univ.filter fun v : Square.V3 => v ≠ 0).card ∧
    Fintype.card CoqCover11.Cell + 3 = (Finset.univ.filter fun v : Square.V3 => v ≠ 0).card := by
  rw [card_cell11, card_fano7]
  exact fourth_face_is_degenerate_constructive

open CoqCover10.Sym in
theorem set4_is_square_of_constructive :
    (CoqCover11.Sym4.S_F ≠ .S_I ∧ CoqCover11.Sym4.S_I ≠ .S_N ∧ CoqCover11.Sym4.S_F ≠ .S_N ∧
      CoqCover11.Sym4.S_F ≠ .S_Div ∧ CoqCover11.Sym4.S_I ≠ .S_Div ∧
      CoqCover11.Sym4.S_N ≠ .S_Div) ∧
    (∀ p : ℕ × ℕ, p.swap.swap = p) ∧ (∀ p : ℕ × ℕ, p.swap = p ↔ p.1 = p.2) ∧
    [CoqCover11.Cell.ZERO, .REAL, .IMAG, .DIAG].length = 4 ∧
    CoqCover11.Cell.DIAG.toPt.1 = CoqCover11.Cell.DIAG.toPt.2 ∧
    (CoqCover11.Cell.REAL.toPt.1 ≠ CoqCover11.Cell.REAL.toPt.2 ∧
      CoqCover11.Cell.IMAG.toPt.1 ≠ CoqCover11.Cell.IMAG.toPt.2) ∧
    (∀ c : CoqCover11.Cell, c.swap.swap = c) ∧
    (CoqCover11.Cell.prism (1, 1, 1) = .DIAG ∧ CoqCover11.Cell.prism (0, 0, 1) = .ZERO) ∧
    (CoqCover11.Cell.xor (CoqCover11.Cell.prism (1, 1, 1)) (CoqCover11.Cell.pInf (1, 1, 1)) =
        .DIAG ∧
      CoqCover11.Cell.xor (CoqCover11.Cell.prism (0, 0, 1)) (CoqCover11.Cell.pInf (0, 0, 1)) =
        .DIAG) ∧
    (CoqCover10.fwdCount (1, 1) > CoqCover10.infCount (1, 1) ∧
      CoqCover10.fwdCount (0, 0) < CoqCover10.infCount (0, 0) ∧
      CoqCover10.fwdCount (1, 1) - CoqCover10.infCount (1, 1) =
        CoqCover10.infCount (0, 0) - CoqCover10.fwdCount (0, 0)) ∧
    (1 * 7 = 7 * 1) := by
  rw [show CoqCover10.fwdCount = fwdCountC from funext fwdCount_eq_fwdCountC,
    show CoqCover10.infCount = infCountC from funext infCount_eq_infCountC]
  exact set4_is_square_constructive

theorem base_dist_fibres_of_constructive (w : Fin 2 → Bool) :
    (Finset.univ.filter (fun v : Fin 3 → Bool =>
        v ≠ (fun _ => false) ∧ (fun i : Fin 2 => v i.castSucc) = w)).card =
      if w = (fun _ => false) then 1 else 2 := by
  have h := base_dist_fibres_constructive w
  refine (card_filter_eq_count _).trans (h.trans ?_)
  by_cases hw : w = fun _ => false
  · rw [@if_pos _ (TDLean.Core.Finite.decEqPi w (fun _ => false)) hw, if_pos hw]
  · rw [@if_neg _ (TDLean.Core.Finite.decEqPi w (fun _ => false)) hw, if_neg hw]

theorem pyramid_tables_of_constructive :
    (∀ p : HigherTables.FanoPoint, p = .Iin ∨ p = .Nin ∨ p = .Fin ∨ p = .Map ∨ p = .Iout ∨
      p = .Nout ∨ p = .Fout) ∧
    (∀ p, HigherTables.faceMap p = p ↔ p = .Map) ∧
    (∀ pp, CoqCover62.pyramidMap (CoqCover62.pyramidMap pp) = pp) ∧
    (∀ pp, CoqCover62.pyramidMap pp = pp ↔ CoqCover62.isApex pp = true) ∧
    (∀ f, CoqCover62.isApex (f, .Map) = true) ∧
    (∀ s, TDLean.Packages.GHS.gForward .F s = .F) ∧
    (Finset.univ : Finset HigherTables.FanoPoint).card = 7 ∧
    HigherTables.fanoLines.length = 7 ∧
    (HigherTables.fanoLines.filter (fun l => HigherTables.FanoPoint.Map ∈ l)).length = 3 ∧
    CoqCover62.onDiagonal (1, 1) ∧ ¬ CoqCover62.onDiagonal (1, 0) ∧
    ¬ CoqCover62.onDiagonal (0, 1) := by
  rw [Finset.card_univ, ← card_eq_fintype_card]
  exact pyramid_tables_constructive

theorem sum_image_involution_of_constructive {α M : Type} [DecidableEq α] [AddCommMonoid M]
    {σ : α → α} (hσ : Function.Involutive σ) (f : α → M) (hf : ∀ x, f (σ x) = f x)
    (D : Finset α) : ∑ x ∈ D.image σ, f x = ∑ x ∈ D, f x := by
  obtain ⟨hnd, hsum⟩ := sum_image_involution_constructive hσ f hf D.toList
  rw [finset_sum_eq_list_sum (l := D.toList.map σ) (hnd (Finset.nodup_toList D)) (fun a => by
      rw [Finset.mem_image, List.mem_map]
      simp only [Finset.mem_toList]),
    finset_sum_eq_list_sum (Finset.nodup_toList D) (fun a => Finset.mem_toList.symm)]
  exact hsum

theorem energy_balanced_of_constructive :
    ∑ x ∈ ({.Yi, .Xi, .Mi} : Finset HigherTables.TSym7).image HigherTables.phi,
        HigherTables.energy x =
      ∑ x ∈ ({.Yi, .Xi, .Mi} : Finset HigherTables.TSym7), HigherTables.energy x ∧
    ∑ x, HigherTables.energy x = 9 :=
  ⟨sum_image_involution_of_constructive HigherTables.phi_involutive _
    (fun x => by cases x <;> rfl) _,
   by rw [← sum_eq_finset_sum]; exact energy_balanced_constructive.2⟩

open TDLean.Symbols.Triangle.Composition in
theorem reconstruct_eq_reconstructC (Ma Mb ra rb : ℕ) (hc : coprime Ma Mb) (ha : ra < Ma)
    (hb : rb < Mb) : reconstruct Ma Mb ra rb = reconstructC Ma Mb ra rb := by
  obtain ⟨h1, h2, h3⟩ := crt_correctness Ma Mb ra rb hc ha hb
  obtain ⟨k1, k2, k3⟩ := crt_correctness_constructive Ma Mb ra rb hc ha hb
  have hm : reconstruct Ma Mb ra rb ≡ reconstructC Ma Mb ra rb [MOD Ma * Mb] :=
    (Nat.modEq_and_modEq_iff_modEq_mul ((coprime_iff _ _).1 hc)).1
      ⟨h1.trans k1.symm, h2.trans k2.symm⟩
  unfold Nat.ModEq at hm
  rwa [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt k3] at hm

open TDLean.Symbols.Triangle.Composition in
theorem composeLearners_eq_composeLearnersC (Ma Mb : ℕ) (A : Learner Ma) (B : Learner Mb)
    (x : ℕ) (hc : coprime Ma Mb) (ha : 0 < Ma) (hb : 0 < Mb) :
    composeLearners Ma Mb A B x = composeLearnersC Ma Mb A B x :=
  reconstruct_eq_reconstructC _ _ _ _ hc (Nat.mod_lt _ ha) (Nat.mod_lt _ hb)

open TDLean.Symbols.Triangle.Composition in
theorem crt_correctness_of_constructive (Ma Mb ra rb : ℕ) (hc : coprime Ma Mb) (ha : ra < Ma)
    (hb : rb < Mb) :
    reconstruct Ma Mb ra rb % Ma = ra ∧ reconstruct Ma Mb ra rb % Mb = rb ∧
      reconstruct Ma Mb ra rb < Ma * Mb := by
  rw [reconstruct_eq_reconstructC Ma Mb ra rb hc ha hb]
  exact crt_correctness_constructive Ma Mb ra rb hc ha hb

open TDLean.Symbols.Triangle.Composition in
theorem axis_projection_invertible_of_constructive (Ma Mb ra rb : ℕ) (hc : coprime Ma Mb)
    (ha : ra < Ma) (hb : rb < Mb) :
    reconstruct Ma Mb ra rb % Ma = ra ∧ reconstruct Ma Mb ra rb % Mb = rb ∧
      reconstruct Ma Mb ra rb < Ma * Mb :=
  crt_correctness_of_constructive Ma Mb ra rb hc ha hb

open TDLean.Symbols.Triangle.Composition in
theorem COMPOSITION_IS_CRT_of_constructive :
    (∀ Ma Mb (A : Learner Ma) (B : Learner Mb) x, coprime Ma Mb → 0 < Ma → 0 < Mb →
      composeLearners Ma Mb A B x % Ma = A x % Ma) ∧
    (∀ Ma Mb (A : Learner Ma) (B : Learner Mb) x, coprime Ma Mb → 0 < Ma → 0 < Mb →
      composeLearners Ma Mb A B x % Mb = B x % Mb) ∧
    (∀ Ma Mb (A : Learner Ma) (B : Learner Mb) x, coprime Ma Mb → 0 < Ma → 0 < Mb →
      composeLearners Ma Mb A B x < Ma * Mb) ∧
    (∀ Ma Mb (A : Learner Ma) (B : Learner Mb) x, coprime Ma Mb → 0 < Ma → 0 < Mb →
      composeLearners Ma Mb A B x % (Ma * Mb) = composeLearners Ma Mb A B x) ∧
    (∀ Ma Mb (A : Learner Ma) (B : Learner Mb) x, coprime Ma Mb → 0 < Ma → 0 < Mb →
      let xab := composeLearners Ma Mb A B x
      xab % Ma = A x % Ma ∧ xab % Mb = B x % Mb ∧ xab < Ma * Mb) := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := COMPOSITION_IS_CRT_constructive
  refine ⟨fun Ma Mb A B x hc ha hb => ?_, fun Ma Mb A B x hc ha hb => ?_,
    fun Ma Mb A B x hc ha hb => ?_, fun Ma Mb A B x hc ha hb => ?_,
    fun Ma Mb A B x hc ha hb => ?_⟩ <;>
    rw [composeLearners_eq_composeLearnersC Ma Mb A B x hc ha hb]
  · exact k1 Ma Mb A B x hc ha hb
  · exact k2 Ma Mb A B x hc ha hb
  · exact k3 Ma Mb A B x hc ha hb
  · exact k4 Ma Mb A B x hc ha hb
  · exact k5 Ma Mb A B x hc ha hb

open TDLean.Symbols.Triangle.Composition in
theorem composition_conjuncts_of_constructive (Ma Mb : ℕ) (A : Learner Ma) (B : Learner Mb)
    (x : ℕ) (hc : coprime Ma Mb) (ha : 0 < Ma) (hb : 0 < Mb) :
    composeLearners Ma Mb A B x % Ma = A x % Ma ∧
    composeLearners Ma Mb A B x % Mb = B x % Mb ∧
    composeLearners Ma Mb A B x < Ma * Mb ∧
    composeLearners Ma Mb A B x % (Ma * Mb) = composeLearners Ma Mb A B x ∧
    (composeLearners Ma Mb A B x % Ma = A x % Ma ∧ composeLearners Ma Mb A B x % Mb = B x % Mb ∧
      composeLearners Ma Mb A B x < Ma * Mb) := by
  rw [composeLearners_eq_composeLearnersC Ma Mb A B x hc ha hb]
  exact composition_conjuncts_constructive Ma Mb A B x hc ha hb

end Bridges

end TDLean.Symbols.ConstructiveCount
