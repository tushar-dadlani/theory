/-
  TDLean.Synthesis.CoqCover6 -- unnamed Coq results of `06-synthesis/` (phase 2, fork F5):
  `SearchVerify.v`, `GeneratorAttractor.v`, `MutualStabilization.v`, `HardScienceProblems.v`,
  `Capstone.v`, `Unified.v`, `GapSynthesis.v`, `millennium_status.v`,
  `samesamebutdifferent.v`, `Evolution.v`.

  Tier L1 or below. Dispositions: `docs/migration/dispositions/06-synthesis.tsv`.
-/
import TDLean.Synthesis.Cores
import TDLean.Synthesis.Tower
import TDLean.Symbols.Refutations

namespace TDLean.Synthesis.CoqCover6

/-! ## `SearchVerify.v` -/

namespace SearchVerify

/-- ORACLE: 06-synthesis/SearchVerify.v : FormalSystem, verbatim (domain, kernel, a least
  domain element `obs`). -/
structure FS where
  domain : ℕ → Prop
  kernel : ℕ → Prop
  k_in_d : ∀ p, kernel p → domain p
  obs : ℕ
  obs_in_domain : domain obs
  obs_is_min : ∀ p, domain p → obs ≤ p

/-- Restricting the candidates from the domain to `{obs}` is a strict narrowing as soon as the
  domain has a second element; and the "division of labour" conjunction, whose clauses are
  excluded middle, the search `pred ∧ domain` (sound and complete by definition), and
  `∃ loc, loc = obs`. ORACLE: 06-synthesis/SearchVerify.v : search_narrows_candidates DIVISION_OPTIMAL -/
theorem search_narrows (F : FS) (h : ∃ p, F.domain p ∧ p ≠ F.obs) :
    ((∀ p, p = F.obs → F.domain p) ∧ ∃ p, F.domain p ∧ ¬ p = F.obs) ∧
    (∀ p, F.domain p → F.kernel p ∨ p = F.obs ∨ (F.domain p ∧ ¬ F.kernel p)) ∧
    (∃ S : (ℕ → Prop) → ℕ → Prop, (∀ pred p, S pred p → pred p ∧ F.domain p) ∧
      ∀ pred p, pred p → F.domain p → ∃ q, S pred q ∧ pred q ∧ F.domain q) ∧
    ∃ loc, loc = F.obs := by
  classical
  refine ⟨⟨fun p hp => hp ▸ F.obs_in_domain, h⟩, fun p hp => ?_,
    ⟨fun pred p => pred p ∧ F.domain p, fun _ _ h => h, fun _ p h1 h2 => ⟨p, ⟨h1, h2⟩, h1, h2⟩⟩,
    ⟨_, rfl⟩⟩
  by_cases hk : F.kernel p
  · exact Or.inl hk
  · by_cases ho : p = F.obs
    · exact Or.inr (Or.inl ho)
    · exact Or.inr (Or.inr ⟨hp, hk⟩)

end SearchVerify

/-! ## `GeneratorAttractor.v` -/

namespace GeneratorAttractor

open TDLean.Synthesis.Cores (Sym3 fieldOp walk walk_eq attractor_walk_N_resolves_false)

/-- `field_op` is `Cores.fieldOp`. ORACLE: 06-synthesis/GeneratorAttractor.v : generator_resolves attractor_absorbs two_field_generator_intersection -/
theorem field_table :
    fieldOp .N .N = .I ∧ (∀ s, fieldOp .F s = .F) ∧ fieldOp .N .N = fieldOp .I .I :=
  ⟨rfl, fun s => by cases s <;> rfl, rfl⟩

/-- The `DiagPoint` swap `T` fixes exactly the diagonal (`Symbols.Refutations.swap_fixed_iff_diag`).
  ORACLE: 06-synthesis/GeneratorAttractor.v : fixed_point_is_diagonal -/
theorem fixed_point_is_diagonal (p : ℕ × ℕ) : p.swap = p ↔ p.1 = p.2 :=
  TDLean.Symbols.Refutations.swap_fixed_iff_diag p

/-- ORACLE: 06-synthesis/GeneratorAttractor.v : attractor_walk_F_absorbs -/
theorem attractor_walk_F_absorbs (n : ℕ) : walk .F n = .F := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [walk, ih]; rfl

/-- `master_convergence` (Admitted) is false: its third conjunct is `walk N 2 = I`, but
  `walk N 2 = N` (`Cores.attractor_walk_N_resolves_false`).
  ORACLE: 06-synthesis/GeneratorAttractor.v : master_convergence -/
theorem master_convergence_false :
    ¬ (fieldOp .N .N = .I ∧ (∀ k : ℕ, k = k) ∧ walk .N 2 = .I ∧ ∀ n, walk .I n = .I) :=
  fun h => attractor_walk_N_resolves_false h.2.2.1

end GeneratorAttractor

/-! ## `MutualStabilization.v` -/

namespace MutualStabilization

open TDLean.Synthesis.Tower (KSystem)

/-- ORACLE: 06-synthesis/MutualStabilization.v : sound_effect, verbatim (add `s` to the
  domain, remove it from the kernel). -/
def soundEffect (B : KSystem ℕ) (s : ℕ) : KSystem ℕ where
  domain p := B.domain p ∨ p = s
  kernel p := B.kernel p ∧ p ≠ s
  kernel_in_domain p h := Or.inl (B.kernel_in_domain p h.1)

/-- ORACLE: 06-synthesis/MutualStabilization.v : sound_advances_receiver -/
theorem sound_advances_receiver (B : KSystem ℕ) (s : ℕ) (hs : B.kernel s) :
    ¬ (soundEffect B s).kernel s ∧ B.kernel s ∧ ∀ p, (soundEffect B s).kernel p → B.kernel p :=
  ⟨fun h => h.2 rfl, hs, fun _ h => h.1⟩

/-- ORACLE: 06-synthesis/MutualStabilization.v : Exchange, verbatim. -/
structure Exchange (A B : KSystem ℕ) where
  sAB : ℕ
  sAB_in_Bkernel : B.kernel sAB
  sAB_in_Adomain : A.domain sAB
  sBA : ℕ
  sBA_in_Akernel : A.kernel sBA
  sBA_in_Bdomain : B.domain sBA

/-- ORACLE: 06-synthesis/MutualStabilization.v : mutual_stabilization -/
theorem mutual_stabilization (A B : KSystem ℕ) (E : Exchange A B) :
    (A.kernel E.sBA ∧ ¬ (soundEffect A E.sBA).kernel E.sBA) ∧
    (B.kernel E.sAB ∧ ¬ (soundEffect B E.sAB).kernel E.sAB) :=
  ⟨⟨E.sBA_in_Akernel, fun h => h.2 rfl⟩, ⟨E.sAB_in_Bkernel, fun h => h.2 rfl⟩⟩

/-- An exchange exists as soon as each kernel point of one system lies in the other's domain
  and both kernels are inhabited. ORACLE: 06-synthesis/MutualStabilization.v : philosopher_stabilized_clean SOUND_STABILIZES_BOTH -/
theorem sound_stabilizes_both (A B : KSystem ℕ) (hA : ∀ p, B.kernel p → A.domain p)
    (hB : ∀ p, A.kernel p → B.domain p) (ka : ∃ p, A.kernel p) (kb : ∃ p, B.kernel p) :
    ∃ E : Exchange A B, (A.kernel E.sBA ∧ ¬ (soundEffect A E.sBA).kernel E.sBA) ∧
      (B.kernel E.sAB ∧ ¬ (soundEffect B E.sAB).kernel E.sAB) ∧ B.domain E.sBA ∧
      A.domain E.sAB := by
  obtain ⟨a, ha⟩ := ka
  obtain ⟨b, hb⟩ := kb
  exact ⟨⟨b, hb, hA b hb, a, ha, hB a ha⟩, ⟨ha, fun h => h.2 rfl⟩, ⟨hb, fun h => h.2 rfl⟩,
    hB a ha, hA b hb⟩

/-- Every system extends to one with empty kernel (the hypotheses of the Rocq statement are
  unused). This is what refutes the file's Admitted `cannot_self_observe_kernel`
  (`Tower.cannot_self_observe_kernel_false`). ORACLE: 06-synthesis/MutualStabilization.v : joint_convergence -/
theorem joint_convergence (A B : KSystem ℕ) :
    ∃ A' B' : KSystem ℕ, (∀ p, ¬ A'.kernel p) ∧ (∀ p, ¬ B'.kernel p) ∧
      (∀ p, A.domain p → A'.domain p) ∧ ∀ p, B.domain p → B'.domain p :=
  ⟨⟨fun p => A.domain p ∨ A.kernel p, fun _ => False, fun _ h => h.elim⟩,
    ⟨fun p => B.domain p ∨ B.kernel p, fun _ => False, fun _ h => h.elim⟩,
    fun _ h => h, fun _ h => h, fun _ h => Or.inl h, fun _ h => Or.inl h⟩

end MutualStabilization

/-! ## `HardScienceProblems.v` -/

namespace HardScienceProblems

open TDLean.Synthesis.Cores (affine_involutive affine_fixed_iff affine_semiconj)

/-- Every "native involution" is `x ↦ c - x` with `c ∈ {1, 2, 3, 4, 5}` (`1` for 21 of the 25
  problems), its lens is `t ↦ c t`, and its listed fixed point is `c / 2`; the facts hold for
  every `c` (`Cores.affine_*`). ORACLE: 06-synthesis/HardScienceProblems.v : hsp_lens_maps_fixed_point hard_science_problems_are_one_involution -/
theorem one_involution (c : ℝ) :
    (∀ x, c - (c - x) = x) ∧ (∀ t, c * (1 - t) = c - c * t) ∧ c * (1 / 2) = c / 2 ∧
    (∀ x, c - x = x ↔ x = c / 2) ∧ ∃ k : ℝ, k > 0 ∧ ∀ n : ℕ, (n : ℝ) + 1 ≤ k * n + k :=
  ⟨affine_involutive c, affine_semiconj c, by ring, affine_fixed_iff c,
    ⟨1, one_pos, fun n => by linarith⟩⟩

/-- ORACLE: 06-synthesis/HardScienceProblems.v : hsp_total_cost_linear -/
theorem hsp_total_cost_linear : ∃ k : ℝ, k > 0 ∧ ∀ n : ℕ, (n : ℝ) + 1 ≤ k * n + k :=
  (one_involution 1).2.2.2.2

end HardScienceProblems

/-! ## `Capstone.v` -/

namespace Capstone

open TDLean.Synthesis.Tower (KSystem)

/-- With `affine = (0,1]`, `projective = [0,1]` and `vanishing_point = 0`
  (`number-systems/GeometryInterval.v`): the two predicates differ at `0`.
  ORACLE: 06-synthesis/Capstone.v : manifold_holds_contradictions -/
theorem manifold_holds_contradictions :
    ((0 : ℝ) ∈ Set.Ioc (0 : ℝ) 1) ≠ ((0 : ℝ) ∈ Set.Icc (0 : ℝ) 1) := by
  intro h
  have : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [← h] at this
  exact lt_irrefl _ this.1

/-- The non-literal content of `tower_structurally_sound`: the limit kernel is empty (by
  definition), `0 ∉ (0,1]`, and `PERELMAN` (`Tower.KSystem.perelman_iff`).
  ORACLE: 06-synthesis/Capstone.v : tower_structurally_sound -/
theorem tower_structurally_sound :
    ((∀ (F0 : KSystem ℕ) p, ¬ F0.limit.kernel p) ∧ ¬ (0 : ℝ) ∈ Set.Ioc (0 : ℝ) 1) ∧
    ∀ F : KSystem ℕ, F.ClosedManifold → F.step.IsSphere :=
  ⟨⟨fun _ _ h => h, fun h => lt_irrefl _ h.1⟩, fun F => (KSystem.perelman_iff F).2⟩

end Capstone

/-! ## `Unified.v` -/

namespace Unified

open TDLean.Synthesis.Tower (HomGG)

/-- The "continuity" field of `HomGG` holds for every map (`δ > 0 →` sits inside the `∃`,
  so `δ = 0` witnesses it). ORACLE: 06-synthesis/Unified.v : gap_continuous -/
theorem gap_continuous {G : Type*} (d : G → G → ℝ) (m : G → G) (x : G) (ε : ℝ) (_ : ε > 0) :
    ∃ δ : ℝ, δ > 0 → ∀ y, d x y < δ → d (m x) (m y) < ε :=
  ⟨0, fun h => absurd h (lt_irrefl 0)⟩

/-- `Millennium_Problems_Unified` (Admitted) is false over its parameters: on a one-point `G`
  with `d = 0` every map is a contraction (`k = 0`), yet the free `gap_entropy` can be `1`,
  so `IsSolved RH_morphism` fails. ORACLE: 06-synthesis/Unified.v : Millennium_Problems_Unified -/
theorem millennium_problems_unified_false :
    ¬ ∀ (G : Type) (d : G → G → ℝ) (gapEntropy : (G → G) → ℝ) (rh : G → G),
      (∀ m, gapEntropy m ≥ 0) →
      (∀ f : HomGG d, ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x y, d (f.map x) (f.map y) ≤ k * d x y) →
      gapEntropy rh = 0 := by
  intro h
  have := h Unit (fun _ _ => 0) (fun _ => 1) id (fun _ => zero_le_one)
    (fun _ => ⟨0, le_rfl, zero_lt_one, fun _ _ => by simp⟩)
  exact one_ne_zero this

/-- `Millennium_Self_Proves` (Admitted) is false over its parameters: its hypotheses only
  constrain the free constants `k_X ∈ [0,1)`, while the conclusion `gap_entropy RH_map = 0`
  concerns an unrelated free parameter. ORACLE: 06-synthesis/Unified.v : Millennium_Self_Proves -/
theorem millennium_self_proves_false :
    ¬ ∀ (G : Type) (gapEntropy : (G → G) → ℝ) (rh : G → G) (k : ℝ),
      (∀ m, gapEntropy m ≥ 0) → 0 ≤ k → k < 1 → gapEntropy rh = 0 :=
  fun h => one_ne_zero (h Unit (fun _ => 1) id 0 (fun _ => zero_le_one) le_rfl zero_lt_one)

end Unified

/-! ## `GapSynthesis.v` -/

namespace GapSynthesis

/-- `aliases M a b := a mod M = b mod M` is symmetric and transitive.
  ORACLE: 06-synthesis/GapSynthesis.v : aliases_sym aliases_trans -/
theorem aliases_equiv (M : ℕ) :
    (∀ a b, a % M = b % M → b % M = a % M) ∧
    ∀ a b c, a % M = b % M → b % M = c % M → a % M = c % M :=
  ⟨fun _ _ h => h.symm, fun _ _ _ h1 h2 => h1.trans h2⟩

/-- ORACLE: 06-synthesis/GapSynthesis.v : composition_separates_gap_truths -/
theorem composition_separates_gap_truths (q a b : ℕ) (T : ℕ → ℕ)
    (hd : (T a - T b) % q ≠ 0 ∨ (T b - T a) % q ≠ 0) : T a % q ≠ T b % q := by
  intro h
  rcases hd with hd | hd
  · exact hd (Nat.sub_mod_eq_zero_of_mod_eq h)
  · exact hd (Nat.sub_mod_eq_zero_of_mod_eq h.symm)

end GapSynthesis

/-! ## `millennium_status.v` -/

namespace MillenniumStatus

/-- The "centers" `1/2, 0.500, 0.178, 1/3, 0.618` (`wall_thickness` is the identity).
  ORACLE: 06-synthesis/millennium_status.v : BSD_shares_RH_position solution_order -/
theorem centers_table :
    (0.500 : ℝ) = 1 / 2 ∧ ((0.178 : ℝ) < 1 / 3 ∧ (1 : ℝ) / 3 < 1 / 2 ∧ (1 : ℝ) / 2 = 0.500 ∧
      (1 : ℝ) / 2 < 0.618) := by
  norm_num

end MillenniumStatus

/-! ## `samesamebutdifferent.v` -/

namespace SameSame

open TDLean.Synthesis.Cores (theLaw)

/-- `the_law` is `Cores.theLaw` (NOR). These two entries hold; the file's Admitted
  `swap_preserves_law` is false (`Cores.swap_preserves_law_false`).
  ORACLE: 06-synthesis/samesamebutdifferent.v : zero_zero one_one -/
theorem law_diag : theLaw .Zero .Zero = .One ∧ theLaw .One .One = .Zero := ⟨rfl, rfl⟩

end SameSame

/-! ## `Evolution.v` -/

namespace Evolution

/-- For any expansive mask operator (`dilate_expansive` is an axiom on a `Parameter`),
  applying it twice is expansive. ORACLE: 06-synthesis/Evolution.v : double_dilate_expansive -/
theorem double_dilate_expansive {M : Type*} (dilate : (M → Bool) → (M → Bool))
    (h : ∀ m x, m x = true → dilate m x = true) (m : M → Bool) (x : M) (hx : m x = true) :
    dilate (dilate m) x = true :=
  h _ x (h m x hx)

end Evolution

end TDLean.Synthesis.CoqCover6
