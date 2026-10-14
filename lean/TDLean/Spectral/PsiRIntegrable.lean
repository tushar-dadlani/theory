/-
  TDLean.Spectral.PsiRIntegrable

  ORACLE: spectral-theory/PsiRIntegrable.v

  WHAT IS PROVED. All 14 Rocq results and 4 definitions, in Rocq's own sense of Riemann
  integrability (the stdlib `Riemann_integrable`, transcribed in `RiemannInt`):
  * the endpoint spike (`spikef`, `spike_adapt`, `spike_pre`, `spikeSF`, `spikeSF_int`,
    `spikeSF_ge`, `spikeSF_a`, `spikeSF_b`, with `pos_Rl_In`): changing a step function at
    `a`, `b` keeps its subdivision and its integral;
  * the transfer `Riemann_integrable_ext_open`: `f = g` on the open `(a, b)` and `g`
    integrable ⇒ `f` integrable;
  * `floorN_INR`, and integrability of the Chebyshev step function `psiR = ψ` on every
    `[a, b] ⊆ [0, ∞)` (`psiR_int_cell`, `psiR_int_k`, `psiR_integrable`) and of the Newman
    integrand `tint t = (ψ(t) − t)/t²` on every `[a, b] ⊆ (0, ∞)` (`tint`, `tint_int_cell`,
    `tint_int_k`, `tint_integrable`).
  Since `Riemann_integrable` is `Type`-valued (as in Rocq), the integrability results are
  `def`s producing the witness.

  NEW BRIDGE. Rocq's stdlib Chasles lemma `RiemannInt_P24` (integrable on `[a,b]` and
  `[b,c]` ⇒ on `[a,c]`), which the repository did not have: `Riemann_integrable_chasles`,
  via the glued step function `glueSF` (subdivision `l₁ ++ l₂.tail`), whose integral is
  computed through the Lebesgue bridge `RiemannInt.StepFun.integral_eq`.

  MATHLIB / REPOSITORY IDENTIFICATIONS. `psiR = TDLean.PNT.psi`
  (`ChebyshevPsiR.psiR_eq_PNT_psi`), so `tint t = (ψ(t) − t)/t²` is the integrand of the
  repository's Newman route. With `RiemannInt.RiemannInt_eq`, Rocq's integrals are
  mathlib's: `psiR_RiemannInt_eq`, `tint_RiemannInt_eq`
  (`RiemannInt (psiR_integrable …) = ∫ x in a..b, TDLean.PNT.psi x`, etc.). On the mathlib
  side, interval integrability alone is immediate (`ψ` is monotone:
  `psi_intervalIntegrable`); the content of the file is the stronger Riemann property.
  mathlib's `NumberTheory.Chebyshev` is not used.

  FINDINGS. All true as stated, not vacuous. `tint` at `t = 0` is `(ψ 0 − 0)/0 = 0` in both
  Rocq and Lean; the results only concern `a > 0`.
  Axioms: Rocq classical Reals; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ChebyshevPsiR
import TDLean.Spectral.RiemannSumGeneral

namespace TDLean.Spectral.PsiRIntegrable

open MeasureTheory Set Filter Interval TDLean.Spectral.RiemannInt TDLean.Spectral.Chebyshev
  TDLean.Spectral.ChebyshevPsiR

/-! ## List helpers -/

/-- ORACLE: spectral-theory/PsiRIntegrable.v : pos_Rl_In. -/
theorem pos_Rl_In (l : List ℝ) (i : ℕ) (Hi : i < l.length) : pos_Rl l i ∈ l := by
  rw [pos_Rl, List.getD_eq_getElem _ _ Hi]; exact List.getElem_mem Hi

/-- An ordered list is monotone in the index (Rocq `RList_P5`/`RList_P7`). -/
theorem ordered_mono {l : List ℝ} (h : ordered_Rlist l) {i j : ℕ} (hij : i ≤ j)
    (hj : j < l.length) : pos_Rl l i ≤ pos_Rl l j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h j (by omega))

theorem pos_Rl_append_left {l1 l2 : List ℝ} {i : ℕ} (h : i < l1.length) :
    pos_Rl (l1 ++ l2) i = pos_Rl l1 i := List.getD_append _ _ _ _ h

theorem pos_Rl_append_right {l1 l2 : List ℝ} {i : ℕ} (h : l1.length ≤ i) :
    pos_Rl (l1 ++ l2) i = pos_Rl l2 (i - l1.length) := List.getD_append_right _ _ _ _ h

/-- The cell points of an adapted couple lie in `[min a b, max a b]`. -/
theorem adapted_bounds {f : ℝ → ℝ} {a b : ℝ} {l lf : List ℝ} (h : adapted_couple f a b l lf)
    {i : ℕ} (hi : i < l.length) : min a b ≤ pos_Rl l i ∧ pos_Rl l i ≤ max a b := by
  obtain ⟨ho, h0, hn, _, _⟩ := h
  exact ⟨h0 ▸ ordered_mono ho (Nat.zero_le i) hi, hn ▸ ordered_mono ho (by omega) (by omega)⟩

/-! ## The endpoint spike -/

/-- ORACLE: spectral-theory/PsiRIntegrable.v : spikef. -/
noncomputable def spikef (a b : ℝ) (ps : StepFun a b) (ma mb : ℝ) (t : ℝ) : ℝ :=
  if t = a then max (ps.fe t) ma else if t = b then max (ps.fe t) mb else ps.fe t

/-- ORACLE: spectral-theory/PsiRIntegrable.v : spike_adapt. -/
theorem spike_adapt (a b : ℝ) (Hab : a ≤ b) (ps : StepFun a b) (ma mb : ℝ) :
    adapted_couple (spikef a b ps ma mb) a b ps.subdivision ps.subdivision_val := by
  have hpre := ps.pre
  obtain ⟨ho, h0, hn, hlen, hconst⟩ := hpre
  refine ⟨ho, h0, hn, hlen, fun i hi x hx => ?_⟩
  have h1 := (adapted_bounds ps.pre (i := i) (by omega)).1
  have h2 := (adapted_bounds ps.pre (i := i + 1) (by omega)).2
  rw [min_eq_left Hab] at h1; rw [max_eq_right Hab] at h2
  have hxa : x ≠ a := by intro h; linarith [hx.1]
  have hxb : x ≠ b := by intro h; linarith [hx.2]
  simp only [spikef, hxa, hxb, if_false]
  exact hconst i hi x hx

/-- ORACLE: spectral-theory/PsiRIntegrable.v : spike_pre. (Rocq's `IsStepFun` data: the
    subdivision of `ps` is adapted to the spiked function.) -/
theorem spike_pre (a b : ℝ) (Hab : a ≤ b) (ps : StepFun a b) (ma mb : ℝ) :
    adapted_couple (spikef a b ps ma mb) a b ps.subdivision ps.subdivision_val :=
  spike_adapt a b Hab ps ma mb

/-- ORACLE: spectral-theory/PsiRIntegrable.v : spikeSF. -/
noncomputable def spikeSF (a b : ℝ) (Hab : a ≤ b) (ps : StepFun a b) (ma mb : ℝ) :
    StepFun a b where
  fe := spikef a b ps ma mb
  subdivision := ps.subdivision
  subdivision_val := ps.subdivision_val
  pre := spike_pre a b Hab ps ma mb

/-- ORACLE: spectral-theory/PsiRIntegrable.v : spikeSF_int. -/
theorem spikeSF_int (a b : ℝ) (Hab : a ≤ b) (ps : StepFun a b) (ma mb : ℝ) :
    RiemannInt_SF (spikeSF a b Hab ps ma mb) = RiemannInt_SF ps := rfl

/-- ORACLE: spectral-theory/PsiRIntegrable.v : spikeSF_ge. -/
theorem spikeSF_ge (a b : ℝ) (Hab : a ≤ b) (ps : StepFun a b) (ma mb t : ℝ) :
    ps.fe t ≤ (spikeSF a b Hab ps ma mb).fe t := by
  simp only [spikeSF, spikef]
  split_ifs <;> simp

/-- ORACLE: spectral-theory/PsiRIntegrable.v : spikeSF_a. -/
theorem spikeSF_a (a b : ℝ) (Hab : a ≤ b) (ps : StepFun a b) (ma mb : ℝ) :
    ma ≤ (spikeSF a b Hab ps ma mb).fe a := by
  simp [spikeSF, spikef]

/-- ORACLE: spectral-theory/PsiRIntegrable.v : spikeSF_b. -/
theorem spikeSF_b (a b : ℝ) (Hab : a ≤ b) (ps : StepFun a b) (ma mb : ℝ) (Hne : a ≠ b) :
    mb ≤ (spikeSF a b Hab ps ma mb).fe b := by
  simp [spikeSF, spikef, Ne.symm Hne]

/-! ## The transfer lemma -/

/-- ORACLE: spectral-theory/PsiRIntegrable.v : Riemann_integrable_ext_open.
    `f = g` on the open interval and `g` Riemann integrable ⇒ `f` Riemann integrable. -/
noncomputable def Riemann_integrable_ext_open (f g : ℝ → ℝ) (a b : ℝ) (Hab : a ≤ b)
    (Heq : ∀ t, a < t ∧ t < b → f t = g t) (Hg : Riemann_integrable g a b) :
    Riemann_integrable f a b := fun ε hε =>
  let p := Hg ε hε
  ⟨(p.1.1, spikeSF a b Hab p.1.2 |f a - p.1.1.fe a| |f b - p.1.1.fe b|), by
    intro t ht
    rw [min_eq_left Hab, max_eq_right Hab] at ht
    by_cases hta : t = a
    · subst hta; exact spikeSF_a _ _ Hab _ _ _
    by_cases htb : t = b
    · subst htb; exact spikeSF_b _ _ Hab _ _ _ (Ne.symm hta)
    have hin : a < t ∧ t < b := ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩
    rw [Heq t hin]
    refine (p.2.1 t ?_).trans (spikeSF_ge _ _ Hab _ _ _ _)
    rw [min_eq_left Hab, max_eq_right Hab]; exact ht, by
    rw [spikeSF_int]; exact p.2.2⟩

/-! ## Chasles for Rocq's Riemann integral (stdlib `RiemannInt_P24`) -/

section Glue

variable {a b c : ℝ}

theorem glue_adapt (Hab : a ≤ b) (Hbc : b ≤ c) (f1 f2 : ℝ → ℝ) (L1 V1 L2 V2 : List ℝ)
    (h1 : adapted_couple f1 a b L1 V1) (h2 : adapted_couple f2 b c L2 V2) :
    adapted_couple (fun t => if t ≤ b then f1 t else f2 t) a c (L1 ++ L2.tail) (V1 ++ V2) := by
  have hb2 : ∀ i, i < L2.length → b ≤ pos_Rl L2 i := fun i hi => by
    simpa [min_eq_left Hbc] using (adapted_bounds h2 hi).1
  obtain ⟨o1, s1, e1, len1, c1⟩ := h1
  obtain ⟨o2, s2, e2, len2, c2⟩ := h2
  rw [min_eq_left Hab] at s1; rw [max_eq_right Hab] at e1
  rw [min_eq_left Hbc] at s2; rw [max_eq_right Hbc] at e2
  obtain ⟨h, T, rfl⟩ : ∃ h T, L2 = h :: T := by
    cases L2 with
    | nil => simp at len2
    | cons h T => exact ⟨h, T, rfl⟩
  simp only [List.tail_cons]
  simp only [List.length_cons] at len2 e2
  set m := V1.length with hm
  have hL : ∀ i, i ≤ m → pos_Rl (L1 ++ T) i = pos_Rl L1 i := fun i hi =>
    pos_Rl_append_left (by omega)
  have hR : ∀ i, m ≤ i → pos_Rl (L1 ++ T) i = pos_Rl (h :: T) (i - m) := by
    intro i hi
    rcases hi.eq_or_lt with rfl | hlt
    · rw [hL m le_rfl, Nat.sub_self, s2, ← e1, len1]; rfl
    · rw [pos_Rl_append_right (by omega)]
      obtain ⟨k, hk⟩ : ∃ k, i - m = k + 1 := ⟨i - m - 1, by omega⟩
      rw [hk, show i - L1.length = k by omega]; rfl
  have hlen : (L1 ++ T).length = m + T.length + 1 := by simp [len1]; omega
  have hcross : pos_Rl L1 m = b := by rw [← e1, len1]; rfl
  refine ⟨fun i hi => ?_, ?_, ?_, by simp only [hlen, List.length_append]; omega,
    fun i hi x hx => ?_⟩
  · rw [hlen] at hi
    by_cases hc : i + 1 ≤ m
    · rw [hL i (by omega), hL (i + 1) hc]; exact o1 i (by omega)
    · rw [hR i (by omega), hR (i + 1) (by omega), show i + 1 - m = i - m + 1 by omega]
      exact o2 _ (by simp; omega)
  · rw [hL 0 (Nat.zero_le _), min_eq_left (Hab.trans Hbc), s1]
  · rw [hlen, max_eq_right (Hab.trans Hbc), hR _ (by omega), show m + T.length + 1 - 1 - m =
      T.length by omega, ← e2]; rfl
  · rw [hlen] at hi
    by_cases hc : i + 1 ≤ m
    · rw [hL i (by omega), hL (i + 1) hc] at hx
      have hxb : x ≤ b := by
        have := ordered_mono o1 hc (by omega); rw [hcross] at this; linarith [hx.2]
      simp only [hxb, if_true]
      rw [c1 i (by omega) x hx, pos_Rl_append_left (by omega)]
    · rw [hR i (by omega), hR (i + 1) (by omega), show i + 1 - m = i - m + 1 by omega] at hx
      have hxb : ¬ x ≤ b := by
        have := hb2 (i - m) (by simp; omega); intro h'; linarith [hx.1]
      simp only [hxb, if_false]
      rw [c2 (i - m) (by simp; omega) x hx, pos_Rl_append_right (by omega)]

/-- Two step functions on `[a, b]` and `[b, c]` glued into one on `[a, c]`. -/
noncomputable def glueSF (Hab : a ≤ b) (Hbc : b ≤ c) (φ1 : StepFun a b) (φ2 : StepFun b c) :
    StepFun a c where
  fe t := if t ≤ b then φ1.fe t else φ2.fe t
  subdivision := φ1.subdivision ++ φ2.subdivision.tail
  subdivision_val := φ1.subdivision_val ++ φ2.subdivision_val
  pre := glue_adapt Hab Hbc _ _ _ _ _ _ φ1.pre φ2.pre

theorem RiemannInt_SF_glue (Hab : a ≤ b) (Hbc : b ≤ c) (φ1 : StepFun a b) (φ2 : StepFun b c) :
    RiemannInt_SF (glueSF Hab Hbc φ1 φ2) = RiemannInt_SF φ1 + RiemannInt_SF φ2 := by
  obtain ⟨hi, hv⟩ := StepFun.integral_eq (glueSF Hab Hbc φ1 φ2)
  rw [← hv, ← (StepFun.integral_eq φ1).2, ← (StepFun.integral_eq φ2).2,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le (Hab.trans Hbc)]; exact ⟨Hab, Hbc⟩)))
      (hi.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (Hab.trans Hbc)]; exact ⟨Hab, Hbc⟩)
        right_mem_uIcc))]
  congr 1
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le Hab] at ht
    simp [glueSF, ht.2]
  · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le Hbc] at ht
    simp [glueSF, not_le.mpr ht.1]

/-- Rocq stdlib `RiemannInt_P24`: Chasles for Rocq-Riemann integrability. -/
noncomputable def Riemann_integrable_chasles {f : ℝ → ℝ} (Hab : a ≤ b) (Hbc : b ≤ c)
    (pr1 : Riemann_integrable f a b) (pr2 : Riemann_integrable f b c) :
    Riemann_integrable f a c := fun ε hε =>
  let p1 := pr1 (ε / 2) (half_pos hε)
  let p2 := pr2 (ε / 2) (half_pos hε)
  ⟨(glueSF Hab Hbc p1.1.1 p2.1.1, glueSF Hab Hbc p1.1.2 p2.1.2), by
    intro t ht
    rw [min_eq_left (Hab.trans Hbc), max_eq_right (Hab.trans Hbc)] at ht
    simp only [glueSF]
    split_ifs with htb
    · exact p1.2.1 t (by rw [min_eq_left Hab, max_eq_right Hab]; exact ⟨ht.1, htb⟩)
    · exact p2.2.1 t (by rw [min_eq_left Hbc, max_eq_right Hbc]; exact ⟨(not_le.mp htb).le, ht.2⟩),
    by
    rw [RiemannInt_SF_glue]
    have := p1.2.2; have := p2.2.2
    calc |RiemannInt_SF p1.1.2 + RiemannInt_SF p2.1.2|
        ≤ |RiemannInt_SF p1.1.2| + |RiemannInt_SF p2.1.2| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := by gcongr
      _ = ε := add_halves ε⟩

end Glue

/-! ## `floorN` of an integer -/

/-- ORACLE: spectral-theory/PsiRIntegrable.v : floorN_INR. -/
theorem floorN_INR (n : ℕ) : floorN (n : ℝ) = n := by
  rw [floorN_eq_natFloor, Nat.floor_natCast]

/-! ## `psiR` is Riemann integrable -/

/-- ORACLE: spectral-theory/PsiRIntegrable.v : psiR_int_cell. -/
noncomputable def psiR_int_cell (N : ℕ) (a b : ℝ) (Ha : (N : ℝ) ≤ a) (Hab : a ≤ b)
    (Hb : b ≤ ((N + 1 : ℕ) : ℝ)) : Riemann_integrable psiR a b :=
  Riemann_integrable_ext_open psiR (fun _ => psi N) a b Hab
    (fun t ht => psiR_step N t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (Riemann_integrable_const (psi N) a b)

/-- The induction step shared by `psiR_int_k` and `tint_int_k`: integrability on every
    `[a, b]` with `a ≥ a₀ ≥ 0` from integrability on sub-cell intervals. -/
noncomputable def int_k_of_cell {f : ℝ → ℝ} {a0 : ℝ} (ha0 : 0 ≤ a0)
    (cell : ∀ (N : ℕ) (a b : ℝ), a0 ≤ a → (N : ℝ) ≤ a → a ≤ b → b ≤ ((N + 1 : ℕ) : ℝ) →
      Riemann_integrable f a b) :
    ∀ (k : ℕ) (a b : ℝ), a0 ≤ a → a ≤ b → floorN b ≤ floorN a + k → Riemann_integrable f a b
  | 0, a, b, Ha, Hab, Hk =>
    cell (floorN a) a b Ha (floorN_spec a (ha0.trans Ha)).1 Hab (by
      have h1 := (floorN_spec b (ha0.trans (Ha.trans Hab))).2
      have h2 : (floorN b : ℝ) ≤ floorN a := by exact_mod_cast (by omega : floorN b ≤ floorN a)
      push_cast; linarith)
  | k + 1, a, b, Ha, Hab, Hk =>
    if Hle : floorN b ≤ floorN a + k then int_k_of_cell ha0 cell k a b Ha Hab Hle
    else
      have hfa := floorN_spec a (ha0.trans Ha)
      have hfb := floorN_spec b (ha0.trans (Ha.trans Hab))
      have Hac : a ≤ ((floorN a + 1 : ℕ) : ℝ) := by push_cast; linarith
      have Hcb : ((floorN a + 1 : ℕ) : ℝ) ≤ b :=
        le_trans (by exact_mod_cast (by omega : floorN a + 1 ≤ floorN b)) hfb.1
      Riemann_integrable_chasles Hac Hcb
        (cell (floorN a) a _ Ha hfa.1 Hac le_rfl)
        (int_k_of_cell ha0 cell k _ b (Ha.trans Hac) Hcb (by rw [floorN_INR]; omega))

/-- ORACLE: spectral-theory/PsiRIntegrable.v : psiR_int_k. -/
noncomputable def psiR_int_k (k : ℕ) (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b)
    (Hk : floorN b ≤ floorN a + k) : Riemann_integrable psiR a b :=
  int_k_of_cell (le_refl 0) (fun N a b _ h1 h2 h3 => psiR_int_cell N a b h1 h2 h3) k a b Ha Hab Hk

/-- ORACLE: spectral-theory/PsiRIntegrable.v : psiR_integrable. -/
noncomputable def psiR_integrable (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) :
    Riemann_integrable psiR a b :=
  psiR_int_k (floorN b) a b Ha Hab (by omega)

/-! ## The Newman/Tauberian integrand -/

/-- ORACLE: spectral-theory/PsiRIntegrable.v : tint. `(ψ(t) − t)/t²`. -/
noncomputable def tint (t : ℝ) : ℝ := (psiR t - t) / (t * t)

/-- ORACLE: spectral-theory/PsiRIntegrable.v : tint_int_cell. -/
noncomputable def tint_int_cell (N : ℕ) (a b : ℝ) (Hpos : 0 < a) (Ha : (N : ℝ) ≤ a)
    (Hab : a ≤ b) (Hb : b ≤ ((N + 1 : ℕ) : ℝ)) : Riemann_integrable tint a b :=
  Riemann_integrable_ext_open tint (fun t => (psi N - t) / (t * t)) a b Hab
    (fun t ht => by
      rw [tint, psiR_step N t ⟨by linarith [ht.1], by linarith [ht.2]⟩])
    (RiemannSumGeneral.riemann_integrable_of_continuousOn Hab (by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
      have : 0 < x := Hpos.trans_le hx.1
      positivity))

/-- ORACLE: spectral-theory/PsiRIntegrable.v : tint_int_k. -/
noncomputable def tint_int_k (k : ℕ) (a b : ℝ) (Ha : 0 < a) (Hab : a ≤ b)
    (Hk : floorN b ≤ floorN a + k) : Riemann_integrable tint a b :=
  int_k_of_cell (f := tint) (a0 := a) Ha.le
    (fun N a' b' h0 h1 h2 h3 => tint_int_cell N a' b' (Ha.trans_le h0) h1 h2 h3) k a b le_rfl Hab Hk

/-- ORACLE: spectral-theory/PsiRIntegrable.v : tint_integrable. -/
noncomputable def tint_integrable (a b : ℝ) (Ha : 0 < a) (Hab : a ≤ b) :
    Riemann_integrable tint a b :=
  tint_int_k (floorN b) a b Ha Hab (by omega)

/-! ## The Rocq integrals are mathlib's -/

/-- Rocq's `RiemannInt` of `psiR` is the interval integral of the repository's `ψ`. -/
theorem psiR_RiemannInt_eq (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) :
    RiemannInt (psiR_integrable a b Ha Hab) = ∫ x in a..b, TDLean.PNT.psi x := by
  rw [RiemannInt_eq]; simp only [psiR_eq_PNT_psi]

/-- Rocq's `RiemannInt` of `tint` is `∫ₐᵇ (ψ(t) − t)/t² dt`. -/
theorem tint_RiemannInt_eq (a b : ℝ) (Ha : 0 < a) (Hab : a ≤ b) :
    RiemannInt (tint_integrable a b Ha Hab) =
      ∫ t in a..b, (TDLean.PNT.psi t - t) / (t * t) := by
  rw [RiemannInt_eq]; simp only [tint, psiR_eq_PNT_psi]

/-- `tint` is interval integrable on every `[a, b] ⊆ (0, ∞)` (from the Rocq witness). -/
theorem tint_intervalIntegrable (a b : ℝ) (Ha : 0 < a) (Hab : a ≤ b) :
    IntervalIntegrable tint volume a b :=
  (tint_integrable a b Ha Hab).intervalIntegrable

/-- The mathlib-side fact is immediate: `ψ` is monotone, hence interval integrable. -/
theorem psi_intervalIntegrable (a b : ℝ) : IntervalIntegrable TDLean.PNT.psi volume a b := by
  have : TDLean.PNT.psi = psiR := funext fun x => (psiR_eq_PNT_psi x).symm
  rw [this]; exact psiR_monotone.intervalIntegrable

end TDLean.Spectral.PsiRIntegrable
