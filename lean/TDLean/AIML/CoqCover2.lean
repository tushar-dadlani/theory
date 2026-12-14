/-
  TDLean.AIML.CoqCover2 -- unnamed `ai-ml/` results, part 2 (phase 2 of the Coq migration):
  `MachineLearning.v`, `ml_gap_filling.v`, `topos_learn.v`, `encoding_decoding_learning.v`,
  `decoder.v`, `learning_symbol_mapping.v`, `agent_pipeline.v`.

  Records: `docs/migration/dispositions/ai-ml.tsv`. Tier: L1 at most. No `sorry`, `axiom`,
  `opaque`, `unsafe`, `native_decide`.
-/
import TDLean.AIML.Learning
import TDLean.AIML.Codec
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.AIML.CoqCover2

/-! ## `MachineLearning.v` and `ml_gap_filling.v` (same gap-filling definitions) -/

namespace ML

open TDLean.AIML.Learning

/-- The defining equation of `fill_all_gaps` on two or more points (both files define it
  identically; `Learning.fillAllGaps` is the port).
  ORACLE: ai-ml/MachineLearning.v : fill_all_gaps_cons2 -/
theorem fill_all_gaps_cons2 (a b : LinearPoint) (rest : List LinearPoint) :
    fillAllGaps (a :: b :: rest) =
      if a.pos + 1 < b.pos then a :: fillGap a b :: fillAllGaps (b :: rest)
      else a :: fillAllGaps (b :: rest) := rfl

/-- ORACLE: ai-ml/ml_gap_filling.v : fill_all_gaps_cons2 -/
theorem fill_all_gaps_cons2' (a b : LinearPoint) (rest : List LinearPoint) :
    fillAllGaps (a :: b :: rest) =
      if a.pos + 1 < b.pos then a :: fillGap a b :: fillAllGaps (b :: rest)
      else a :: fillAllGaps (b :: rest) := rfl

/-- Coq `MLModel`. -/
structure MLModel where
  line : List LinearPoint
  epoch : ℕ
  target : ℕ

/-- Coq `train_step`. -/
def trainStep (m : MLModel) : MLModel := ⟨fillAllGaps m.line, m.epoch + 1, m.target⟩

/-- Coq `run_training`. -/
def runTraining : MLModel → ℕ → MLModel
  | m, 0 => m
  | m, e + 1 => runTraining (trainStep m) e

/-- ORACLE: ai-ml/MachineLearning.v : epoch_advances -/
theorem epoch_advances (m : MLModel) (E : ℕ) : m.epoch + E = (runTraining m E).epoch := by
  induction E generalizing m with
  | zero => rfl
  | succ e ih => rw [runTraining, ← ih]; simp only [trainStep]; omega

theorem runTraining_line (m : MLModel) (E : ℕ) : (runTraining m E).line = train m.line E := by
  induction E generalizing m with
  | zero => rfl
  | succ e ih => rw [runTraining, ih, train, train, Function.iterate_succ_apply]; rfl

/-- Coq `DualAngle` (both fields `nat`). -/
structure DualAngle where
  cosineSim : ℕ
  euclDist : ℕ

/-- Coq `at_diagonal_fixed_point`. -/
def AtFixed (d : DualAngle) : Prop := d.cosineSim = 1 ∧ d.euclDist = 0

/-- ORACLE: ai-ml/MachineLearning.v : fixed_point_collapse -/
theorem fixed_point_collapse (d₁ d₂ : DualAngle) (h₁ : AtFixed d₁) (h₂ : AtFixed d₂) :
    d₁.cosineSim = d₂.cosineSim ∧ d₁.euclDist = d₂.euclDist :=
  ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩

/-- Coq `observer_denom`, `critical_denom`. -/
def observerDenom (n : ℕ) : ℕ := n + 1
def criticalDenom (n : ℕ) : ℕ := 2 * (n + 1)

/-- ORACLE: ai-ml/MachineLearning.v : observer_positive critical_below_observer tower_never_reaches_zero -/
theorem observer_denoms (n : ℕ) :
    1 ≤ observerDenom n ∧ observerDenom n < criticalDenom n := by
  unfold observerDenom criticalDenom; constructor <;> omega

/-- Coq `extend_line`. -/
def extendLine (l : List LinearPoint) (p : LinearPoint) : List LinearPoint := l ++ [p]

/-- ORACLE: ai-ml/MachineLearning.v : extend_increases_length -/
theorem extend_increases_length (l : List LinearPoint) (p : LinearPoint) :
    l.length < (extendLine l p).length := by
  simp only [extendLine, List.length_append, List.length_cons, List.length_nil]; omega

/-- The master theorem, conjunct by conjunct (monotone training via `Learning.train_monotone`).
  ORACLE: ai-ml/MachineLearning.v : MACHINE_LEARNING_IS_GAP_FILLING -/
theorem machine_learning_is_gap_filling :
    (∀ (m : MLModel) (E : ℕ), m.line.length ≤ (runTraining m E).line.length) ∧
    (∀ N r₁ r₂ : ℕ, r₁ + r₁ + 1 = N → r₂ + r₂ + 1 = N → r₁ = r₂) ∧
    (∀ n : ℕ, observerDenom (n + 1) > observerDenom n) ∧
    (∀ (l : List LinearPoint) (p : LinearPoint), l.length < (extendLine l p).length) ∧
    (∀ (l : List LinearPoint) (p : LinearPoint) (E : ℕ),
      l.length < (train (extendLine l p) (E + 1)).length) ∧
    (∀ d : DualAngle, AtFixed d → d.cosineSim = 1 ∧ d.euclDist = 0) := by
  refine ⟨fun m E => ?_, fun N r₁ r₂ h₁ h₂ => by omega, fun n => by
    unfold observerDenom; omega, extend_increases_length, fun l p E => ?_, fun _ h => h⟩
  · rw [runTraining_line]; exact train_monotone _ _
  · exact Nat.lt_of_lt_of_le (extend_increases_length l p) (train_monotone _ _)

end ML

/-! ## `topos_learn.v` -/

namespace ToposLearn

/-- Coq `obs_depth n = (1, n + 1)` (an unreduced fraction). -/
def obsDepth (n : ℕ) : ℕ × ℕ := (1, n + 1)

/-- ORACLE: ai-ml/topos_learn.v : observer_always_positive observer_strictly_decreasing -/
theorem observer_depth (n : ℕ) :
    (1 ≤ (obsDepth n).1 ∧ 1 ≤ (obsDepth n).2) ∧ (obsDepth n).2 < (obsDepth (n + 1)).2 := by
  simp only [obsDepth]; exact ⟨⟨by omega, by omega⟩, by omega⟩

/-- Coq `Omega`. -/
inductive Omega | true_ | false_ | vanishing
  deriving DecidableEq

/-- Coq `pos_classifier`. -/
def posClassifier (p N : ℕ) (filled : List ℕ) : Omega :=
  if p = 0 then .vanishing
  else if p ≤ N then (if filled.any (fun x => p == x) then .true_ else .vanishing)
  else .false_

/-- ORACLE: ai-ml/topos_learn.v : zero_is_always_vanishing -/
theorem zero_is_always_vanishing (N : ℕ) (filled : List ℕ) :
    posClassifier 0 N filled = .vanishing := rfl

/-- ORACLE: ai-ml/topos_learn.v : classifier_agrees_on_interior -/
theorem classifier_agrees_on_interior (p N : ℕ) (hp : 1 ≤ p) (hpN : p ≤ N) (filled : List ℕ)
    (hin : p ∈ filled) : posClassifier p N filled = .true_ := by
  have h0 : p ≠ 0 := by omega
  have hany : filled.any (fun x => p == x) = true :=
    List.any_eq_true.2 ⟨p, hin, beq_iff_eq.2 rfl⟩
  simp only [posClassifier, if_neg h0, if_pos hpN, hany, if_true]

/-- Coq `NQModel`. -/
structure NQModel where
  N : ℕ
  filled : List ℕ
  level : ℕ

/-- The master theorem (with `Learning.QConverged` for `q_converged`). The gap count
  `N - |filled|` is `≤ N` only by truncated subtraction.
  ORACLE: ai-ml/topos_learn.v : NQ_LEARNING_MODEL_IS_COMPLETE -/
theorem nq_learning_model (m : NQModel) :
    (1 ≤ (obsDepth m.level).1 ∧ 1 ≤ (obsDepth m.level).2) ∧
    (∀ e : ℕ, 1 ≤ e → ∃ n : ℕ, e < n + 1) ∧
    (∀ (N : ℕ) (f : List ℕ), posClassifier 0 N f = .vanishing) ∧
    m.N - m.filled.length ≤ m.N ∧
    (∀ v : List (ℕ × ℕ), TDLean.AIML.Learning.QConverged v v) :=
  ⟨(observer_depth _).1, fun e _ => ⟨e, Nat.lt_succ_self e⟩, zero_is_always_vanishing,
    Nat.sub_le _ _, fun _ => ⟨rfl, rfl⟩⟩

end ToposLearn

/-! ## `encoding_decoding_learning.v` and `decoder.v` -/

namespace CodecV

open TDLean.AIML.Codec

/-- `Codec.encode_mod2`, `Codec.encode_div2`.
  ORACLE: ai-ml/encoding_decoding_learning.v : encode_mod2 encode_div2 -/
theorem encode_mod2_div2 (rank ib : ℕ) (h : ib ≤ 1) :
    (2 * rank + ib) % 2 = ib ∧ (2 * rank + ib) / 2 = rank :=
  ⟨encode_mod2 rank ib h, encode_div2 rank ib h⟩

/-- Coq `decode_rank`, `decode_info`. -/
def decodeRank (p : ℕ) : ℕ := p / 2
def decodeInfo (p : ℕ) : ℕ := p % 2

/-- Coq `input_spectral`, `output_spectral`. -/
def inputSpectral (s : InSym) : ℕ × ℕ := (encodeInput s % 3, encodeInput s % 2)
def outputSpectral (s : OutSym) : ℕ × ℕ := (encodeOutput s % 3, encodeOutput s % 2)

/-- Coq `Side`, `fano_side`. -/
inductive Side | input | output | map
  deriving DecidableEq

def fanoSide : FanoPoint → Side
  | .I_in | .N_in | .F_in => .input
  | .Map => .map
  | .I_out | .N_out | .F_out => .output

/-- Coq `in_to_fano`, `out_to_fano`. -/
def inToFano : InSym → FanoPoint
  | .I_in => .I_in | .N_in => .N_in | .F_in => .F_in
def outToFano : OutSym → FanoPoint
  | .I_out => .I_out | .N_out => .N_out | .F_out => .F_out

/-- The whole finite table of the file, by `decide`.
  ORACLE: ai-ml/encoding_decoding_learning.v : I_in_is_I_phase N_in_is_N_phase F_in_at_rank1 input_spectral_complete output_spectral_complete T_encodes T_decodes T_flips_side T_flips_side_out pipeline_encode_via_T pipeline_decode_via_T pipeline_preserves_rank pipeline_preserves_phase spectral_pairs_distinct -/
theorem codec_table :
    decodeInfo (encodeInput .I_in) = 0 ∧ decodeInfo (encodeInput .N_in) = 1 ∧
    decodeRank (encodeInput .F_in) = 1 ∧
    (inputSpectral .I_in = (0, 0) ∧ inputSpectral .N_in = (1, 1) ∧ inputSpectral .F_in = (2, 0)) ∧
    (outputSpectral .I_out = (1, 0) ∧ outputSpectral .N_out = (2, 1) ∧
      outputSpectral .F_out = (0, 0)) ∧
    (T .I_in = .I_out ∧ T .N_in = .N_out ∧ T .F_in = .F_out) ∧
    (T .I_out = .I_in ∧ T .N_out = .N_in ∧ T .F_out = .F_in) ∧
    (∀ p, fanoSide p = .input → fanoSide (T p) = .output) ∧
    (∀ p, fanoSide p = .output → fanoSide (T p) = .input) ∧
    (∀ s, T (inToFano s) = outToFano (pipelineEncode s)) ∧
    (∀ s, T (outToFano s) = inToFano (pipelineDecode s)) ∧
    (∀ s, decodeRank (encodeInput s) + 2 = decodeRank (encodeOutput (pipelineEncode s))) ∧
    (∀ s, decodeInfo (encodeInput s) = decodeInfo (encodeOutput (pipelineEncode s))) ∧
    (inputSpectral .I_in ≠ inputSpectral .N_in ∧ inputSpectral .N_in ≠ inputSpectral .F_in ∧
      inputSpectral .I_in ≠ inputSpectral .F_in) := by
  decide

/-- Traversal 1 keeps the discriminant exactly when `4n ≤ s²` (`Codec.disc` is the
  `halfstep_to_gaussian` discriminant).
  ORACLE: ai-ml/decoder.v : traversal1_disc_exact -/
theorem traversal1_disc_exact (s n : ℕ) (h : 4 * n ≤ s * s) : disc s n = s * s - 4 * n := by
  unfold disc; rw [if_pos h]

end CodecV

/-! ## `learning_symbol_mapping.v` -/

namespace LearningSymbol

open TDLean.AIML.Codec

variable {U : Type} [DecidableEq U]

/-- Coq `same_in_U`. -/
def sameInU (u v : U) : Bool := decide (u = v)

/-- ORACLE: ai-ml/learning_symbol_mapping.v : same_in_U_refl same_in_U_diff -/
theorem same_in_U (u v : U) : sameInU u u = true ∧ (u ≠ v → sameInU u v = false) :=
  ⟨decide_eq_true rfl, fun h => decide_eq_false h⟩

/-- Coq `learn_sequence`. -/
def learnSequence : ℕ → U → List U → List ℕ
  | _, _, [] => []
  | rank, prev, s :: rest => encodeLearned rank prev s :: learnSequence (rank + 1) s rest

/-- ORACLE: ai-ml/learning_symbol_mapping.v : sequence_same_pair_halfstep -/
theorem sequence_same_pair_halfstep (rank : ℕ) (u : U) (rest : List U) :
    (learnSequence rank u (u :: rest)).headD 0 = 2 * rank + 1 := by
  simp [learnSequence, encodeLearned, learnedBit]

end LearningSymbol

/-! ## `agent_pipeline.v` -/

namespace AgentPipeline

/-- The generated rational comparisons: `observer_unique` (`9/10 ≥ 1/128`, `4/10 ≥ 1/128`),
  `in_effect_zone` (`1 ≥ 1/3`, four times), `1/3 ≤ 1`, `7/10 ≥ 0`.
  ORACLE: ai-ml/agent_pipeline.v : obs_high_unique eff_input_in_effect_zone input_valid obs_low_unique eff_fallback_in_effect_zone fallback_valid authorized_observer_in_range output_trust_sufficient -/
theorem agent_pipeline_literals :
    (1 / 128 : ℚ) ≤ 900000 / 1000000 ∧ (1 / 3 : ℚ) ≤ 1 ∧ (1 / 128 : ℚ) ≤ 400000 / 1000000 ∧
      (0 : ℚ) ≤ 700000 / 1000000 := by
  norm_num

end AgentPipeline

end TDLean.AIML.CoqCover2
