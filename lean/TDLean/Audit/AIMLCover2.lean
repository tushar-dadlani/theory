/-
  TDLean.Audit.AIMLCover2 -- axiom guards for TDLean.AIML.CoqCover2
  (unnamed-results wave, agAB). Tier L1 or below (no sorryAx).
-/
import TDLean.AIML.CoqCover2

/-- info: 'TDLean.AIML.CoqCover2.ML.fill_all_gaps_cons2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.CoqCover2.ML.fill_all_gaps_cons2

/-- info: 'TDLean.AIML.CoqCover2.ML.epoch_advances' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.CoqCover2.ML.epoch_advances

/-- info: 'TDLean.AIML.CoqCover2.ML.runTraining_line' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.CoqCover2.ML.runTraining_line

/-- info: 'TDLean.AIML.CoqCover2.ML.fixed_point_collapse' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.CoqCover2.ML.fixed_point_collapse

/-- info: 'TDLean.AIML.CoqCover2.ML.observer_denoms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.CoqCover2.ML.observer_denoms

/-- info: 'TDLean.AIML.CoqCover2.ML.extend_increases_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.CoqCover2.ML.extend_increases_length

/-- info: 'TDLean.AIML.CoqCover2.ML.machine_learning_is_gap_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.CoqCover2.ML.machine_learning_is_gap_filling

/-- info: 'TDLean.AIML.CoqCover2.ToposLearn.observer_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.CoqCover2.ToposLearn.observer_depth

/-- info: 'TDLean.AIML.CoqCover2.ToposLearn.zero_is_always_vanishing' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.CoqCover2.ToposLearn.zero_is_always_vanishing

/-- info: 'TDLean.AIML.CoqCover2.ToposLearn.classifier_agrees_on_interior' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.CoqCover2.ToposLearn.classifier_agrees_on_interior

/-- info: 'TDLean.AIML.CoqCover2.ToposLearn.nq_learning_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.CoqCover2.ToposLearn.nq_learning_model

/-- info: 'TDLean.AIML.CoqCover2.CodecV.encode_mod2_div2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.CoqCover2.CodecV.encode_mod2_div2

/-- info: 'TDLean.AIML.CoqCover2.CodecV.codec_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.CoqCover2.CodecV.codec_table

/-- info: 'TDLean.AIML.CoqCover2.CodecV.traversal1_disc_exact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.CoqCover2.CodecV.traversal1_disc_exact

/-- info: 'TDLean.AIML.CoqCover2.LearningSymbol.same_in_U' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.CoqCover2.LearningSymbol.same_in_U

/-- info: 'TDLean.AIML.CoqCover2.LearningSymbol.sequence_same_pair_halfstep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.CoqCover2.LearningSymbol.sequence_same_pair_halfstep

/-- info: 'TDLean.AIML.CoqCover2.AgentPipeline.agent_pipeline_literals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.CoqCover2.AgentPipeline.agent_pipeline_literals

/-- info: 'TDLean.AIML.CoqCover2.ML.fill_all_gaps_cons2'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.AIML.CoqCover2.ML.fill_all_gaps_cons2'
