/-
  TDLean.Audit.ARCCover3 -- axiom guards for TDLean.ARC.CoqCover3
  (unnamed arc-agi results, phase 2). Tier L1 or below (no sorryAx).
-/
import TDLean.ARC.CoqCover3

/-- info: 'TDLean.ARC.CoqCover3.color10Eqb_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover3.color10Eqb_spec

/-- info: 'TDLean.ARC.CoqCover3.colorPhase_total' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover3.colorPhase_total

/-- info: 'TDLean.ARC.CoqCover3.terminal_color_bijection' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover3.terminal_color_bijection

/-- info: 'TDLean.ARC.CoqCover3.TR.serialize_forall2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover3.TR.serialize_forall2

/-- info: 'TDLean.ARC.CoqCover3.TR.natToColor_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover3.TR.natToColor_out

/-- info: 'TDLean.ARC.CoqCover3.TR.parseRow_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover3.TR.parseRow_of_valid

/-- info: 'TDLean.ARC.CoqCover3.TR.task_reader_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover3.TR.task_reader_ok

/-- info: 'TDLean.ARC.CoqCover3.RN.serialisation_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover3.RN.serialisation_facts

/-- info: 'TDLean.ARC.CoqCover3.RN.bind_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover3.RN.bind_facts

/-- info: 'TDLean.ARC.CoqCover3.RN.task_runner_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover3.RN.task_runner_ok

/-- info: 'TDLean.ARC.CoqCover3.GR.atomic_transform_marker' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover3.GR.atomic_transform_marker

/-- info: 'TDLean.ARC.CoqCover3.GR.step_middle' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover3.GR.step_middle

/-- info: 'TDLean.ARC.CoqCover3.GR.steps_middle_swap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover3.GR.steps_middle_swap

/-- info: 'TDLean.ARC.CoqCover3.CG.apply_compose_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover3.CG.apply_compose_split

/-- info: 'TDLean.ARC.CoqCover3.CG.compose_grammar_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover3.CG.compose_grammar_ok
