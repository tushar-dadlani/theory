/-
  TDLean.Audit.ConstructiveWave545 -- axiom guards for: W545: the clamped grid, windows as sums of cells, AM-GM on windows (Selberg C3).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWin

/-! ### W545: the clamped grid, windows as sums of cells, AM-GM on windows (Selberg C3)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.tgc_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tgc_lt

/-- info: 'TDLean.Constructive.Cx.tgc_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tgc_bd

/-- info: 'TDLean.Constructive.Cx.win_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.win_split

/-- info: 'TDLean.Constructive.Cx.amgm_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.amgm_pt

/-- info: 'TDLean.Constructive.Cx.amgm_win' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.amgm_win

/-- info: 'TDLean.Constructive.Cx.amgm_b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.amgm_b

