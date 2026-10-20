/-
  TDLean.Audit.ConstructiveWave190 -- axiom guards for: Constructive ladder --
  xi with explicit derivative data, HoloR on rectangles, the zero count

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiData

/-- info: 'TDLean.Constructive.Cx.xd0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xd0

/-- info: 'TDLean.Constructive.Cx.xd1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xd1

/-- info: 'TDLean.Constructive.Cx.Pw_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Pw_hasDeriv

/-- info: 'TDLean.Constructive.Cx.Lz_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lz_hasDeriv

/-- info: 'TDLean.Constructive.Cx.Pw_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Pw_bd

/-- info: 'TDLean.Constructive.Cx.Pwd_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Pwd_bd

/-- info: 'TDLean.Constructive.Cx.Lz_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lz_bd

/-- info: 'TDLean.Constructive.Cx.Lzd_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lzd_bd

/-- info: 'TDLean.Constructive.Cx.Xi_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xi_hasDeriv

/-- info: 'TDLean.Constructive.Cx.Xi_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xi_bd

/-- info: 'TDLean.Constructive.Cx.Xid_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xid_bd

/-- info: 'TDLean.Constructive.Cx.gPd_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gPd_respects

/-- info: 'TDLean.Constructive.Cx.Iw'_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Iw'_respects

/-- info: 'TDLean.Constructive.Cx.Xid_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xid_respects

/-- info: 'TDLean.Constructive.Cx.Ball_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ball_respects

/-- info: 'TDLean.Constructive.Cx.Xi_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xi_ucs

/-- info: 'TDLean.Constructive.Cx.db_ball' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.db_ball

/-- info: 'TDLean.Constructive.Cx.SddG_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SddG_bd

/-- info: 'TDLean.Constructive.Cx.XdW' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.XdW

/-- info: 'TDLean.Constructive.Cx.XdW_31' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.XdW_31

/-- info: 'TDLean.Constructive.Cx.XdW_0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.XdW_0

/-- info: 'TDLean.Constructive.Cx.XdW_k' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.XdW_k

/-- info: 'TDLean.Constructive.Cx.Xid_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xid_ucs

/-- info: 'TDLean.Constructive.Cx.xiHolo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiHolo

/-- info: 'TDLean.Constructive.Cx.xi_count_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_count_int
