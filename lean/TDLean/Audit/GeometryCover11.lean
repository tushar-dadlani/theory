/-
  TDLean.Audit.GeometryCover11 -- axiom guards for TDLean.Geometry.CoqCover11
  (SDF.v fixed-width hash collisions). Tier L1 or below.
-/
import TDLean.Geometry.CoqCover11

/-- info: 'TDLean.Geometry.CoqCover11.not_injective_of_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover11.not_injective_of_infinite

/-- info: 'TDLean.Geometry.CoqCover11.content_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover11.content_collision

/-- info: 'TDLean.Geometry.CoqCover11.children_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover11.children_collision

/-- info: 'TDLean.Geometry.CoqCover11.hash_content_sensitive_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover11.hash_content_sensitive_false

/-- info: 'TDLean.Geometry.CoqCover11.hash_children_sensitive_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover11.hash_children_sensitive_false

/-- info: 'TDLean.Geometry.CoqCover11.bitVec_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover11.bitVec_finite

/-- info: 'TDLean.Geometry.CoqCover11.hash_sensitive_bitVec_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover11.hash_sensitive_bitVec_false

/-- info: 'TDLean.Geometry.CoqCover11.truncated_hash_sensitive_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover11.truncated_hash_sensitive_false

/-- info: 'TDLean.Geometry.CoqCover11.content_collision_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Geometry.CoqCover11.content_collision_bytes
