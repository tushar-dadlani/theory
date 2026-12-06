/-
  TDLean.Audit.Topology3DLinkGuards -- axiom guards for `TDLean.Topology3D.LinkSphere`: the conversion of
  Topology3D vertex links to Topology2D surfaces, the bridge `sphere2_sound`, the link theorem
  `link_sphere` (every vertex link of a closed combinatorial 3-manifold is move-equivalent to the
  boundary of the tetrahedron), `Closed3Spec'`, and the `decide +kernel` sanity checks.

  Whitespace-lax so the guards do not depend on line wrapping.
-/
import TDLean.Topology3D.LinkSphere

/-- info: 'TDLean.Topology3D.toSurf_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.toSurf_length

/-- info: 'TDLean.Topology3D.VL_toSurf_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.VL_toSurf_length

/-- info: 'TDLean.Topology3D.EL_toSurf_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.EL_toSurf_length

/-- info: 'TDLean.Topology3D.chi_toSurf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.chi_toSurf

/-- info: 'TDLean.Topology3D.cnt_toSurf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.cnt_toSurf

/-- info: 'TDLean.Topology3D.link_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.link_chain

/-- info: 'TDLean.Topology3D.linkConn_toSurf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.linkConn_toSurf

/-- info: 'TDLean.Topology3D.conn_toSurf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.conn_toSurf

/-- info: 'TDLean.Topology3D.edge2_toSurf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.edge2_toSurf

/-- info: 'TDLean.Topology3D.closedSurface_toSurf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.closedSurface_toSurf

/-- info: 'TDLean.Topology3D.sphere2_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.sphere2_sound

/-- info: 'TDLean.Topology3D.sphere2_pequiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.sphere2_pequiv

/-- info: 'TDLean.Topology3D.closed3_link_sphere2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.closed3_link_sphere2

/-- info: 'TDLean.Topology3D.link_surf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.link_surf

/-- info: 'TDLean.Topology3D.link_sphere' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.link_sphere

/-- info: 'TDLean.Topology3D.link_sphere_verts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.link_sphere_verts

/-- info: 'TDLean.Topology3D.closed3_sound'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.closed3_sound'

/-- info: 'TDLean.Topology3D.linksSurfB_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.linksSurfB_sound

/-- info: 'TDLean.Topology3D.bdry4simplex_link0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.bdry4simplex_link0

/-- info: 'TDLean.Topology3D.bdry4simplex_linksSurfB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.bdry4simplex_linksSurfB

/-- info: 'TDLean.Topology3D.subdiv13_linksSurfB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.subdiv13_linksSurfB

/-- info: 'TDLean.Topology3D.bdry4simplex_links' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.bdry4simplex_links

/-- info: 'TDLean.Topology3D.bdry4simplex_links'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.bdry4simplex_links'

/-- info: 'TDLean.Topology3D.subdiv13_links' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.subdiv13_links

/-- info: 'TDLean.Topology3D.subdiv13_links'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.subdiv13_links'

/-- info: 'TDLean.Topology3D.subdiv13_closed3Spec'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology3D.subdiv13_closed3Spec'
