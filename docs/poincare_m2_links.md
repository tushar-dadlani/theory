# Poincaré M2: vertex links are 2-spheres (M1 ↔ M2 bridge)

File: `lean/TDLean/Topology3D/LinkSphere.lean` (namespace `TDLean.Topology3D`), guards in
`lean/TDLean/Audit/Topology3DLinkGuards.lean` (26 guards, all `[propext, Quot.sound]` or fewer).

This connects the M2 kernel (`docs/poincare_m2_kernel.md`), whose vertex-link test is `sphere2`
("closed connected surface with V + F = E + 2"), to the 2-D pilot (`docs/poincare2d_pilot.md`),
whose theorem `sphere_of_chi : Closed S → Conn S → chi S = 2 → PEquiv S tet0` classifies such surfaces.

## Conversion

- `toFace : List Nat → Face`, `[a, b, c] ↦ (a, b, c)`; `toSurf K := K.facets.map toFace`.
- Under `Shape3 K` (facets are increasing triples, which `closedSurface` checks):
  `toSurf_length`, `VL_toSurf_length` (= `K.verts.length`), `EL_toSurf_length` (= `K.edges.length`),
  `chi_toSurf : chi (toSurf K) = euler2 K`, `cnt_toSurf : cnt (toSurf K) x y = K.degree [x, y]`.

## Bridge

```
theorem sphere2_sound {K : Cx} (h : sphere2 K = true) :
    Closed (toSurf K) ∧ Conn (toSurf K) ∧ chi (toSurf K) = 2
theorem sphere2_pequiv {K : Cx} (h : sphere2 K = true) : PEquiv (toSurf K) tet0
```

Definitional mismatches bridged (no existing file edited):

- Link connectivity: Topology3D checks that the link *graph* of each vertex (edges `eraseN v t`) is
  connected (`connectedOn`); Topology2D's `LinkConn` asks that the *triangles* around each vertex are
  connected through shared edges `wy`. Bridged by `link_chain` (a path in the link graph gives a chain of
  triangles in both directions, i.e. the line graph of a connected graph is connected).
- Edge condition: `degree e = 2` for listed edges (`countP subN`) vs `Edge2` (`cnt` ∈ {0, 2} for all pairs).
- Distinctness: `(dedupL facets).length = facets.length` vs `List.Nodup`; dedup via `dedupL`/`dedupN`
  vs `nub`, compared via `length_same`.
- Nonemptiness: Topology2D's `Closed` requires `S ≠ []`; this follows from `V + F = E + 2`.
- Edges `[a, b] : List Nat` vs `(a, b) : Nat × Nat` (`toPair`, `mem_EL_toSurf`).

## Link theorem

```
theorem link_sphere {T : Cx} (h : Closed3 T) :
    ∀ v, v < T.n → PEquiv (toSurf (T.link v)) tet0
theorem link_sphere_verts {T : Cx} (h : Closed3 T) :
    ∀ v ∈ T.verts, PEquiv (toSurf (T.link v)) tet0
structure Closed3Spec' (T : Cx) : Prop extends Closed3Spec T  -- + link_surf, link_pequiv
theorem closed3_sound' {T : Cx} (h : Closed3 T) : Closed3Spec' T
```

So the M2 link condition `sphere2` is now *proved* equivalent in strength to "the link is a
combinatorial 2-sphere (bistellar-equivalent to ∂Δ³)" in the soundness direction; `sphere2` stays
the executable definition.

## Kernel sanity

`linksSurfB T` runs the independent Topology2D checker (`surfB` and `chi = 2`) on every vertex link;
`linksSurfB_sound` gives the same conclusion. By `decide +kernel`: `bdry4simplex_linksSurfB`,
`subdiv13_linksSurfB`, `bdry4simplex_link0` (the link of 0 in ∂Δ⁴ is ∂Δ³ on 1, 2, 3, 4). Via the
theorem: `bdry4simplex_links`, `subdiv13_links`, `subdiv13_closed3Spec'`.

## Joint imports

Topology2D and Topology3D import together without clashes (checked with a scratch file importing
`Topology2D.Examples` and all of `Topology3D`). Short names defined in both namespaces: `Adj` and
`Step` (so `open`ing both makes those ambiguous; use qualified names).
