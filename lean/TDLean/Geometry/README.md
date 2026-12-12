# TDLean.Geometry — the `geometry-metric/` port

A port of the Rocq directory `geometry-metric/` (24 files). Every headline is axiom-guarded in
`TDLean/Audit/GeometryWave1.lean` (tier L1 or below). File-by-file dispositions:
`docs/migration/wave_geometry_sat_millennium.md`.

**What this is not.** No Rocq file in the directory uses a point of ℝ², an inner product or an
angle. The "metrics" are 3×3 tables on the symbols `{I, N, F}` (all copies of one table, which is
`SignType` under multiplication), "Pythagoras" is `3² + 4² = 5²` by `reflexivity`, and five files
(`Grid`, `Zone`, `TowerGrid`, `SDF`, `Section`) are not geometry at all. The only genuine distance
function is `set_metric.v`'s, and it is a metric only on `(0, ∞)`. The Lean side states the
Euclidean content in mathlib's `EuclideanSpace ℝ (Fin 2)`, `InnerProductGeometry` and
`EuclideanGeometry`.

| Module | Rocq source | Content |
|---|---|---|
| `SymbolTables` | `metricpole.v`, `triadic_geometry.v`, `metricwalk.v`, `AffineTransformBetweenSpaces.v`, `Manifold.v` | the table is `SignType` (`sym3MulEquiv`, `toSign_mul`, associativity); **two inconsistent files** refuted; `compose_affine` is composition exactly off `(N, F)`; `Manifold.v`'s `Axiom tower_covers` proved (and the "charts" are disjoint) |
| `SetMetric` | `set_metric.v` | symmetry and triangle inequality confirmed; **not a metric on ℝ** (`d(1, 0) = 0`), a metric on `(0, ∞)` isometric to ℝ via `logb (3/2)`; both Admitted lemmas proved |
| `Euclid` | `three_rays_unit_metric.v`, `ForcedGeometryAtEachLevel.v`, `Pythagoras*.v`, `PythagoreanTriangle.v`, `InverseDistance.v`, `QuotientRemainderGeometry.v`, `triadic_euclidean_geometry.v`, `metricpole.v`, `DiamondMetric.v` | the Gram matrix of the 0°/90°/45° rays (the Rocq table has it backwards); bisector angle `π/4`; converse of Pythagoras for `3, 4, 5`; minimality of `(3, 4, 5)`; Euclid's parametrisation over ℤ and mathlib's classification; `(a − b)²` is not a metric; `4i + 1` square ⇔ `i` pronic; uniqueness of division; Euclid I and Playfair in any affine space; `z ↦ z(1 + i)/2` fixes only `0` and contracts every orbit to it |
| `Flow` | `Flow.v` | the flow of `x' = 1 − x` that the file names but never builds: ODE, group law, unique attracting fixed point `1` |

## Rocq statements found false or inconsistent

| Rocq | Status | Lean |
|---|---|---|
| `metricpole.v:111 equator_is_attractor` (+3 Admitted containing it; banner "ZERO Admitted") | **false** (`tensor_step I = N`); file **inconsistent** | `equator_is_attractor_false`, `tensor_step_fixed_iff` |
| `triadic_geometry.v:56 A1_self_identity` (Admitted) | **false** at `Inverse`; file **inconsistent** | `A1_self_identity_false`, `A1_self_identity_iff` |
| `set_metric.v` "metric" | identity of indiscernibles fails on ℝ | `fieldMetric_not_metric`, `eq_of_fieldMetric_eq_zero` |
| `three_rays_unit_metric.v : g` | the table inverts the Gram matrix | `three_rays_gram`, `three_rays_dependent` |
| `AffineTransformBetweenSpaces.v : compose_affine` | not composition at `(N, F)` | `compose_affine_not_composition`, `apply_compose` |
| `InverseDistance.v:71` "`(b − a)²` is a metric" | **false** | `gap_sq_not_metric` |
| `metricpole.v:98` "fixed points: 0 or the diagonal" | only `0` | `metricpole_fixed_iff` |
| `ManifoldCompleteness.v:284` "finite levels have non-empty kernel" | **false** for every `n ≥ 1` | `Millennium.TowerCollapse.tower_kernel_empty` |
