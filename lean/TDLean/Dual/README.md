# TDLean/Dual — dual boundary emergence

Constructive (choice-free) Lean for the hypothesis that zero and infinity can arise together as the two
boundaries of one completion of a multiplicative progression. Guards: `TDLean/Audit/DualWave1.lean`.

| File | Obligations | Statement |
|---|---|---|
| `Orbit` | P01–P05 | `Grp` (group laws as equations). **P01** `zpow_inj`: infinite order ⇒ `k ↦ pᵏ` injective on `ℤ`. **P02** `no_finite_orbit`: `x ↦ p·x` has no nonempty finite invariant subset (closure given as a map `σ`). **P03** `inv_fwd`, `inv_bwd`, `inv_T`: inversion exchanges `pⁿ` and `p⁻ⁿ`. **P04** `finite_orbit_of_order`, `bool_counterexample`. **P05** `mul_hom_one`, `left_mul_hom`: `x ↦ p·x` is multiplicative only if `p = 1`. |
| `Ends` | P06, P11, P12 | Three infinities kept apart (`PotentialExt`, `NonClosure`, `ActualInf`); `actual_of_nonclosure` (non-closure + a point ⇒ an embedding of `Nat`), `nonclosure_empty` (the point is needed). E₂ (two ends) and E₁ (one point) both satisfy the bare data (`BareDual`): `bare_insufficient`, `no_map_E1_E2`. **Universal property**: `ends_lift`, `ends_lift_unique` — E₂ is initial among Hausdorff neighbourhood spaces receiving `ℤ` with both ends convergent. `dual_forced`: a continuous extension of `k ↦ −k` must exchange the limits. `order_separates`. |
| `Segment` | P07–P10 | `t = x/(1+x)` on positive rationals: `seg_recip` (reciprocal = reflection `1 − t`), `seg_mono`/`seg_reflect` (order embedding), `bwd_lim`, `fwd_lim` (limits with rate `1/(k+1)` for `n ≥ k`), `seg_lo`, `seg_hi`, `D_cont`, `seg_lift` (the map from E₂). |
| `Order` | order route | `OGrp` (decidable total order, multiplication monotone). **A** `no_lub_fwd`, `no_glb_bwd`: for `p > 1` the paths have no supremum/infimum in `G` — a limit is always a new point. **B** `fwd_tends_iff`, `joint_emergence`, `bwd_tends_iff`: in `G∞ = G ∪ {z, ω}` with order convergence, `pⁿ → ω` iff `⟨p⟩` cofinal iff `p⁻ⁿ → z`; `archimedean_iff`. **C** `anti_invol_swaps`, `ext_inv_unique`: every order-reversing involution of `G∞` swaps `z, ω`; the extension of inversion is unique. Models: `int_emerges` (ℤ), `lex_no_emergence` (ℤ×ℤ lex, `p = (0,1)`: neither boundary reached). Ordered ⇒ torsion-free (`inf_order_of_ne_one`). |
| `ZBar` | constructive completion | **ℤ̄** = down-closed `ℤ → Bool` (two-sided `ℕ∞`): `fin m`, `zb`, `om`; `D` (extension of `k ↦ −k`) an antitone involution swapping the ends; Cantor-like topology, Hausdorff, `fin (∓n) → zb, om`, `bare` (a `BareDual`), `zb_lift` (the map from E₂). **`classify_iff_LPO`**: every point is `zb`, `om` or finite **iff** LPO. |
| `Stages` | inverse limit | Stages `[−(n+1), n+1]` with clamping; `Thread` = the inverse limit (`lim_lift`, `lim_lift_unique`); **`toZ_toTh`, `toTh_toZ`: the inverse limit is ℤ̄**, matching `fin`, `zb`, `om` and `D` (`toZ_fin`, `toZ_Z`, `toZ_W`, `toZ_D`). |

Not claimed: that `G∞` is the canonical completion (the Dedekind completion would turn the lexicographic gaps into
points); for the `Ends` universal property, convergence of both ends is an input; that `z` is an additive zero or `ω` a number; anything for a general monoid
beyond the cyclic progression; any HoTT content (phase D not started).
