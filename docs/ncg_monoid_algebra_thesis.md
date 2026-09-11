# Potential thesis: the monoid algebra as the commutative core of Bost–Connes / adele-class NCG

_A proposed research/formalization direction connecting the repo's monoid-algebra line
(`Adj`/`gconv`, primorial tensor factorization, cyclic units, Dirichlet/Möbius/von
Mangoldt observables) to Connes' noncommutative geometry (NCG) and the Bost–Connes (BC)
system. Marked throughout for what is a solid correspondence vs. an analogy / not-yet-built._

## Thesis statement

The repo's monoid algebra `Z[M]` (with convolution `gconv`) is precisely the **commutative
function-algebra core** of the Bost–Connes / adele-class noncommutative-geometry picture.
It becomes genuine NCG upon (i) forming the **crossed product** with the multiplicative
prime-shift dynamics (the noncommutative step) and (ii) equipping the resulting algebra
acting on the `Ell2` Hilbert space with a **Dirac / number operator** `D` whose partition
function `Tr(e^{-βD})` reproduces `ζ` and exhibits the BC KMS phase transition. The
formalization goal is to build that spectral triple on top of the algebra already in hand.

## The correspondence (solid — standard mathematics)

| Repo object | NCG / Bost–Connes counterpart |
|---|---|
| `Adj` monoid + `gconv` (Dirichlet convolution) | multiplication in the group/monoid algebra = the *un-crossed* BC product |
| `Z[M_6] ≅ Z[M_2] ⊗ Z[M_3]` (Brick 5, CRT-as-tensor) | Euler-product factorization of BC as a restricted tensor product of per-prime local systems (coprimality → independence → tensor) |
| `(Z/p)^×` cyclic (Brick 3c), `ProfiniteCRT`, `ZmodUnitsCyclic` | the BC symmetry group `Ẑ^× = ∏_p Z_p^×` (profinite product of local unit groups) |
| `DirichletConv`, `mu`, `Λ`, `INFProduct.val_n` | arithmetic observables/states; the BC **partition function is ζ** |
| `ProductFormulaQ`, `ArakelovDegree`, `Γ`-factor / completed `ξ` work | the adele-class side (finite + archimedean places) NCG needs |

The single distinction from NCG is **commutativity**: `gconv` is commutative (integers
multiply commutatively), so `Z[M]` is the commutative skeleton. NCG turns noncommutative
exactly when the *prime-shift action* (a semigroup of endomorphisms) is adjoined via a
crossed product `A ⋊ semigroup`.

## What the geometry proper requires (the not-yet-built gap)

NCG's geometry is a **spectral triple** `(A, H, D)`:
- `A` — the algebra. **Have it**: `Z[M]` / its crossed product.
- `H` — a Hilbert space `A` acts on. **Reaching for it**: the `Ell2` / `Ell2Operator` layer.
- `D` — a Dirac operator whose spectrum encodes the metric/dimension, and whose partition
  function recovers `ζ`. **Missing**: the number/Dirac operator and the representation.

Concretely the two missing constructions:
1. the **crossed-product (noncommutative) step** wiring the multiplicative prime dynamics
   into the algebra;
2. a **Dirac/number operator `D`** on the `Ell2` space with `Tr(e^{-βD}) = ζ(β)` and the BC
   KMS phase transition at the critical temperature (primes as the spectrum).

The repo has candidate pieces (`SpectralTripleRH`, `Ell2Operator`, the profinite tower,
the product formula) but they are not wired into one Connes-type spectral triple.

## Honest scope

- **Solid / standard**: `Z[M]` = commutative half of the group/crossed-product algebra;
  primorial tensor split = Euler-product factorization; profinite unit groups = `Ẑ^×`
  symmetry; Dirichlet observables with `ζ` as partition function.
- **Analogy / open**: a bona fide spectral triple *from the monoid algebra* needs the
  crossed product plus `D`; establishing it (and the KMS/phase-transition statement) is the
  thesis's core construction, not a repackaging of existing theorems.

## Suggested formalization milestones (sketch)

1. Represent `Z[M]` (or its crossed product) on the `Ell2` space — a `*`-algebra action.
2. Define the number operator `N` (prime-power grading) and `D`; identify `Tr(e^{-βN})`
   with the repo's `zetaC` / Euler product for `Re β > 1`.
3. State the KMS/equilibrium condition and the symmetry action of `Ẑ^×` (from the existing
   `ProfiniteCRT` / cyclic-units machinery).
4. Connect to the archimedean place via `ProductFormulaQ` / the completed `ξ` and `Γ`-factor
   files, toward the adele-class-space formulation.

_One line: the monoid algebra is the commutative core of the BC/adele-class NCG algebra —
same convolution, same prime-tensor factorization, same unit-group symmetry — and becomes
noncommutative geometry once crossed with the prime-shift dynamics and given a Dirac
operator on the ℓ² space._
