# TDLean.Factor — certified multiplicative arithmetic

An implementation of the "Certified Multiplicative Arithmetic" handoff (a specification with an
uncompiled scaffold, `FactorGraph.lean`). The goal: factorisation as a persistent finite labelled
graph, certified extensions, the primorial and multiplicity-complete towers with their colimits, and
later an arithmetic interpretation. **No `Classical.choice`**: every headline is guarded in
`TDLean/Audit/FactorWave*.lean` (tier L1: at most `propext` and `Quot.sound`).

## Deviation from the scaffold, and why

The scaffold uses mathlib's `Prime →₀ ℕ`. Compiled against the pinned mathlib it fails as written:
`multiply`, `extendBy` and `reflect` must be marked `noncomputable`. Worse, even the trivial lemmas
`multiply_extends_left` and `reflect_involution` depend on `Classical.choice`, because `Finsupp`
addition is classical. That contradicts the handoff's own axiom requirement (A9).

So here a graph is an exponent function **indexed by the prime index** `i` (the exponent of the
`i`-th prime), with its support bound carried as **data**, modulo pointwise equality
(`FactorGraph := Quotient repSetoid`, costing only `Quot.sound`). The bound must be data, not an `∃`
in `Prop`: stage membership and evaluation (a product over `i < len`) need it computationally.
Indexing by the prime index makes "the first `n` primes" literally `i < n`. The stage and colimit
theory therefore needs no primes at all, and primes enter only through the enumeration `i ↦ pᵢ`
(wave 2). An equivalence with mathlib's `{p // p.Prime} →₀ ℕ` can be added in a separate, explicitly
classical bridge file.

## Status against the acceptance criteria

| Item | Statement | Status | Lean (`TDLean.Factor.FactorGraph.…`) |
|---|---|---|---|
| A1 | graphs, identity, composition = exponent addition, a commutative monoid | **done** (wave 1) | `FactorGraph`, `one`, `mul`, `ext`, `bounded`, `CommMonoid` instance |
| A2 | certified extensions: reflexive, transitive, antisymmetric, compose; `extendBy` | **done** | `Extends`, `extends_refl/trans/antisymm`, `extends_mul`, `CertifiedExtension`, `extendBy`, `CertifiedExtension.comp`, `extendBy_comp` |
| — | **extension = divisibility in the graph monoid**: `Extends a b ↔ ∃ d, b = a * d` | **done** | `extends_iff_dvd` |
| A3 | primorial recurrence (index form) P1–P5 | **done** | `primorial_zero` (P1), `primorial_succ` (P2), `primorial_extends` (P3, P4), `primorial_stage` (P5) |
| A3 | prime enumeration `i ↦ pᵢ`, increasing, exhaustive (`Nat.minFac` and `Nat.Prime.dvd_mul` use choice, so bounded search, a Boolean primality test and Euclid are rebuilt) | **done** (wave 2) | `TDLean.Factor.`: `bfind`, `primeB_iff`, `prime_dvd_mul`, `ldiv_prime`, `exists_prime_gt`, `nextPrime`, `nthPrime_prime`, `nthPrime_strictMono`, `nthPrime_injective`, `nthPrime_surj` |
| A4 | finite-prime stage monoids, inclusions, transitions, truncation | **done** | `Stage`, `incl`, `incl_injective`, `transition`, `incl_transition`, `restrict`, `restrictHom` |
| A5 | every graph factors through a finite stage | **done** | `covering` |
| A6 | universal property of the colimit (existence and uniqueness) | **done** | `CompatFamily`, `colimLift`, `colimLift_spec`, `colimLift_unique` |
| A7 | truncation a retraction only on its stage; counterexample to a global inverse | **done** | `restrict_incl`, `restrict_agree`, `restrict_not_inverse`, `restrict_compat` |
| §4A | squarefree tower: stages are sets, not submonoids; covering | **done** | `SqStage`, `sq_not_closed`, `sq_covering` |
| §6 | direct vs projective limit: graphs embed; the all-ones family is compatible but no graph | **done** | `ProjLim`, `toProj_injective`, `allOnes`, `allOnes_not_graph` |
| P6 | the primorial graph evaluates to `p₀ ⋯ pₙ₋₁` | **done** (wave 3) | `eval_primorial` |
| A8 | evaluation `g ↦ ∏ pᵢ^{gᵢ}`: well defined, positive, a monoid homomorphism | **done** | `eval`, `eval_eq`, `eval_pos`, `eval_one`, `eval_mul` |
| A8 | **`Extends a b ↔ eval a ∣ eval b`**: the extension order is divisibility, not `≤` | **done** | `eval_split` (`pᵢ`-part with `pᵢ ∤` rest), `extends_iff_dvd_eval` |
| P7 | evaluation is injective (unique factorisation) | **done** | `eval_injective` |
| A8 | **graphs are the positive integers**, both directions as data | **done** | `ofNat` (least-prime-factor recursion), `eval_ofNat`, `evalEquiv : FactorGraph ≃ {n // 0 < n}` |
| §8 | `ℤ`-exponent graphs, a commutative group; `ℕ` graphs embed, preserving and reflecting extension | **done** (wave 4) | `ZGraph`, `embed`, `embed_injective`, `embed_extends_iff` |
| §8 | reflection `g ↦ g⁻¹`: involution, `1 ↦ 1`, a homomorphism; **reverses** extension and does not preserve it | **done** | `reflect_reflect`, `reflect_one`, `reflect_mul`, `reflect_reverses`, `reflect_not_monotone` |
| §8 | **positive rationals**: `g = g⁺/g⁻` with disjoint supports, so coprime values; `ZGraph ≃` reduced fractions, both ways as data; reflection swaps numerator and denominator; multiplication is fraction multiplication | **done** | `decomp`, `coprime_of_disjoint`, `evalQ`, `evalQEquiv`, `evalQ_reflect`, `evalQ_mul` |
| §9 | **e from a normalised multiplicative flow**, with the extra structure listed: the constructive reals (completion of `ℚ`) and a flow `F` respecting equality, `F(s+t) = F(s)F(t)`, `F(h) = 1 + h + o(h)` with explicit modulus. Then `F(0) = 1`, `F` is bounded on `[−M, M]`, `F' = F`, `F(t)e^{−t}` is constant, so **`F = exp`**; `exp` is such a flow; `e = F(1)`. The normalisation `F'(0) = 1` is a choice (`F'(0) = c` gives `exp(ct)`), not forced by arithmetic | **done** (wave 5) | `MulFlow`, `MulFlow.zero`, `MulFlow.bound`, `MulFlow.deriv`, `MulFlow.P_const`, `MulFlow.eq_exp`, `MulFlow.unique`, `MulFlow.e_eq`, `expFlow` |
| — | **μ through the INF monoid**: INF `{I, N, F}` a commutative monoid, `val` multiplicative; each exponent's symbol `0 ↦ I, 1 ↦ N, ≥2 ↦ F`, the graph's symbol their product, `μ = val ∘ muSym`; `μ(1) = 1`, `μ(p) = −1`, `μ(p^k) = 0` (`k ≥ 2`), multiplicative on disjoint supports / coprime integers, `μ = 0` iff not squarefree | **done** (wave 6) | `INF.*`, `muSym`, `mu`, `mu_mul_disjoint`, `mu_eq_zero_iff`, `muNat`, `muNat_mul`, `muNat_prime`, `muNat_prime_pow` |
| — | **Möbius inversion** `Σ_{d ∣ N} μ(d) = [N = 1]`: sub-graphs listed coordinatewise, the sum factorises into `∏ᵢ Σ_{k≤gᵢ} val(symOf k)`; the divisors of `N` as a duplicate-free list | **done** (wave 7) | `mobius_graph`, `divList`, `mem_divList`, `divList_nodup`, `mobius_inversion` |
| — | **Mertens**: `M(x) = Σ_{n≤x} μ(n)`, `|M(x)| ≤ x`; equal sums over duplicate-free lists with the same members (by `filter`); the divisor-sum swap `Σ_{m≤x} Σ_{d∣m} f(d) = Σ_{d≤x} f(d)⌊x/d⌋`; **`Σ_{d≤x} μ(d)⌊x/d⌋ = 1`** | **done** (wave 8) | `mertens`, `mertens_abs`, `lsum_nodup_eq`, `divisor_swap`, `mertens_identity` |
| — | **the Euclid loop, with no axioms at all** (no `Classical.choice`, `propext` or `Quot.sound`): a stage of distinct primes is the operand, the operator is the least factor of `∏ s + 1`, its output a *certified extension* (prime, witness `p ∣ ∏ s + 1`, freshness), fed back as `p :: s`. From the empty stage: `2, 3, 7, 43, 13, 53, 5` (Euclid–Mullin), kernel-checked; `3` comes from `2 + 1`. The same operator on `B! + 1` gives a prime above `B`. Divisibility is decided by *oracle proposes, kernel checks*: `n / k` only suggests the quotient, the bracket `kq ≤ n < k(q+1)` and `kq = n` are checked by comparison, and quotient uniqueness is pure order reasoning, so no `%`/`/` lemma (all of which use `propext`) is needed | **done** (wave 9) | `TDLean.Factor.EuclidLoop.`: `quot_unique`, `not_dvd_succ`, `decDvd`, `lf_prime`, `fresh_of_dvd`, `PrimeExt`, `stepExt`, `Stage.extend`, `prod_extend`, `loop`, `euclid_primes`, `euclid_seven`, `primeAbove_spec` |
| — | **the bridge**: the loop's `IsPrime` is `Nat.Prime`; its operator is wave 2's `ldiv`, `primeAbove B = ldiv (B! + 1)`; each new prime's index in `nthPrime` as data (first seven: `2, 15, 5, 13, 3, 1, 0`); a stage as a graph with `eval = ∏`; **one turn of the loop is `extendBy (stageGraph S) (single i 1)`**, a `CertifiedExtension` onto the next stage's graph, at a coordinate that was `0` before. `propext` enters only here | **done** (wave 10) | `EuclidLoop.`: `isPrime_iff`, `lf_eq_ldiv`, `primeAbove_eq`, `stepIdx_spec`, `euclid_idx`, `stageGraph`, `stageGraph_extend`, `stepCert`, `stepCert_after`, `fresh_coord` |
| — | **exponent vectors with no axioms** (no `Classical.choice`, `propext` or `Quot.sound`): vectors are `List Nat`, graph equality `Eqv` is a decidable relation instead of a quotient; `norm` (drop trailing zeros) picks one canonical list per class, and `Eqv v w ↔ norm v = norm w`; multiplication is pointwise addition, a commutative monoid up to `Eqv`; `Extends` is decidable and equivalent to a witness `d` with `b ≈ a·d` (`d = sub b a` as data); `CertExt` stores its witness and composes. Pitfall found: an overlapping `match` makes Lean's match compiler use `propext` | **done** (wave 11) | `Pure.`: `Eqv`, `decEqv`, `norm`, `canon_eq`, `norm_eq_of_eqv`, `mul_assoc`, `mul_comm`, `decExtends`, `extends_iff_witness`, `CertExt`, `CertExt.comp`, `certify` |
| — | **the prime enumeration and evaluation with no axioms**: primality decided by the loop's search (`p` prime iff `lf p = p`); `nextPrime` bounded by the loop's own `primeAbove n ≤ n! + 1`; `nthPrime` prime, strictly increasing, injective, and exhaustive (`primeIdx_spec`); `eval v = ∏ pᵢ^{vᵢ}` positive, respecting `Eqv`, multiplicative, `eval (single i 1) = pᵢ`, extension ⇒ `eval after = eval before · eval d`; the loop's stages as vectors, one turn = `extendBy` one new coordinate (`stageVecStep`); first seven turns as a vector, kernel-checked | **done** (wave 12) | `Pure.`: `decPrime`, `find_spec`, `nextPrime_spec`, `nthPrime_mono`, `primeIdx_spec`, `eval_mul`, `eval_respects`, `eval_single`, `eval_extends`, `eval_stageVec`, `stageVecStep`, `stageVec_seven` |
| — | **unique factorisation with no axioms**: division with remainder by induction; **Euclid's lemma** `p ∣ ab ⇒ p ∣ a ∨ p ∣ b` (disjunct decided), gcd-free: for `0 < a < p`, `p = aq + r` gives `p ∣ rb` with `0 < r < a`; `pᵢ` divides no product of later prime powers; `pᵃX = pᵇY` cancels; **`eval` injective** (`eval v = eval w ⇒ norm v = norm w`); `ofNat` by least-factor recursion with fuel, **`eval (ofNat n) = n`** and `norm (ofNat (eval v)) = norm v`: graphs are the positive integers, both ways as data; **`Extends a b ↔ eval a ∣ eval b`** | **done** (wave 13) | `Pure.`: `divmod_exists`, `euclid_lemma`, `not_dvd_evalFrom`, `pow_cancel`, `eval_injective`, `eval_norm_eq`, `ofNat`, `eval_ofNat`, `norm_ofNat_eval`, `ofNat_360`, `extends_iff_dvd` |
| — | **the positive rationals as graphs, with no axioms** (and no `Int` or `Rat`): a `ℤ`-graph is a pair `(pos, neg)` read `pos/neg`; equality `a⁺ + b⁻ = b⁺ + a⁻` pointwise, decidable; a commutative group, **reflection** (swap) the inverse; `ℕ`-graphs embed, preserving and reflecting extension; reflection **reverses** extension and does not preserve it; `reduce` cancels common exponents (disjoint supports) and **`g ≈ h ↔ canon g = canon h`**; `evalQ g = (num, den)` is **coprime**, cross-multiplication is graph equality, multiplication is fraction multiplication, reflection swaps num/den; **`evalQ (ofFrac n d) = (n, d)` for coprime `n, d`** and `ofFrac (evalQ g) ≈ g`: graphs are the reduced positive fractions, both ways. Pitfall: `rw` with an `↔` lemma uses `propext` | **done** (wave 14) | `Pure.`: `ZVec`, `ZEqv`, `decZEqv`, `zmul_reflect`, `reflect_reverses`, `reflect_not_monotone`, `reduce_disjoint`, `zeqv_iff_canon`, `evalQ_coprime`, `zeqv_iff_cross`, `evalQ_mul`, `evalQ_reflect`, `evalQ_ofFrac`, `ofFrac_evalQ` |
| — | **Möbius with no axioms** (no `Int`: signed sums are `(plus, minus)` pairs): the INF monoid `{I, N, F}`; `μ` of a graph the product of its exponents' symbols, respecting graph equality and multiplicative on disjoint supports; `μ(1) = I`, `μ(p) = N`, `μ(p^k) = F` (`k ≥ 2`), `μ(mn) = μ(m)μ(n)` for coprime `m, n`; `μ(1..10)` kernel-checked; sub-vectors `subs v` are the divisors; **Möbius inversion as a box sum**: `Σ_{w≤v} μ(w)` is `(1, 0)` at `v ≈ 1` and balanced otherwise, so `Σ_{d∣n} μ(d) = [n = 1]` over `divisors n` | **done** (wave 15) | `Pure.`: `Sym`, `muSym_respects`, `muSym_mul_disjoint`, `muNat_prime_pow`, `muNat_mul`, `muNat_first_ten`, `mobius_box_one`, `mobius_box`, `mobius_inversion_one`, `mobius_inversion`, `divisors_12` |
| — | **Mertens with no axioms**: counting replaces membership (`cntV u (subs v)` is `1` iff `u` extends to `v`, else `0`; no `List.Mem`, no `Nodup`), so the divisor sum has range form `Σ_{d∣m} μ(d) = Σ_{d=1}^{m} [d∣m] μ(d)`; `M(x) = Σ_{d≤x} μ(d)` with `plus + minus ≤ x`; `fl d x` (multiples of `d` up to `x`) is `⌊x/d⌋` (`d·fl ≤ x < d·(fl+1)`); **`Σ_{d≤x} μ(d)⌊x/d⌋ = 1`** by a rectangular swap of `Σ_{m≤x} Σ_{d∣m} μ(d) = 1` | **done** (wave 16) | `Pure.`: `cnt_subs_pos`, `cnt_subs_neg`, `gsum_count`, `musum_divisors_range`, `rsum_swap`, `mertens`, `mertens_bound`, `fl_spec`, `sum_mobius`, `mertens_identity` |
| — | **the bridge: the axiom-free core is the quotient layer without the quotient**. The two prime enumerations are the same function; `toGraph v = ofNat (eval v)`, `toVec g = Pure.ofNat (eval g)` (both layers are `ℕ⁺`), and exponents match exactly because on both sides `k ≤ exponent at i ↔ pᵢ^k ∣ value`; `toGraph` identifies exactly the `Pure.Eqv`-equal vectors, and **`graphEquiv : FactorGraph ≃ {v // Canon v}`**; monoid map, evaluation and extension preserved; **`μ` and Mertens agree** (`Int` value = `plus − minus`). `propext`/`Quot.sound` enter only here | **done** (wave 17) | `PureBridge.`: `nthPrime_eq`, `exp_toGraph`, `get_toVec`, `toGraph_eq_iff`, `graphEquiv`, `toGraph_mul`, `toGraph_single`, `extends_toGraph_iff`, `mu_toGraph`, `muNat_eq`, `mertens_eq` |
| — | **the rationals bridge**: `toZGraph g = embed (toGraph pos) · (embed (toGraph neg))⁻¹` with `exp = pos_i − neg_i`, `toZVec z = (z⁺, z⁻)`; `toZGraph` identifies exactly the `ZEqv`-equal pairs, and **`zgraphEquiv : ZGraph ≃ {p // ZCanon p}`** (pairs of canonical lists with disjoint supports: the quotient replaced by `reduce` and `norm`); a group map extending `toGraph`, reflection to inverse, extension preserved both ways; **the reduced fractions agree** (`(ZGraph.evalQ (toZGraph g)).1 = Pure.evalQ g`) | **done** (wave 18) | `PureBridge.`: `exp_toZGraph`, `toZGraph_eq_iff`, `toZGraph_toZVec`, `zgraphEquiv`, `toZGraph_mul`, `toZGraph_reflect`, `toZGraph_embed`, `zextends_toZGraph_iff`, `evalQ_toZGraph` |
| — | **wave 1's structure with no axioms**: `Stage n = {v // InStage n v}`, transitions, inclusions; **covering as data** (stage `length v`, where the quotient layer had `∃ n`); truncation `trunc n` (agrees below `n`, a monoid map up to `Eqv`, a retraction on its stage but not a global inverse, compatible); **the colimit with no quotient**: a compatible `Family` of stage maps lifts to `colimLift F v = F.f (length v) ⟨v, _⟩`, restricting to each stage, multiplicative, respecting `Eqv`, unique; squarefree stages are sets not submonoids, and cover; primorial ladder P1–P5 with `eval (primorial n) = p₀⋯pₙ₋₁`; projective limit: vectors embed, the all-ones ladder is compatible but no vector | **done** (wave 19) | `Pure.`: `inStage_length`, `trunc_incl`, `trunc_not_inverse`, `trunc_compat`, `Family`, `colimLift`, `colimLift_spec`, `colimLift_mul`, `colimLift_unique`, `sq_not_closed`, `primorial_succ`, `eval_primorial`, `toProj_injective`, `allOnes_not_graph` |
| §9 | **e from a normalised multiplicative flow, with no axioms**: wave 5 ported onto the axiom-free reals `TDLean.PureReal` (regular sequences of rationals over pairs of naturals, ring normaliser `pring`, `exp`, derivatives, the mean value inequality). Every normalised flow is `exp`, `exp` is one, flows are unique, `F(1) = e` | **done** (R7) | `Pure.`: `MulFlow`, `MulFlow.bound`, `MulFlow.deriv`, `MulFlow.P_const`, `MulFlow.eq_exp`, `MulFlow.unique`, `MulFlow.e_eq`, `expFlow` |
| A9 | axiom audit | **done for waves 1–19 and R7**: no `Classical.choice`; waves 9, 11–16, 19 and the R7 flow use no axioms at all (the axiom-free core, now complete including §9); waves 10, 17, 18 are the bridges | `TDLean/Audit/FactorWave{1,…,19}.lean`, `TDLean/Audit/PureRealWave7.lean` |

Not yet done from §4A: the universal property for set maps out of the squarefree tower. Elimination
from the quotient into maps on `{g // Squarefree g}` needs a dependent recursor. The colimit is
characterised for now by covering and the inclusions.

## What already exists elsewhere in TDLean

* `TDLean/Core` (choice-free, partly axiom-free): positive collections, division certificates,
  `factorise` with `FactorGrid.unique` (unique factorisation as lists of prime collections), and a
  choice-free Euclid lemma. Wave 3's evaluation and injectivity can reuse it. Its queued
  "layer 2" (exponent vectors, divisibility = coordinatewise ≤) is what A8 asks for.
* `TDLean/MonoidAlgebra/PrimorialLimit.lean` (classical): the inverse limit of the primorial
  *rings* `ℤ/pₙ#` is `∏ 𝔽_p`, not `Ẑ = ∏ ℤ_p`. It is the ring-level counterpart of §6.
* `TDLean/Constructive` (choice-free): Bishop reals as the completion of `ℚ`, `exp` and `e`. Section 9's
  analytic extension can start there. What is missing is the characterisation of continuous
  multiplicative flows `F(s+t) = F(s)F(t)`, `F'(0) = 1` as `exp`.

## Open obligations

* "Mertens bound ⇒ zero-free half-plane": `|M(x)| ≤ Cx^{σ₀}` makes `Σ μ(n)n^{−s}` converge on `Re s > σ₀` (partial
  summation), the product with `ζ` is `1` on `Re s > 1` (Dirichlet convolution and Möbius inversion), and
  the identity principle extends it to `Re s > σ₀`, so `ζ ≠ 0` there.

* The universal property for set maps out of the squarefree tower (§4A); covering and the inclusions
  are proved.
* A classical bridge file: `FactorGraph ≃ ({p // p.Prime} →₀ ℕ)` for interoperability with mathlib.
* §9 identifies the completion with the reals by construction (`R` *is* the Cauchy completion of
  `ℚ`). The order and metric on the positive-rational graphs (`ZGraph ≃ PosRat`) are not yet
  connected to `R`: the map `PosRat → R` and its density in the positive reals remain to be done.
