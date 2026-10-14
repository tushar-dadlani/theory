# ProteinSpectral — the spectral model, formalised

A standalone Rocq development for the order/disorder model in `td-theory/biology/`.

It is deliberately **not** wired into the root `_CoqProject` or `Makefile`: this
builds on its own, so none of the files in the main tree that fail to compile can
affect it.

```sh
make        # build the three files
make audit  # mechanically check the assumption profile
```

Rocq 9.1.1.

## Why it exists

The experiment in `../out/report.md` refuted the model empirically. This development
establishes *why* — the two central findings are theorems about the definitions, not
just measurements.

| File | Contents |
|---|---|
| `AminoAcid.v` | The 20 residues, decidable equality, and the Kyte-Doolittle table as a **function**. |
| `Spectral.v` | `gersh_radius`, `stability`, `sign_at`, a computable `Spec`; the tridiagonal operator; the two negative results. |
| `Gershgorin.v` | Gershgorin's circle theorem over `R`, plus corollaries. |
| `Audit.v` | `Print Assumptions` for every headline result. |

## What it proves

### An axiom eliminated

`biology/bio_spectral_axioms.v` assumes

```coq
Axiom PhysicochemicalObservable :
  forall (aa : nat), (aa < 20)%nat -> exists (h : Z), -4500 <= h /\ h <= 4500.
```

which has no content — it asserts only that *some* integer in the range exists for
each index, which is true of any index and says nothing about hydropathy. Writing
the table down makes it a theorem:

```coq
Definition kd_milli (a : AminoAcid) : Z := match a with Ile => 4500 | ... end.
Theorem kd_bounded : forall a, -4500 <= kd_milli a <= 4500.
Proof. destruct a; cbn; lia. Qed.
```

`kd_milli` is the same table as `KD_MILLI` in `../spectral.py`; `../crosscheck.py`
keeps them honest.

### `Spec` is defined rather than deferred

`biology/bio_bioproto_category.v` builds a category whose objects are sign vectors,
but never defines the map from an operator to its sign vector — a comment defers it
to a Rust implementation absent from that repo. Here it is a function, so `Compute`
works:

```coq
Definition Spec (D : Matrix) (n : nat) : list SignClass := map (sign_at D n) (seq 0 n).

Example demo_spec : Spec (tridiag demo_h 100) 3 = [Ordered; Transition; Ordered].
Proof. reflexivity. Qed.
```

### The main negative result — `rank_invariance`

```coq
Theorem rank_invariance : forall h c n i j,
  interior n i -> interior n j ->
  (stability (tridiag h c) n i <= stability (tridiag h c) n j <-> h i <= h j).
```

On interior residues the model induces **exactly** the ordering of the raw hydropathy
profile: the coupling contributes the same constant `2|c|` to every residue, so it
cancels in every comparison. The model cannot re-rank residues relative to
Kyte-Doolittle, *for any coupling constant whatsoever*.

Since Spearman correlation depends only on ranks, this predicts that the measured ρ
for the model must equal the measured ρ for the bare hydropathy baseline. That is
what `../out/report.md` found: median |ρ_a − ρ_KD| = 4.8 × 10⁻⁴, the residual coming
only from the two termini, where the tridiagonal degree is 1 rather than 2.

Supporting: `tridiag_radius_interior` (the radius is `2|c|`, independent of `i`),
`tridiag_is_hydropathy_threshold`, and `threshold_shift_is_bounded` (with the axioms'
own bounds `R_i ∈ [100,280]` against `h_i ∈ [−4500,4500]`, the coupling can move the
cut by at most 180 in a span of 9000 — 2%).

### The sign problem — `stability_antitone_in_coupling`

```coq
Theorem stability_antitone_in_coupling : forall (D D' : Matrix) n i,
  D' i i = D i i ->
  (forall j, (j < n)%nat -> j <> i -> Z.abs (D i j) <= Z.abs (D' i j)) ->
  stability D' n i <= stability D n i.
```

Strengthening any coupling, or adding contacts, can only **lower** stability and push
a residue toward `Transition` (`more_contacts_lowers_stability` states this for
contact maps directly).

Empirically, coordination number correlates *positively* with pLDDT in 500/500
proteins (median ρ = 0.652): heavily-contacted residues are buried, packed, and
exactly the ones AlphaFold is most confident about. The model subtracts that
quantity. Hence replacing the tridiagonal coupling with a real 8 Å contact map made
the model worse in 498/500 proteins (p = 1.3 × 10⁻⁸³).

The theorem makes the defect a consequence of the definitions rather than an
observation about one dataset.

### Gershgorin's circle theorem, proved

`bio_spectral_axioms.v` states

```coq
Theorem GershgorinCertificate : forall (h_i R_i : Z),
  is_ordered h_i R_i -> stability h_i R_i > 0.
Proof. intros. unfold is_ordered in H. unfold stability. lia. Qed.
```

which is `h_i > R_i -> h_i - R_i > 0`: a restatement of the definition, discharged by
`lia`, saying nothing about eigenvalues. The actual theorem is absent from that repo
(`Axiom DiracOperator` merely asserts radii exist). Here:

```coq
Theorem gershgorin : forall (D : RMatrix) (n : nat) (lambda : R) (v : RVec),
  is_eigenpair D n lambda v ->
  (exists k, (k < n)%nat /\ v k <> 0) ->
  exists i, (i < n)%nat /\ in_disc D n i lambda.
```

with `outside_all_discs_not_eigenvalue` and `all_stable_implies_positive_spectrum` —
the last being the statement `GershgorinCertificate` was reaching for, and a theorem
about the operator rather than about a subtraction.

### The pLDDT bridge, stated honestly

`bio_dirac_proofs.v` Section 16 has

```coq
Theorem spectral_gap_is_plddt_lower_bound : forall i threshold,
  ordered_by_plddt i threshold -> ordered_by_gap i threshold ->
  rat_lt rat_zero (spectral_gap i) /\ rat_le threshold (plddt i).
Proof. intros i threshold Hplddt Hgap. split. - exact Hgap. - exact Hplddt. Qed.
```

i.e. `A -> B -> B /\ A`, where `plddt` and `spectral_gap` are unrelated free
variables. pLDDT is a neural network's output; there is no mathematical object for a
theorem about it to range over. So `PredictsOrder` here is a **definition** with an
explicit `STATUS: EMPIRICAL` marker, accompanied by `PredictsOrder_is_not_vacuous`,
which exhibits a concrete counterexample — recording the refutation in the
development rather than only in prose.

## Assumptions

`make audit` checks this mechanically and fails if the profile changes.

| Group | Results | Assumptions |
|---|---|---|
| `AminoAcid.v`, `Spectral.v` | 14 | **Closed under the global context** |
| `Gershgorin.v` | 3 | `ClassicalDedekindReals.sig_forall_dec`, `FunctionalExtensionality.functional_extensionality_dep` |

Zero `Admitted` throughout. The two axioms in the second group are Stdlib's
axiomatisation of `R`, shared by essentially all real analysis in Coq; they are not
assumptions about proteins or about the model. Porting to `Qc` would remove them, but
`lra` has no ordered-field instance for `Qc`, so every arithmetic step would have to
be rebuilt by hand — judged not worth it.

This table is stated precisely because the defect this development exists to document
includes three files in `biology/` whose headers claim *"ALL PROOFS ZERO Admitted"*
while containing 1, 2, and 5 `Admitted` respectively.

## Cross-check against the Python

`../crosscheck.py` emits a real protein's hydropathy profile as a Coq term, runs
`vm_compute` on `Spec (tridiag h 100) n`, and compares residue by residue with
`../spectral.py`:

```
protein O60829, n = 102, coupling = 100
coq:    19 Ordered, 83 Transition
python: 19 Ordered, 83 Transition
PASS: all 102 residues agree
PASS: 100 interior residues match tridiag_stability_interior
```
