---
id: 2026-10-16-cseries-one-way
title: "Obstruction on record: Rocq series convergence is not HasSum"
kind: obstruction
status: one-way
concepts: [limits-series]
decls: [TDLean.Spectral.CSeries.Cseries_cv_iff_hasSum, TDLean.Spectral.CSeries.Cseries_cv_not_hasSum]
trust: kernel-checked
source: backfill
ours: "Cseries_cv a S (partial sums converge)"
theirs: "HasSum a S (unconditional)"
---
The bridge holds only one way. Under `Summable a` the two agree (`Cseries_cv_iff_hasSum`), but a
kernel-checked counterexample shows a series whose partial sums converge while `a` is not summable
(`Cseries_cv_not_hasSum`). A negative result is a discovery too: no factory run should try to
prove the unconditional equivalence.
