---
id: 2026-10-16-complex-field-ringequiv
title: The Rocq complex numbers are mathlib's ℂ, as rings
kind: bridge
status: exact
concepts: [complex-numbers]
decls: [TDLean.Spectral.ComplexField.toComplex]
trust: kernel-checked
source: backfill
ours: "C = mkC {Re; Im}"
theirs: "ℂ"
---
The foundation bridge of the spectral-theory port. The Rocq record `C` carries a transported `Field`
structure and a ring isomorphism to `ℂ`. Every later complex-analytic port states its results over
mathlib's `ℂ` and reaches the Rocq definitions through this one equivalence.
