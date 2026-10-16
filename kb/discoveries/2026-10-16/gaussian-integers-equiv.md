---
id: 2026-10-16-gaussian-integers-equiv
title: ZI meets GaussianInt, as a bijection but not yet as a ring map
kind: bridge
status: exact
concepts: [gaussian-integers]
decls: [TDLean.Spectral.GaussianIntegers.toGaussianInt, TDLean.Spectral.GaussianIntegers.ZIg.ringEquiv]
trust: kernel-checked
source: backfill
ours: "ZI (pairs of integers)"
theirs: "GaussianInt = ℤ√(-1)"
---
`toGaussianInt` is a plain `Equiv`. The generalised record `ZIg d` does have a `RingEquiv` to `ℤ√d`.
So the ring structure of the specific `ZI` reaches mathlib only through per-operation transport lemmas (67 declarations use `toGaussianInt`)
(division, remainder, products, …). Upgrading `toGaussianInt` to `ZI ≃+* GaussianInt` is a factory
target (see the queue).
