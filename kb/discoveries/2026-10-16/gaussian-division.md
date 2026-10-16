---
id: 2026-10-16-gaussian-division
title: Rocq's Gaussian division with remainder is mathlib's, including b = 0
kind: bridge
status: exact
concepts: [gaussian-integers]
decls: [TDLean.Spectral.GaussianDivision.toGaussianInt_ZIdiv]
trust: kernel-checked
source: backfill
ours: "ZIdiv, ZImod"
theirs: "/ and % on GaussianInt"
---
An exact identification, including the degenerate divisor `b = 0`, where conventions often differ.
It means Euclidean-domain results about `GaussianInt` apply verbatim to the Rocq port.
