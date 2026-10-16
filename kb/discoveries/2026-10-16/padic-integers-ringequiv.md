---
id: 2026-10-16-padic-integers-ringequiv
title: Coherent residue sequences are the p-adic integers ℤ_[p]
kind: bridge
status: exact
concepts: [p-adic]
decls: [TDLean.Spectral.PadicIntegers.zpEquivPadicInt]
trust: kernel-checked
source: backfill
ours: "Zp p (coherent sequences mod pⁿ)"
theirs: "ℤ_[p]"
---
The inverse-limit construction from the Rocq development, `Zp p`, is ring-isomorphic to mathlib's
`PadicInt` for every prime `p`. The isomorphism factors through the subring of coherent sequences
(`ringEquivCoh`, then `cohEquivPadicInt`).
