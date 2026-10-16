---
id: 2026-10-16-primorial-crt
title: The primorial tower splits ZMod into its prime residue fields
kind: bridge
status: exact
concepts: [crt-primorial]
decls: [TDLean.MonoidAlgebra.primorialRingEquiv]
trust: kernel-checked
source: backfill
ours: "ZMod (∏ p ∈ s, p)"
theirs: "Π p ∈ s, ZMod p"
---
The Chinese remainder theorem along any finite set of primes, as a ring isomorphism. It is the
finite stage of the primorial limit behind the `MonoidAlgebra` route.
