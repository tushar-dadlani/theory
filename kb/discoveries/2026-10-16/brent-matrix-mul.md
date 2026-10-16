---
id: 2026-10-16-brent-matrix-mul
title: A bilinear scheme satisfying the Brent equations computes A·B over every ring
kind: bridge
status: exact
concepts: [bilinear-rank-omega]
decls: [TDLean.Inference.Bilinear.apply_eq_mul]
trust: kernel-checked
source: ladder:omega
ours: "Bilinear n m p r with Brent"
theirs: "A * B : Matrix (Fin n) (Fin p) R, any Ring R"
---
The bottom rung of the ω ladder. It connects the library's combinatorial objects (coefficient
tensors U, V, W) to mathlib's matrix multiplication. `check_bilinear` produces certificates for this
theorem.
