# Skipping work along a Kronecker chain

`Kronecker.lean` formalises the one exact "skip" a Kronecker chain allows: apply
A₁ ⊗ … ⊗ A_N to a vector without forming the product, one factor at a time. For an
abelian product group G = G₁ × … × G_N the Fourier transform is such a chain (characters
of a product are products of characters), so this is the fast transform for product
groups.

| Theorem | Statement |
|---|---|
| `fast_val` | the factor-by-factor algorithm computes exactly (⊗ Aᵢ)·v |
| `fast_cost` | it costs \|X\|·Σᵢ\|Xᵢ\| multiplications (direct: \|X\|² = \|X\|·Πᵢ\|Xᵢ\|) |
| `fast_le_direct` | with every factor of size ≥ 2 it is never worse |
| `walsh_cost` | Walsh–Hadamard on (ℤ/2)^(N+1): (N+1)·2^(N+2) vs 4^(N+1) |
| `dftProd_mat_apply`, `dftProd_cost` | DFT leaves: the product's matrix is the character table of ℤ/n₁ × ℤ/n₂; cost n₁n₂(n₁+n₂) vs (n₁n₂)² |

Value and cost come from the same program (`Inference.Costed`); a leaf is a schoolbook
matrix-vector product (n² multiplications). All headlines depend only on
`propext, Classical.choice, Quot.sound`.

**Not covered:** Cooley–Tukey for one cyclic group ℤ/2^N (twiddle factors), the Good–Thomas
CRT reindexing ℤ/nm ≅ ℤ/n × ℤ/m (n, m coprime), non-abelian groups (Wedderburn blocks), and
the convolution theorem for product groups. A chain of the same group does **not** improve
the group-theoretic bound on ω (see `Inference/TPP.lean`); this file is about applying
structured transforms, not about general matrix multiplication.
