# Floating-point error of matrix multiplication -- as theorems

Every exactness theorem in `Inference/` and `Omega/` holds over a **ring**. Floating point
is not one. This directory proves rounding-error bounds in the standard model, so that
"fast schemes lose accuracy at low precision" is a theorem about upper bounds rather than
only a measurement (`scripts/matmul/fp_sim.py`).

| File | Contents |
|---|---|
| `Model.lean` | `RoundModel` (fl with \|fl x − x\| ≤ u·\|x\|: Higham's standard model, a hypothesis structure); **`nearest p`**: round-to-nearest with p+1 significand bits *is* such a model with u = 2^-(p+1) (`roundNearest_err`); `theta u k = (1+u)^k − 1`; **`fdot_err`/`fsum_err`**: a floating-point dot product of length k has error ≤ θ(u, k+1)·Σ\|aᵢbᵢ\| |
| `MatMul.lean` | **`classical_err`**: classical matmul, entrywise, ≤ θ(u_acc, m+1)·(\|A\|\|B\|)_ab; `Alg.Valid.eval_eq`; `fastEval` (a bilinear scheme with pre-additions rounded in `Rin`, products and sums in `Racc`); `growth`; **`fast_err`**: ≤ ((1+θ_W)(1+θ_U)(1+θ_V)(1+u_acc) − 1)·growth_ab·max\|A\|·max\|B\| |
| `Strassen.lean` | `strassenR` (valid over ℝ); **`strassen_growth_le`**: growth ≤ 12 (attained: 11 fails); **`strassen_err`**: one level of Strassen, ≈ 12·(10·u_in + 9·u_acc)·max\|A\|·max\|B\| to first order |

All headline theorems depend only on `propext, Classical.choice, Quot.sound`.

## Limits

* **Upper bounds only.** They explain the measured gap (bf16 pre-additions: error ∝ u_in·growth;
  classical: ∝ u_acc) but do not prove a scheme is *actually* worse; that needs a matching
  lower-bound example.
* **No overflow / underflow** (the standard model's assumption). fp8 e4m3 saturation is out of
  scope.
* **One level of recursion.** Multi-level error growth is next.
* θ(u, k+1) is slightly weaker than Higham's γ_k = ku/(1−ku); same first-order behaviour.
