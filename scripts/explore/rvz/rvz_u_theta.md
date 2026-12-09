# Route T, M4 (T5(i)): the gap `θ_p` and the bound `δ_p`

Script: `rvz_u_theta.py` (output `rvz_u_theta.out`). Certificates: `rvz_u_gen.py` →
`lean/TDLean/Millennium/BSDRVZU<p>.lean` (generic lemma `BSDRVZU1.cube_lamU_le`).

## Normalisation

The repo's `Λ_p = LamPE (scC p) 1 aₙ (a_kX_bd k)` (the `Λ` of `BSDRVZH2.hecke_trick_cube_aN`, `hecke_trick_E19`
and of `BSDCubeDer2nd<p>.LamD2<p>_der2_apart`) has, at `s = 1` (`rvz_cube_inst.py`):

    Λ_p(1) = 2 Σₙ aₙ/(c n) e^{−c n},   c = 2π/√N,  N = 27p²,
           = (√N / 2π) · L(E_p, 1) = (3√3 p / 2π) · L(E_p, 1).

The torsion form (T) of `docs/rvz_scoping.md` §1.3 is `L(E_p, 1) = (6Ω₁/p)·T_p`,
`T_p = Σ_{x∈(O/p)^*} χ(x)/(X(xP₁) − 12)`, `Ω₁ = Γ(1/3)³/(2π√3)`. Hence

    Λ_p(1) = κ · T_p,   κ = 9√3 Ω₁/π = 8.765990917237913…   (independent of p).

Checked at the rank-0 primes `p ≡ 1 (mod 9)` `p = 73, 109` (`rvz_u_theta.out`):
`Λ_73(1) = 229.67171…`, `T_73 = 26.20031…`, `Λ/T = 8.765990917238`; `Λ_109(1) = 300.03824…`,
`T_109 = 34.22753…`, `Λ/T = 8.765990917238`; and `5184·T_p³` is an integer there
(`93236184`, `207869976`).

In the Hecke identity `π·6Λ_p(1) = √3 Σ_{a,b<3p} Re λ(a+bω) Re 𝓔(z_ab)` this reads
`Σ Re λ · Re 𝓔 = 2√3π κ T_p = 54 Ω₁ · T_p` (`c_p = 54Ω₁ = 95.398…`; at `p = 73`: `6πΛ_73(1) = 4329.2098…`,
`= √3 · 2499.47…`, as in `rvz_cube_inst.py`).

## The gap

`5184·T_p³ ∈ ℤ` (T4). If `T_p ≠ 0` then `|T_p|³ ≥ 1/5184`, so

    |Λ_p(1)| ≥ θ := κ / 5184^{1/3} = 0.506499886…   (the same for every p).

Equivalently `|L(E_p, 1)| ≥ 0.6125/p` (`≈ 0.032` at `p = 19`, `≈ 1.4·10⁻³` at `p = 433`, the figures of
`rvz_scoping.md` T5(i)).

## The bound

`δ_p = δ = 1/20 ≤ θ/10 = 0.05065` for all eight primes. The certificates prove `|Re Λ_p(1)| ≤ 1/20`
(`lamU<p>_le`); numerically `Λ_p(1) ≈ 10⁻¹⁴` at all eight rank-2 primes, and the certified enclosures are
`±0.017` (`p = 19`) … `±0.030` (`p = 379, 397`), dominated by the tail bound from `|aₙ| ≤ 12n`.

Final argument (M2/M3 + T6): `6πΛ_p(1) = √3·c'·T_p` with `5184T_p³ ∈ ℤ`; `|Re Λ_p(1)| ≤ 1/20 < θ` forces
`T_p = 0`, hence `Λ_p(1) ≈ 0` and `LZero_of_LamPE`.

| p | head `M` | enclosure of `Re Λ_p(1)` |
|---|---|---|
| 19 | 200 | ±0.0170 |
| 37 | 450 | ±0.0091 |
| 127 | 1700 | ±0.0246 |
| 163 | 2250 | ±0.0245 |
| 271 | 3950 | ±0.0267 |
| 379 | 5700 | ±0.0298 |
| 397 | 6000 | ±0.0299 |
| 433 | 6650 | ±0.0264 |
