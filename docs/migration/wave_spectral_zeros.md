# Spectral wave §3.14a: critical-line zeros

Ten files of `spectral-theory/` had no Lean declaration citing them via an `ORACLE:` line:

`FirstZero.v`, `FirstZeroT16.v`, `SecondZero.v`, `SecondZeroT22.v`, `ThirdZero.v`, `ThirdZeroT26.v`, `FourthZero.v`, `NineZeros.v`, `ZfunSigns.v`, `ZeroCountSandwich.v`.

They prove that Ξ has zeros on the critical line, from the first one in `10 < t < 16` up to nine. They also state both sides of the zero count in `|z| < 50`.

Each file now has a Lean module of the same name in `lean/TDLean/Spectral/`. The guards are in `lean/TDLean/Audit/SpectralZerosWave1.lean`. The transfer to mathlib's `riemannZeta` is in `lean/TDLean/Audit/SpectralZerosMathlib.lean`. The ledger entry is `lean/LEDGER.md` §3.14a.

## What was already there

Most of the work had already been done under other names. All of the following were in Lean and kernel-checked (`decide +kernel`, no `native_decide`):
- every sign the Coq files need: `Ξ(10) > 0`, `Ξ(16) < 0`, `Ξ(22) > 0`, `Ξ(26) < 0`, `Ξ(31.5) > 0`, and the five `MoreZeros` signs at 35, 39, 42, 45 and 49;
- the intermediate-value machinery (`ZeroCounting`);
- the collapse capstone (`CritLineZeroCollapse`);
- even a count of nine zeros of ζ in `(0, 49)` (`MoreZeros.nine_le_encard_zeros`).

None of it cited these ten files. The wave adds the Coq-named statements, and in a few places the Coq proof route.

## Verdicts

| Coq file | Coq results | Verdict | Lean |
|---|---|---|---|
| `FirstZeroT16.v` | `pos768`, `h16`, `msum16_b`, `xir_16_neg` | 3 confirmed. `msum16_b` is confirmed **conditionally** on the pending `chk16`. | `FirstZeroT16.*`. The sign `xir_16_neg` is unconditional, by an independent 129-node certificate. The Coq route under the `chk16` hypothesis is `xir_16_neg_of_chk16`. |
| `SecondZeroT22.v` | `pos512`, `h22`, `ssum22_b`, `xir_22_pos` | 4 confirmed, unconditional | `SecondZeroT22.*`. `ssum22_b` comes from the independent certificate `SecondZeroChk22.ssum22_le`, because Coq's `chk22` is still pending. `xir_22_pos` re-runs the Coq proof. |
| `ThirdZeroT26.v` | `pos1024`, `h26`, `ssum26_b`, `xir_26_neg` | 4 confirmed, unconditional | `ThirdZeroT26.*`, the same pattern via `ThirdZeroChk26.ssum26_ge` |
| `FirstZero.v` | `first_zero_exists` | confirmed, strengthened | `FirstZero.first_zero_exists`, plus `first_zero_exists_zeta` and `crit_zero_payload` |
| `SecondZero.v` | `second_zero_exists`, `two_distinct_zeros_exist` | confirmed, strengthened | `SecondZero.*`, plus `second_zero_exists_zeta` |
| `ThirdZero.v` | `third_zero_exists`, `three_distinct_zeros_exist` | confirmed, strengthened | `ThirdZero.*`, plus `third_zero_exists_zeta` |
| `FourthZero.v` | `chk315`, `xir_315_pos`, `fourth_zero_exists`, `four_distinct_zeros_exist` | 4 confirmed | `FourthZero.*`. `chk315` is now **kernel-checked**, the Coq statement verbatim. Its first 50 ζ terms reuse `MoreZeros.sum63h_50`. Two new 10-term blocks and a 400-term θ enclosure complete it. |
| `NineZeros.v` | `sq`, `sq_mono`, `sq_alt`, `eight_zeros_in_gaps`, `ninth_zero_in_10_16`, `nine_zeros` | confirmed, strengthened | `NineZeros.*`, plus `nine_le_encard_zeros_10_49` (a `Set.encard` count) |
| `ZfunSigns.v` | `Zfun_10_neg`, `Zfun_16_pos`, `Zfun_22_neg`, `Zfun_26_pos`, `Zfun_alternates` | 5 confirmed. They duplicate unnamed `XirSignZ` lemmas. | `ZfunSigns.*`, plus `Zfun_zero_10_16` |
| `ZeroCountSandwich.v` | `spec_to_zero`, `crit_inj`, `Re_crit`, `Cmod_crit_lt50`, `zero_count_sandwich` | 5 confirmed, strengthened; one prose correction | `ZeroCountSandwich.*`, plus `zero_count_sandwich_18` and `Bxi_50_le` |

Nothing was refuted, and no Coq axiom, `Admitted` or `Hypothesis` occurs in these files. Two items are not proved unconditionally in Lean, both for cost only:
- `chk16`, which the conditional `msum16_b` depends on;
- `chk22`/`chk26`, the Coq vm_compute runs. These are not in these ten files, and their conclusions are proved by other certificates.

## Which object the zeros are zeros of

The Coq ledger warns that Coq's `XiC` is tied to ζ only on the real ray `s > 1` (`ZetaXiLink.v`). That warning does **not** carry over to these Lean zeros:
- `RiemannXiEntire.XiC_eq_xi : XiC = TDLean.FE.xi`. This is Riemann's `ξ(s) = s(s−1)/2 · Λ(s)`, with `Λ` the Mellin-defined completed zeta.
- `ξ(½ + it) = 0` gives `ζ(½ + it) = 0` for the from-scratch `ζ = TDLean.Zeta.zetaCont` (`SecondZeroChk22.zetaCont_zero_of_xir`).
- `zetaCont` agrees with mathlib's `riemannZeta` on `Re s > 0`, `s ≠ 1` (`Audit.BridgeMathlibRH.zetaCont_eq_riemannZeta`).

So `Audit.SpectralZerosMathlib.riemannZeta_first_zero` and `riemannZeta_nine_le_encard` state the zeros for mathlib's ζ itself.

The ledger line "no nontrivial zero is exhibited anywhere in this development" (§3.1d) was stale before this wave: `XirSignChange.zetaCont_zero_14_15` predates it. It is now corrected.

## Prose findings

- `NineZeros.v` says "the tenth zero in (10,16)". There are ten sample points and nine zeros.
- `ZeroCountSandwich.v` says "Bxi 50 ~ 731". That is an unproved estimate; Lean proves `Bxi 50 ≤ 11482`.
- `ZeroCountSandwich.v` says the disc `|z| < 50` holds "18" zeros. It holds 20: the ordinates below 50 are 14.13, 21.02, 25.01, 30.42, 32.94, 37.59, 40.92, 43.33, 48.01 and 49.77, each with its mirror. This is a numerical fact and is not formalised. The certified list reaches 18 (the nine zeros and their mirrors, `zero_count_sandwich_18`), because the last sign point is 49 < 49.77.
- "RH up to height T" would be the equality `N₀(T) = N(T)`. The sandwich proves neither side equal to the other. Nothing here bears on RH.

## Axiom tier

All headlines are at **L1**, `[propext, Classical.choice, Quot.sound]`, like the neighbouring Spectral modules (`MoreZeros`, `ThirdZeroChk26`, `CritLineZeroCollapse`).
