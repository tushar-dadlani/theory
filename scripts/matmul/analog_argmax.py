#!/usr/bin/env python3
"""
analog_argmax.py -- the output head as an ANALOG circuit: crossbar + ADC or winner-take-all.

The digital streaming experiment (stream_argmax.py) hit a sqrt(d) wall: a GUARANTEED
interval must assume unread bits align with x, so its width grows like Σ|x_j| while logit
gaps grow like ‖x‖. Analog error is not adversarial -- device noise is random and adds
in quadrature -- so the prediction is: with independent noise and proper gain staging,
the argmax error rate does NOT degrade with width d. Correlated effects (IR drop) can
break that, and are modelled separately.

This is a TOY model. Every parameter is explicit, in units stated below; none is
calibrated to a real device. Standard library only.

    python3 analog_argmax.py selftest
    python3 analog_argmax.py run   [--V 512] [--d 1024] [--margin 2] [noise options]
    python3 analog_argmax.py sweep --param d --values 64 256 1024 4096 [options]

Signal chain for logit i (one "chip" = one draw of the static errors):

    y_i = rowgain_i · Σ_j (w_ij + p_ij) · a_ij · x_j      crossbar (Ohm + Kirchhoff)
          + r_i                                          read noise, fresh per query
          + o_i                                          output noise, fresh per query
    then clip to ±rail, then readout.

  p_ij ~ N(0, (σ_prog · w_max)²)      static programming error, per device
  r_i  ~ N(0, (σ_read · w_max · ‖x‖)²) per-device read noise summed over the row (exact)
  o_i  ~ N(0, (σ_out · rail)²)        amplifier / integrator noise
  a_ij = 1 − β · (j/d) · (d/256)      IR drop: attenuation along the row wire, growing
                                       with array width (β = --irdrop; 0 = off)
  rowgain_i ~ 1 + N(0, σ_gain²)       static per-row gain mismatch
  rail = headroom · std_i(ideal logits)   ideal gain staging: the output range tracks the
                                       logit spread, so rails/ADC steps don't depend on d

Readouts:
  adc : each y_i quantised by a b-bit ADC over [−rail, rail], then digital argmax.
        Bits out per query: V·b.
  wta : analog winner-take-all with static input offsets ~ N(0, (σ_wta · rail)²).
        Bits out per query: ceil(log2 V).

Queries: x ~ N(0, I); `--margin m` adds c·w_t/‖w_t‖ to x for a random target row t,
raising its logit by m logit standard deviations (nominal).
Metrics: error rate (chosen ≠ exact argmax of the ideal W x), mean and max regret
(best logit − chosen logit, in logit stds), saturation rate.
"""
from __future__ import annotations

import argparse
import math
import random
import statistics
import sys
from dataclasses import dataclass, replace


@dataclass
class Params:
    V: int = 512
    d: int = 1024
    margin: float = 2.0
    sigma_prog: float = 0.02
    sigma_read: float = 0.02
    sigma_out: float = 0.01
    sigma_gain: float = 0.0
    irdrop: float = 0.0
    headroom: float = 4.0
    readout: str = "adc"
    adc_bits: int = 6
    sigma_wta: float = 0.01
    chips: int = 3
    queries: int = 60
    seed: int = 0


def make_chip(p: Params, rng: random.Random):
    W = [[rng.gauss(0, 1) for _ in range(p.d)] for _ in range(p.V)]
    w_max = max(abs(v) for r in W for v in r)
    att = [1 - p.irdrop * (j / p.d) * (p.d / 256) for j in range(p.d)]
    G = []
    for r in W:
        g = 1 + rng.gauss(0, p.sigma_gain) if p.sigma_gain else 1.0
        G.append([g * (w + rng.gauss(0, p.sigma_prog * w_max)) * a
                  for w, a in zip(r, att)] if (p.sigma_prog or p.irdrop or p.sigma_gain)
                 else list(r))
    wta_off = [rng.gauss(0, 1) for _ in range(p.V)]          # scaled by σ_wta·rail later
    norms = [math.sqrt(sum(v * v for v in r)) for r in W]
    return W, G, w_max, wta_off, norms


def dot(a, b):
    return math.fsum(map(float.__mul__, a, b))


def make_query(p: Params, chip, rng: random.Random):
    """x ~ N(0, I), plus c·w_t/‖w_t‖ raising logit t by `margin` logit stds (≈ ‖x‖)."""
    W, _, _, _, norms = chip
    x = [rng.gauss(0, 1) for _ in range(p.d)]
    t = rng.randrange(p.V)
    if p.margin:
        nx = math.sqrt(sum(v * v for v in x))
        c = p.margin * nx / norms[t]                        # logit_t rises by c·‖w_t‖ = m·‖x‖
        x = [v + c * w / norms[t] for v, w in zip(x, W[t])]
    return x, t


def query(p: Params, chip, rng: random.Random):
    W, G, w_max, wta_off, norms = chip
    x, _ = make_query(p, chip, rng)
    ideal = [dot(r, x) for r in W]
    std = statistics.pstdev(ideal)
    rail = p.headroom * std
    nx = math.sqrt(sum(v * v for v in x))
    y, sat = [], 0
    for i in range(p.V):
        v = dot(G[i], x)
        v += rng.gauss(0, p.sigma_read * w_max * nx) if p.sigma_read else 0.0
        v += rng.gauss(0, p.sigma_out * rail) if p.sigma_out else 0.0
        if abs(v) > rail:
            sat += 1
            v = math.copysign(rail, v)
        y.append(v)
    if p.readout == "adc":
        step = 2 * rail / (2 ** p.adc_bits)
        codes = [min(2 ** p.adc_bits - 1, int((v + rail) / step)) for v in y]
        top = max(codes)
        cands = [i for i, c in enumerate(codes) if c == top]
        chosen = rng.choice(cands)                          # ties in the code: unbiased pick
        bits_out = p.V * p.adc_bits
    else:
        chosen = max(range(p.V), key=lambda i: y[i] + p.sigma_wta * rail * wta_off[i])
        bits_out = math.ceil(math.log2(p.V))
    best = max(range(p.V), key=ideal.__getitem__)
    regret = (ideal[best] - ideal[chosen]) / std
    return chosen != best, regret, sat / p.V, bits_out


def measure(p: Params) -> dict:
    rng = random.Random(p.seed)
    errs, regrets, sats = [], [], []
    bits = 0
    for _ in range(p.chips):
        chip = make_chip(p, rng)
        for _ in range(p.queries):
            e, r, s, bits = query(p, chip, rng)
            errs.append(e); regrets.append(r); sats.append(s)
    n = len(errs)
    k = sum(errs)
    # Wilson 95% interval for the error rate.
    z = 1.96
    centre = (k + z * z / 2) / (n + z * z)
    half = z * math.sqrt(k * (n - k) / n + z * z / 4) / (n + z * z)
    return {"n": n, "err": k / n, "err_lo": max(0.0, centre - half), "err_hi": centre + half,
            "regret_mean": statistics.mean(regrets), "regret_max": max(regrets),
            "sat": statistics.mean(sats), "bits_out": bits}


# ── Self-test ───────────────────────────────────────────────────────────────────

def selftest() -> int:
    fails = 0
    # Noise off, fine ADC, ample headroom: the analog argmax must be exact.
    p = Params(V=64, d=64, margin=1.0, sigma_prog=0, sigma_read=0, sigma_out=0,
               adc_bits=24, headroom=50, chips=2, queries=40)
    r = measure(p)
    if r["err"] != 0 or r["sat"] != 0:
        fails += 1; print("FAIL noiseless adc", r)
    r = measure(replace(p, readout="wta", sigma_wta=0))
    if r["err"] != 0:
        fails += 1; print("FAIL noiseless wta", r)
    # Huge noise: the error rate must be high (the model actually injects noise).
    r = measure(replace(p, sigma_read=5.0, margin=0.0))
    if r["err"] < 0.5:
        fails += 1; print("FAIL noisy should err", r)
    # Regret is never negative (chosen logit can't beat the true best).
    if measure(replace(p, sigma_read=0.1))["regret_mean"] < 0:
        fails += 1; print("FAIL regret sign")
    # The planted margin is in logit stds at EVERY width (a sqrt(d) bug lived here once).
    for d in (64, 1024):
        q = Params(V=128, d=d, margin=3.0)
        rng = random.Random(3)
        chip = make_chip(replace(q, sigma_prog=0), rng)
        boosts = []
        for _ in range(30):
            state = rng.getstate()
            x0, t0 = make_query(replace(q, margin=0), chip, rng)
            rng.setstate(state)
            x, t = make_query(q, chip, rng)
            assert t == t0
            std0 = statistics.pstdev([dot(r, x0) for r in chip[0]])
            boosts.append((dot(chip[0][t], x) - dot(chip[0][t], x0)) / std0)
        m = statistics.mean(boosts)
        if not 2.5 < m < 3.5:
            fails += 1; print(f"FAIL planted margin at d={d}: {m:.2f} stds, want 3")
    print("selftest:", "OK" if fails == 0 else f"{fails} failure(s)")
    return 1 if fails else 0


# ── CLI ─────────────────────────────────────────────────────────────────────────

FIELDS = {f: t for f, t in Params.__annotations__.items()}


def add_params(ap):
    d = Params()
    for f in Params.__dataclass_fields__:
        default = getattr(d, f)
        kind = {"int": int, "float": float, "str": str}[FIELDS[f]]
        ap.add_argument("--" + f.replace("_", "-"), type=kind, default=default,
                        **({"choices": ["adc", "wta"]} if f == "readout" else {}))


def row(label, r):
    return (f"{label:>14} {100 * r['err']:6.1f}% [{100 * r['err_lo']:5.1f},{100 * r['err_hi']:5.1f}] "
            f"{r['regret_mean']:8.3f} {r['regret_max']:7.3f} {100 * r['sat']:6.2f}% "
            f"{r['bits_out']:7d}")


HEADER = (f"{'':>14} {'error':>7} {'95% CI':>13} {'regret':>8} {'max':>7} {'sat':>7} "
          f"{'bits out':>7}")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("selftest")
    add_params(sub.add_parser("run"))
    sp = sub.add_parser("sweep")
    add_params(sp)
    sp.add_argument("--param", required=True)
    sp.add_argument("--values", nargs="+", required=True)
    args = ap.parse_args()
    if args.cmd == "selftest":
        return selftest()
    p = Params(**{f: getattr(args, f) for f in Params.__dataclass_fields__})
    print(" ".join(f"{k}={v}" for k, v in vars(p).items()))
    print(HEADER)
    if args.cmd == "run":
        print(row("", measure(p)))
        return 0
    kind = {"int": int, "float": float, "str": str}[FIELDS[args.param]]
    for v in args.values:
        print(row(f"{args.param}={v}", measure(replace(p, **{args.param: kind(v)}))))
    return 0


if __name__ == "__main__":
    sys.exit(main())
