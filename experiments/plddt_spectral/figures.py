"""Figures for out/report.md. Run after analyze.py."""

from __future__ import annotations

import csv
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

from spectral import contact_map, hydropathy, parse_cif  # noqa: E402

HERE = Path(__file__).parent
OUT = HERE / "out"

NAMES = ["kd_baseline", "tridiag", "contact", "contact_flip", "terminus", "coordination"]
LABELS = {
    "kd_baseline": "KD alone\n(baseline)",
    "tridiag": "(a) tridiag\n= Coq protein_D",
    "contact": "(b) contact\nh - R",
    "contact_flip": "(b') contact\nh + R",
    "terminus": "terminus dist\n(baseline)",
    "coordination": "coordination\nalone",
}


def load():
    res = json.loads((OUT / "results.json").read_text())
    with (OUT / "per_protein.csv").open() as f:
        rows = list(csv.DictReader(f))
    return res, rows


def fig_distributions(rows):
    fig, axes = plt.subplots(1, 2, figsize=(13, 5), sharey=True)
    for ax, prefix, title in [
        (axes[0], "rho_", "All residues"),
        (axes[1], "srho_", "Within folded domains only\n(contiguous pLDDT > 70, len >= 30)"),
    ]:
        data = []
        for k in NAMES:
            v = [float(r[prefix + k]) for r in rows
                 if r[prefix + k] and np.isfinite(float(r[prefix + k]))]
            data.append(v)
        bp = ax.boxplot(data, tick_labels=[LABELS[k] for k in NAMES],
                        showfliers=False, patch_artist=True, medianprops=dict(color="black"))
        colors = ["#bbbbbb", "#4C78A8", "#E45756", "#54A24B", "#bbbbbb", "#F58518"]
        for patch, c in zip(bp["boxes"], colors):
            patch.set_facecolor(c)
            patch.set_alpha(0.75)
        ax.axhline(0, color="k", lw=0.8, ls="--")
        ax.set_title(title)
        ax.tick_params(axis="x", labelsize=8)
        ax.grid(axis="y", alpha=0.3)
    axes[0].set_ylabel("per-protein Spearman rho vs pLDDT")
    fig.suptitle("Per-residue predictors of AlphaFold pLDDT (500 human proteins)",
                 fontsize=12)
    fig.tight_layout()
    fig.savefig(OUT / "fig1_distributions.png", dpi=150)
    plt.close(fig)


def fig_sweep(res):
    sweep = res["coupling_sweep_contact"]
    c = [s["coupling"] for s in sweep]
    minus = [s["minus"]["median"] for s in sweep]
    plus = [s["plus"]["median"] for s in sweep]
    coord = res["unstratified"]["coordination"]["median"]

    fig, ax = plt.subplots(figsize=(7.5, 5))
    ax.plot(c, minus, "o-", color="#E45756", label="h - R  (Coq definition)")
    ax.plot(c, plus, "o-", color="#54A24B", label="h + R  (sign flipped)")
    ax.axhline(coord, color="#F58518", ls=":", label=f"coordination alone ({coord:.3f})")
    ax.axhline(0, color="k", lw=0.8, ls="--")
    ax.set_xscale("symlog", linthresh=25)
    ax.set_xlim(left=-3)
    ax.set_xlabel("coupling constant c (milli-units)")
    ax.set_ylabel("median per-protein Spearman rho")
    ax.set_title("The Coq sign convention is optimised by deleting the coupling term")
    ax.annotate("c = 0: no spectral term at all\n(pure Kyte-Doolittle)",
                xy=(0, minus[0]), xytext=(60, 0.45), fontsize=8,
                arrowprops=dict(arrowstyle="->", lw=0.8))
    ax.legend(fontsize=9)
    ax.grid(alpha=0.3)
    fig.tight_layout()
    fig.savefig(OUT / "fig2_coupling_sweep.png", dpi=150)
    plt.close(fig)


def fig_paired(rows):
    a = np.array([float(r["rho_tridiag"]) for r in rows])
    b = np.array([float(r["rho_contact"]) for r in rows])
    ok = np.isfinite(a) & np.isfinite(b)
    a, b = a[ok], b[ok]

    fig, ax = plt.subplots(figsize=(6, 6))
    ax.scatter(a, b, s=12, alpha=0.5, color="#4C78A8", edgecolors="none")
    lim = [min(a.min(), b.min()) - 0.05, max(a.max(), b.max()) + 0.05]
    ax.plot(lim, lim, "k--", lw=1, label="equal")
    ax.set_xlim(lim)
    ax.set_ylim(lim)
    ax.set_xlabel("rho, variant (a) tridiagonal")
    ax.set_ylabel("rho, variant (b) contact-derived")
    ax.set_title(f"Adding real contacts makes it worse\nin {(b < a).sum()}/{len(a)} proteins")
    ax.legend()
    ax.grid(alpha=0.3)
    fig.tight_layout()
    fig.savefig(OUT / "fig3_paired.png", dpi=150)
    plt.close(fig)


def fig_example():
    """A well-folded protein: pLDDT tracks coordination, not hydrophobicity."""
    with (HERE / "data" / "manifest.csv").open() as f:
        rows = list(csv.DictReader(f))
    rows.sort(key=lambda r: -float(r["mean_plddt"]))
    row = rows[2]
    p = parse_cif(HERE / row["cif"], row["accession"])

    def z(x):
        return (x - np.mean(x)) / np.std(x)

    coord = contact_map(p).sum(axis=1).astype(float)
    fig, ax = plt.subplots(figsize=(11, 4.5))
    idx = np.arange(p.n)
    ax.plot(idx, z(p.plddt), color="black", lw=1.8, label="pLDDT")
    ax.plot(idx, z(coord), color="#F58518", lw=1.2, alpha=0.9, label="coordination number")
    ax.plot(idx, z(hydropathy(p)), color="#4C78A8", lw=1.0, alpha=0.7,
            label="windowed Kyte-Doolittle")
    ax.set_xlabel("residue index")
    ax.set_ylabel("z-score")
    ax.set_title(f"{p.accession} (mean pLDDT {float(row['mean_plddt']):.1f})")
    ax.legend(fontsize=9, ncol=3)
    ax.grid(alpha=0.3)
    fig.tight_layout()
    fig.savefig(OUT / "fig4_example.png", dpi=150)
    plt.close(fig)


def main() -> int:
    res, rows = load()
    fig_distributions(rows)
    fig_sweep(res)
    fig_paired(rows)
    fig_example()
    print("wrote 4 figures to", OUT)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
