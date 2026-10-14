"""The Gershgorin spectral model from td-theory/biology/, in executable form.

Mirrors these Coq definitions:

  bio_spectral_axioms.v
    Definition stability (h_i R_i : Z) : Z := h_i - R_i.
    Definition is_ordered (h_i R_i : Z) : Prop := h_i > R_i.

  bio_dirac_proofs.v, Section ProteinSpectralGap
    Definition protein_D (n i j : nat) : Rat :=
      if Nat.eqb i j then hydrophobicity i
      else if (Nat.eqb (S i) j || Nat.eqb i (S j))%bool then peptide_coupling
           else rat_zero.

KD_MILLI below is the table that becomes `Definition kd_milli : AminoAcid -> Z` in Coq
(roadmap T0.2), replacing `Axiom PhysicochemicalObservable`. Keep the two in sync.

Units are milli-units (KD x 1000), matching the Coq axiom bounds h_i in [-4500, 4500].
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

import numpy as np

# Kyte-Doolittle hydropathy, x1000. Ile +4.5 ... Arg -4.5.
KD_MILLI: dict[str, int] = {
    "ILE": 4500, "VAL": 4200, "LEU": 3800, "PHE": 2800, "CYS": 2500,
    "MET": 1900, "ALA": 1800, "GLY": -400, "THR": -700, "SER": -800,
    "TRP": -900, "TYR": -1300, "PRO": -1600, "HIS": -3200,
    "GLU": -3500, "GLN": -3500, "ASP": -3500, "ASN": -3500,
    "LYS": -3900, "ARG": -4500,
}

CONTACT_CUTOFF_A = 8.0   # CB-CB, the standard contact definition
KD_WINDOW = 3            # +/- 3 residues, standard KD smoothing
DEFAULT_COUPLING = 100   # milli-units; Coq's DiracOperator axiom implies c in ~[50, 140]


@dataclass
class Protein:
    accession: str
    resnames: list[str]      # 3-letter, length n
    plddt: np.ndarray        # (n,) per-residue, from CIF B-factor column
    cb: np.ndarray           # (n, 3) CB coords (CA for Gly / missing CB)

    @property
    def n(self) -> int:
        return len(self.resnames)


def parse_cif(path: Path, accession: str) -> Protein | None:
    """Extract per-residue pLDDT and CB coordinates from an AlphaFold mmCIF.

    AlphaFold writes pLDDT into the B-factor column, constant across a residue's atoms.
    Glycine has no CB, so CA stands in.
    """
    from Bio.PDB.MMCIF2Dict import MMCIF2Dict

    try:
        d = MMCIF2Dict(str(path))
    except Exception:
        return None

    try:
        atoms = d["_atom_site.label_atom_id"]
        comps = d["_atom_site.label_comp_id"]
        seqs = d["_atom_site.label_seq_id"]
        xs = d["_atom_site.Cartn_x"]
        ys = d["_atom_site.Cartn_y"]
        zs = d["_atom_site.Cartn_z"]
        bs = d["_atom_site.B_iso_or_equiv"]
    except KeyError:
        return None

    ca: dict[int, tuple[str, np.ndarray, float]] = {}
    cb: dict[int, np.ndarray] = {}

    for atom, comp, seq, x, y, z, b in zip(atoms, comps, seqs, xs, ys, zs, bs):
        try:
            i = int(seq)
        except (ValueError, TypeError):
            continue
        pos = np.array([float(x), float(y), float(z)])
        if atom == "CA":
            ca[i] = (comp, pos, float(b))
        elif atom == "CB":
            cb[i] = pos

    if not ca:
        return None

    order = sorted(ca)
    resnames = [ca[i][0] for i in order]
    plddt = np.array([ca[i][2] for i in order], dtype=float)
    coords = np.array([cb.get(i, ca[i][1]) for i in order], dtype=float)

    # Drop non-standard residues rather than guessing a hydropathy for them.
    keep = [k for k, r in enumerate(resnames) if r in KD_MILLI]
    if len(keep) < 30:
        return None
    if len(keep) != len(resnames):
        resnames = [resnames[k] for k in keep]
        plddt = plddt[keep]
        coords = coords[keep]

    return Protein(accession=accession, resnames=resnames, plddt=plddt, cb=coords)


def hydropathy(p: Protein, window: int = KD_WINDOW) -> np.ndarray:
    """Windowed Kyte-Doolittle profile, milli-units. This is the matrix diagonal."""
    raw = np.array([KD_MILLI[r] for r in p.resnames], dtype=float)
    if window <= 0:
        return raw
    n = len(raw)
    out = np.empty(n)
    for i in range(n):
        lo, hi = max(0, i - window), min(n, i + window + 1)
        out[i] = raw[lo:hi].mean()
    return out


def contact_map(p: Protein, cutoff: float = CONTACT_CUTOFF_A) -> np.ndarray:
    """Boolean CB-CB contact map, zero diagonal, symmetric."""
    delta = p.cb[:, None, :] - p.cb[None, :, :]
    dist = np.sqrt((delta ** 2).sum(-1))
    contacts = dist < cutoff
    np.fill_diagonal(contacts, False)
    return contacts


def gersh_radius(p: Protein, variant: str, coupling: float = DEFAULT_COUPLING) -> np.ndarray:
    """R_i = sum_{j != i} |D[i][j]|.

    Both variants use a constant coupling magnitude, so R_i reduces to
    `coupling * (number of off-diagonal partners of i)`:

      tridiag : partners = sequence neighbours only -> 2 interior, 1 at each terminus.
                This is `protein_D` as written in bio_dirac_proofs.v.
      contact : partners = all residues within 8A (CB-CB) -> the coordination number.
    """
    n = p.n
    if variant == "tridiag":
        deg = np.full(n, 2.0)
        deg[0] = 1.0
        deg[-1] = 1.0
    elif variant == "contact":
        deg = contact_map(p).sum(axis=1).astype(float)
    else:
        raise ValueError(f"unknown variant: {variant!r}")
    return coupling * deg


def stability(
    p: Protein,
    variant: str,
    coupling: float = DEFAULT_COUPLING,
    sign: int = -1,
) -> np.ndarray:
    """stability_i = h_i + sign * R_i.

    sign = -1 is the Coq definition (`stability h_i R_i := h_i - R_i`), the Gershgorin
    disc's left edge. sign = +1 is the repaired variant tested after E2 showed the
    coupling term enters with the wrong sign relative to pLDDT.
    """
    return hydropathy(p) + sign * gersh_radius(p, variant, coupling)


def terminus_distance(p: Protein) -> np.ndarray:
    """Baseline: residues nearer a terminus have lower pLDDT."""
    idx = np.arange(p.n)
    return np.minimum(idx, p.n - 1 - idx).astype(float)
