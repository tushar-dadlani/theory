"""Sample human proteins and cache their AlphaFold structures.

Two stages:
  1. UniProt REST -> reviewed human accessions, length 100-500 (~11.6k available).
     Random sample of CANDIDATES with a fixed seed.
  2. AlphaFold DB API -> per-accession metadata (globalMetricValue = mean pLDDT, cifUrl).
     Stratify the candidates into quintiles by mean pLDDT and take an equal number from
     each, so the final set spans well-ordered and largely-disordered proteins. Without
     this the stratified test in analyze.py (E3) has nothing to bite on.

Only the finally-selected accessions have their CIF downloaded. Resumable: anything
already in data/ is skipped.

Note AFDB is at v6. URLs are read from the API response, never constructed.
"""

from __future__ import annotations

import csv
import json
import random
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).parent
DATA = HERE / "data"
CIF_DIR = DATA / "cif"
MANIFEST = DATA / "manifest.csv"

SEED = 20260724
N_CANDIDATES = 1000
N_FINAL = 500
N_STRATA = 5

UNIPROT_URL = "https://rest.uniprot.org/uniprotkb/search"
UNIPROT_QUERY = "organism_id:9606 AND reviewed:true AND length:[100 TO 500]"
AFDB_API = "https://alphafold.ebi.ac.uk/api/prediction/{acc}"

USER_AGENT = "td-theory-plddt-spectral/0.1 (research; contact tushardadlani@gmail.com)"
MAX_WORKERS = 8


def _get(url: str, retries: int = 4, timeout: int = 60) -> bytes:
    """GET with exponential backoff. Returns b'' on a persistent 404."""
    delay = 1.0
    for attempt in range(retries):
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(req, timeout=timeout) as r:
                return r.read()
        except urllib.error.HTTPError as e:
            if e.code == 404:
                return b""
            if e.code in (429, 500, 502, 503, 504) and attempt < retries - 1:
                time.sleep(delay)
                delay *= 2
                continue
            raise
        except (urllib.error.URLError, TimeoutError):
            if attempt < retries - 1:
                time.sleep(delay)
                delay *= 2
                continue
            raise
    return b""


def uniprot_pool() -> list[tuple[str, int]]:
    """All reviewed human accessions in the length band, via cursor pagination."""
    cache = DATA / "uniprot_pool.tsv"
    if cache.exists():
        with cache.open() as f:
            rows = [line.rstrip("\n").split("\t") for line in f if line.strip()]
        return [(a, int(n)) for a, n in rows]

    out: list[tuple[str, int]] = []
    url = (
        f"{UNIPROT_URL}?query={urllib.parse.quote(UNIPROT_QUERY)}"
        "&fields=accession,length&format=tsv&size=500"
    )
    while url:
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        with urllib.request.urlopen(req, timeout=60) as r:
            body = r.read().decode()
            link = r.headers.get("Link", "")
        for line in body.splitlines()[1:]:  # skip header
            if not line.strip():
                continue
            acc, length = line.split("\t")[:2]
            out.append((acc, int(length)))
        # UniProt paginates via a Link: <url>; rel="next" header
        url = ""
        if 'rel="next"' in link:
            url = link.split("<", 1)[1].split(">", 1)[0]
        print(f"  uniprot: {len(out)} accessions", file=sys.stderr)

    cache.parent.mkdir(parents=True, exist_ok=True)
    with cache.open("w") as f:
        for acc, n in out:
            f.write(f"{acc}\t{n}\n")
    return out


def afdb_meta(acc: str) -> dict | None:
    """Per-accession AFDB metadata. Cached as JSON so reruns are free."""
    cache = DATA / "meta" / f"{acc}.json"
    if cache.exists():
        try:
            return json.loads(cache.read_text())
        except json.JSONDecodeError:
            pass
    raw = _get(AFDB_API.format(acc=acc))
    if not raw:
        return None
    try:
        entries = json.loads(raw)
    except json.JSONDecodeError:
        return None
    if not entries:
        return None
    d = entries[0]
    meta = {
        "accession": acc,
        "cifUrl": d.get("cifUrl", ""),
        "plddtDocUrl": d.get("plddtDocUrl", ""),
        "globalMetricValue": d.get("globalMetricValue"),
        "uniprotEnd": d.get("uniprotEnd"),
        "latestVersion": d.get("latestVersion"),
    }
    cache.parent.mkdir(parents=True, exist_ok=True)
    cache.write_text(json.dumps(meta))
    return meta


def download_cif(meta: dict) -> Path | None:
    acc = meta["accession"]
    dest = CIF_DIR / f"{acc}.cif"
    if dest.exists() and dest.stat().st_size > 1000:
        return dest
    url = meta.get("cifUrl")
    if not url:
        return None
    raw = _get(url)
    if not raw:
        return None
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(raw)
    return dest


def main() -> int:
    DATA.mkdir(parents=True, exist_ok=True)

    print("stage 1: uniprot pool", file=sys.stderr)
    pool = uniprot_pool()
    print(f"  pool = {len(pool)} proteins", file=sys.stderr)

    rng = random.Random(SEED)
    candidates = rng.sample(pool, min(N_CANDIDATES, len(pool)))

    print(f"stage 2: afdb metadata for {len(candidates)} candidates", file=sys.stderr)
    with ThreadPoolExecutor(max_workers=MAX_WORKERS) as ex:
        metas = list(ex.map(lambda ap: afdb_meta(ap[0]), candidates))

    lengths = {acc: n for acc, n in candidates}
    good = [
        m for m in metas
        if m and m.get("cifUrl") and isinstance(m.get("globalMetricValue"), (int, float))
    ]
    print(f"  {len(good)} with structures", file=sys.stderr)
    if not good:
        print("no structures resolved; aborting", file=sys.stderr)
        return 1

    # Stratify by mean pLDDT into equal-count quintiles, take N_FINAL/N_STRATA from each.
    good.sort(key=lambda m: m["globalMetricValue"])
    per_stratum = N_FINAL // N_STRATA
    edges = [round(i * len(good) / N_STRATA) for i in range(N_STRATA + 1)]
    selected: list[dict] = []
    for s in range(N_STRATA):
        bucket = good[edges[s]:edges[s + 1]]
        take = rng.sample(bucket, min(per_stratum, len(bucket)))
        lo = bucket[0]["globalMetricValue"] if bucket else float("nan")
        hi = bucket[-1]["globalMetricValue"] if bucket else float("nan")
        print(
            f"  stratum {s}: mean-pLDDT {lo:.1f}-{hi:.1f}, "
            f"{len(bucket)} available, {len(take)} taken",
            file=sys.stderr,
        )
        selected.extend(take)

    print(f"stage 3: downloading {len(selected)} structures", file=sys.stderr)
    done = 0
    with ThreadPoolExecutor(max_workers=MAX_WORKERS) as ex:
        paths = []
        for p in ex.map(download_cif, selected):
            paths.append(p)
            done += 1
            if done % 50 == 0:
                print(f"  {done}/{len(selected)}", file=sys.stderr)

    rows = []
    for meta, path in zip(selected, paths):
        if path is None:
            continue
        rows.append({
            "accession": meta["accession"],
            "length": lengths.get(meta["accession"], meta.get("uniprotEnd") or ""),
            "mean_plddt": meta["globalMetricValue"],
            "af_version": meta.get("latestVersion", ""),
            "plddt_doc_url": meta.get("plddtDocUrl", ""),
            "cif": str(path.relative_to(HERE)),
        })

    with MANIFEST.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)

    print(f"done: {len(rows)} structures -> {MANIFEST}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
