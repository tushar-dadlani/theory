#!/usr/bin/env python3
"""Re-record the expected axioms in existing `#guard_msgs` axiom guards.

    scripts/refresh_guards.py TDLean/Audit/<File>.lean [...]

`audit_section.py` writes guards once. When a proof is changed to need FEWER axioms (e.g. a
`Classical.choice` removed), its guard no longer matches and the build fails, by design. This
script re-probes `#print axioms` for every guarded name in the given files (using each file's own
imports) and rewrites the `/-- info: ... -/` blocks whose axioms changed (as whitespace-lax guards;
unchanged guards, strict or lax, are left byte for byte), printing every change so it can be reviewed:
a guard that GAINS an axiom is reported as such and should be investigated, not accepted.
Run from `lean/` after building the modules.
"""
import pathlib, re, subprocess, sys, tempfile

sys.path.insert(0, str(pathlib.Path(__file__).parent))
from audit_section import wrap  # noqa: E402

GUARD = re.compile(
    r'(?P<info>/-- info: (?:(?!-/).)*?-/)\n(?P<opt>(?:set_option linter\.style\.longLine false in\n)?)'
    r'#guard_msgs(?P<lax> \(whitespace := lax\))? in\n#print axioms (?P<name>\S+)', re.S)


def axioms_of(text: str) -> set[str]:
    m = re.search(r'depends on axioms: \[([^\]]*)\]', ' '.join(text.split()))
    return {a.strip() for a in m.group(1).split(',')} if m else set()


def refresh(path: pathlib.Path) -> None:
    src = path.read_text()
    imports = re.findall(r'^import \S+$', src, re.M)
    names = [m.group('name') for m in GUARD.finditer(src)]
    probe = '\n'.join(imports) + '\n\n' + ''.join(f'#print axioms {n}\n' for n in names)
    with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False) as f:
        f.write(probe)
    out = subprocess.run(['lake', 'env', 'lean', f.name], capture_output=True, text=True)
    text = (out.stdout + out.stderr).strip()
    if out.returncode != 0:
        sys.exit(f'probe failed for {path}:\n{text[-2000:]}')
    msgs = re.split(r"\n(?=')", text)
    assert len(msgs) == len(names), (path, len(msgs), len(names))
    new = {}
    for m in msgs:
        flat = ' '.join(m.split())
        name = re.match(r"'(.+?)' (?:depends|does not depend)", flat).group(1)
        new[name] = flat

    def sub(mt):
        name, old = mt.group('name'), mt.group('info')
        flat = new[name]
        before, after = axioms_of(old), axioms_of(flat)
        if before == after:
            return mt.group(0)  # unchanged: keep the guard byte for byte (strict ones included)
        tag = 'GAINED' if after - before else 'dropped'
        print(f'  {tag:7} {name}: {sorted(before)} -> {sorted(after)}')
        doc = wrap(flat)
        opt = 'set_option linter.style.longLine false in\n' if (
            any(len(l) > 100 for l in doc) or len('#print axioms ' + name) > 100) else ''
        return '\n'.join(doc) + '\n' + opt + f'#guard_msgs (whitespace := lax) in\n#print axioms {name}'

    path.write_text(GUARD.sub(sub, src))
    print(f'{path}: {len(names)} guards re-recorded')


if __name__ == '__main__':
    for p in sys.argv[1:]:
        refresh(pathlib.Path(p))
