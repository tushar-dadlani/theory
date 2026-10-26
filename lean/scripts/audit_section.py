#!/usr/bin/env python3
"""Append a block of axiom guards to TDLean/Audit.lean, and import the modules.

    scripts/audit_section.py HEADLINES PREFIX TITLE [FILE]

HEADLINES has one line per module: `<Module> <name> <name> ...` (names as they appear
inside the module's namespace). PREFIX is the namespace above the modules, e.g.
`TDLean.Spectral`. Each module is imported by TDLean.lean and Audit.lean (after the last
existing import), and every headline gets a

    /-- info: '<name>' depends on axioms: [...] -/
    #guard_msgs (whitespace := lax) in
    #print axioms <name>

block whose expected text is what Lean prints *now* -- so this records the current axiom
footprint, and the build fails if a later change adds `sorryAx` (or any axiom) to it.
With `--flat`, all modules share the namespace PREFIX (headline `n` of any row is `PREFIX.n`).
With FILE (e.g. `SpectralWave18`), the guards go in a new module `TDLean/Audit/FILE.lean`
instead, imported by TDLean.lean right after `TDLean.Audit`. That leaves `TDLean/Audit.lean`
untouched, so it is not re-elaborated (thousands of guards) each time a section is added.
Run from `lean/`, after `lake build` of the modules.
"""
import pathlib
import re
import subprocess
import sys
import tempfile


def wrap(text: str, width: int = 100) -> list[str]:
    lines, cur = [], '/-- info:'
    for w in text.split(' '):
        if len(cur) + 1 + len(w) > width:
            lines.append(cur)
            cur = w
        else:
            cur += ' ' + w
    return lines + ([cur + ' -/'] if len(cur) + 3 <= width else [cur, '-/'])


def main() -> None:
    flat = '--flat' in sys.argv
    allow_choice = '--allow-choice' in sys.argv
    argv = [a for a in sys.argv if a not in ('--flat', '--allow-choice')]
    headlines, prefix, title = argv[1], argv[2], argv[3]
    file = argv[4] if len(argv) > 4 else None
    rows = [l.split() for l in open(headlines) if l.strip()]
    mods = [f'{prefix}.{r[0]}' for r in rows]
    # --flat: the modules share the namespace `prefix`, so names are `prefix.<name>`
    names = [f'{prefix}.{t}' if flat else f'{prefix}.{r[0]}.{t}' for r in rows for t in r[1:]]
    probe = ''.join(f'import {m}\n' for m in mods) + '\n' + \
        ''.join(f'#print axioms {n}\n' for n in names)
    with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False) as f:
        f.write(probe)
    out = subprocess.run(['lake', 'env', 'lean', f.name], capture_output=True, text=True)
    text = (out.stdout + out.stderr).strip()
    errors = [l for l in text.splitlines() if re.search(r':\d+:\d+: error|^error', l)]
    if out.returncode != 0 or errors:  # not a bare 'error' substring: names can contain it
        sys.exit('probe failed:\n' + '\n'.join(errors or text.splitlines()[-20:]))
    msgs = re.split(r"\n(?=')", text)
    assert len(msgs) == len(names), (len(msgs), len(names))
    tainted = [re.match(r"'(.+?)'", ' '.join(m.split())).group(1) for m in msgs if 'Classical.choice' in m]
    if tainted and not allow_choice:  # the constructive tree must stay choice-free; refuse to record it
        sys.exit('Classical.choice in: ' + ', '.join(tainted) + '  (pass --allow-choice to record anyway)')
    block = ['', f'/-! ### {title}', '', 'Whitespace-lax so the guards do not depend on line '
             'wrapping. -/', '']
    for m in msgs:
        flat = ' '.join(m.split())
        name = re.match(r"'(.+?)' (?:depends|does not depend)", flat).group(1)  # names may end in '
        doc = wrap(flat)
        if any(len(l) > 100 for l in doc) or len('#print axioms ' + name) > 100:
            block.append('set_option linter.style.longLine false in')
        block += doc + ['#guard_msgs (whitespace := lax) in', f'#print axioms {name}', '']
    imports = [f'-- {title}'] + [f'import {m}' for m in sorted(mods)]
    if file:
        p = pathlib.Path(f'TDLean/Audit/{file}.lean')
        assert not p.exists(), p
        p.parent.mkdir(exist_ok=True)
        head = [f'/-\n  TDLean.Audit.{file} -- axiom guards for: {title}.', '',
                '  Part of the roll-call in TDLean/Audit.lean (see its header); a separate',
                '  module so that adding it does not re-elaborate the existing guards.\n-/']
        p.write_text('\n'.join(head + [f'import {m}' for m in sorted(mods)] + block) + '\n')
        t = pathlib.Path('TDLean.lean')
        src = t.read_text()
        at = re.search(r'(?m)^import TDLean\.Audit\n', src).start()
        src = src[:at] + '\n'.join(imports) + '\n\n' + src[at:]
        src = src.rstrip('\n') + f'\nimport TDLean.Audit.{file}\n'
        t.write_text(src)
    else:
        for path, append in (('TDLean.lean', False), ('TDLean/Audit.lean', True)):
            p = pathlib.Path(path)
            src = p.read_text()
            audit = re.search(r'(?m)^import TDLean\.Audit\n', src)
            if audit:  # TDLean.lean imports the audit last, by convention
                at = audit.start()
                src = src[:at] + '\n'.join(imports) + '\n\n' + src[at:]
            else:
                last = [m.end() for m in re.finditer(r'(?m)^import .*\n', src)][-1]
                src = src[:last] + '\n'.join(imports) + '\n' + src[last:]
            if append:
                src += '\n'.join(block)
            p.write_text(src)
    print(f'{len(mods)} modules imported, {len(names)} guards added')


if __name__ == '__main__':
    main()
