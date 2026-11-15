#!/usr/bin/env python3
"""proofdb.py: queries on the proof database (see scripts/proofdb/README.md). Run from lean/.

  python3 scripts/proofdb/proofdb.py DB summary
  python3 scripts/proofdb/proofdb.py DB axioms NAME            # axiom set of a declaration (suffix match)
  python3 scripts/proofdb/proofdb.py DB uses NAME [DEPTH]      # what it depends on (TDLean only)
  python3 scripts/proofdb/proofdb.py DB usedby NAME [DEPTH]    # what depends on it (TDLean only)
  python3 scripts/proofdb/proofdb.py DB guards                 # agreement with the kernel's axiom messages
  python3 scripts/proofdb/proofdb.py DB dupes [TOWER]          # theorems with the same statement hash
  python3 scripts/proofdb/proofdb.py DB unreachable            # tower modules nothing cited depends on
  python3 scripts/proofdb/proofdb.py DB diff OLDDB             # cited theorems whose tree hash changed

The database is derived from the compiled files and is never a source of trust: the Lean kernel is.
"""
import sqlite3, sys
from collections import deque

TOWERS = ('Constructive', 'PureReal', 'Factor')


def one(db, name):
    r = db.execute('SELECT id, name FROM decls WHERE name = ?', (name,)).fetchone()
    if r:
        return r
    rows = db.execute("SELECT id, name FROM decls WHERE name LIKE ? AND name LIKE 'TDLean.%' LIMIT 6",
                      ('%.' + name,)).fetchall()
    if len(rows) == 1:
        return rows[0]
    if not rows:
        sys.exit(f'no declaration named {name}')
    sys.exit('ambiguous: ' + ', '.join(r[1] for r in rows))


def walk(db, start, depth, direction):
    col, other = ('src', 'dst') if direction == 'uses' else ('dst', 'src')
    seen = {start: 0}
    q = deque([start])
    while q:
        v = q.popleft()
        if seen[v] >= depth:
            continue
        for (w,) in db.execute(f'SELECT {other} FROM edges WHERE {col} = ?', (v,)):
            if w not in seen:
                seen[w] = seen[v] + 1
                q.append(w)
    return seen


def main():
    db = sqlite3.connect(sys.argv[1])
    cmd = sys.argv[2]
    if cmd == 'summary':
        for k, v in db.execute('SELECT key, value FROM meta'):
            print(f'{k:16} {v}')
        print('\ndeclarations by tower and axiom set (towers only):')
        for t, ax, c in db.execute(f"SELECT tower, axioms, COUNT(*) FROM decls WHERE tower IN {TOWERS} "
                                   f"GROUP BY tower, axioms ORDER BY tower, COUNT(*) DESC"):
            print(f'  {t:13} {c:8}  [{ax}]')
    elif cmd == 'axioms':
        i, n = one(db, sys.argv[3])
        ax, kind, mod, th = db.execute('SELECT axioms, kind, module, tree_hash FROM decls WHERE id = ?', (i,)).fetchone()
        print(f'{n}\n  kind {kind}, module {mod}\n  axioms [{ax}]\n  tree hash {th[:16]}…')
    elif cmd in ('uses', 'usedby'):
        i, n = one(db, sys.argv[3])
        depth = int(sys.argv[4]) if len(sys.argv) > 4 else 1
        seen = walk(db, i, depth, cmd)
        rows = db.execute(f"SELECT id, name, axioms FROM decls WHERE id IN ({','.join(map(str, seen))}) "
                          f"AND name LIKE 'TDLean.%' ORDER BY name").fetchall()
        print(f'{n}: {len(seen) - 1} declarations within depth {depth} ({len(rows)} in TDLean)')
        for j, nm, ax in rows[:200]:
            if j != i:
                print(f'  {seen[j]} {nm}  [{ax}]')
    elif cmd == 'guards':
        tot, ok, bad, absent = db.execute(
            'SELECT COUNT(*), SUM(ok = 1), SUM(ok = 0), SUM(ok IS NULL) FROM guards').fetchone()
        print(f'axiom checks {tot}: agree {ok}, disagree {bad}, not in the database {absent}')
        for r in db.execute('SELECT name, audit_file, expected, computed FROM guards WHERE ok = 0 LIMIT 30'):
            print('  DISAGREE', r)
        for r in db.execute('SELECT name, audit_file FROM guards WHERE ok IS NULL LIMIT 30'):
            print('  ABSENT', r)
    elif cmd == 'dupes':
        tw = sys.argv[3] if len(sys.argv) > 3 else None
        cond = f"tower = '{tw}'" if tw else f'tower IN {TOWERS}'
        q = (f"SELECT type_hash, GROUP_CONCAT(name, ' | '), COUNT(*) FROM decls WHERE kind = 'thm' AND {cond} "
             f"AND instr(name, '._') = 0 AND instr(name, '.eq_') = 0 AND instr(name, '.proof_') = 0 "
             f"AND instr(name, '.injEq') = 0 AND instr(name, 'congr_simp') = 0 AND instr(name, '.match_') = 0 "
             f"GROUP BY type_hash HAVING COUNT(*) > 1 ORDER BY COUNT(*) DESC")
        rows = db.execute(q).fetchall()
        print(f'{len(rows)} groups of theorems with the same statement hash (equal hashes, not checked for equality)')
        for th, names, c in rows[:60]:
            print(f'  {c}: {names[:300]}')
    elif cmd == 'unreachable':
        cited = [r[0] for r in db.execute(
            "SELECT d.id FROM guards g JOIN decls d ON d.name = g.name")]
        seen = set(cited)
        q = deque(cited)
        while q:
            v = q.popleft()
            for (w,) in db.execute('SELECT dst FROM edges WHERE src = ?', (v,)):
                if w not in seen:
                    seen.add(w); q.append(w)
        mods = db.execute(f"SELECT m.name, COUNT(d.id) FROM modules m JOIN decls d ON d.module = m.name "
                          f"WHERE m.tower IN {TOWERS} GROUP BY m.name").fetchall()
        dead = []
        for m, c in mods:
            ids = [r[0] for r in db.execute('SELECT id FROM decls WHERE module = ?', (m,))]
            if not any(i in seen for i in ids):
                dead.append((m, c))
        print(f'{len(dead)} tower modules with no declaration reachable from any guarded name '
              f'(roots: {len(cited)} guarded names)')
        for m, c in sorted(dead)[:100]:
            print(f'  {m} ({c} declarations)')
    elif cmd == 'diff':
        old = sqlite3.connect(sys.argv[3])
        names = [r[0] for r in db.execute('SELECT name FROM guards')]
        changed = []
        for n in names:
            a = db.execute('SELECT tree_hash FROM decls WHERE name = ?', (n,)).fetchone()
            b = old.execute('SELECT tree_hash FROM decls WHERE name = ?', (n,)).fetchone()
            if a and b and a[0] != b[0]:
                changed.append(n)
            elif a and not b:
                changed.append(n + ' (new)')
        print(f'{len(changed)} of {len(names)} guarded theorems changed below (tree hash differs)')
        for n in changed[:100]:
            print('  ' + n)
    else:
        sys.exit(__doc__)


if __name__ == '__main__':
    main()
