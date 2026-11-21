import json, sys, math
import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
rows = [json.loads(l) for l in open(sys.argv[1])]; rows.sort(key=lambda r: float(r['A']))
A = [float(r['A']) for r in rows]
def lm(r, s): return min(float(r[s]['e']), float(r[s]['o']))
def slog(x): return math.copysign(math.log10(1 + abs(x)/1e-8), x)   # symlog-like with linthresh 1e-8
fig, ax = plt.subplots(1, 2, figsize=(13, 5))
sty = {'inf': ('W∞ (archimedean)', '#888888', '-'), '2': ('W∞+W₂', '#1f77b4', '-'), '3': ('W∞+W₃', '#2ca02c', '--'),
       '23': ('W∞+W₂+W₃', '#d62728', '-'), 'full': ('full (p≤7)', '#000000', ':')}
for s, (lab, c, ls) in sty.items():
    ax[0].plot(A, [lm(r, s) for r in rows], ls, color=c, label=lab, lw=1.6)
ax[0].set_yscale('symlog', linthresh=1e-8); ax[0].axhline(0, color='k', lw=0.5)
for x, t in [(math.log(2)/2, 'log2/2'), (math.log(3)/2, 'log3/2'), (math.log(4)/2, 'log4/2'), (math.log(5)/2, 'log5/2')]:
    ax[0].axvline(x, color='#bbbbbb', lw=0.7, ls='--'); ax[0].text(x+0.003, -0.3, t, rotation=90, fontsize=8, va='top')
ax[0].set_xlabel('support a'); ax[0].set_ylabel('λmin of W_S on PWL(a) (Python units, /‖f‖²)'); ax[0].legend(fontsize=8)
ax[0].set_title('λmin of the semi-local form W_S (hat basis, k = %d)' % rows[0]['k'])
for s, (lab, c, ls) in sty.items():
    if s in ('full',): continue
    ax[1].plot(A, [float(r[s]['e']) for r in rows], '-', color=c, label=lab + ' even', lw=1.4)
    ax[1].plot(A, [float(r[s]['o']) for r in rows], ':', color=c, label=lab + ' odd', lw=1.4)
ax[1].set_yscale('symlog', linthresh=1e-8); ax[1].axhline(0, color='k', lw=0.5)
ax[1].set_xlabel('support a'); ax[1].set_title('even (solid) and odd (dotted) sectors'); ax[1].legend(fontsize=7, ncol=2)
plt.tight_layout(); plt.savefig(sys.argv[2], dpi=130)
