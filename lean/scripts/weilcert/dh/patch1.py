p = '/home/dev/pureport/port308/dh/gen/gen_dhdata.py'
s = open(p).read()
s = s.replace("    d = mp.mpf(10) ** -13 * max(1, abs(v))", "    d = mp.mpf(3) * mp.mpf(10) ** -14 + mp.mpf(10) ** -15 * abs(v)")
a = s.index("/-- A lag with cutoff at most 148. -/")
b = s.index("''')\nL.append(qlist('dhTqL'")
s = s[:a] + '''/-- **One lag**: `q_DH(m/36) ∈ T` from the literal frequency list `L = cosL 36 m`, the prime sum in certified
  segments up to `Nw` (all frequencies `≤ λmax ≤ log(Nw+1)`, later terms vanish) and one Boolean check. -/
theorem dhq_lag (m : Nat) (L : List (Q × Q)) (hL : cosL 36 dh36 m = L) (Nw d mG : Nat) (lmax : Q)
    (hN : dhCutN 36 m = Nw + d) (hNw : Nw ≤ 148) (hk : dhKnotB L lmax = true) (hlm : Q.Le lmax (dhUI Nw).1)
    (cs : List (Nat × (Q × Q))) (hcN : dhCN cs = Nw) (hcs : dhChunksOK L 0 cs) {T : Q × Q}
    (hc : (ge3OK L && dhSubB (dhWI L (ge3GtI L mG) (dhCI (0, 0) cs)) T) = true) : InIv (dhqN 36 dh36 m) T := by
  subst hL
  simp only [Bool.and_eq_true] at hc
  have hG := dhGt_in (cosL_pos 36 dh36 m) (cosL_abs 36 dh36 m) hc.1 mG
  have hS0 := dhChunks_in (cosL 36 dh36 m) cs 0 (0, 0) (const_in 0) hcs
  rw [Nat.zero_add, hcN] at hS0
  have hstop : R.Eqv (dhPS (cosL 36 dh36 m) (dhCutN 36 m)) (dhPS (cosL 36 dh36 m) Nw) := by
    rw [hN]; exact dhPS_stop _ hk Nw (R.le_trans (R.ofQ_le hlm) (dhU_in Nw hNw).1) d
  exact dh_subB (dhW_in (cosL 36 dh36 m) (cosL_pos 36 dh36 m) (cosL_abs 36 dh36 m) (dhCutN 36 m) hG
    (inIv_respects (R.eqv_symm hstop) hS0)) hc.2
''' + s[b:]
s = s.replace("  * **`Cx.dhq_cert`**: one Boolean check per lag gives `q_DH(m/h) ∈ T` (`Cx.dhW_in`, `Cx.dhGt_in`, `Cx.dhPS_in`).",
              "  * **`Cx.dhq_cert`**, **`Cx.dhq_lag`**: per lag, certified prime-sum segments and one Boolean check give\n    `q_DH(m/36) ∈ T` (`Cx.dhW_in`, `Cx.dhGt_in`, `Cx.dhChunks_in`, `Cx.dhPS_stop`).")
a = s.index("# ---------------- lag files ----------------")
b = s.index("# ---------------- final ----------------")
s = s[:a] + open('/home/dev/pureport/port308/dh/gen/lagpart.py').read() + s[b:]
s = s.replace("""import TDLean.Constructive.CxDHLag1
import TDLean.Constructive.CxDHLag2
import TDLean.Constructive.CxDHLag3""", """import TDLean.Constructive.CxDHLag1
import TDLean.Constructive.CxDHLag2
import TDLean.Constructive.CxDHLag3
import TDLean.Constructive.CxDHLag4
import TDLean.Constructive.CxDHLag5
import TDLean.Constructive.CxDHLag6""")
s = s.replace("W1196: a certified NEGATIVE", "W1199: a certified NEGATIVE").replace("(W1193–W1195)", "(W1193–W1198)").replace("(W1188–W1196)", "(W1188–W1199)")
open(p, 'w').write(s)
print('patched')
