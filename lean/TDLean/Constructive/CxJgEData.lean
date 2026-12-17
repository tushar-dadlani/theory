/-
  TDLean.Constructive.CxJgEData -- **W1095: the window certificates for `E_M` (cells)** (move 15, P4).

  One kernel `decide` per cell (generators `weil/m15/p6/gen.py`, `mkdata3.py`; third-order Taylor bounds with explicit
  theta terms `m ≤ 3` and the tail `m ≥ 4`, `Cx.jkCell`): 9 cells for `E_M‴ ≥ 1/4` on `[0, 0.0698]` and 84 cells for
  `E_M ≥ 0` on `[1/32, 1.069]`, for every `M ≥ 3`; the chains are joined in `CxJgEChain`.

  The Turán inequalities for the Taylor coefficients of `Ξ` are an unconditional family in the literature
  (Csordas–Norfolk–Varga 1986); they do not bear on RH, which is open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgECert
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option Elab.async false

namespace Cx

/-- `n/16384`. -/
def jkDy (n : Nat) : Q := ⟨(n : Int), 16384, by decide⟩

theorem jk_dy_add (a b : Nat) : Q.Eqv (jkDy a + jkDy b) (jkDy (a + b)) := by
  unfold Q.Eqv jkDy; simp only [add_num, add_den]; push_cast; iring

/-- One checked cell on `[a, a + b]` (units `2⁻¹⁴`). -/
theorem jk_cell' (L : JeQ) {μ : Q} {a b : Nat} (hc : jkCell L μ (jkDy a) (jkDy b) = true) (M : Nat) (hM : 3 ≤ M) :
    ∀ t : R, R.Le (R.ofQ (jkDy a)) t → R.Le t (R.ofQ (jkDy (a + b))) → R.Le (R.ofQ μ) (jeG M t L) := fun t h1 h2 =>
  jk_cell L hc M hM h1 (R.le_trans h2 (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm (jk_dy_add a b)))
    (jk_ofQ_add _ _))))

/-- **Joining two overlapping intervals.** -/
theorem jk_join {P : R → Prop} {a b a' c : Q} (h1 : ∀ t : R, R.Le (R.ofQ a) t → R.Le t (R.ofQ b) → P t)
    (h2 : ∀ t : R, R.Le (R.ofQ a') t → R.Le t (R.ofQ c) → P t)
    (hov : Q.Le (a' + invSucc 65535 + invSucc 65535) b) :
    ∀ t : R, R.Le (R.ofQ a) t → R.Le t (R.ofQ c) → P t := fun t ha hc => by
  rcases R.dichQ t a' 65535 with ht | ht
  · exact h1 t ha (R.le_trans ht (R.ofQ_le hov))
  · exact h2 t ht hc

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkAc0 : jkCell (jeGDn 3 jeE) (invSucc 3) (jkDy 0) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkAc1 : jkCell (jeGDn 3 jeE) (invSucc 3) (jkDy 127) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkAc2 : jkCell (jeGDn 3 jeE) (invSucc 3) (jkDy 254) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkAc3 : jkCell (jeGDn 3 jeE) (invSucc 3) (jkDy 381) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkAc4 : jkCell (jeGDn 3 jeE) (invSucc 3) (jkDy 508) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkAc5 : jkCell (jeGDn 3 jeE) (invSucc 3) (jkDy 635) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkAc6 : jkCell (jeGDn 3 jeE) (invSucc 3) (jkDy 762) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkAc7 : jkCell (jeGDn 3 jeE) (invSucc 3) (jkDy 889) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkAc8 : jkCell (jeGDn 3 jeE) (invSucc 3) (jkDy 1016) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc0 : jkCell jeE 0 (jkDy 512) (jkDy 64) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc1 : jkCell jeE 0 (jkDy 575) (jkDy 64) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc2 : jkCell jeE 0 (jkDy 638) (jkDy 64) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc3 : jkCell jeE 0 (jkDy 701) (jkDy 64) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc4 : jkCell jeE 0 (jkDy 764) (jkDy 64) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc5 : jkCell jeE 0 (jkDy 827) (jkDy 64) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc6 : jkCell jeE 0 (jkDy 890) (jkDy 64) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc7 : jkCell jeE 0 (jkDy 953) (jkDy 64) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc8 : jkCell jeE 0 (jkDy 1016) (jkDy 64) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc9 : jkCell jeE 0 (jkDy 1079) (jkDy 64) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc10 : jkCell jeE 0 (jkDy 1142) (jkDy 64) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc11 : jkCell jeE 0 (jkDy 1205) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc12 : jkCell jeE 0 (jkDy 1332) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc13 : jkCell jeE 0 (jkDy 1459) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc14 : jkCell jeE 0 (jkDy 1586) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc15 : jkCell jeE 0 (jkDy 1713) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc16 : jkCell jeE 0 (jkDy 1840) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc17 : jkCell jeE 0 (jkDy 1967) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc18 : jkCell jeE 0 (jkDy 2094) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc19 : jkCell jeE 0 (jkDy 2221) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc20 : jkCell jeE 0 (jkDy 2348) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc21 : jkCell jeE 0 (jkDy 2475) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc22 : jkCell jeE 0 (jkDy 2602) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc23 : jkCell jeE 0 (jkDy 2729) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc24 : jkCell jeE 0 (jkDy 2856) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc25 : jkCell jeE 0 (jkDy 2983) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc26 : jkCell jeE 0 (jkDy 3110) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc27 : jkCell jeE 0 (jkDy 3237) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc28 : jkCell jeE 0 (jkDy 3364) (jkDy 128) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc29 : jkCell jeE 0 (jkDy 3491) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc30 : jkCell jeE 0 (jkDy 3746) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc31 : jkCell jeE 0 (jkDy 4001) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc32 : jkCell jeE 0 (jkDy 4256) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc33 : jkCell jeE 0 (jkDy 4511) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc34 : jkCell jeE 0 (jkDy 4766) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc35 : jkCell jeE 0 (jkDy 5021) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc36 : jkCell jeE 0 (jkDy 5276) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc37 : jkCell jeE 0 (jkDy 5531) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc38 : jkCell jeE 0 (jkDy 5786) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc39 : jkCell jeE 0 (jkDy 6041) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc40 : jkCell jeE 0 (jkDy 6296) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc41 : jkCell jeE 0 (jkDy 6551) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc42 : jkCell jeE 0 (jkDy 6806) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc43 : jkCell jeE 0 (jkDy 7061) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc44 : jkCell jeE 0 (jkDy 7316) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc45 : jkCell jeE 0 (jkDy 7571) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc46 : jkCell jeE 0 (jkDy 7826) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc47 : jkCell jeE 0 (jkDy 8081) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc48 : jkCell jeE 0 (jkDy 8336) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc49 : jkCell jeE 0 (jkDy 8591) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc50 : jkCell jeE 0 (jkDy 8846) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc51 : jkCell jeE 0 (jkDy 9101) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc52 : jkCell jeE 0 (jkDy 9356) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc53 : jkCell jeE 0 (jkDy 9611) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc54 : jkCell jeE 0 (jkDy 9866) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc55 : jkCell jeE 0 (jkDy 10121) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc56 : jkCell jeE 0 (jkDy 10376) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc57 : jkCell jeE 0 (jkDy 10631) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc58 : jkCell jeE 0 (jkDy 10886) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc59 : jkCell jeE 0 (jkDy 11141) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc60 : jkCell jeE 0 (jkDy 11396) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc61 : jkCell jeE 0 (jkDy 11651) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc62 : jkCell jeE 0 (jkDy 11906) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc63 : jkCell jeE 0 (jkDy 12161) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc64 : jkCell jeE 0 (jkDy 12416) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc65 : jkCell jeE 0 (jkDy 12671) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc66 : jkCell jeE 0 (jkDy 12926) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc67 : jkCell jeE 0 (jkDy 13181) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc68 : jkCell jeE 0 (jkDy 13436) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc69 : jkCell jeE 0 (jkDy 13691) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc70 : jkCell jeE 0 (jkDy 13946) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc71 : jkCell jeE 0 (jkDy 14201) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc72 : jkCell jeE 0 (jkDy 14456) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc73 : jkCell jeE 0 (jkDy 14711) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc74 : jkCell jeE 0 (jkDy 14966) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc75 : jkCell jeE 0 (jkDy 15221) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc76 : jkCell jeE 0 (jkDy 15476) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc77 : jkCell jeE 0 (jkDy 15731) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc78 : jkCell jeE 0 (jkDy 15986) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc79 : jkCell jeE 0 (jkDy 16241) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc80 : jkCell jeE 0 (jkDy 16496) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc81 : jkCell jeE 0 (jkDy 16751) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc82 : jkCell jeE 0 (jkDy 17006) (jkDy 256) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jkBc83 : jkCell jeE 0 (jkDy 17261) (jkDy 256) = true := by decide +kernel

end Cx

end TDLean.Constructive
