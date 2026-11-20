/-
  TDLean.Constructive.CxJgEChain -- **W1096: the window certificates for `E_M` (chains)** (move 15, P4).

  The cells of `CxJgEData` joined into intervals (`Cx.jk_join`, overlaps `≥ 2⁻¹⁵`):

  * **`Cx.jk_cert1`**: `E_M‴(t) ≥ 1/4` for `0 ≤ t ≤ 1/16` (the input of `Cx.je_near`);
  * **`Cx.jk_cert2`**: `E_M(t) ≥ 0` for `1/32 ≤ t ≤ 17/16`;

  for every `M ≥ 3`. The Turán inequalities for the Taylor coefficients of `Ξ` are an unconditional family in the
  literature (Csordas–Norfolk–Varga 1986); they do not bear on RH, which is open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgEData

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem jkAr8 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 1016)) t → R.Le t (R.ofQ (jkDy 1144)) →
    R.Le (R.ofQ (invSucc 3)) (jeG M t (jeGDn 3 jeE)) :=
  jk_cell' (jeGDn 3 jeE) (a := 1016) (b := 128) jkAc8 M hM

theorem jkAr7 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 889)) t → R.Le t (R.ofQ (jkDy 1144)) →
    R.Le (R.ofQ (invSucc 3)) (jeG M t (jeGDn 3 jeE)) :=
  jk_join (jk_cell' (jeGDn 3 jeE) (a := 889) (b := 128) jkAc7 M hM) (jkAr8 M hM) (by decide)

theorem jkAr6 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 762)) t → R.Le t (R.ofQ (jkDy 1144)) →
    R.Le (R.ofQ (invSucc 3)) (jeG M t (jeGDn 3 jeE)) :=
  jk_join (jk_cell' (jeGDn 3 jeE) (a := 762) (b := 128) jkAc6 M hM) (jkAr7 M hM) (by decide)

theorem jkAr5 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 635)) t → R.Le t (R.ofQ (jkDy 1144)) →
    R.Le (R.ofQ (invSucc 3)) (jeG M t (jeGDn 3 jeE)) :=
  jk_join (jk_cell' (jeGDn 3 jeE) (a := 635) (b := 128) jkAc5 M hM) (jkAr6 M hM) (by decide)

theorem jkAr4 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 508)) t → R.Le t (R.ofQ (jkDy 1144)) →
    R.Le (R.ofQ (invSucc 3)) (jeG M t (jeGDn 3 jeE)) :=
  jk_join (jk_cell' (jeGDn 3 jeE) (a := 508) (b := 128) jkAc4 M hM) (jkAr5 M hM) (by decide)

theorem jkAr3 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 381)) t → R.Le t (R.ofQ (jkDy 1144)) →
    R.Le (R.ofQ (invSucc 3)) (jeG M t (jeGDn 3 jeE)) :=
  jk_join (jk_cell' (jeGDn 3 jeE) (a := 381) (b := 128) jkAc3 M hM) (jkAr4 M hM) (by decide)

theorem jkAr2 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 254)) t → R.Le t (R.ofQ (jkDy 1144)) →
    R.Le (R.ofQ (invSucc 3)) (jeG M t (jeGDn 3 jeE)) :=
  jk_join (jk_cell' (jeGDn 3 jeE) (a := 254) (b := 128) jkAc2 M hM) (jkAr3 M hM) (by decide)

theorem jkAr1 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 127)) t → R.Le t (R.ofQ (jkDy 1144)) →
    R.Le (R.ofQ (invSucc 3)) (jeG M t (jeGDn 3 jeE)) :=
  jk_join (jk_cell' (jeGDn 3 jeE) (a := 127) (b := 128) jkAc1 M hM) (jkAr2 M hM) (by decide)

theorem jkAr0 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 0)) t → R.Le t (R.ofQ (jkDy 1144)) →
    R.Le (R.ofQ (invSucc 3)) (jeG M t (jeGDn 3 jeE)) :=
  jk_join (jk_cell' (jeGDn 3 jeE) (a := 0) (b := 128) jkAc0 M hM) (jkAr1 M hM) (by decide)

theorem jkBr83 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 17261)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_cell' jeE (a := 17261) (b := 256) jkBc83 M hM

theorem jkBr82 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 17006)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 17006) (b := 256) jkBc82 M hM) (jkBr83 M hM) (by decide)

theorem jkBr81 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 16751)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 16751) (b := 256) jkBc81 M hM) (jkBr82 M hM) (by decide)

theorem jkBr80 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 16496)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 16496) (b := 256) jkBc80 M hM) (jkBr81 M hM) (by decide)

theorem jkBr79 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 16241)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 16241) (b := 256) jkBc79 M hM) (jkBr80 M hM) (by decide)

theorem jkBr78 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 15986)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 15986) (b := 256) jkBc78 M hM) (jkBr79 M hM) (by decide)

theorem jkBr77 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 15731)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 15731) (b := 256) jkBc77 M hM) (jkBr78 M hM) (by decide)

theorem jkBr76 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 15476)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 15476) (b := 256) jkBc76 M hM) (jkBr77 M hM) (by decide)

theorem jkBr75 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 15221)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 15221) (b := 256) jkBc75 M hM) (jkBr76 M hM) (by decide)

theorem jkBr74 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 14966)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 14966) (b := 256) jkBc74 M hM) (jkBr75 M hM) (by decide)

theorem jkBr73 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 14711)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 14711) (b := 256) jkBc73 M hM) (jkBr74 M hM) (by decide)

theorem jkBr72 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 14456)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 14456) (b := 256) jkBc72 M hM) (jkBr73 M hM) (by decide)

theorem jkBr71 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 14201)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 14201) (b := 256) jkBc71 M hM) (jkBr72 M hM) (by decide)

theorem jkBr70 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 13946)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 13946) (b := 256) jkBc70 M hM) (jkBr71 M hM) (by decide)

theorem jkBr69 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 13691)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 13691) (b := 256) jkBc69 M hM) (jkBr70 M hM) (by decide)

theorem jkBr68 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 13436)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 13436) (b := 256) jkBc68 M hM) (jkBr69 M hM) (by decide)

theorem jkBr67 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 13181)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 13181) (b := 256) jkBc67 M hM) (jkBr68 M hM) (by decide)

theorem jkBr66 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 12926)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 12926) (b := 256) jkBc66 M hM) (jkBr67 M hM) (by decide)

theorem jkBr65 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 12671)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 12671) (b := 256) jkBc65 M hM) (jkBr66 M hM) (by decide)

theorem jkBr64 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 12416)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 12416) (b := 256) jkBc64 M hM) (jkBr65 M hM) (by decide)

theorem jkBr63 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 12161)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 12161) (b := 256) jkBc63 M hM) (jkBr64 M hM) (by decide)

theorem jkBr62 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 11906)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 11906) (b := 256) jkBc62 M hM) (jkBr63 M hM) (by decide)

theorem jkBr61 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 11651)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 11651) (b := 256) jkBc61 M hM) (jkBr62 M hM) (by decide)

theorem jkBr60 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 11396)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 11396) (b := 256) jkBc60 M hM) (jkBr61 M hM) (by decide)

theorem jkBr59 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 11141)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 11141) (b := 256) jkBc59 M hM) (jkBr60 M hM) (by decide)

theorem jkBr58 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 10886)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 10886) (b := 256) jkBc58 M hM) (jkBr59 M hM) (by decide)

theorem jkBr57 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 10631)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 10631) (b := 256) jkBc57 M hM) (jkBr58 M hM) (by decide)

theorem jkBr56 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 10376)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 10376) (b := 256) jkBc56 M hM) (jkBr57 M hM) (by decide)

theorem jkBr55 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 10121)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 10121) (b := 256) jkBc55 M hM) (jkBr56 M hM) (by decide)

theorem jkBr54 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 9866)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 9866) (b := 256) jkBc54 M hM) (jkBr55 M hM) (by decide)

theorem jkBr53 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 9611)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 9611) (b := 256) jkBc53 M hM) (jkBr54 M hM) (by decide)

theorem jkBr52 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 9356)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 9356) (b := 256) jkBc52 M hM) (jkBr53 M hM) (by decide)

theorem jkBr51 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 9101)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 9101) (b := 256) jkBc51 M hM) (jkBr52 M hM) (by decide)

theorem jkBr50 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 8846)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 8846) (b := 256) jkBc50 M hM) (jkBr51 M hM) (by decide)

theorem jkBr49 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 8591)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 8591) (b := 256) jkBc49 M hM) (jkBr50 M hM) (by decide)

theorem jkBr48 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 8336)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 8336) (b := 256) jkBc48 M hM) (jkBr49 M hM) (by decide)

theorem jkBr47 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 8081)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 8081) (b := 256) jkBc47 M hM) (jkBr48 M hM) (by decide)

theorem jkBr46 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 7826)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 7826) (b := 256) jkBc46 M hM) (jkBr47 M hM) (by decide)

theorem jkBr45 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 7571)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 7571) (b := 256) jkBc45 M hM) (jkBr46 M hM) (by decide)

theorem jkBr44 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 7316)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 7316) (b := 256) jkBc44 M hM) (jkBr45 M hM) (by decide)

theorem jkBr43 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 7061)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 7061) (b := 256) jkBc43 M hM) (jkBr44 M hM) (by decide)

theorem jkBr42 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 6806)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 6806) (b := 256) jkBc42 M hM) (jkBr43 M hM) (by decide)

theorem jkBr41 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 6551)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 6551) (b := 256) jkBc41 M hM) (jkBr42 M hM) (by decide)

theorem jkBr40 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 6296)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 6296) (b := 256) jkBc40 M hM) (jkBr41 M hM) (by decide)

theorem jkBr39 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 6041)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 6041) (b := 256) jkBc39 M hM) (jkBr40 M hM) (by decide)

theorem jkBr38 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 5786)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 5786) (b := 256) jkBc38 M hM) (jkBr39 M hM) (by decide)

theorem jkBr37 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 5531)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 5531) (b := 256) jkBc37 M hM) (jkBr38 M hM) (by decide)

theorem jkBr36 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 5276)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 5276) (b := 256) jkBc36 M hM) (jkBr37 M hM) (by decide)

theorem jkBr35 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 5021)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 5021) (b := 256) jkBc35 M hM) (jkBr36 M hM) (by decide)

theorem jkBr34 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 4766)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 4766) (b := 256) jkBc34 M hM) (jkBr35 M hM) (by decide)

theorem jkBr33 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 4511)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 4511) (b := 256) jkBc33 M hM) (jkBr34 M hM) (by decide)

theorem jkBr32 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 4256)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 4256) (b := 256) jkBc32 M hM) (jkBr33 M hM) (by decide)

theorem jkBr31 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 4001)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 4001) (b := 256) jkBc31 M hM) (jkBr32 M hM) (by decide)

theorem jkBr30 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 3746)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 3746) (b := 256) jkBc30 M hM) (jkBr31 M hM) (by decide)

theorem jkBr29 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 3491)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 3491) (b := 256) jkBc29 M hM) (jkBr30 M hM) (by decide)

theorem jkBr28 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 3364)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 3364) (b := 128) jkBc28 M hM) (jkBr29 M hM) (by decide)

theorem jkBr27 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 3237)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 3237) (b := 128) jkBc27 M hM) (jkBr28 M hM) (by decide)

theorem jkBr26 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 3110)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 3110) (b := 128) jkBc26 M hM) (jkBr27 M hM) (by decide)

theorem jkBr25 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 2983)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 2983) (b := 128) jkBc25 M hM) (jkBr26 M hM) (by decide)

theorem jkBr24 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 2856)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 2856) (b := 128) jkBc24 M hM) (jkBr25 M hM) (by decide)

theorem jkBr23 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 2729)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 2729) (b := 128) jkBc23 M hM) (jkBr24 M hM) (by decide)

theorem jkBr22 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 2602)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 2602) (b := 128) jkBc22 M hM) (jkBr23 M hM) (by decide)

theorem jkBr21 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 2475)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 2475) (b := 128) jkBc21 M hM) (jkBr22 M hM) (by decide)

theorem jkBr20 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 2348)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 2348) (b := 128) jkBc20 M hM) (jkBr21 M hM) (by decide)

theorem jkBr19 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 2221)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 2221) (b := 128) jkBc19 M hM) (jkBr20 M hM) (by decide)

theorem jkBr18 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 2094)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 2094) (b := 128) jkBc18 M hM) (jkBr19 M hM) (by decide)

theorem jkBr17 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 1967)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 1967) (b := 128) jkBc17 M hM) (jkBr18 M hM) (by decide)

theorem jkBr16 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 1840)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 1840) (b := 128) jkBc16 M hM) (jkBr17 M hM) (by decide)

theorem jkBr15 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 1713)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 1713) (b := 128) jkBc15 M hM) (jkBr16 M hM) (by decide)

theorem jkBr14 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 1586)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 1586) (b := 128) jkBc14 M hM) (jkBr15 M hM) (by decide)

theorem jkBr13 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 1459)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 1459) (b := 128) jkBc13 M hM) (jkBr14 M hM) (by decide)

theorem jkBr12 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 1332)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 1332) (b := 128) jkBc12 M hM) (jkBr13 M hM) (by decide)

theorem jkBr11 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 1205)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 1205) (b := 128) jkBc11 M hM) (jkBr12 M hM) (by decide)

theorem jkBr10 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 1142)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 1142) (b := 64) jkBc10 M hM) (jkBr11 M hM) (by decide)

theorem jkBr9 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 1079)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 1079) (b := 64) jkBc9 M hM) (jkBr10 M hM) (by decide)

theorem jkBr8 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 1016)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 1016) (b := 64) jkBc8 M hM) (jkBr9 M hM) (by decide)

theorem jkBr7 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 953)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 953) (b := 64) jkBc7 M hM) (jkBr8 M hM) (by decide)

theorem jkBr6 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 890)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 890) (b := 64) jkBc6 M hM) (jkBr7 M hM) (by decide)

theorem jkBr5 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 827)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 827) (b := 64) jkBc5 M hM) (jkBr6 M hM) (by decide)

theorem jkBr4 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 764)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 764) (b := 64) jkBc4 M hM) (jkBr5 M hM) (by decide)

theorem jkBr3 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 701)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 701) (b := 64) jkBc3 M hM) (jkBr4 M hM) (by decide)

theorem jkBr2 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 638)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 638) (b := 64) jkBc2 M hM) (jkBr3 M hM) (by decide)

theorem jkBr1 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 575)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 575) (b := 64) jkBc1 M hM) (jkBr2 M hM) (by decide)

theorem jkBr0 (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy 512)) t → R.Le t (R.ofQ (jkDy 17517)) →
    R.Le (R.ofQ 0) (jeG M t jeE) :=
  jk_join (jk_cell' jeE (a := 512) (b := 64) jkBc0 M hM) (jkBr1 M hM) (by decide)

/-- **`E_M‴ ≥ 1/4` on `[0, 1/16]`.** -/
theorem jk_cert1 (M : Nat) (hM : 3 ≤ M) : ∀ t, R.Le (R.ofQ 0) t → R.Le t (R.ofQ (invSucc 15)) →
    R.Le (R.ofQ (invSucc 3)) (jeG M t (jeGDn 3 jeE)) := fun t h1 h2 =>
  jkAr0 M hM t (R.le_trans (R.ofQ_le (show Q.Le (jkDy 0) 0 by decide)) h1)
    (R.le_trans h2 (R.ofQ_le (show Q.Le (invSucc 15) (jkDy 1144) by decide)))

/-- **`E_M ≥ 0` on `[1/32, 17/16]`.** -/
theorem jk_cert2 (M : Nat) (hM : 3 ≤ M) : ∀ t, R.Le (R.ofQ (invSucc 31)) t → R.Le t (R.ofQ (mq 17 * invSucc 15)) →
    R.Le (R.ofQ 0) (jeG M t jeE) := fun t h1 h2 =>
  jkBr0 M hM t (R.le_trans (R.ofQ_le (show Q.Le (jkDy 512) (invSucc 31) by decide)) h1)
    (R.le_trans h2 (R.ofQ_le (show Q.Le (mq 17 * invSucc 15) (jkDy 17517) by decide)))

end Cx

end TDLean.Constructive
