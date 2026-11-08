/-
  TDLean.PureReal.CEMTay308 -- **H218: the Taylor form of the sharp Euler-Maclaurin tail, with no axioms at all** (the parts of
  `TDLean.Constructive.CxEMTay` the height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave258.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CDirMisc308

set_option Elab.async false


namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-- **The exact Taylor coefficients** `S_k(s) = Σᵢ cᵢ βᵢᵏ` of the remainder function (`k! ×` the `k`-th coefficient). -/
abbrev emSK (s : C) (k : Nat) : C :=
  emc1 s * pow emb1 k + emc2 s * pow emb2 k + emc3 s * pow (emb3 s) k + emc4 s * pow (emb4 s) k + emc5 s * pow (emb5 s) k

/-- `Σ_{k ≤ K} S_k Lᵏ/k!`. -/
def tayF (s : C) (L : R) : Nat → C
  | 0 => ecoef 0 * (emSK s 0 * pow (ofR L) 0)
  | K + 1 => tayF s L K + ecoef (K + 1) * (emSK s (K + 1) * pow (ofR L) (K + 1))

/-- `c₀ + Σᵢ cᵢ T_K(βᵢ L)`: the order-`K` Taylor polynomial of `F`, term by term. -/
abbrev emTK (s : C) (L : R) (K : Nat) : C :=
  emc0 s + emc1 s * psumN ecoef (emb1 * ofR L) K + emc2 s * psumN ecoef (emb2 * ofR L) K +
    emc3 s * psumN ecoef (emb3 s * ofR L) K + emc4 s * psumN ecoef (emb4 s * ofR L) K +
    emc5 s * psumN ecoef (emb5 s * ofR L) K

theorem tay_base_alg (c0 c1 c2 c3 c4 c5 e p1 p2 p3 p4 p5 l : C) :
    Eqv (c0 + c1 * (e * (p1 * l)) + c2 * (e * (p2 * l)) + c3 * (e * (p3 * l)) + c4 * (e * (p4 * l)) + c5 * (e * (p5 * l)))
      (c0 + e * ((c1 * p1 + c2 * p2 + c3 * p3 + c4 * p4 + c5 * p5) * l)) :=
  ⟨RE.eqvQ [(c0).re, (c0).im, (c1).re, (c1).im, (c2).re, (c2).im, (c3).re, (c3).im, (c4).re, (c4).im, (c5).re, (c5).im, (e).re, (e).im, (p1).re, (p1).im, (p2).re, (p2).im, (p3).re, (p3).im, (p4).re, (p4).im, (p5).re, (p5).im, (l).re, (l).im]
      (e1 := (.add (.add (.add (.add (.add (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 12) (.add (.mul (.var 14) (.var 24)) (.neg (.mul (.var 15) (.var 25))))) (.neg (.mul (.var 13) (.add (.mul (.var 14) (.var 25)) (.mul (.var 15) (.var 24))))))) (.neg (.mul (.var 3) (.add (.mul (.var 12) (.add (.mul (.var 14) (.var 25)) (.mul (.var 15) (.var 24)))) (.mul (.var 13) (.add (.mul (.var 14) (.var 24)) (.neg (.mul (.var 15) (.var 25)))))))))) (.add (.mul (.var 4) (.add (.mul (.var 12) (.add (.mul (.var 16) (.var 24)) (.neg (.mul (.var 17) (.var 25))))) (.neg (.mul (.var 13) (.add (.mul (.var 16) (.var 25)) (.mul (.var 17) (.var 24))))))) (.neg (.mul (.var 5) (.add (.mul (.var 12) (.add (.mul (.var 16) (.var 25)) (.mul (.var 17) (.var 24)))) (.mul (.var 13) (.add (.mul (.var 16) (.var 24)) (.neg (.mul (.var 17) (.var 25)))))))))) (.add (.mul (.var 6) (.add (.mul (.var 12) (.add (.mul (.var 18) (.var 24)) (.neg (.mul (.var 19) (.var 25))))) (.neg (.mul (.var 13) (.add (.mul (.var 18) (.var 25)) (.mul (.var 19) (.var 24))))))) (.neg (.mul (.var 7) (.add (.mul (.var 12) (.add (.mul (.var 18) (.var 25)) (.mul (.var 19) (.var 24)))) (.mul (.var 13) (.add (.mul (.var 18) (.var 24)) (.neg (.mul (.var 19) (.var 25)))))))))) (.add (.mul (.var 8) (.add (.mul (.var 12) (.add (.mul (.var 20) (.var 24)) (.neg (.mul (.var 21) (.var 25))))) (.neg (.mul (.var 13) (.add (.mul (.var 20) (.var 25)) (.mul (.var 21) (.var 24))))))) (.neg (.mul (.var 9) (.add (.mul (.var 12) (.add (.mul (.var 20) (.var 25)) (.mul (.var 21) (.var 24)))) (.mul (.var 13) (.add (.mul (.var 20) (.var 24)) (.neg (.mul (.var 21) (.var 25)))))))))) (.add (.mul (.var 10) (.add (.mul (.var 12) (.add (.mul (.var 22) (.var 24)) (.neg (.mul (.var 23) (.var 25))))) (.neg (.mul (.var 13) (.add (.mul (.var 22) (.var 25)) (.mul (.var 23) (.var 24))))))) (.neg (.mul (.var 11) (.add (.mul (.var 12) (.add (.mul (.var 22) (.var 25)) (.mul (.var 23) (.var 24)))) (.mul (.var 13) (.add (.mul (.var 22) (.var 24)) (.neg (.mul (.var 23) (.var 25)))))))))))
      (e2 := (.add (.var 0) (.add (.mul (.var 12) (.add (.mul (.add (.add (.add (.add (.add (.mul (.var 2) (.var 14)) (.neg (.mul (.var 3) (.var 15)))) (.add (.mul (.var 4) (.var 16)) (.neg (.mul (.var 5) (.var 17))))) (.add (.mul (.var 6) (.var 18)) (.neg (.mul (.var 7) (.var 19))))) (.add (.mul (.var 8) (.var 20)) (.neg (.mul (.var 9) (.var 21))))) (.add (.mul (.var 10) (.var 22)) (.neg (.mul (.var 11) (.var 23))))) (.var 24)) (.neg (.mul (.add (.add (.add (.add (.add (.mul (.var 2) (.var 15)) (.mul (.var 3) (.var 14))) (.add (.mul (.var 4) (.var 17)) (.mul (.var 5) (.var 16)))) (.add (.mul (.var 6) (.var 19)) (.mul (.var 7) (.var 18)))) (.add (.mul (.var 8) (.var 21)) (.mul (.var 9) (.var 20)))) (.add (.mul (.var 10) (.var 23)) (.mul (.var 11) (.var 22)))) (.var 25))))) (.neg (.mul (.var 13) (.add (.mul (.add (.add (.add (.add (.add (.mul (.var 2) (.var 14)) (.neg (.mul (.var 3) (.var 15)))) (.add (.mul (.var 4) (.var 16)) (.neg (.mul (.var 5) (.var 17))))) (.add (.mul (.var 6) (.var 18)) (.neg (.mul (.var 7) (.var 19))))) (.add (.mul (.var 8) (.var 20)) (.neg (.mul (.var 9) (.var 21))))) (.add (.mul (.var 10) (.var 22)) (.neg (.mul (.var 11) (.var 23))))) (.var 25)) (.mul (.add (.add (.add (.add (.add (.mul (.var 2) (.var 15)) (.mul (.var 3) (.var 14))) (.add (.mul (.var 4) (.var 17)) (.mul (.var 5) (.var 16)))) (.add (.mul (.var 6) (.var 19)) (.mul (.var 7) (.var 18)))) (.add (.mul (.var 8) (.var 21)) (.mul (.var 9) (.var 20)))) (.add (.mul (.var 10) (.var 23)) (.mul (.var 11) (.var 22)))) (.var 24))))))))
      (by decide +kernel),
    RE.eqvQ [(c0).re, (c0).im, (c1).re, (c1).im, (c2).re, (c2).im, (c3).re, (c3).im, (c4).re, (c4).im, (c5).re, (c5).im, (e).re, (e).im, (p1).re, (p1).im, (p2).re, (p2).im, (p3).re, (p3).im, (p4).re, (p4).im, (p5).re, (p5).im, (l).re, (l).im]
      (e1 := (.add (.add (.add (.add (.add (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 12) (.add (.mul (.var 14) (.var 25)) (.mul (.var 15) (.var 24)))) (.mul (.var 13) (.add (.mul (.var 14) (.var 24)) (.neg (.mul (.var 15) (.var 25))))))) (.mul (.var 3) (.add (.mul (.var 12) (.add (.mul (.var 14) (.var 24)) (.neg (.mul (.var 15) (.var 25))))) (.neg (.mul (.var 13) (.add (.mul (.var 14) (.var 25)) (.mul (.var 15) (.var 24))))))))) (.add (.mul (.var 4) (.add (.mul (.var 12) (.add (.mul (.var 16) (.var 25)) (.mul (.var 17) (.var 24)))) (.mul (.var 13) (.add (.mul (.var 16) (.var 24)) (.neg (.mul (.var 17) (.var 25))))))) (.mul (.var 5) (.add (.mul (.var 12) (.add (.mul (.var 16) (.var 24)) (.neg (.mul (.var 17) (.var 25))))) (.neg (.mul (.var 13) (.add (.mul (.var 16) (.var 25)) (.mul (.var 17) (.var 24))))))))) (.add (.mul (.var 6) (.add (.mul (.var 12) (.add (.mul (.var 18) (.var 25)) (.mul (.var 19) (.var 24)))) (.mul (.var 13) (.add (.mul (.var 18) (.var 24)) (.neg (.mul (.var 19) (.var 25))))))) (.mul (.var 7) (.add (.mul (.var 12) (.add (.mul (.var 18) (.var 24)) (.neg (.mul (.var 19) (.var 25))))) (.neg (.mul (.var 13) (.add (.mul (.var 18) (.var 25)) (.mul (.var 19) (.var 24))))))))) (.add (.mul (.var 8) (.add (.mul (.var 12) (.add (.mul (.var 20) (.var 25)) (.mul (.var 21) (.var 24)))) (.mul (.var 13) (.add (.mul (.var 20) (.var 24)) (.neg (.mul (.var 21) (.var 25))))))) (.mul (.var 9) (.add (.mul (.var 12) (.add (.mul (.var 20) (.var 24)) (.neg (.mul (.var 21) (.var 25))))) (.neg (.mul (.var 13) (.add (.mul (.var 20) (.var 25)) (.mul (.var 21) (.var 24))))))))) (.add (.mul (.var 10) (.add (.mul (.var 12) (.add (.mul (.var 22) (.var 25)) (.mul (.var 23) (.var 24)))) (.mul (.var 13) (.add (.mul (.var 22) (.var 24)) (.neg (.mul (.var 23) (.var 25))))))) (.mul (.var 11) (.add (.mul (.var 12) (.add (.mul (.var 22) (.var 24)) (.neg (.mul (.var 23) (.var 25))))) (.neg (.mul (.var 13) (.add (.mul (.var 22) (.var 25)) (.mul (.var 23) (.var 24))))))))))
      (e2 := (.add (.var 1) (.add (.mul (.var 12) (.add (.mul (.add (.add (.add (.add (.add (.mul (.var 2) (.var 14)) (.neg (.mul (.var 3) (.var 15)))) (.add (.mul (.var 4) (.var 16)) (.neg (.mul (.var 5) (.var 17))))) (.add (.mul (.var 6) (.var 18)) (.neg (.mul (.var 7) (.var 19))))) (.add (.mul (.var 8) (.var 20)) (.neg (.mul (.var 9) (.var 21))))) (.add (.mul (.var 10) (.var 22)) (.neg (.mul (.var 11) (.var 23))))) (.var 25)) (.mul (.add (.add (.add (.add (.add (.mul (.var 2) (.var 15)) (.mul (.var 3) (.var 14))) (.add (.mul (.var 4) (.var 17)) (.mul (.var 5) (.var 16)))) (.add (.mul (.var 6) (.var 19)) (.mul (.var 7) (.var 18)))) (.add (.mul (.var 8) (.var 21)) (.mul (.var 9) (.var 20)))) (.add (.mul (.var 10) (.var 23)) (.mul (.var 11) (.var 22)))) (.var 24)))) (.mul (.var 13) (.add (.mul (.add (.add (.add (.add (.add (.mul (.var 2) (.var 14)) (.neg (.mul (.var 3) (.var 15)))) (.add (.mul (.var 4) (.var 16)) (.neg (.mul (.var 5) (.var 17))))) (.add (.mul (.var 6) (.var 18)) (.neg (.mul (.var 7) (.var 19))))) (.add (.mul (.var 8) (.var 20)) (.neg (.mul (.var 9) (.var 21))))) (.add (.mul (.var 10) (.var 22)) (.neg (.mul (.var 11) (.var 23))))) (.var 24)) (.neg (.mul (.add (.add (.add (.add (.add (.mul (.var 2) (.var 15)) (.mul (.var 3) (.var 14))) (.add (.mul (.var 4) (.var 17)) (.mul (.var 5) (.var 16)))) (.add (.mul (.var 6) (.var 19)) (.mul (.var 7) (.var 18)))) (.add (.mul (.var 8) (.var 21)) (.mul (.var 9) (.var 20)))) (.add (.mul (.var 10) (.var 23)) (.mul (.var 11) (.var 22)))) (.var 25))))))))
      (by decide +kernel)⟩

theorem tay_step_alg (c0 c1 c2 c3 c4 c5 A1 A2 A3 A4 A5 e p1 p2 p3 p4 p5 l : C) :
    Eqv (c0 + c1 * (A1 + e * (p1 * l)) + c2 * (A2 + e * (p2 * l)) + c3 * (A3 + e * (p3 * l)) + c4 * (A4 + e * (p4 * l)) + c5 * (A5 + e * (p5 * l)))
      ((c0 + c1 * A1 + c2 * A2 + c3 * A3 + c4 * A4 + c5 * A5) + e * ((c1 * p1 + c2 * p2 + c3 * p3 + c4 * p4 + c5 * p5) * l)) :=
  ⟨RE.eqvQ [(c0).re, (c0).im, (c1).re, (c1).im, (c2).re, (c2).im, (c3).re, (c3).im, (c4).re, (c4).im, (c5).re, (c5).im, (A1).re, (A1).im, (A2).re, (A2).im, (A3).re, (A3).im, (A4).re, (A4).im, (A5).re, (A5).im, (e).re, (e).im, (p1).re, (p1).im, (p2).re, (p2).im, (p3).re, (p3).im, (p4).re, (p4).im, (p5).re, (p5).im, (l).re, (l).im]
      (e1 := (.add (.add (.add (.add (.add (.var 0) (.add (.mul (.var 2) (.add (.var 12) (.add (.mul (.var 22) (.add (.mul (.var 24) (.var 34)) (.neg (.mul (.var 25) (.var 35))))) (.neg (.mul (.var 23) (.add (.mul (.var 24) (.var 35)) (.mul (.var 25) (.var 34)))))))) (.neg (.mul (.var 3) (.add (.var 13) (.add (.mul (.var 22) (.add (.mul (.var 24) (.var 35)) (.mul (.var 25) (.var 34)))) (.mul (.var 23) (.add (.mul (.var 24) (.var 34)) (.neg (.mul (.var 25) (.var 35))))))))))) (.add (.mul (.var 4) (.add (.var 14) (.add (.mul (.var 22) (.add (.mul (.var 26) (.var 34)) (.neg (.mul (.var 27) (.var 35))))) (.neg (.mul (.var 23) (.add (.mul (.var 26) (.var 35)) (.mul (.var 27) (.var 34)))))))) (.neg (.mul (.var 5) (.add (.var 15) (.add (.mul (.var 22) (.add (.mul (.var 26) (.var 35)) (.mul (.var 27) (.var 34)))) (.mul (.var 23) (.add (.mul (.var 26) (.var 34)) (.neg (.mul (.var 27) (.var 35))))))))))) (.add (.mul (.var 6) (.add (.var 16) (.add (.mul (.var 22) (.add (.mul (.var 28) (.var 34)) (.neg (.mul (.var 29) (.var 35))))) (.neg (.mul (.var 23) (.add (.mul (.var 28) (.var 35)) (.mul (.var 29) (.var 34)))))))) (.neg (.mul (.var 7) (.add (.var 17) (.add (.mul (.var 22) (.add (.mul (.var 28) (.var 35)) (.mul (.var 29) (.var 34)))) (.mul (.var 23) (.add (.mul (.var 28) (.var 34)) (.neg (.mul (.var 29) (.var 35))))))))))) (.add (.mul (.var 8) (.add (.var 18) (.add (.mul (.var 22) (.add (.mul (.var 30) (.var 34)) (.neg (.mul (.var 31) (.var 35))))) (.neg (.mul (.var 23) (.add (.mul (.var 30) (.var 35)) (.mul (.var 31) (.var 34)))))))) (.neg (.mul (.var 9) (.add (.var 19) (.add (.mul (.var 22) (.add (.mul (.var 30) (.var 35)) (.mul (.var 31) (.var 34)))) (.mul (.var 23) (.add (.mul (.var 30) (.var 34)) (.neg (.mul (.var 31) (.var 35))))))))))) (.add (.mul (.var 10) (.add (.var 20) (.add (.mul (.var 22) (.add (.mul (.var 32) (.var 34)) (.neg (.mul (.var 33) (.var 35))))) (.neg (.mul (.var 23) (.add (.mul (.var 32) (.var 35)) (.mul (.var 33) (.var 34)))))))) (.neg (.mul (.var 11) (.add (.var 21) (.add (.mul (.var 22) (.add (.mul (.var 32) (.var 35)) (.mul (.var 33) (.var 34)))) (.mul (.var 23) (.add (.mul (.var 32) (.var 34)) (.neg (.mul (.var 33) (.var 35))))))))))))
      (e2 := (.add (.add (.add (.add (.add (.add (.var 0) (.add (.mul (.var 2) (.var 12)) (.neg (.mul (.var 3) (.var 13))))) (.add (.mul (.var 4) (.var 14)) (.neg (.mul (.var 5) (.var 15))))) (.add (.mul (.var 6) (.var 16)) (.neg (.mul (.var 7) (.var 17))))) (.add (.mul (.var 8) (.var 18)) (.neg (.mul (.var 9) (.var 19))))) (.add (.mul (.var 10) (.var 20)) (.neg (.mul (.var 11) (.var 21))))) (.add (.mul (.var 22) (.add (.mul (.add (.add (.add (.add (.add (.mul (.var 2) (.var 24)) (.neg (.mul (.var 3) (.var 25)))) (.add (.mul (.var 4) (.var 26)) (.neg (.mul (.var 5) (.var 27))))) (.add (.mul (.var 6) (.var 28)) (.neg (.mul (.var 7) (.var 29))))) (.add (.mul (.var 8) (.var 30)) (.neg (.mul (.var 9) (.var 31))))) (.add (.mul (.var 10) (.var 32)) (.neg (.mul (.var 11) (.var 33))))) (.var 34)) (.neg (.mul (.add (.add (.add (.add (.add (.mul (.var 2) (.var 25)) (.mul (.var 3) (.var 24))) (.add (.mul (.var 4) (.var 27)) (.mul (.var 5) (.var 26)))) (.add (.mul (.var 6) (.var 29)) (.mul (.var 7) (.var 28)))) (.add (.mul (.var 8) (.var 31)) (.mul (.var 9) (.var 30)))) (.add (.mul (.var 10) (.var 33)) (.mul (.var 11) (.var 32)))) (.var 35))))) (.neg (.mul (.var 23) (.add (.mul (.add (.add (.add (.add (.add (.mul (.var 2) (.var 24)) (.neg (.mul (.var 3) (.var 25)))) (.add (.mul (.var 4) (.var 26)) (.neg (.mul (.var 5) (.var 27))))) (.add (.mul (.var 6) (.var 28)) (.neg (.mul (.var 7) (.var 29))))) (.add (.mul (.var 8) (.var 30)) (.neg (.mul (.var 9) (.var 31))))) (.add (.mul (.var 10) (.var 32)) (.neg (.mul (.var 11) (.var 33))))) (.var 35)) (.mul (.add (.add (.add (.add (.add (.mul (.var 2) (.var 25)) (.mul (.var 3) (.var 24))) (.add (.mul (.var 4) (.var 27)) (.mul (.var 5) (.var 26)))) (.add (.mul (.var 6) (.var 29)) (.mul (.var 7) (.var 28)))) (.add (.mul (.var 8) (.var 31)) (.mul (.var 9) (.var 30)))) (.add (.mul (.var 10) (.var 33)) (.mul (.var 11) (.var 32)))) (.var 34))))))))
      (by decide +kernel),
    RE.eqvQ [(c0).re, (c0).im, (c1).re, (c1).im, (c2).re, (c2).im, (c3).re, (c3).im, (c4).re, (c4).im, (c5).re, (c5).im, (A1).re, (A1).im, (A2).re, (A2).im, (A3).re, (A3).im, (A4).re, (A4).im, (A5).re, (A5).im, (e).re, (e).im, (p1).re, (p1).im, (p2).re, (p2).im, (p3).re, (p3).im, (p4).re, (p4).im, (p5).re, (p5).im, (l).re, (l).im]
      (e1 := (.add (.add (.add (.add (.add (.var 1) (.add (.mul (.var 2) (.add (.var 13) (.add (.mul (.var 22) (.add (.mul (.var 24) (.var 35)) (.mul (.var 25) (.var 34)))) (.mul (.var 23) (.add (.mul (.var 24) (.var 34)) (.neg (.mul (.var 25) (.var 35)))))))) (.mul (.var 3) (.add (.var 12) (.add (.mul (.var 22) (.add (.mul (.var 24) (.var 34)) (.neg (.mul (.var 25) (.var 35))))) (.neg (.mul (.var 23) (.add (.mul (.var 24) (.var 35)) (.mul (.var 25) (.var 34)))))))))) (.add (.mul (.var 4) (.add (.var 15) (.add (.mul (.var 22) (.add (.mul (.var 26) (.var 35)) (.mul (.var 27) (.var 34)))) (.mul (.var 23) (.add (.mul (.var 26) (.var 34)) (.neg (.mul (.var 27) (.var 35)))))))) (.mul (.var 5) (.add (.var 14) (.add (.mul (.var 22) (.add (.mul (.var 26) (.var 34)) (.neg (.mul (.var 27) (.var 35))))) (.neg (.mul (.var 23) (.add (.mul (.var 26) (.var 35)) (.mul (.var 27) (.var 34)))))))))) (.add (.mul (.var 6) (.add (.var 17) (.add (.mul (.var 22) (.add (.mul (.var 28) (.var 35)) (.mul (.var 29) (.var 34)))) (.mul (.var 23) (.add (.mul (.var 28) (.var 34)) (.neg (.mul (.var 29) (.var 35)))))))) (.mul (.var 7) (.add (.var 16) (.add (.mul (.var 22) (.add (.mul (.var 28) (.var 34)) (.neg (.mul (.var 29) (.var 35))))) (.neg (.mul (.var 23) (.add (.mul (.var 28) (.var 35)) (.mul (.var 29) (.var 34)))))))))) (.add (.mul (.var 8) (.add (.var 19) (.add (.mul (.var 22) (.add (.mul (.var 30) (.var 35)) (.mul (.var 31) (.var 34)))) (.mul (.var 23) (.add (.mul (.var 30) (.var 34)) (.neg (.mul (.var 31) (.var 35)))))))) (.mul (.var 9) (.add (.var 18) (.add (.mul (.var 22) (.add (.mul (.var 30) (.var 34)) (.neg (.mul (.var 31) (.var 35))))) (.neg (.mul (.var 23) (.add (.mul (.var 30) (.var 35)) (.mul (.var 31) (.var 34)))))))))) (.add (.mul (.var 10) (.add (.var 21) (.add (.mul (.var 22) (.add (.mul (.var 32) (.var 35)) (.mul (.var 33) (.var 34)))) (.mul (.var 23) (.add (.mul (.var 32) (.var 34)) (.neg (.mul (.var 33) (.var 35)))))))) (.mul (.var 11) (.add (.var 20) (.add (.mul (.var 22) (.add (.mul (.var 32) (.var 34)) (.neg (.mul (.var 33) (.var 35))))) (.neg (.mul (.var 23) (.add (.mul (.var 32) (.var 35)) (.mul (.var 33) (.var 34)))))))))))
      (e2 := (.add (.add (.add (.add (.add (.add (.var 1) (.add (.mul (.var 2) (.var 13)) (.mul (.var 3) (.var 12)))) (.add (.mul (.var 4) (.var 15)) (.mul (.var 5) (.var 14)))) (.add (.mul (.var 6) (.var 17)) (.mul (.var 7) (.var 16)))) (.add (.mul (.var 8) (.var 19)) (.mul (.var 9) (.var 18)))) (.add (.mul (.var 10) (.var 21)) (.mul (.var 11) (.var 20)))) (.add (.mul (.var 22) (.add (.mul (.add (.add (.add (.add (.add (.mul (.var 2) (.var 24)) (.neg (.mul (.var 3) (.var 25)))) (.add (.mul (.var 4) (.var 26)) (.neg (.mul (.var 5) (.var 27))))) (.add (.mul (.var 6) (.var 28)) (.neg (.mul (.var 7) (.var 29))))) (.add (.mul (.var 8) (.var 30)) (.neg (.mul (.var 9) (.var 31))))) (.add (.mul (.var 10) (.var 32)) (.neg (.mul (.var 11) (.var 33))))) (.var 35)) (.mul (.add (.add (.add (.add (.add (.mul (.var 2) (.var 25)) (.mul (.var 3) (.var 24))) (.add (.mul (.var 4) (.var 27)) (.mul (.var 5) (.var 26)))) (.add (.mul (.var 6) (.var 29)) (.mul (.var 7) (.var 28)))) (.add (.mul (.var 8) (.var 31)) (.mul (.var 9) (.var 30)))) (.add (.mul (.var 10) (.var 33)) (.mul (.var 11) (.var 32)))) (.var 34)))) (.mul (.var 23) (.add (.mul (.add (.add (.add (.add (.add (.mul (.var 2) (.var 24)) (.neg (.mul (.var 3) (.var 25)))) (.add (.mul (.var 4) (.var 26)) (.neg (.mul (.var 5) (.var 27))))) (.add (.mul (.var 6) (.var 28)) (.neg (.mul (.var 7) (.var 29))))) (.add (.mul (.var 8) (.var 30)) (.neg (.mul (.var 9) (.var 31))))) (.add (.mul (.var 10) (.var 32)) (.neg (.mul (.var 11) (.var 33))))) (.var 34)) (.neg (.mul (.add (.add (.add (.add (.add (.mul (.var 2) (.var 25)) (.mul (.var 3) (.var 24))) (.add (.mul (.var 4) (.var 27)) (.mul (.var 5) (.var 26)))) (.add (.mul (.var 6) (.var 29)) (.mul (.var 7) (.var 28)))) (.add (.mul (.var 8) (.var 31)) (.mul (.var 9) (.var 30)))) (.add (.mul (.var 10) (.var 33)) (.mul (.var 11) (.var 32)))) (.var 35))))))))
      (by decide +kernel)⟩

theorem tay_four_alg (c0 e1 e2 e3 e4 l1 l2 l3 l4 : C) :
    Eqv (c0 + (ofR (R.ofQ 1) * (-c0 * ofR (R.ofQ 1)) + e1 * (ofR (R.ofQ 0) * l1) + e2 * (ofR (R.ofQ 0) * l2) + e3 * (ofR (R.ofQ 0) * l3) + e4 * (ofR (R.ofQ 0) * l4)))
      (ofR (R.ofQ 0)) :=
  ⟨RE.eqvQ [(c0).re, (c0).im, (e1).re, (e1).im, (e2).re, (e2).im, (e3).re, (e3).im, (e4).re, (e4).im, (l1).re, (l1).im, (l2).re, (l2).im, (l3).re, (l3).im, (l4).re, (l4).im]
      (e1 := (.add (.var 0) (.add (.add (.add (.add (.add (.mul (.const 1) (.add (.mul (.neg (.var 0)) (.const 1)) (.neg (.mul (.neg (.var 1)) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.neg (.var 0)) (.const 0)) (.mul (.neg (.var 1)) (.const 1)))))) (.add (.mul (.var 2) (.add (.mul (.const 0) (.var 10)) (.neg (.mul (.const 0) (.var 11))))) (.neg (.mul (.var 3) (.add (.mul (.const 0) (.var 11)) (.mul (.const 0) (.var 10))))))) (.add (.mul (.var 4) (.add (.mul (.const 0) (.var 12)) (.neg (.mul (.const 0) (.var 13))))) (.neg (.mul (.var 5) (.add (.mul (.const 0) (.var 13)) (.mul (.const 0) (.var 12))))))) (.add (.mul (.var 6) (.add (.mul (.const 0) (.var 14)) (.neg (.mul (.const 0) (.var 15))))) (.neg (.mul (.var 7) (.add (.mul (.const 0) (.var 15)) (.mul (.const 0) (.var 14))))))) (.add (.mul (.var 8) (.add (.mul (.const 0) (.var 16)) (.neg (.mul (.const 0) (.var 17))))) (.neg (.mul (.var 9) (.add (.mul (.const 0) (.var 17)) (.mul (.const 0) (.var 16)))))))))
      (e2 := (.const 0))
      (by decide +kernel),
    RE.eqvQ [(c0).re, (c0).im, (e1).re, (e1).im, (e2).re, (e2).im, (e3).re, (e3).im, (e4).re, (e4).im, (l1).re, (l1).im, (l2).re, (l2).im, (l3).re, (l3).im, (l4).re, (l4).im]
      (e1 := (.add (.var 1) (.add (.add (.add (.add (.add (.mul (.const 1) (.add (.mul (.neg (.var 0)) (.const 0)) (.mul (.neg (.var 1)) (.const 1)))) (.mul (.const 0) (.add (.mul (.neg (.var 0)) (.const 1)) (.neg (.mul (.neg (.var 1)) (.const 0)))))) (.add (.mul (.var 2) (.add (.mul (.const 0) (.var 11)) (.mul (.const 0) (.var 10)))) (.mul (.var 3) (.add (.mul (.const 0) (.var 10)) (.neg (.mul (.const 0) (.var 11))))))) (.add (.mul (.var 4) (.add (.mul (.const 0) (.var 13)) (.mul (.const 0) (.var 12)))) (.mul (.var 5) (.add (.mul (.const 0) (.var 12)) (.neg (.mul (.const 0) (.var 13))))))) (.add (.mul (.var 6) (.add (.mul (.const 0) (.var 15)) (.mul (.const 0) (.var 14)))) (.mul (.var 7) (.add (.mul (.const 0) (.var 14)) (.neg (.mul (.const 0) (.var 15))))))) (.add (.mul (.var 8) (.add (.mul (.const 0) (.var 17)) (.mul (.const 0) (.var 16)))) (.mul (.var 9) (.add (.mul (.const 0) (.var 16)) (.neg (.mul (.const 0) (.var 17)))))))))
      (e2 := (.const 0))
      (by decide +kernel)⟩

theorem tay_assoc_alg (a b c : C) :
    Eqv (a + (b + c))
      ((a + b) + c) :=
  ⟨RE.eqvQ [(a).re, (a).im, (b).re, (b).im, (c).re, (c).im]
      (e1 := (.add (.var 0) (.add (.var 2) (.var 4))))
      (e2 := (.add (.add (.var 0) (.var 2)) (.var 4)))
      (by decide +kernel),
    RE.eqvQ [(a).re, (a).im, (b).re, (b).im, (c).re, (c).im]
      (e1 := (.add (.var 1) (.add (.var 3) (.var 5))))
      (e2 := (.add (.add (.var 1) (.var 3)) (.var 5)))
      (by decide +kernel)⟩

theorem tay_zadd_alg (a : C) :
    Eqv (ofR (R.ofQ 0) + a)
      (a) :=
  ⟨RE.eqvQ [(a).re, (a).im]
      (e1 := (.add (.const 0) (.var 0)))
      (e2 := (.var 0))
      (by decide +kernel),
    RE.eqvQ [(a).re, (a).im]
      (e1 := (.add (.const 0) (.var 1)))
      (e2 := (.var 1))
      (by decide +kernel)⟩

theorem tay_ibase_alg (i e S l : C) :
    Eqv (i * (e * (S * l)))
      (e * ((i * S) * l)) :=
  ⟨RE.eqvQ [(i).re, (i).im, (e).re, (e).im, (S).re, (S).im, (l).re, (l).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))))
      (e2 := (.add (.mul (.var 2) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6)))))))
      (by decide +kernel),
    RE.eqvQ [(i).re, (i).im, (e).re, (e).im, (S).re, (S).im, (l).re, (l).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))))
      (e2 := (.add (.mul (.var 2) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6)))) (.mul (.var 3) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))))))
      (by decide +kernel)⟩

theorem tay_istep_alg (i A e S l : C) :
    Eqv (i * (A + e * (S * l)))
      (i * A + e * ((i * S) * l)) :=
  ⟨RE.eqvQ [(i).re, (i).im, (A).re, (A).im, (e).re, (e).im, (S).re, (S).im, (l).re, (l).im]
      (e1 := (.add (.mul (.var 0) (.add (.var 2) (.add (.mul (.var 4) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))) (.neg (.mul (.var 5) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))))))) (.neg (.mul (.var 1) (.add (.var 3) (.add (.mul (.var 4) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))) (.mul (.var 5) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))))))))))
      (e2 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 9))))) (.neg (.mul (.var 5) (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 8))))))))
      (by decide +kernel),
    RE.eqvQ [(i).re, (i).im, (A).re, (A).im, (e).re, (e).im, (S).re, (S).im, (l).re, (l).im]
      (e1 := (.add (.mul (.var 0) (.add (.var 3) (.add (.mul (.var 4) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))) (.mul (.var 5) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))))))) (.mul (.var 1) (.add (.var 2) (.add (.mul (.var 4) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))) (.neg (.mul (.var 5) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))))))))
      (e2 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 8)))) (.mul (.var 5) (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 9))))))))
      (by decide +kernel)⟩

theorem tay_split_alg (F T : C) :
    Eqv (F)
      (T + (F + -T)) :=
  ⟨RE.eqvQ [(F).re, (F).im, (T).re, (T).im]
      (e1 := (.var 0))
      (e2 := (.add (.var 2) (.add (.var 0) (.neg (.var 2)))))
      (by decide +kernel),
    RE.eqvQ [(F).re, (F).im, (T).re, (T).im]
      (e1 := (.var 1))
      (e2 := (.add (.var 3) (.add (.var 1) (.neg (.var 3)))))
      (by decide +kernel)⟩

theorem tay_term_alg (i N T Rm m : C) :
    Eqv (i * (N * ((T + Rm) * m)))
      (N * ((i * T + i * Rm) * m)) :=
  ⟨RE.eqvQ [(i).re, (i).im, (N).re, (N).im, (T).re, (T).im, (Rm).re, (Rm).im, (m).re, (m).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.add (.var 4) (.var 6)) (.var 8)) (.neg (.mul (.add (.var 5) (.var 7)) (.var 9))))) (.neg (.mul (.var 3) (.add (.mul (.add (.var 4) (.var 6)) (.var 9)) (.mul (.add (.var 5) (.var 7)) (.var 8))))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.add (.var 4) (.var 6)) (.var 9)) (.mul (.add (.var 5) (.var 7)) (.var 8)))) (.mul (.var 3) (.add (.mul (.add (.var 4) (.var 6)) (.var 8)) (.neg (.mul (.add (.var 5) (.var 7)) (.var 9))))))))))
      (e2 := (.add (.mul (.var 2) (.add (.mul (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))) (.var 8)) (.neg (.mul (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))) (.var 9))))) (.neg (.mul (.var 3) (.add (.mul (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))) (.var 9)) (.mul (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))) (.var 8)))))))
      (by decide +kernel),
    RE.eqvQ [(i).re, (i).im, (N).re, (N).im, (T).re, (T).im, (Rm).re, (Rm).im, (m).re, (m).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.add (.var 4) (.var 6)) (.var 9)) (.mul (.add (.var 5) (.var 7)) (.var 8)))) (.mul (.var 3) (.add (.mul (.add (.var 4) (.var 6)) (.var 8)) (.neg (.mul (.add (.var 5) (.var 7)) (.var 9))))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.add (.var 4) (.var 6)) (.var 8)) (.neg (.mul (.add (.var 5) (.var 7)) (.var 9))))) (.neg (.mul (.var 3) (.add (.mul (.add (.var 4) (.var 6)) (.var 9)) (.mul (.add (.var 5) (.var 7)) (.var 8)))))))))
      (e2 := (.add (.mul (.var 2) (.add (.mul (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))) (.var 9)) (.mul (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))) (.var 8)))) (.mul (.var 3) (.add (.mul (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))) (.var 8)) (.neg (.mul (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))) (.var 9)))))))
      (by decide +kernel)⟩


/-- **`c₀ + Σᵢ cᵢ T_K(βᵢL) = c₀ + Σ_{k ≤ K} S_k Lᵏ/k!`.** -/
theorem emTK_eqv (s : C) (L : R) : ∀ K, Eqv (emTK s L K) (emc0 s + tayF s L K)
  | 0 => by
    have d := fun (b : C) => mul_respects (eqv_refl (ecoef 0)) (pow_mulC b (ofR L) 0)
    exact eqv_trans (add_respects (add_respects (add_respects (add_respects (add_respects (eqv_refl _)
      (mul_respects (eqv_refl _) (d _))) (mul_respects (eqv_refl _) (d _))) (mul_respects (eqv_refl _) (d _)))
      (mul_respects (eqv_refl _) (d _))) (mul_respects (eqv_refl _) (d _)))
      (tay_base_alg _ _ _ _ _ _ _ _ _ _ _ _ _)
  | K + 1 => by
    have d := fun (b : C) => add_respects (eqv_refl (psumN ecoef (b * ofR L) K))
      (mul_respects (eqv_refl (ecoef (K + 1))) (pow_mulC b (ofR L) (K + 1)))
    refine eqv_trans (add_respects (add_respects (add_respects (add_respects (add_respects (eqv_refl _)
      (mul_respects (eqv_refl _) (d _))) (mul_respects (eqv_refl _) (d _))) (mul_respects (eqv_refl _) (d _)))
      (mul_respects (eqv_refl _) (d _))) (mul_respects (eqv_refl _) (d _)))
      (eqv_trans (tay_step_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_)
    exact eqv_trans (add_respects (emTK_eqv s L K) (eqv_refl _)) (eqv_symm (tay_assoc_alg _ _ _))

/-- One remainder term, with the factorial: `‖c (e^{βL} − T_K(βL))‖ ≤ C_B · ((S+2)L)^{K+1}/(K+1)! · e`. -/
theorem emterm_bdK {c β : C} {L : R} {CB S : Nat} (hc : R.Le (n1 c) (R.ofQ (qn CB)))
    (hβ : R.Le (n1 β) (R.ofQ (qn (S + 2)))) (hL0 : R.Le (R.ofQ 0) L)
    (hSL : R.Le (R.ofQ (qn (S + 2)) * L) (R.ofQ (qn 1))) (K : Nat) :
    R.Le (n1 (c * (cexp (β * ofR L) + -psumN ecoef (β * ofR L) K)))
      (R.ofQ (qn CB) * (R.ofQ (tm (qn 1) (K + 1)) * (R.pw (R.ofQ (qn (S + 2)) * L) (K + 1) * R.ofQ (qn (eB 1))))) := by
  have hw : R.Le (n1 (β * ofR L)) (R.ofQ (qn (S + 2)) * L) :=
    R.le_trans (n1_mul_le _ _) (rmul_le2 hβ (R.le_of_eqv (R.eqv_trans (n1_ofR L) (R.abs_of_nonneg' hL0)))
      (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))
  have hr := exp_remKs (β * ofR L) K
  have hp := R.pw_mono (n1_nonneg _) hw (K + 1)
  have he : R.Le (R.exp (n1 (β * ofR L))) (R.ofQ (qn (eB 1))) :=
    R.le_trans (R.exp_mono (R.le_trans hw hSL)) (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _))
  have hP0 := R.pw_nonneg (n1_nonneg (β * ofR L)) (K + 1)
  have hE0 := R.exp_nonneg (n1 (β * ofR L))
  have ht0 : R.Le (R.ofQ 0) (R.ofQ (tm (qn 1) (K + 1))) := R.ofQ_le (tm_nonneg 1 _)
  exact R.le_trans (n1_mul_le _ _) (rmul_le2 hc (R.le_trans hr (R.mul_le_mul_left ht0 (rmul_le2 hp he
    (R.pw_nonneg (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hL0) (K + 1)) hE0))) (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))

/-- The crude constant of the order-`K` remainder: `5 C_B(S) (K+1)!⁻¹ (S+2)^{K+1} e`. -/
abbrev emCK (S K : Nat) : Q := qn (5 * emCB S) * (tm (qn 1) (K + 1) * (qn ((S + 2) ^ (K + 1)) * qn (eB 1)))

/-- **`‖F(s, L) − (c₀ + Σ_{k ≤ K} S_k Lᵏ/k!)‖ ≤ 5 C_B(S) ((S+2)L)^{K+1}/(K+1)! e`** for `‖s‖ ≤ S`, `0 ≤ L`, `(S+2)L ≤ 1`. -/
theorem ty_re1 (v0 : Q) (S : Nat) :
    Q.Eqv ((((((qn (emCB S)) * (v0)) + ((qn (emCB S)) * (v0))) + ((qn (emCB S)) * (v0))) + ((qn (emCB S)) * (v0))) + ((qn (emCB S)) * (v0))) ((qn (5 * emCB S)) * (v0)) := by pring

theorem emF_tay {S : Nat} {s : C} (hS : R.Le (n1 s) (R.ofQ (qn S))) {L : R} (hL0 : R.Le (R.ofQ 0) L)
    (hSL : R.Le (R.ofQ (qn (S + 2)) * L) (R.ofQ (qn 1))) (K : Nat) :
    R.Le (n1 (emF s L + -(emc0 s + tayF s L K)))
      (R.ofQ (qn (5 * emCB S)) * (R.ofQ (tm (qn 1) (K + 1)) * (R.pw (R.ofQ (qn (S + 2)) * L) (K + 1) * R.ofQ (qn (eB 1))))) := by
  obtain ⟨_, c1, c2, c3, c4, c5⟩ := emc_bd hS
  have b1 : R.Le (n1 emb1) (R.ofQ (qn (S + 2))) := R.le_trans one_le_mq1 (mqle (Nat.succ_le_succ (Nat.zero_le (S + 1))))
  have b2 : R.Le (n1 emb2) (R.ofQ (qn (S + 2))) :=
    R.le_trans (norm_q_le2) (mqle (Nat.le_add_left 2 S))
  have b3 : R.Le (n1 (emb3 s)) (R.ofQ (qn (S + 2))) :=
    R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add one_le_mq1 (R.le_of_eqv_of_le (n1_neg _) hS))
      (R.le_trans (R.le_of_eqv (mq_addR _ _)) (mqle (Nat.le_trans (Nat.le_of_eq (Nat.add_comm 1 S)) (Nat.le_succ _)))))
  have b4 : R.Le (n1 (emb4 s)) (R.ofQ (qn (S + 2))) := R.le_of_eqv_of_le (n1_neg _) (R.le_trans hS (mqle (Nat.le_add_right S 2)))
  have b5 : R.Le (n1 (emb5 s)) (R.ofQ (qn (S + 2))) :=
    R.le_of_eqv_of_le (n1_neg _) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add hS one_le_mq1)
      (R.le_trans (R.le_of_eqv (mq_addR _ _)) (mqle (Nat.le_succ (S + 1))))))
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm (emTK_eqv s L K))))
    (emFT_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))
    (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add
      (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add
        (emterm_bdK c1 b1 hL0 hSL K) (emterm_bdK c2 b2 hL0 hSL K))) (emterm_bdK c3 b3 hL0 hSL K))) (emterm_bdK c4 b4 hL0 hSL K)))
      (emterm_bdK c5 b5 hL0 hSL K)) (R.le_of_eqv ?_)))
  exact RE.eqv [R.ofQ (tm (qn 1) (K + 1)) * (R.pw (R.ofQ (qn (S + 2)) * L) (K + 1) * R.ofQ (qn (eB 1)))]
    (e1 := .add (.add (.add (.add (.mul (.const (qn (emCB S))) (.var 0)) (.mul (.const (qn (emCB S))) (.var 0)))
      (.mul (.const (qn (emCB S))) (.var 0))) (.mul (.const (qn (emCB S))) (.var 0))) (.mul (.const (qn (emCB S))) (.var 0)))
    (e2 := .mul (.const (qn (5 * emCB S))) (.var 0)) fun v => ty_re1 (v 0) S

/-- `Σ_{5 ≤ k ≤ K'+5} S_k Lᵏ/k!`. -/
def tayF5 (s : C) (L : R) : Nat → C
  | 0 => ecoef 5 * (emSK s 5 * pow (ofR L) 5)
  | K + 1 => tayF5 s L K + ecoef (K + 6) * (emSK s (K + 6) * pow (ofR L) (K + 6))

/-- The first five terms cancel `c₀`: `c₀ + Σ_{k ≤ 4} S_k Lᵏ/k! = 0` (`C.emS0K` … `C.emS4K`). -/
theorem tayF_four (s : C) (L : R) : Eqv (emc0 s + tayF s L 4) (ofR (R.ofQ 0)) := by
  show Eqv (emc0 s + (ecoef 0 * (emSK s 0 * pow (ofR L) 0) + ecoef 1 * (emSK s 1 * pow (ofR L) 1) +
    ecoef 2 * (emSK s 2 * pow (ofR L) 2) + ecoef 3 * (emSK s 3 * pow (ofR L) 3) + ecoef 4 * (emSK s 4 * pow (ofR L) 4))) _
  have e0 : Eqv (ecoef 0) (ofR (R.ofQ 1)) := eqv_refl _
  have l0 : Eqv (pow (ofR L) 0) (ofR (R.ofQ 1)) := eqv_refl _
  refine eqv_trans (add_respects (eqv_refl _) (add_respects (add_respects (add_respects (add_respects
    (mul_respects e0 (mul_respects (emS0K s) l0)) (mul_respects (eqv_refl _) (mul_respects (emS1K s) (eqv_refl _))))
    (mul_respects (eqv_refl _) (mul_respects (emS2K s) (eqv_refl _))))
    (mul_respects (eqv_refl _) (mul_respects (emS3K s) (eqv_refl _))))
    (mul_respects (eqv_refl _) (mul_respects (emS4K s) (eqv_refl _))))) ?_
  exact tay_four_alg _ _ _ _ _ _ _ _ _

/-- **The partial sums start at `k = 5`**: `c₀ + Σ_{k ≤ K'+5} S_k Lᵏ/k! = Σ_{5 ≤ k ≤ K'+5} S_k Lᵏ/k!`. -/
theorem tayF_split (s : C) (L : R) : ∀ K', Eqv (emc0 s + tayF s L (K' + 5)) (tayF5 s L K')
  | 0 => by
    show Eqv (emc0 s + (tayF s L 4 + ecoef 5 * (emSK s 5 * pow (ofR L) 5))) _
    exact eqv_trans (tay_assoc_alg _ _ _) (eqv_trans (add_respects (tayF_four s L) (eqv_refl _)) (tay_zadd_alg _))
  | K' + 1 => by
    show Eqv (emc0 s + (tayF s L (K' + 5) + ecoef (K' + 6) * (emSK s (K' + 6) * pow (ofR L) (K' + 6))))
      (tayF5 s L K' + ecoef (K' + 6) * (emSK s (K' + 6) * pow (ofR L) (K' + 6)))
    exact eqv_trans (tay_assoc_alg _ _ _) (add_respects (tayF_split s L K') (eqv_refl _))

/-- **The exact coefficients divided by `s − 1`**: `d_k = S_k/(s−1)`. -/
abbrev dcoef (s : C) (a : Apart0 (s + -ofR (R.ofQ 1))) (k : Nat) : C := invA (s + -ofR (R.ofQ 1)) a * emSK s k

/-- `Σ_{5 ≤ k ≤ K'+5} d_k Lᵏ/k!`. -/
def dtay (s : C) (a : Apart0 (s + -ofR (R.ofQ 1))) (L : R) : Nat → C
  | 0 => ecoef 5 * (dcoef s a 5 * pow (ofR L) 5)
  | K + 1 => dtay s a L K + ecoef (K + 6) * (dcoef s a (K + 6) * pow (ofR L) (K + 6))

theorem dtay_eqv (s : C) (a : Apart0 (s + -ofR (R.ofQ 1))) (L : R) :
    ∀ K', Eqv (invA (s + -ofR (R.ofQ 1)) a * tayF5 s L K') (dtay s a L K')
  | 0 => tay_ibase_alg _ _ _ _
  | K' + 1 => eqv_trans (tay_istep_alg _ _ _ _ _) (add_respects (dtay_eqv s a L K') (eqv_refl _))

theorem norm_ecoef_le (k : Nat) : R.Le (n1 (ecoef k)) (R.ofQ (tm (qn 1) k)) :=
  R.le_of_eqv (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.ofQ_le (tm_nonneg 1 k))))

/-- `‖Σ_k d_k Lᵏ/k!‖ ≤ Σ_k ‖d_k‖ Lᵏ/k!` for `0 ≤ L`. -/
theorem norm_dtay (s : C) (a : Apart0 (s + -ofR (R.ofQ 1))) {L : R} (hL0 : R.Le (R.ofQ 0) L) :
    ∀ K', R.Le (n1 (dtay s a L K'))
      (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw L (i + 5))) K')
  | 0 => by
    have hp := R.le_of_eqv_of_le (n1_respects (pow_ofR L 5))
      (R.le_of_eqv (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.pw_nonneg hL0 5))))
    exact R.le_trans (n1_mul_le _ _) (rmul_le2 (norm_ecoef_le 5) (R.le_trans (n1_mul_le _ _)
      (R.mul_le_mul_left (n1_nonneg _) hp)) (R.ofQ_le (tm_nonneg 1 _)) (n1_nonneg _))
  | K' + 1 => by
    have hp := R.le_of_eqv_of_le (n1_respects (pow_ofR L (K' + 6)))
      (R.le_of_eqv (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.pw_nonneg hL0 (K' + 6)))))
    exact R.le_trans (n1_add_le _ _) (R.add_le_add (norm_dtay s a hL0 K') (R.le_trans (n1_mul_le _ _)
      (rmul_le2 (norm_ecoef_le _) (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_left (n1_nonneg _) hp))
        (R.ofQ_le (tm_nonneg 1 _)) (n1_nonneg _))))

theorem sumR_mul_const (g : Nat → R) (c : R) : ∀ n, R.Eqv (R.sumR g n * c) (R.sumR (fun i => g i * c) n)
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans (RE.eqvQ [R.sumR g n, g (n + 1), c] (e1 := .mul (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) (by decide +kernel))
      (R.add_respects (sumR_mul_const g c n) (R.eqv_refl _))

theorem tay_add_nn {a b : R} (ha : R.Le (R.ofQ 0) a) (hb : R.Le (R.ofQ 0) b) : R.Le (R.ofQ 0) (a + b) :=
  R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) (by decide +kernel)))
    (R.add_le_add ha hb)

theorem sumR_nonneg {g : Nat → R} (h : ∀ i, R.Le (R.ofQ 0) (g i)) : ∀ n, R.Le (R.ofQ 0) (R.sumR g n)
  | 0 => h 0
  | n + 1 => tay_add_nn (sumR_nonneg h n) (h (n + 1))

/-- `L^{i+5} (n+1) ≤ (n+1)^{−(i+4)}` for `L ≤ 1/(n+1)`. -/
theorem ty_re2 (v0 : Q) (n : Nat) :
    Q.Eqv (((v0) * (invSucc n)) * (qn (n + 1))) (v0) := by pring

theorem pwL_shift {L : R} (hL0 : R.Le (R.ofQ 0) L) {n : Nat} (hLh : R.Le L (R.ofQ (invSucc n))) (k : Nat) :
    R.Le (R.pw L (k + 1) * R.ofQ (qn (n + 1))) (R.pw (R.ofQ (invSucc n)) k) := by
  have hp := R.pw_mono hL0 hLh (k + 1)
  refine R.le_trans (R.mul_le_mul_right_r hp (R.ofQ_le (Q.ofNat_nonneg _))) (R.le_of_eqv ?_)
  exact RE.eqv [R.pw (R.ofQ (invSucc n)) k] (e1 := .mul (.mul (.var 0) (.const (invSucc n))) (.const (qn (n + 1))))
    (e2 := .var 0) fun v => ty_re2 (v 0) n

/-- **The sharp term bound**: for `‖s‖ ≤ S`, `n + 1 ≥ S + 2`,
  `‖eₙ(s)‖ ≤ 2 (n+1)^{−Re s} (Σ_{i ≤ K'} ‖d_{i+5}‖ (n+1)^{−(i+4)}/(i+5)! + ‖1/(s−1)‖ C_{K'+5} (n+1)^{−(K'+5)})`. -/
theorem ty_re3 (v0 v1 : Q) (S K' : Nat) :
    Q.Eqv (((qn ((S + 2) ^ (K' + 5 + 1))) * (v0)) * (v1)) ((qn ((S + 2) ^ (K' + 5 + 1))) * ((v0) * (v1))) := by pring

theorem ty_re4 (v0 v1 v2 v3 : Q) (S : Nat) :
    Q.Eqv (((v0) + ((v1) * ((qn (5 * emCB S)) * (v2)))) * (v3)) (((v0) * (v3)) + ((v1) * ((qn (5 * emCB S)) * ((v2) * (v3))))) := by pring

theorem emterm_tay {S : Nat} {s : C} (hS : R.Le (n1 s) (R.ofQ (qn S))) (a : Apart0 (s + -ofR (R.ofQ 1)))
    {n : Nat} (hn : S + 2 ≤ n + 1) (K' : Nat) :
    R.Le (n1 (emtermK s n))
      (R.ofQ (qn 2) * R.rpowNeg s.re n *
        (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (R.ofQ (invSucc n)) (i + 4))) K' +
          n1 (invA (s + -ofR (R.ofQ 1)) a) * (R.ofQ (emCK S (K' + 5)) * R.pw (R.ofQ (invSucc n)) (K' + 5)))) := by
  have hL0 := lgap_nonneg n
  have hLh : R.Le (lgap n) (R.ofQ (invSucc n)) := R.lnat_gap_up n
  have hSh : R.Le (R.ofQ (qn (S + 2)) * R.ofQ (invSucc n)) (R.ofQ (qn 1)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qn (S + 2))) (.const (invSucc n)))
      (e2 := .const (qn (S + 2) * invSucc n)) fun _ => Q.eqv_refl' _)) (R.ofQ_le (mq_inv_le1 hn))
  have hSL : R.Le (R.ofQ (qn (S + 2)) * lgap n) (R.ofQ (qn 1)) :=
    R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hLh) hSh
  have hF := emF_tay hS hL0 hSL (K' + 5)
  have hh0 : R.Le (R.ofQ 0) (R.ofQ (invSucc n)) := R.ofQ_le (Q.invSucc_nonneg n)
  -- the crude remainder, with the factor `n + 1`
  have hcr : R.Le (R.ofQ (tm (qn 1) (K' + 5 + 1)) * (R.pw (R.ofQ (qn (S + 2)) * lgap n) (K' + 5 + 1) * R.ofQ (qn (eB 1))) *
      R.ofQ (qn (n + 1))) (R.ofQ (tm (qn 1) (K' + 5 + 1) * (qn ((S + 2) ^ (K' + 5 + 1)) * qn (eB 1))) *
        R.pw (R.ofQ (invSucc n)) (K' + 5)) := by
    have hp : R.Le (R.pw (R.ofQ (qn (S + 2)) * lgap n) (K' + 5 + 1) * R.ofQ (qn (n + 1)))
        (R.ofQ (qn ((S + 2) ^ (K' + 5 + 1))) * R.pw (R.ofQ (invSucc n)) (K' + 5)) := by
      refine R.le_trans (R.mul_le_mul_right_r (R.le_of_eqv (R.eqv_trans (R.pw_mul _ _ _)
        (R.mul_respects (pw_mq _ _) (R.eqv_refl _)))) (R.ofQ_le (Q.ofNat_nonneg _))) ?_
      refine R.le_trans (R.le_of_eqv (RE.eqv [R.pw (lgap n) (K' + 5 + 1), R.ofQ (qn (n + 1))]
        (e1 := .mul (.mul (.const (qn ((S + 2) ^ (K' + 5 + 1)))) (.var 0)) (.var 1))
        (e2 := .mul (.const (qn ((S + 2) ^ (K' + 5 + 1)))) (.mul (.var 0) (.var 1))) fun v => ty_re3 (v 0) (v 1) S K')) ?_
      exact R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (pwL_shift hL0 hLh (K' + 5))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.pw (R.ofQ (qn (S + 2)) * lgap n) (K' + 5 + 1), R.ofQ (qn (n + 1))]
      (e1 := .mul (.mul (.const (tm (qn 1) (K' + 5 + 1))) (.mul (.var 0) (.const (qn (eB 1))))) (.var 1))
      (e2 := .mul (.const (tm (qn 1) (K' + 5 + 1) * qn (eB 1))) (.mul (.var 0) (.var 1))) fun v => by show Q.Eqv (((tm (qn 1) (K' + 5 + 1)) * ((v 0) * (qn (eB 1)))) * (v 1)) ((tm (qn 1) (K' + 5 + 1) * qn (eB 1)) * ((v 0) * (v 1))); generalize qn (eB 1) = E; generalize v 0 = v0; generalize v 1 = v1; pring)) ?_
    refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.mul_nonneg (tm_nonneg 1 _) (Q.ofNat_nonneg _))) hp) (R.le_of_eqv ?_)
    generalize R.pw (R.ofQ (invSucc n)) (K' + 5) = P
    generalize eB 1 = E
    generalize tm (qn 1) (K' + 5 + 1) = T
    generalize (S + 2) ^ (K' + 5 + 1) = M
    exact RE.eqv [P] (e1 := .mul (.const (T * qn E)) (.mul (.const (qn M)) (.var 0)))
      (e2 := .mul (.const (T * (qn M * qn E))) (.var 0)) fun v => by
        show Q.Eqv ((T * qn E) * ((qn M) * (v 0))) ((T * (qn M * qn E)) * (v 0)); generalize v 0 = v0; pring
  -- the main sum, with the factor `n + 1`
  have hmain : R.Le (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (lgap n) (i + 5))) K' *
      R.ofQ (qn (n + 1)))
      (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (R.ofQ (invSucc n)) (i + 4))) K') := by
    refine R.le_of_eqv_of_le (sumR_mul_const _ _ K') (R.sumR_le fun i _ => ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqvQ [R.ofQ (tm (qn 1) (i + 5)), n1 (dcoef s a (i + 5)), R.pw (lgap n) (i + 5), R.ofQ (qn (n + 1))]
      (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.var 3)) (e2 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
      (by decide +kernel))) ?_
    exact R.mul_le_mul_left (R.ofQ_le (tm_nonneg 1 _)) (R.mul_le_mul_left (n1_nonneg _) (pwL_shift hL0 hLh (i + 4)))
  -- assemble
  have hinv0 := n1_nonneg (invA (s + -ofR (R.ofQ 1)) a)
  have hnp := n1_npowN_le s n
  have hN := norm_ofQ_le (n + 1)
  have hr0 : R.Le (R.ofQ 0) (R.rpowNeg s.re n) := R.exp_nonneg _
  have e := inv_cancel_alg (s + -ofR (R.ofQ 1)) (invA _ a) (emtermK s n) (mul_invA _ _)
  have eF := tay_split_alg (emF s (lgap n)) (emc0 s + tayF s (lgap n) (K' + 5))
  have eT := eqv_trans (mul_respects (eqv_refl (invA (s + -ofR (R.ofQ 1)) a)) (tayF_split s (lgap n) K')) (dtay_eqv s a (lgap n) K')
  have hD := norm_dtay s a hL0 K'
  have hT : R.Le (n1 (invA (s + -ofR (R.ofQ 1)) a * (emc0 s + tayF s (lgap n) (K' + 5)) +
      invA (s + -ofR (R.ofQ 1)) a * (emF s (lgap n) + -(emc0 s + tayF s (lgap n) (K' + 5)))))
      (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (lgap n) (i + 5))) K' +
        n1 (invA (s + -ofR (R.ofQ 1)) a) * (R.ofQ (qn (5 * emCB S)) * (R.ofQ (tm (qn 1) (K' + 5 + 1)) *
          (R.pw (R.ofQ (qn (S + 2)) * lgap n) (K' + 5 + 1) * R.ofQ (qn (eB 1)))))) :=
    R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (n1_respects eT) hD)
      (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_left hinv0 hF)))
  have hB0 : R.Le (R.ofQ 0) (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (lgap n) (i + 5))) K' +
      n1 (invA (s + -ofR (R.ofQ 1)) a) * (R.ofQ (qn (5 * emCB S)) * (R.ofQ (tm (qn 1) (K' + 5 + 1)) *
        (R.pw (R.ofQ (qn (S + 2)) * lgap n) (K' + 5 + 1) * R.ofQ (qn (eB 1)))))) :=
    tay_add_nn (sumR_nonneg (fun i => R.mul_nonneg (R.ofQ_le (tm_nonneg 1 _)) (R.mul_nonneg (n1_nonneg _)
      (R.pw_nonneg hL0 _))) K') (R.mul_nonneg hinv0 (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _))
        (R.mul_nonneg (R.ofQ_le (tm_nonneg 1 _)) (R.mul_nonneg (R.pw_nonneg (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hL0) _)
          (R.ofQ_le (Q.ofNat_nonneg _))))))
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans e (eqv_trans (mul_respects (eqv_refl _) (emterm_idK s n))
    (eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects eF (eqv_refl _))))
      (tay_term_alg _ _ _ _ _))))) ?_
  refine R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 hnp (R.le_trans (n1_mul_le _ _) (rmul_le2 hT hN hB0 (n1_nonneg _)))
    (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hr0) (n1_nonneg _)) ?_)
  -- distribute `n + 1`
  have h2 : R.Le (R.ofQ 0) (R.ofQ (qn 2) * R.rpowNeg s.re n) := R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hr0
  refine R.mul_le_mul_left h2 ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (lgap n) (i + 5))) K',
    n1 (invA (s + -ofR (R.ofQ 1)) a), R.ofQ (tm (qn 1) (K' + 5 + 1)) * (R.pw (R.ofQ (qn (S + 2)) * lgap n) (K' + 5 + 1) * R.ofQ (qn (eB 1))),
    R.ofQ (qn (n + 1))]
    (e1 := .mul (.add (.var 0) (.mul (.var 1) (.mul (.const (qn (5 * emCB S))) (.var 2)))) (.var 3))
    (e2 := .add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.mul (.const (qn (5 * emCB S))) (.mul (.var 2) (.var 3))))) fun v => ty_re4 (v 0) (v 1) (v 2) (v 3) S)) ?_
  refine R.add_le_add hmain (R.mul_le_mul_left hinv0 ?_)
  refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hcr) (R.le_of_eqv ?_)
  show R.Eqv _ (R.ofQ (qn (5 * emCB S) * (tm (qn 1) (K' + 5 + 1) * (qn ((S + 2) ^ (K' + 5 + 1)) * qn (eB 1)))) * _)
  generalize R.pw (R.ofQ (invSucc n)) (K' + 5) = P
  generalize eB 1 = E
  generalize tm (qn 1) (K' + 5 + 1) = T
  generalize (S + 2) ^ (K' + 5 + 1) = M
  generalize 5 * emCB S = C5
  exact RE.eqv [P] (e1 := .mul (.const (qn C5)) (.mul (.const (T * (qn M * qn E))) (.var 0)))
    (e2 := .mul (.const (qn C5 * (T * (qn M * qn E)))) (.var 0)) fun v => by
      show Q.Eqv ((qn C5) * ((T * (qn M * qn E)) * (v 0))) ((qn C5 * (T * (qn M * qn E))) * (v 0)); generalize v 0 = v0; pring

/-- `h^{k+2} ≤ h₀^k · h²` for `0 ≤ h ≤ h₀`. -/
theorem pw_split2 {h h0 : R} (hh0 : R.Le (R.ofQ 0) h) (hh : R.Le h h0) (k : Nat) :
    R.Le (R.pw h (k + 2)) (R.pw h0 k * (h * h)) := by
  have hp := R.pw_mono hh0 hh k
  refine R.le_trans (R.le_of_eqv (R.pw_add h k 2)) (R.le_trans (R.mul_le_mul_right_r hp (R.pw_nonneg hh0 2)) (R.le_of_eqv ?_))
  exact RE.eqvQ [R.pw h0 k, h] (e1 := .mul (.var 0) (.mul (.mul (.const 1) (.var 1)) (.var 1)))
    (e2 := .mul (.var 0) (.mul (.var 1) (.var 1))) (by decide +kernel)

/-- A series whose terms are `≤ A/(N₀+2+m)²` has sum `≤ A/(N₀+1)` (`C.qsq_tail`). -/
theorem tail_of_sq {f : Nat → C} {K j : Nat} (hf : DBound f K j) {A : R} (hA0 : R.Le (R.ofQ 0) A) (N0 : Nat)
    (ht : ∀ m, R.Le (n1 (f m)) (A * R.ofQ (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m)))) :
    R.Le (n1 (dLim f hf)) (A * R.ofQ (invSucc N0)) := by
  refine dLim_le_part hf fun M => ?_
  refine R.le_trans (norm_dsum_le _ M) (R.le_trans (R.sumR_le fun m _ => ht m) ?_)
  refine R.le_trans (R.le_of_eqv (R.sumR_smul A _ M)) ?_
  have hq := qsq_tail N0 M
  have hq' : R.Le (R.sumR (fun m => R.ofQ (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m))) M) (R.ofQ (invSucc N0)) :=
    R.le_trans (le_add_nn (R.ofQ_le (Q.invSucc_nonneg _))) hq
  exact R.mul_le_mul_left hA0 hq'

/-- **The sharp tail**: on `Re s ≥ 0`, `‖s‖ ≤ S`, `N₀ + 2 ≥ S + 2`,
  `‖Σ_m e_{N₀+1+m}(s)‖ ≤ 2 (N₀+2)^{−Re s} (N₀+1)^{−1} (Σ_{i ≤ K'} ‖d_{i+5}‖ (N₀+1)^{−(i+2)}/(i+5)! + ‖1/(s−1)‖ C_{K'+5} (N₀+1)^{−(K'+3)})`. -/
theorem emtail_tay {S N0 K j : Nat} {s : C} (hS : R.Le (n1 s) (R.ofQ (qn S))) (a : Apart0 (s + -ofR (R.ofQ 1)))
    (hσ : R.Le (R.ofQ 0) s.re) (hN0 : S + 2 ≤ N0 + 2)
    (hD : DBound (fun m => emtermK s (N0 + 1 + m)) K j) (K' : Nat) :
    R.Le (n1 (dLim _ hD))
      (R.ofQ (qn 2) * R.rpowNeg s.re (N0 + 1) *
        (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (R.ofQ (invSucc N0)) (i + 2))) K' +
          n1 (invA (s + -ofR (R.ofQ 1)) a) * (R.ofQ (emCK S (K' + 5)) * R.pw (R.ofQ (invSucc N0)) (K' + 3))) *
        R.ofQ (invSucc N0)) := by
  have hh00 : R.Le (R.ofQ 0) (R.ofQ (invSucc N0)) := R.ofQ_le (Q.invSucc_nonneg N0)
  have hinv0 := n1_nonneg (invA (s + -ofR (R.ofQ 1)) a)
  have hCK : R.Le (R.ofQ 0) (R.ofQ (emCK S (K' + 5))) :=
    R.ofQ_le (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.mul_nonneg (tm_nonneg 1 _) (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.ofNat_nonneg _))))
  -- the bracket at `n = N₀ + 1 + m` is at most the bracket at `N₀` times `h_n²`
  have hbr : ∀ m, R.Le (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) *
        R.pw (R.ofQ (invSucc (N0 + 1 + m))) (i + 4))) K' + n1 (invA (s + -ofR (R.ofQ 1)) a) *
          (R.ofQ (emCK S (K' + 5)) * R.pw (R.ofQ (invSucc (N0 + 1 + m))) (K' + 5)))
        ((R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (R.ofQ (invSucc N0)) (i + 2))) K' +
          n1 (invA (s + -ofR (R.ofQ 1)) a) * (R.ofQ (emCK S (K' + 5)) * R.pw (R.ofQ (invSucc N0)) (K' + 3))) *
          (R.ofQ (invSucc (N0 + 1 + m)) * R.ofQ (invSucc (N0 + 1 + m)))) := fun m => by
    have hh : Q.Le (invSucc (N0 + 1 + m)) (invSucc N0) := Q.invSucc_anti (Nat.le_trans (Nat.le_succ N0) (Nat.le_add_right _ m))
    have hhn : R.Le (R.ofQ 0) (R.ofQ (invSucc (N0 + 1 + m))) := R.ofQ_le (Q.invSucc_nonneg _)
    have hs1 : R.Le (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) *
        R.pw (R.ofQ (invSucc (N0 + 1 + m))) (i + 4))) K')
        (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (R.ofQ (invSucc N0)) (i + 2))) K' *
          (R.ofQ (invSucc (N0 + 1 + m)) * R.ofQ (invSucc (N0 + 1 + m)))) := by
      refine R.le_trans (R.sumR_le fun i _ => ?_) (R.le_of_eqv (R.eqv_symm (sumR_mul_const _ _ K')))
      refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (tm_nonneg 1 _)) (R.mul_le_mul_left (n1_nonneg _)
        (pw_split2 hhn (R.ofQ_le hh) (i + 2)))) (R.le_of_eqv ?_)
      exact RE.eqvQ [R.ofQ (tm (qn 1) (i + 5)), n1 (dcoef s a (i + 5)), R.pw (R.ofQ (invSucc N0)) (i + 2), R.ofQ (invSucc (N0 + 1 + m))]
        (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.mul (.var 3) (.var 3)))))
        (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 3) (.var 3))) (by decide +kernel)
    have hs2 : R.Le (n1 (invA (s + -ofR (R.ofQ 1)) a) * (R.ofQ (emCK S (K' + 5)) * R.pw (R.ofQ (invSucc (N0 + 1 + m))) (K' + 5)))
        (n1 (invA (s + -ofR (R.ofQ 1)) a) * (R.ofQ (emCK S (K' + 5)) * R.pw (R.ofQ (invSucc N0)) (K' + 3)) *
          (R.ofQ (invSucc (N0 + 1 + m)) * R.ofQ (invSucc (N0 + 1 + m)))) := by
      refine R.le_trans (R.mul_le_mul_left hinv0 (R.mul_le_mul_left hCK (pw_split2 hhn (R.ofQ_le hh) (K' + 3)))) (R.le_of_eqv ?_)
      exact RE.eqvQ [n1 (invA (s + -ofR (R.ofQ 1)) a), R.ofQ (emCK S (K' + 5)), R.pw (R.ofQ (invSucc N0)) (K' + 3), R.ofQ (invSucc (N0 + 1 + m))]
        (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.mul (.var 3) (.var 3)))))
        (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 3) (.var 3))) (by decide +kernel)
    refine R.le_trans (R.add_le_add hs1 hs2) (R.le_of_eqv ?_)
    exact RE.eqvQ [R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (R.ofQ (invSucc N0)) (i + 2))) K',
      n1 (invA (s + -ofR (R.ofQ 1)) a) * (R.ofQ (emCK S (K' + 5)) * R.pw (R.ofQ (invSucc N0)) (K' + 3)), R.ofQ (invSucc (N0 + 1 + m))]
      (e1 := .add (.mul (.var 0) (.mul (.var 2) (.var 2))) (.mul (.var 1) (.mul (.var 2) (.var 2))))
      (e2 := .mul (.add (.var 0) (.var 1)) (.mul (.var 2) (.var 2))) (by decide +kernel)
  have hB0 : R.Le (R.ofQ 0) (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (R.ofQ (invSucc N0)) (i + 2))) K' +
      n1 (invA (s + -ofR (R.ofQ 1)) a) * (R.ofQ (emCK S (K' + 5)) * R.pw (R.ofQ (invSucc N0)) (K' + 3))) :=
    tay_add_nn (sumR_nonneg (fun i => R.mul_nonneg (R.ofQ_le (tm_nonneg 1 _))
      (R.mul_nonneg (n1_nonneg _) (R.pw_nonneg hh00 _))) K') (R.mul_nonneg hinv0 (R.mul_nonneg hCK (R.pw_nonneg hh00 _)))
  generalize R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (R.ofQ (invSucc N0)) (i + 2))) K' +
      n1 (invA (s + -ofR (R.ofQ 1)) a) * (R.ofQ (emCK S (K' + 5)) * R.pw (R.ofQ (invSucc N0)) (K' + 3)) = B at hbr hB0 ⊢
  have hA0 : R.Le (R.ofQ 0) (R.ofQ (qn 2) * R.rpowNeg s.re (N0 + 1) * B) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.exp_nonneg _)) hB0
  refine tail_of_sq hD hA0 N0 fun m => ?_
  have h1 := emterm_tay hS a (n := N0 + 1 + m) (Nat.le_trans hN0 (Nat.succ_le_succ (Nat.le_add_right (N0 + 1) m))) K'
  have hr := R.rpow_mono_n hσ (Nat.le_add_right (N0 + 1) m)
  have hhn : R.Le (R.ofQ 0) (R.ofQ (invSucc (N0 + 1 + m))) := R.ofQ_le (Q.invSucc_nonneg _)
  have hsq : R.Eqv (R.ofQ (invSucc (N0 + 1 + m)) * R.ofQ (invSucc (N0 + 1 + m)))
      (R.ofQ (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m))) :=
    RE.eqv [] (e1 := .mul (.const (invSucc (N0 + 1 + m))) (.const (invSucc (N0 + 1 + m))))
      (e2 := .const (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m))) fun _ => Q.eqv_refl' _
  have hc0 : R.Le (R.ofQ 0) (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) *
      R.pw (R.ofQ (invSucc (N0 + 1 + m))) (i + 4))) K' + n1 (invA (s + -ofR (R.ofQ 1)) a) *
        (R.ofQ (emCK S (K' + 5)) * R.pw (R.ofQ (invSucc (N0 + 1 + m))) (K' + 5))) :=
    tay_add_nn (sumR_nonneg (fun i => R.mul_nonneg (R.ofQ_le (tm_nonneg 1 _)) (R.mul_nonneg (n1_nonneg _)
      (R.pw_nonneg hhn _))) K') (R.mul_nonneg hinv0 (R.mul_nonneg hCK (R.pw_nonneg hhn _)))
  refine R.le_trans h1 (R.le_trans (rmul_le2 (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hr) (hbr m)
    (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.exp_nonneg _)) hc0) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqvQ [R.ofQ (qn 2) * R.rpowNeg s.re (N0 + 1), B, R.ofQ (invSucc (N0 + 1 + m)) * R.ofQ (invSucc (N0 + 1 + m))]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (by decide +kernel))) ?_
  exact R.mul_le_mul_left hA0 (R.le_of_eqv hsq)

end C

end TDLean.PureReal
