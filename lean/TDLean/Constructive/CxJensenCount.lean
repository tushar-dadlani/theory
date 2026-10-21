/-
  TDLean.Constructive.CxJensenCount -- **Jensen's inequality as a root count**.

  If `(ρ²)^{B+1} · 2κMP < ((R − ρ)²/2)^{B+1} · m₀` and `m₀ ≤ |p(c)|²`, then a monic `p` has at most `B` roots
  within `ρ` of `c` (`Cx.jensen_count`: any sublist of its roots lying within `ρ` has length `≤ B`).
  Proof: otherwise Jensen applied to the first `B + 1` of them contradicts the hypothesis, so no division by
  `ρ^{2L}` is needed.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJensen

namespace TDLean.Constructive

open Q

namespace Cx

/-- **The Jensen count**: at most `B` roots of `p` within `ρ` of the centre. -/
theorem jensen_count {r : Rct} {px py : Q} {E0 M n : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
    (hpx : Q.Le (Q.abs px) (mq M)) (hpy : Q.Le (Q.abs py) (mq M)) (hbox : ∀ z, r.In z → PBox px py (2 * M) z)
    (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
    (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2)
    {p : List Cx} (hlen : p.length = n + 1) (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))
    {Rr ρ : Q} (hρ0 : Q.Le 0 ρ) (hρR : Q.Le ρ Rr) (hR : OnBd r fun z => R.Le (R.ofQ Rr) (norm (z + -ctr px py)))
    {Mb : R} (hMb : OnBd r fun z => R.Le (normSq (peval p z)) Mb)
    {m0 : R} (hm0 : R.Le m0 (normSq (peval p (ctr px py)))) {B : Nat}
    (hB : R.Lt (R.pw (R.ofQ (ρ * ρ)) (B + 1) * ((R.ofQ 2 * Mb) * R.ofQ (mq (2 * (E0 + 1))) *
        (R.ofQ (Q.abs (r.x2 - r.x1)) + R.ofQ (Q.abs (r.y2 - r.y1)))))
      (R.pw (R.ofQ ((Rr + -ρ) * (Rr + -ρ) * invSucc 1)) (B + 1) * m0))
    {L : List Cx} (hL : L.Sublist (pfactor n p hlen hlead).1)
    (hLρ : ∀ w, w ∈ L → R.Le (norm (w + -ctr px py)) (R.ofQ ρ)) : L.length ≤ B := by
  rcases Nat.lt_or_ge L.length (B + 1) with h | h
  · omega
  · exfalso
    have hl : (L.take (B + 1)).length = B + 1 := by rw [List.length_take]; omega
    have j := jensen hM hM1 hpx hpy hbox hx1 hx2 hy1 hy2 hlen hlead hρ0 hρR hR hMb
      ((List.take_sublist (B + 1) L).trans hL) (fun w hw => hLρ w (List.mem_of_mem_take hw))
    rw [hl] at j
    have hd0 : Q.Le 0 (Rr + -ρ) := Q.sub_nonneg' hρR
    have hA0 : R.Le (R.ofQ 0) (R.ofQ ((Rr + -ρ) * (Rr + -ρ) * invSucc 1)) :=
      R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg hd0 hd0) (invSucc_nonneg 1))
    exact R.not_lt_of_le (R.le_trans (R.mul_le_mul_left' (R.pw_nonneg hA0 _) hm0) j) hB

end Cx

end TDLean.Constructive
