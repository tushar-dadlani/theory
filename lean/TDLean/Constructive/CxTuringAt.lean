/-
  TDLean.Constructive.CxTuringAt -- **Turing's criterion at caller-chosen heights** (W685, practical Turing constants,
  part 34).

  The chain `zeta_logint_logJ → side_zlow_bd → turing_moment_logT → turing_certify_logT/_dom/_gam/_far` hid the two
  ingredients a computed instance has to name: the constants `K₁, K₀` (behind `∃`) and the heights (a pigeonhole line
  `iy ≤ zKc T` of `zC_line`, behind `∃`). Each link now has an `_at` form with `K₁ = 3`, `K₀ = 24` (W738; `8`, `28` in W737, `17`, `41` in W736, `44` in W735, was `75`, `449`) written out and the
  line `iy` plus the `|ζ|` lower bound on it (`hl`) as inputs; the old `∃` statements are corollaries. Here, on the
  line `iy = 0`, `zHt T 0 = T − ¼` (`zHt_zero`, symbolic in the grid size `zKc T`, which is never evaluated), so
  **`Cx.turing_certify_far0`** asks for `2y₁ = T₁ − ¼`, `2y₂ = T₂ − ¼` and a numerical `|ζ(σ + i(Tᵢ − ¼))| ≥ 1/(zLB Tᵢ + 1)`
  on `σ ∈ [½, 17/10]`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTuringFar
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

theorem yC_zero (y0 : Q) (S : Nat) : Q.Eqv (yC y0 S 0) y0 := by
  unfold yC Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring

/-- The line `iy = 0` is at height `T − ¼`. -/
theorem zHt_zero (T : Nat) : Q.Eqv (zHt T 0) (mq T + y0c) := Q.add_respects (Q.eqv_refl _) (yC_zero _ _)

/-- **Turing's completeness criterion at heights `T₁ − ¼`, `T₂ − ¼`** with `K₁ = 3`, `K₀ = 24` (W738; `8`, `28` in W737, `17`, `41` in W736, `44` in W735, was `75`, `449`): all hypotheses are
  statements a computation can certify. -/
theorem turing_certify_far0 {T1 : Nat} (hT1 : 24 ≤ T1) {T2 : Nat} (hT2 : 24 ≤ T2)
    (hl1 : ∀ x, R.Le (R.ofQ (invSucc (zLB T1))) (norm (zseg (zHt T1 0) (T1 + 1) (zHt_ge (le24_5 hT1)) (zHt_abs (le24_5 hT1) (Nat.zero_le (zKc T1))) x)))
    (hl2 : ∀ x, R.Le (R.ofQ (invSucc (zLB T2))) (norm (zseg (zHt T2 0) (T2 + 1) (zHt_ge (le24_5 hT2)) (zHt_abs (le24_5 hT2) (Nat.zero_le (zKc T2))) x))) :
    ∀ {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
    (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hx1 : Q.Lt r.x1 (invSucc 3)) (hx2 : Q.Lt (invSucc 3) r.x2)
    (h4M : Q.Le (Q.abs (invSucc 3)) (mq M)) (hy0 : Q.Lt 0 r.y1)
    {c : Nat} (hlow : BdLowF r Xi c) (hlowl : BdLowF (rLow r hy0) Xi c)
    (hlowR : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (Xi (vp r.x2 0 r.y1 t))))
    {k : Nat} (h14 : Q.Le (invSucc 3) r.x2) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1))
    (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZx : Q.Le (mq Z0) r.x2) (hσ : Q.Le (mq sig0) (r.x2 + r.x2))
    {n : Nat} (hn : 2 ≤ n) (hσn : Q.Le (mq (2 + n)) (r.x2 + r.x2))
    {Ba Bb Bc : Nat} (ha0 : Q.Le (Q.abs (invSucc 3)) (mq Ba)) (hb0 : Q.Le (Q.abs r.y2) (mq Bb))
    (hc : R.Le (norm (ctr (invSucc 3) r.y2)) (R.ofQ (mq Bc)))
    {K : Nat}
    (hxK : Q.Le r.x2 (mq K)) (hy2 : Q.Le (mq 2) r.y1)
    {kG eG : Nat} (hkG : Q.Le (invSucc kG) r.y1) (heG : Q.Le (invSucc eG) r.y1) (hZy : Q.Le (mq Z0) r.y1)
    (h17 : Q.Lt (qr 17 19) r.x2) (h17M : Q.Le (Q.abs (qr 17 19)) (mq M)) {Bb2 : Nat}
    (hb2 : Q.Le s17 (qr 2 0 * r.x2)) (hbB2 : Q.Le (Q.abs (qr 2 0 * r.x2)) (mq Bb2)) (hyS1 : Q.Eqv (r.y1 + r.y1) (mq T1 + y0c)) (hyS2 : Q.Eqv (r.y2 + r.y2) (mq T2 + y0c))
    {x0 y0 : Q} {Kq A MB B0 : Nat} (hxq : Q.Le (Q.abs x0) (mq B0)) (hyq : Q.Le (Q.abs y0) (mq B0))
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (Kq + 1) * invSucc 7)))
    (nz : Nat) (hMB : (bigSq x0 y0 (4 * pw32 nz Kq - 1)).Bd MB) (zs : Nat → ZPt r M)
    (h0s : ∀ i, i < nz → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < nz → j < nz → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {nt : Nat} (hnz : Eqv (windI (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq nt))))
    (Nf : Int)
    (hcrit : R.Lt (((((((R.ofQ (invSucc 1) * R.ofQ (mq (3 * lg2N (T2 + 8) + 24) * Q.abs (s17 - invSucc 1))) + (R.ofQ (invSucc 1) * R.ofQ (mq (lg2N (7 * 7) + lg2N (c2i 7 + 1)) * Q.abs (qr 2 0 * r.x2 - s17)))) + ((R.ofQ (invSucc 1) * R.ofQ (mq (3 * lg2N (T2 + 8) + 24) * Q.abs (s17 - invSucc 1))) + (R.ofQ (invSucc 1) * R.ofQ (mq (lg2N (7 * 7) + lg2N (c2i 7 + 1)) * Q.abs (qr 2 0 * r.x2 - s17))))) + (((R.ofQ (invSucc 1) * R.ofQ (mq (3 * lg2N (T1 + 8) + 24) * Q.abs (s17 - invSucc 1))) + (R.ofQ (invSucc 1) * R.ofQ (mq (lg2N (7 * 7) + lg2N (c2i 7 + 1)) * Q.abs (qr 2 0 * r.x2 - s17)))) + ((R.ofQ (invSucc 1) * R.ofQ (mq (3 * lg2N (T1 + 8) + 24) * Q.abs (s17 - invSucc 1))) + (R.ofQ (invSucc 1) * R.ofQ (mq (lg2N (7 * 7) + lg2N (c2i 7 + 1)) * Q.abs (qr 2 0 * r.x2 - s17)))))) +
          (R.ofQ r.y2 + -R.ofQ r.y1) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)) + R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
          (((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))) +
            ((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))))) + (R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2 + R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2) + (R.ofQ r.y2 + -R.ofQ r.y1) * (R.piHalf + R.piHalf) + -(R.ofQ 2 * R.pi * sumH (R.ofQ r.y2) zs nz))
      (R.ofQ (ofInt (Nf + 1)) * ((R.ofQ r.y2 + -R.ofQ r.y1) * R.pi))),
    ∃ N : Int, Eqv (xiCount (rLow_bd hM hy0) c) (c2pi * ofR (R.ofQ (ofInt N))) ∧ N ≤ Nf := by
  intro r M hM hM1 hx hx1 hx2 h4M hy0 c hlow hlowl hlowR k h14 hk he hZx hσ n hn hσn Ba Bb Bc ha0 hb0 hc K hxK hy2 kG eG hkG heG hZy h17 h17M Bb2 hb2 hbB2 hyS1 hyS2 x0 y0 Kq A MB B0 hxq hyq hin nz hMB zs h0s hap nt hnz Nf hcrit
  exact turing_certify_far_at hT1 hT2 (Nat.zero_le _) (Nat.zero_le _) hl1 hl2 hM hM1 hx hx1 hx2 h4M hy0 hlow hlowl hlowR h14 hk he hZx hσ hn hσn ha0 hb0 hc hxK hy2 hkG heG hZy
    h17 h17M hb2 hbB2 (Q.eqv_trans hyS1 (Q.eqv_symm (zHt_zero T1))) (Q.eqv_trans hyS2 (Q.eqv_symm (zHt_zero T2))) hxq hyq hin (A := A) nz hMB zs h0s hap hnz Nf hcrit

end Cx

end TDLean.Constructive
