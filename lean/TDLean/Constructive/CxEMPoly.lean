/-
  TDLean.Constructive.CxEMPoly -- **`(s − 1) ζ_E(s)` approximated by one explicit polynomial** on a box around `c`.

  With `s = c + u`, `(s−1) ζ_E(s) = (s−1) Σ_{n≤N₀} (n+1)^{−s} + (N₀+2)^{1−s} + (s−1)·½(N₀+2)^{−s}
  + (s−1)·s/12·(N₀+2)^{−s−1} + (s−1)·tail`, so the `1/(s−1)` disappears.  Each power is the exponential
  `(N₀+2)^{−c'} e^{−u log(N₀+2)}`, Taylor-expanded in `u` to degree `D` (`Cx.tterm_err`), and the linear factors
  `s − 1 = (c − 1) + u`, `s = c + u` are `Cx.pmulLin`.  **`Cx.gpoly_err`**: for `‖u‖ ≤ R`,
  `‖(s−1)ζ_E(s) − P(u)‖ ≤ ‖s−1‖(N₀+1)E(N₀) + E(N₀+1) + ‖s−1‖E(N₀+1) + ‖s−1‖‖s‖E(N₀+1) + ‖s−1‖‖tail‖`
  with `E(N) = 2 (R log(N+1))^{D+1}/(D+1)! (N+1)^R`.  **`Cx.emtail_small`**: the tail is at most
  `K (N₀+2)^{−1/(i+1)} (j+2) + 2/(k+1)` once `Re s + 4 ≥ 1 + 1/(j+1) + 1/(i+1)`, so it is small for large `N₀`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTaylorSum

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem gp1_alg (z A B I H s k N L : Cx) : Eqv (z * (A + B * I + H + (s * k) * N + L)) (z * A + B * (z * I) + z * H + z * (s * (k * N)) + z * L) :=
  ⟨RE.eqv [z.re, z.im, A.re, A.im, B.re, B.im, I.re, I.im, H.re, H.im, s.re, s.im, k.re, k.im, N.re, N.im, L.re, L.im]
    (e1 := (.add (.mul (.var 0) (.add (.add (.add (.add (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.var 8)) (.add (.mul (.add (.mul (.var 10) (.var 12)) (.neg (.mul (.var 11) (.var 13)))) (.var 14)) (.neg (.mul (.add (.mul (.var 10) (.var 13)) (.mul (.var 11) (.var 12))) (.var 15))))) (.var 16))) (.neg (.mul (.var 1) (.add (.add (.add (.add (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.var 9)) (.add (.mul (.add (.mul (.var 10) (.var 12)) (.neg (.mul (.var 11) (.var 13)))) (.var 15)) (.mul (.add (.mul (.var 10) (.var 13)) (.mul (.var 11) (.var 12))) (.var 14)))) (.var 17))))))
    (e2 := (.add (.add (.add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))) (.neg (.mul (.var 5) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))))))) (.add (.mul (.var 0) (.var 8)) (.neg (.mul (.var 1) (.var 9))))) (.add (.mul (.var 0) (.add (.mul (.var 10) (.add (.mul (.var 12) (.var 14)) (.neg (.mul (.var 13) (.var 15))))) (.neg (.mul (.var 11) (.add (.mul (.var 12) (.var 15)) (.mul (.var 13) (.var 14))))))) (.neg (.mul (.var 1) (.add (.mul (.var 10) (.add (.mul (.var 12) (.var 15)) (.mul (.var 13) (.var 14)))) (.mul (.var 11) (.add (.mul (.var 12) (.var 14)) (.neg (.mul (.var 13) (.var 15)))))))))) (.add (.mul (.var 0) (.var 16)) (.neg (.mul (.var 1) (.var 17)))))) fun v => by qringc,
  RE.eqv [z.re, z.im, A.re, A.im, B.re, B.im, I.re, I.im, H.re, H.im, s.re, s.im, k.re, k.im, N.re, N.im, L.re, L.im]
    (e1 := (.add (.mul (.var 0) (.add (.add (.add (.add (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.var 9)) (.add (.mul (.add (.mul (.var 10) (.var 12)) (.neg (.mul (.var 11) (.var 13)))) (.var 15)) (.mul (.add (.mul (.var 10) (.var 13)) (.mul (.var 11) (.var 12))) (.var 14)))) (.var 17))) (.mul (.var 1) (.add (.add (.add (.add (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.var 8)) (.add (.mul (.add (.mul (.var 10) (.var 12)) (.neg (.mul (.var 11) (.var 13)))) (.var 14)) (.neg (.mul (.add (.mul (.var 10) (.var 13)) (.mul (.var 11) (.var 12))) (.var 15))))) (.var 16)))))
    (e2 := (.add (.add (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))) (.mul (.var 5) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))))) (.add (.mul (.var 0) (.var 9)) (.mul (.var 1) (.var 8)))) (.add (.mul (.var 0) (.add (.mul (.var 10) (.add (.mul (.var 12) (.var 15)) (.mul (.var 13) (.var 14)))) (.mul (.var 11) (.add (.mul (.var 12) (.var 14)) (.neg (.mul (.var 13) (.var 15))))))) (.mul (.var 1) (.add (.mul (.var 10) (.add (.mul (.var 12) (.var 14)) (.neg (.mul (.var 13) (.var 15))))) (.neg (.mul (.var 11) (.add (.mul (.var 12) (.var 15)) (.mul (.var 13) (.var 14))))))))) (.add (.mul (.var 0) (.var 17)) (.mul (.var 1) (.var 16))))) fun v => by qringc⟩
theorem gp2_alg (B : Cx) : Eqv (B * ofR (R.ofQ 1)) B :=
  ⟨RE.eqv [B.re, B.im]
    (e1 := (.add (.mul (.var 0) (.const 1)) (.neg (.mul (.var 1) (.const 0)))))
    (e2 := (.var 0)) fun v => by qringc,
  RE.eqv [B.re, B.im]
    (e1 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))))
    (e2 := (.var 1)) fun v => by qringc⟩
theorem gp3_alg (X1 X2 X3 X4 X5 P1 P2 P3 P4 : Cx) : Eqv (X1 + X2 + X3 + X4 + X5 + -(P1 + P2 + P3 + P4)) ((X1 + -P1) + (X2 + -P2) + (X3 + -P3) + (X4 + -P4) + X5) :=
  ⟨RE.eqv [X1.re, X1.im, X2.re, X2.im, X3.re, X3.im, X4.re, X4.im, X5.re, X5.im, P1.re, P1.im, P2.re, P2.im, P3.re, P3.im, P4.re, P4.im]
    (e1 := (.add (.add (.add (.add (.add (.var 0) (.var 2)) (.var 4)) (.var 6)) (.var 8)) (.neg (.add (.add (.add (.var 10) (.var 12)) (.var 14)) (.var 16)))))
    (e2 := (.add (.add (.add (.add (.add (.var 0) (.neg (.var 10))) (.add (.var 2) (.neg (.var 12)))) (.add (.var 4) (.neg (.var 14)))) (.add (.var 6) (.neg (.var 16)))) (.var 8))) fun v => by qringc,
  RE.eqv [X1.re, X1.im, X2.re, X2.im, X3.re, X3.im, X4.re, X4.im, X5.re, X5.im, P1.re, P1.im, P2.re, P2.im, P3.re, P3.im, P4.re, P4.im]
    (e1 := (.add (.add (.add (.add (.add (.var 1) (.var 3)) (.var 5)) (.var 7)) (.var 9)) (.neg (.add (.add (.add (.var 11) (.var 13)) (.var 15)) (.var 17)))))
    (e2 := (.add (.add (.add (.add (.add (.var 1) (.neg (.var 11))) (.add (.var 3) (.neg (.var 13)))) (.add (.var 5) (.neg (.var 15)))) (.add (.var 7) (.neg (.var 17)))) (.var 9))) fun v => by qringc⟩
theorem gp4_alg (c u o : Cx) : Eqv (c + u + o) (c + o + u) :=
  ⟨RE.eqv [c.re, c.im, u.re, u.im, o.re, o.im]
    (e1 := (.add (.add (.var 0) (.var 2)) (.var 4)))
    (e2 := (.add (.add (.var 0) (.var 4)) (.var 2))) fun v => by qringc,
  RE.eqv [c.re, c.im, u.re, u.im, o.re, o.im]
    (e1 := (.add (.add (.var 1) (.var 3)) (.var 5)))
    (e2 := (.add (.add (.var 1) (.var 5)) (.var 3))) fun v => by qringc⟩
/-- The Taylor error of one exponential term. -/
abbrev tErr (Rr N D : Nat) : R :=
  R.ofQ (mq 2) * (R.ofQ (tm (mq 1) (D + 1)) * (R.pw (R.ofQ (mq Rr) * R.lnat N) (D + 1) * R.ofQ (mq ((N + 1) ^ Rr))))

/-- **One term**: `‖(n+1)^{−(c+u)} − T_D(u)‖ ≤ E(N)` for `n ≤ N`. -/
theorem tterm_err {c u : Cx} {Rr N D n : Nat} (hc : R.Le (R.ofQ 0) c.re) (hu : R.Le (norm u) (R.ofQ (mq Rr)))
    (hn : n ≤ N) : R.Le (norm (npow (c + u) n + -peval (tlist (tcoefN c n) (D + 1)) u)) (tErr Rr N D) := by
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (peval_term c u n D)))) ?_
  have hL := R.lnat_nonneg n
  have hLN := R.lnat_le hn
  have hw : R.Le (norm (-ofR (R.lnat n) * u)) (R.ofQ (mq Rr) * R.lnat N) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_trans (norm_neg _)
      (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg hL))) (R.eqv_refl _))) (R.le_trans (rmul_le2 hLN hu
        (R.le_trans hL hLN) (norm_nonneg _)) (R.le_of_eqv (R.mul_comm _ _))))
  have hr := exp_remKs (-ofR (R.lnat n) * u) D
  have hnp : R.Le (norm (npow c n)) (R.ofQ (mq 2)) :=
    R.le_trans (norm_npow_le c n) (R.le_of_le_of_eqv (R.mul_le_mul_ofQ (ofInt_nonneg _) (rpow_le_one _ hc n))
      (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const 1)) (e2 := .const (mq 2)) fun v => by first | qr2 | qrh2 | qringc))
  have he : R.Le (R.exp (norm (-ofR (R.lnat n) * u))) (R.ofQ (mq ((N + 1) ^ Rr))) :=
    R.le_trans (R.exp_mono hw) (R.le_of_eqv (R.eqv_trans (R.exp_respects (R.eqv_refl _)) (R.exp_mul_lnat N Rr)))
  have h0w := norm_nonneg (-ofR (R.lnat n) * u)
  exact R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (npow_split c u n) (eqv_refl _)) (ts4_alg _ _ _)))
    (R.le_trans (norm_mul_le _ _) (rmul_le2 hnp (R.le_trans hr (R.mul_le_mul_left' (R.ofQ_le (tm_nonneg 1 _))
      (rmul_le2 (R.pw_mono h0w hw _) he (R.pw_nonneg (R.le_trans h0w hw) _) (R.exp_nonneg _))))
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))

/-- **A linear factor** `z = a + u`: `‖zX − (pmulLin a p)(u)‖ ≤ ‖z‖ ‖X − p(u)‖`. -/
theorem lin_err {z a u : Cx} (h : Eqv z (a + u)) (X : Cx) (p : List Cx) :
    R.Le (norm (z * X + -peval (pmulLin a p) u)) (norm z * norm (X + -peval p u)) :=
  R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_trans
    (peval_pmulLin a p u) (mul_respects (eqv_symm h) (eqv_refl _))))) (ts4_alg _ _ _))) (norm_mul_le _ _)

/-- **A scalar** `‖k‖ ≤ 1`: `‖kX − (k·p)(u)‖ ≤ ‖X − p(u)‖`. -/
theorem sc_err {k : Cx} (hk : R.Le (norm k) (R.ofQ 1)) (X u : Cx) (p : List Cx) :
    R.Le (norm (k * X + -peval (pscale k p) u)) (norm (X + -peval p u)) :=
  R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects (peval_pscale k p u)))
    (ts4_alg _ _ _))) (R.le_trans (norm_mul_le _ _) (R.le_of_le_of_eqv (rmul_le2 hk (R.le_refl _) (R.ofQ_le (by unfold Q.Le; decide)) (norm_nonneg _))
      (RE.eqv [norm (X + -peval p u)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc)))

theorem norm_invSucc_le (i : Nat) : R.Le (norm (ofR (R.ofQ (invSucc i)))) (R.ofQ 1) :=
  R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg i))))
    (R.ofQ_le (invSucc_le_one i))

theorem norm5_le {Y1 Y2 Y3 Y4 Y5 : Cx} {b1 b2 b3 b4 b5 : R} (h1 : R.Le (norm Y1) b1) (h2 : R.Le (norm Y2) b2)
    (h3 : R.Le (norm Y3) b3) (h4 : R.Le (norm Y4) b4) (h5 : R.Le (norm Y5) b5) :
    R.Le (norm (Y1 + Y2 + Y3 + Y4 + Y5)) (b1 + b2 + b3 + b4 + b5) :=
  R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans
    (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add h1 h2)) h3)) h4)) h5)

/-- **The polynomial** in `u` approximating `(s − 1) ζ_E(s)` at `s = c + u`. -/
def gpoly (c : Cx) (N0 D : Nat) : List Cx :=
  padd (padd (padd (pmulLin (c + -ofR (R.ofQ 1)) (tpoly c D N0))
    (tlist (tcoefN (c + -ofR (R.ofQ 1)) (N0 + 1)) (D + 1)))
    (pmulLin (c + -ofR (R.ofQ 1)) (pscale (ofR (R.ofQ (invSucc 1))) (tlist (tcoefN c (N0 + 1)) (D + 1)))))
    (pmulLin (c + -ofR (R.ofQ 1)) (pmulLin c (pscale (ofR (R.ofQ (invSucc 11)))
      (tlist (tcoefN (c + ofR (R.ofQ 1)) (N0 + 1)) (D + 1)))))

theorem peval_gpoly (c u : Cx) (N0 D : Nat) :
    Eqv (peval (gpoly c N0 D) u)
      (peval (pmulLin (c + -ofR (R.ofQ 1)) (tpoly c D N0)) u +
        peval (tlist (tcoefN (c + -ofR (R.ofQ 1)) (N0 + 1)) (D + 1)) u +
        peval (pmulLin (c + -ofR (R.ofQ 1)) (pscale (ofR (R.ofQ (invSucc 1))) (tlist (tcoefN c (N0 + 1)) (D + 1)))) u +
        peval (pmulLin (c + -ofR (R.ofQ 1)) (pmulLin c (pscale (ofR (R.ofQ (invSucc 11)))
          (tlist (tcoefN (c + ofR (R.ofQ 1)) (N0 + 1)) (D + 1))))) u) :=
  eqv_trans (peval_padd _ _ u) (add_respects (eqv_trans (peval_padd _ _ u)
    (add_respects (peval_padd _ _ u) (eqv_refl _))) (eqv_refl _))

/-- **`‖(s−1)ζ_E(s) − P(u)‖`** at `s = c + u`, `‖u‖ ≤ R`, `Re(c − 1) ≥ 0`. -/
theorem gpoly_err {c u : Cx} {Rr N0 D K j : Nat} (hc0 : R.Le (R.ofQ 0) c.re)
    (hc1 : R.Le (R.ofQ 0) (c + -ofR (R.ofQ 1)).re) (hc2 : R.Le (R.ofQ 0) (c + ofR (R.ofQ 1)).re)
    (hu : R.Le (norm u) (R.ofQ (mq Rr))) (a : Apart0 (c + u + -ofR (R.ofQ 1)))
    (hD : DBound (fun m => emterm (c + u) (N0 + 1 + m)) K j) :
    R.Le (norm ((c + u + -ofR (R.ofQ 1)) * zetaE N0 (c + u) a hD + -peval (gpoly c N0 D) u))
      (norm (c + u + -ofR (R.ofQ 1)) * (R.ofQ (mq (N0 + 1)) * tErr Rr N0 D) + tErr Rr (N0 + 1) D +
        norm (c + u + -ofR (R.ofQ 1)) * tErr Rr (N0 + 1) D +
        norm (c + u + -ofR (R.ofQ 1)) * (norm (c + u) * tErr Rr (N0 + 1) D) +
        norm (c + u + -ofR (R.ofQ 1)) * norm (dLim (fun m => emterm (c + u) (N0 + 1 + m)) hD)) := by
  have h1 : Eqv (c + u + -ofR (R.ofQ 1)) (c + -ofR (R.ofQ 1) + u) := gp4_alg _ _ _
  have hz := norm_nonneg (c + u + -ofR (R.ofQ 1))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_trans (gp1_alg _ _ _ _ _ _ _ _ _)
    (add_respects (add_respects (add_respects (add_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _)
      (mul_inv _ a)) (gp2_alg _))) (eqv_refl _)) (eqv_refl _)) (eqv_refl _))) (neg_respects (peval_gpoly c u N0 D))))
    (R.le_of_eqv_of_le (norm_respects (gp3_alg _ _ _ _ _ _ _ _ _)) (norm5_le ?_ ?_ ?_ ?_ (norm_mul_le _ _)))
  · exact R.le_trans (lin_err h1 _ _) (R.mul_le_mul_left' hz (tpoly_err hc0 hu))
  · exact R.le_of_eqv_of_le (norm_respects (add_respects (npow_respects h1 _) (eqv_refl _)))
      (tterm_err hc1 hu (Nat.le_refl _))
  · exact R.le_trans (lin_err h1 _ _) (R.mul_le_mul_left' hz (R.le_trans (sc_err (norm_invSucc_le 1) _ _ _)
      (tterm_err hc0 hu (Nat.le_refl _))))
  · refine R.le_trans (lin_err h1 _ _) (R.mul_le_mul_left' hz (R.le_trans (lin_err (eqv_refl _) _ _)
      (R.mul_le_mul_left' (norm_nonneg _) (R.le_trans (sc_err (norm_invSucc_le 11) _ _ _) ?_))))
    exact R.le_of_eqv_of_le (norm_respects (add_respects (npow_respects (gp4_alg _ _ _) _) (eqv_refl _)))
      (tterm_err hc2 hu (Nat.le_refl _))

theorem rpow_split (a b : R) (n : Nat) : R.Eqv (R.rpowNeg (a + b) n) (R.rpowNeg a n * R.rpowNeg b n) :=
  R.eqv_trans (R.exp_respects (RE.eqv [a, b, R.lnat n]
    (e1 := .neg (.mul (.add (.var 0) (.var 1)) (.var 2)))
    (e2 := .add (.neg (.mul (.var 0) (.var 2))) (.neg (.mul (.var 1) (.var 2)))) fun v => by qringc)) (R.exp_add _ _)

/-- **The Euler–Maclaurin tail is small for large `N₀`**: `≤ K (N₀+2)^{−1/(i+1)} (j+2) + 2/(k'+1)`. -/
theorem emtail_small {S k j i N0 K' j' : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hk : R.Le (R.ofQ (invSucc k)) (norm (s + -ofR (R.ofQ 1)))) (hN0 : S + 2 ≤ N0 + 2)
    (hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc j) + R.ofQ (invSucc i)) (s.re + R.ofQ (mq 4)))
    (hD : DBound (fun m => emterm s (N0 + 1 + m)) K' j') (k' : Nat) :
    R.Le (norm (dLim (fun m => emterm s (N0 + 1 + m)) hD))
      ((R.ofQ (mq (emK S k)) * R.rpowNeg (R.ofQ (invSucc i)) (N0 + 1)) * R.ofQ (mq (j + 2)) +
        R.ofQ (invSucc k' + invSucc k')) := by
  have h0a : R.Le (R.ofQ 0) (R.ofQ 1 + R.ofQ (invSucc j)) :=
    R.add_nn (R.ofQ_le (by unfold Q.Le; decide)) (R.ofQ_le (invSucc_nonneg j))
  have h0b : R.Le (R.ofQ 0) (R.ofQ (invSucc i)) := R.ofQ_le (invSucc_nonneg i)
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq (emK S k)) * R.rpowNeg (R.ofQ (invSucc i)) (N0 + 1)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)
  have hg : ∀ m, R.Le (norm (emterm s (N0 + 1 + m)))
      ((R.ofQ (mq (emK S k)) * R.rpowNeg (R.ofQ (invSucc i)) (N0 + 1)) *
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m) := fun m =>
    R.le_trans (emterm_le hS hk (n := N0 + 1 + m) (by omega)) (R.le_trans (R.mul_le_mul_left'
      (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (R.rpow_anti hσ _) (R.le_trans (R.le_of_eqv (rpow_split _ _ _))
        (rmul_le2 (R.rpow_mono_n h0a (Nat.le_add_left m (N0 + 1))) (R.rpow_mono_n h0b (Nat.le_add_right (N0 + 1) m))
          (R.rpow_nonneg _ _) (R.rpow_nonneg _ _))))) (R.le_of_eqv (RE.eqv
            [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m, R.rpowNeg (R.ofQ (invSucc i)) (N0 + 1)]
            (e1 := .mul (.const (mq (emK S k))) (.mul (.var 0) (.var 1)))
            (e2 := .mul (.mul (.const (mq (emK S k))) (.var 1)) (.var 0)) fun v => by qringc)))
  have hs := dsum_le_real' hc hg (dμ K' j' k')
  have e := dLim_spec hD k' (dμ K' j' k') (Nat.le_refl _)
  exact R.le_of_eqv_of_le (norm_respects (dlsub_alg (dsum _ (dμ K' j' k')) _)) (R.le_trans
    (norm_add_le _ _) (R.add_le_add hs (R.le_of_eqv_of_le (norm_neg _) e)))

end Cx

end TDLean.Constructive
