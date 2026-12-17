/-
  TDLean.Constructive.CxStirCont -- **Stirling's exponent `φ + ρ` is uniformly continuous**, toward the
  `Γ` factor of `N(T)`.

  On `Re w ≥ 1/(2j+2)`, `Z₀ ≤ ‖w‖ ≤ S`: each term `r(w + k)` of the Stirling series is Lipschitz with a
  constant depending on `j`, `S`, `k` (`Cx.rk_lip`, from `Cx.lg_lip` for the logarithms); the series has a
  tail bound uniform in `w` (`Cx.rk_dbound`), so a limit of uniformly close partial sums is close
  (`Cx.dLim_close`) and **`ρ` has an explicit modulus** (`Cx.rhoS_close`); `φ(w) = (w − ½) log w − w` is
  Lipschitz (`Cx.phk_lip`), so **`Sx = φ + ρ` has an explicit modulus** (`Cx.Sx_close`). This is what pins
  the `2πi`-ambiguity when `Sx` is used as a continuous logarithm of `Γ` along a path.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxArgMul
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem sc_plip_alg (X X' D D' : Cx) : Eqv (X * D + -(X' * D')) ((X + -X') * D + X' * (D + -D')) :=
  ⟨RE.eqv [X.re, X.im, D.re, D.im, X'.re, X'.im, D'.re, D'.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
    (e2 := (.add (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 2)) (.neg (.mul (.add (.var 1) (.neg (.var 5))) (.var 3)))) (.add (.mul (.var 4) (.add (.var 2) (.neg (.var 6)))) (.neg (.mul (.var 5) (.add (.var 3) (.neg (.var 7)))))))) fun v => by qringc,
  RE.eqv [X.re, X.im, D.re, D.im, X'.re, X'.im, D'.re, D'.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))
    (e2 := (.add (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 3)) (.mul (.add (.var 1) (.neg (.var 5))) (.var 2))) (.add (.mul (.var 4) (.add (.var 3) (.neg (.var 7)))) (.mul (.var 5) (.add (.var 2) (.neg (.var 6))))))) fun v => by qringc⟩

theorem canc_alg (P P' o : Cx) : Eqv ((P + -o) + -(P' + -o)) (P + -P') :=
  ⟨RE.eqv [P.re, P.im, o.re, o.im, P'.re, P'.im]
    (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 4) (.neg (.var 2))))))
    (e2 := (.add (.var 0) (.neg (.var 4)))) fun v => by qringc,
  RE.eqv [P.re, P.im, o.re, o.im, P'.re, P'.im]
    (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.var 5) (.neg (.var 3))))))
    (e2 := (.add (.var 1) (.neg (.var 5)))) fun v => by qringc⟩

theorem xx_alg (w w' a h : Cx) : Eqv (((w + a) + h) + -((w' + a) + h)) (w + -w') :=
  ⟨RE.eqv [w.re, w.im, a.re, a.im, h.re, h.im, w'.re, w'.im]
    (e1 := (.add (.add (.add (.var 0) (.var 2)) (.var 4)) (.neg (.add (.add (.var 6) (.var 2)) (.var 4)))))
    (e2 := (.add (.var 0) (.neg (.var 6)))) fun v => by qringc,
  RE.eqv [w.re, w.im, a.re, a.im, h.re, h.im, w'.re, w'.im]
    (e1 := (.add (.add (.add (.var 1) (.var 3)) (.var 5)) (.neg (.add (.add (.var 7) (.var 3)) (.var 5)))))
    (e2 := (.add (.var 1) (.neg (.var 7)))) fun v => by qringc⟩

theorem xxn_alg (w w' a h : Cx) : Eqv (((w + a) + -h) + -((w' + a) + -h)) (w + -w') :=
  ⟨RE.eqv [w.re, w.im, a.re, a.im, h.re, h.im, w'.re, w'.im]
    (e1 := (.add (.add (.add (.var 0) (.var 2)) (.neg (.var 4))) (.neg (.add (.add (.var 6) (.var 2)) (.neg (.var 4))))))
    (e2 := (.add (.var 0) (.neg (.var 6)))) fun v => by qringc,
  RE.eqv [w.re, w.im, a.re, a.im, h.re, h.im, w'.re, w'.im]
    (e1 := (.add (.add (.add (.var 1) (.var 3)) (.neg (.var 5))) (.neg (.add (.add (.var 7) (.var 3)) (.neg (.var 5))))))
    (e2 := (.add (.var 1) (.neg (.var 7)))) fun v => by qringc⟩

theorem sc_shift_alg (w w' a : Cx) : Eqv ((w + a) + -(w' + a)) (w + -w') :=
  ⟨RE.eqv [w.re, w.im, a.re, a.im, w'.re, w'.im]
    (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 4) (.var 2)))))
    (e2 := (.add (.var 0) (.neg (.var 4)))) fun v => by qringc,
  RE.eqv [w.re, w.im, a.re, a.im, w'.re, w'.im]
    (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.add (.var 5) (.var 3)))))
    (e2 := (.add (.var 1) (.neg (.var 5)))) fun v => by qringc⟩

theorem dd_alg (a b a' b' : Cx) : Eqv ((a + -b) + -(a' + -b')) ((a + -a') + -(b + -b')) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im, a'.re, a'.im, b'.re, b'.im]
    (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 4) (.neg (.var 6))))))
    (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.neg (.add (.var 2) (.neg (.var 6)))))) fun v => by qringc,
  RE.eqv [a.re, a.im, b.re, b.im, a'.re, a'.im, b'.re, b'.im]
    (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.var 5) (.neg (.var 7))))))
    (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.neg (.add (.var 3) (.neg (.var 7)))))) fun v => by qringc⟩

theorem sc_ph_alg (X X' l l' z z' : Cx) : Eqv ((X * l + -z) + -(X' * l' + -z')) ((X * l + -(X' * l')) + -(z + -z')) :=
  ⟨RE.eqv [X.re, X.im, l.re, l.im, z.re, z.im, X'.re, X'.im, l'.re, l'.im, z'.re, z'.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.var 4))) (.neg (.add (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.neg (.var 10))))))
    (e2 := (.add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))))) (.neg (.add (.var 4) (.neg (.var 10)))))) fun v => by qringc,
  RE.eqv [X.re, X.im, l.re, l.im, z.re, z.im, X'.re, X'.im, l'.re, l'.im, z'.re, z'.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.var 5))) (.neg (.add (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.neg (.var 11))))))
    (e2 := (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))) (.neg (.add (.var 5) (.neg (.var 11)))))) fun v => by qringc⟩

theorem tri3_alg (A a b B : Cx) : Eqv (A + -B) ((A + -a) + (a + -b) + (b + -B)) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, a.re, a.im, b.re, b.im]
    (e1 := (.add (.var 0) (.neg (.var 2))))
    (e2 := (.add (.add (.add (.var 0) (.neg (.var 4))) (.add (.var 4) (.neg (.var 6)))) (.add (.var 6) (.neg (.var 2))))) fun v => by qringc,
  RE.eqv [A.re, A.im, B.re, B.im, a.re, a.im, b.re, b.im]
    (e1 := (.add (.var 1) (.neg (.var 3))))
    (e2 := (.add (.add (.add (.var 1) (.neg (.var 5))) (.add (.var 5) (.neg (.var 7)))) (.add (.var 7) (.neg (.var 3))))) fun v => by qringc⟩

theorem sx_alg (p r p' r' : Cx) : Eqv ((p + r) + -(p' + r')) ((p + -p') + (r + -r')) :=
  ⟨RE.eqv [p.re, p.im, r.re, r.im, p'.re, p'.im, r'.re, r'.im]
    (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 4) (.var 6)))))
    (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.add (.var 2) (.neg (.var 6))))) fun v => by qringc,
  RE.eqv [p.re, p.im, r.re, r.im, p'.re, p'.im, r'.re, r'.im]
    (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.add (.var 5) (.var 7)))))
    (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.add (.var 3) (.neg (.var 7))))) fun v => by qringc⟩

theorem lsub0_alg (l z : Cx) : Eqv l ((l + -z) + z) :=
  ⟨RE.eqv [l.re, l.im, z.re, z.im]
    (e1 := (.var 0))
    (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.var 2))) fun v => by qringc,
  RE.eqv [l.re, l.im, z.re, z.im]
    (e1 := (.var 1))
    (e2 := (.add (.add (.var 1) (.neg (.var 3))) (.var 3))) fun v => by qringc⟩

theorem mqle {a b : Nat} (h : a ≤ b) : R.Le (R.ofQ (mq a)) (R.ofQ (mq b)) :=
  R.ofQ_le (ofInt_le (Int.ofNat_le.mpr h))

/-- The shifts `w + k`, `k ≤ N`, lie in the log domain. -/
theorem wk_LD {j S : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) {k N : Nat} (hk : k ≤ N) : LD (2 * j + 1) (S + N) (wk w k) :=
  ⟨re_shift hd k, R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hS (norm_ofQ_le k))
    (R.le_trans (R.le_of_eqv (mq_addR _ _)) (mqle (by omega))))⟩

theorem plip {X X' D D' : Cx} {BD BX : R} (hD : R.Le (norm D) BD) (hX : R.Le (norm X') BX) :
    R.Le (norm (X * D + -(X' * D'))) (norm (X + -X') * BD + BX * norm (D + -D')) :=
  R.le_of_eqv_of_le (norm_respects (sc_plip_alg _ _ _ _)) (R.le_trans (norm_add_le _ _) (R.add_le_add
    (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _) hD))
    (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg hX (norm_nonneg _)))))

theorem one_shift_alg (w : Cx) (k : Nat) : Eqv (wk w (k + 1) + -wk w k) (ofR (R.ofQ 1)) :=
  ⟨RE.eqv [w.re] (e1 := .add (.add (.var 0) (.const (mq (k + 1)))) (.neg (.add (.var 0) (.const (mq k)))))
      (e2 := .const 1) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring,
    RE.eqv [w.im] (e1 := .add (.add (.var 0) (.const 0)) (.neg (.add (.var 0) (.const 0))))
      (e2 := .const 0) fun v => by qringc⟩

theorem norm_half_le : R.Le (norm (ofR (R.ofQ qhalf))) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le (R.eqv_symm (R.abs_of_nonneg (R.ofQ_le (by decide))))
    (R.ofQ_le (by decide)))

/-- The Lipschitz constant of `r(w + k)` on `‖w‖ ≤ T − N`. -/
abbrev rkC (j T : Nat) : Nat := lgK (2 * j + 1) T + (T + 1) * (2 * lgK (2 * j + 1) T)

/-- **`r(w + k)` is Lipschitz** for `k < N`. -/
theorem rk_lip {j S N : Nat} {w w' : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd' : R.Le (R.ofQ (invSucc (2 * j + 1))) w'.re) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : R.Le (norm w') (R.ofQ (mq S))) {k : Nat} (hk : k + 1 ≤ N) :
    R.Le (norm (rk w hd k + -rk w' hd' k)) (R.ofQ (mq (rkC j (S + N))) * norm (w + -w')) := by
  have h0 := wk_LD hd hS (Nat.le_of_succ_le hk)
  have h1 := wk_LD hd hS hk
  have h0' := wk_LD hd' hS' (Nat.le_of_succ_le hk)
  have h1' := wk_LD hd' hS' hk
  have hD : R.Le (norm (lzk w hd (k + 1) + -lzk w hd k)) (R.ofQ (mq (lgK (2 * j + 1) (S + N))) * R.ofQ (mq 1)) :=
    R.le_trans (lg_lip h0 h1) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_of_eqv_of_le (norm_respects (one_shift_alg w k)) one_le_mq1))
  have hX : R.Le (norm (wk w' k + ofR (R.ofQ qhalf))) (R.ofQ (mq (S + N)) + R.ofQ (mq 1)) :=
    R.le_trans (norm_add_le _ _) (R.add_le_add h0'.2 norm_half_le)
  have hl1 : R.Le (norm (lzk w hd (k + 1) + -lzk w' hd' (k + 1))) (R.ofQ (mq (lgK (2 * j + 1) (S + N))) * norm (w + -w')) :=
    R.le_trans (lg_lip h1' h1) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (norm_respects (sc_shift_alg _ _ _))))
  have hl0 : R.Le (norm (lzk w hd k + -lzk w' hd' k)) (R.ofQ (mq (lgK (2 * j + 1) (S + N))) * norm (w + -w')) :=
    R.le_trans (lg_lip h0' h0) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (norm_respects (sc_shift_alg _ _ _))))
  have hDD : R.Le (norm ((lzk w hd (k + 1) + -lzk w hd k) + -(lzk w' hd' (k + 1) + -lzk w' hd' k)))
      (R.ofQ (mq (lgK (2 * j + 1) (S + N))) * norm (w + -w') + R.ofQ (mq (lgK (2 * j + 1) (S + N))) * norm (w + -w')) :=
    R.le_of_eqv_of_le (norm_respects (dd_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
      (R.add_le_add hl1 (R.le_of_eqv_of_le (norm_neg _) hl0)))
  have hP := plip (X := wk w k + ofR (R.ofQ qhalf)) (D' := lzk w' hd' (k + 1) + -lzk w' hd' k) hD hX
  refine R.le_of_eqv_of_le (norm_respects (canc_alg _ _ _)) (R.le_trans hP ?_)
  refine R.le_trans (R.add_le_add (R.le_of_eqv (R.mul_respects (norm_respects (xx_alg _ _ _ _)) (R.eqv_refl _)))
    (R.mul_le_mul_left' (R.add_nn (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) hDD)) (R.le_of_eqv ?_)
  exact RE.eqv [norm (w + -w')]
    (e1 := .add (.mul (.var 0) (.mul (.const (mq (lgK (2 * j + 1) (S + N)))) (.const (mq 1))))
      (.mul (.add (.const (mq (S + N))) (.const (mq 1))) (.add (.mul (.const (mq (lgK (2 * j + 1) (S + N)))) (.var 0))
        (.mul (.const (mq (lgK (2 * j + 1) (S + N)))) (.var 0)))))
    (e2 := .mul (.const (mq (rkC j (S + N)))) (.var 0)) fun v => by
      unfold rkC; generalize lgK (2 * j + 1) (S + N) = L; generalize S + N = T; qringc

/-- Partial sums close term by term. -/
theorem dsum_diff_le {f g : Nat → Cx} {C : R} (N : Nat) (h : ∀ n, n ≤ N → R.Le (norm (f n + -g n)) C) :
    R.Le (norm (dsum f N + -dsum g N)) (R.ofQ (mq (N + 1)) * C) :=
  R.le_of_eqv_of_le (norm_respects (dsum_sub f g N)) (dsum_norm_const N h)

/-- **Limits of close partial sums are close**, with a uniform tail. -/
theorem dLim_close {f g : Nat → Cx} {K i : Nat} (hf : DBound f K i) (hg : DBound g K i) {k N : Nat}
    (hN : dμ K i (2 * (2 * (2 * k + 1) + 1) + 1) ≤ N)
    (h : R.Le (norm (dsum f N + -dsum g N)) (R.ofQ (invSucc (2 * k + 1)))) :
    R.Le (norm (dLim f hf + -dLim g hg)) (R.ofQ (invSucc k)) := by
  have ef := dLim_spec hf _ N hN
  have eg := dLim_spec hg _ N hN
  refine R.le_of_eqv_of_le (norm_respects (tri3_alg _ (dsum f N) (dsum g N) _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (norm_sub_comm _ _) ef) h))
      eg) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.const (invSucc (2 * (2 * (2 * k + 1) + 1) + 1) + invSucc (2 * (2 * (2 * k + 1) + 1) + 1)))
      (.const (invSucc (2 * k + 1)))) (.const (invSucc (2 * (2 * (2 * k + 1) + 1) + 1) + invSucc (2 * (2 * (2 * k + 1) + 1) + 1))))
    (e2 := .const (invSucc k)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den]; first | iring | (push_cast; iring)

/-- The truncation index of the modulus of `ρ`. -/
abbrev rhoN (j k : Nat) : Nat := dμ (rhoK j) 0 (2 * (2 * (2 * k + 1) + 1) + 1)
/-- **The modulus of `ρ`** on `‖w‖ ≤ S`. -/
abbrev rhoW (j S k : Nat) : Nat := (rhoN j k + 1) * rkC j (S + (rhoN j k + 1)) * (2 * k + 1 + 1)

/-- **`ρ` is uniformly continuous** on `Re w ≥ 1/(2j+2)`, `Z₀ ≤ ‖w‖ ≤ S`. -/
theorem rhoS_close {j S : Nat} {w w' : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd' : R.Le (R.ofQ (invSucc (2 * j + 1))) w'.re) (hZ : R.Le (R.ofQ (mq Z0)) (norm w))
    (hZ' : R.Le (R.ofQ (mq Z0)) (norm w')) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : R.Le (norm w') (R.ofQ (mq S))) (k : Nat) (h : R.Le (norm (w + -w')) (R.ofQ (invSucc (rhoW j S k)))) :
    R.Le (norm (rhoS w hd hZ + -rhoS w' hd' hZ')) (R.ofQ (invSucc k)) := by
  refine dLim_close (rk_dbound hd hZ) (rk_dbound hd' hZ') (N := rhoN j k) (Nat.le_refl _) ?_
  refine R.le_trans (dsum_diff_le (rhoN j k) fun n hn => rk_lip (N := rhoN j k + 1) hd hd' hS hS' (k := n) (by omega)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm (w + -w')]
    (e1 := .mul (.const (mq (rhoN j k + 1))) (.mul (.const (mq (rkC j (S + (rhoN j k + 1))))) (.var 0)))
    (e2 := .mul (.const (mq ((rhoN j k + 1) * rkC j (S + (rhoN j k + 1))))) (.var 0)) fun v => by
      generalize rkC j (S + (rhoN j k + 1)) = C; generalize rhoN j k + 1 = N; qringc)) ?_
  exact small_mul h

/-- `‖log z‖ ≤ K(T + 1)` on the log domain. -/
theorem lgD_norm_le {e T : Nat} {z : Cx} (hz : LD e T z) (hT : 1 ≤ T) :
    R.Le (norm (lgD e T z hz)) (R.ofQ (mq (lgK e T)) * (R.ofQ (mq T) + R.ofQ (mq 1))) := by
  have h1 : LD e T (ofR (R.ofQ 1)) := ⟨R.ofQ_le (invSucc_le_one e), R.le_trans one_le_mq1 (mqle hT)⟩
  have hl := lg_lip h1 hz
  have e0 := log_one (R.posBound_of_ge e h1.1)
  refine R.le_of_eqv_of_le (norm_respects (lsub0_alg _ (lgD e T _ h1))) (R.le_trans (norm_add_le _ _) ?_)
  refine R.le_trans (R.add_le_add (R.le_trans hl (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (norm_add_le _ _) (R.add_le_add hz.2 (R.le_of_eqv_of_le (norm_neg _) one_le_mq1)))))
    (R.le_of_eqv (R.eqv_trans (norm_respects e0) (R.eqv_trans (norm_ofR _) R.abs_zero_eqv)))) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ (mq (lgK e T)) * (R.ofQ (mq T) + R.ofQ (mq 1))] (e1 := .add (.var 0) (.const 0))
    (e2 := .var 0) fun v => by first | qr2 | qringc

/-- The Lipschitz constant of `φ` on `‖w‖ ≤ S`. -/
abbrev phC (j S : Nat) : Nat := lgK (2 * j + 1) (S + 1) * (S + 1 + 1) + (S + 1 + 1) * lgK (2 * j + 1) (S + 1) + 1

/-- **`φ(w) = (w − ½) log w − w` is Lipschitz** on `‖w‖ ≤ S`. -/
theorem phk_lip {j S : Nat} {w w' : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd' : R.Le (R.ofQ (invSucc (2 * j + 1))) w'.re) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : R.Le (norm w') (R.ofQ (mq S))) :
    R.Le (norm (phk w hd 0 + -phk w' hd' 0)) (R.ofQ (mq (phC j S)) * norm (w + -w')) := by
  have h0 := wk_LD hd hS (k := 0) (N := 1) (Nat.zero_le _)
  have h0' := wk_LD hd' hS' (k := 0) (N := 1) (Nat.zero_le _)
  have hD := lgD_norm_le h0 (Nat.le_add_left 1 S)
  have hX : R.Le (norm (wk w' 0 + -ofR (R.ofQ qhalf))) (R.ofQ (mq (S + 1)) + R.ofQ (mq 1)) :=
    R.le_trans (norm_add_le _ _) (R.add_le_add h0'.2 (R.le_of_eqv_of_le (norm_neg _) norm_half_le))
  have hl : R.Le (norm (lzk w hd 0 + -lzk w' hd' 0)) (R.ofQ (mq (lgK (2 * j + 1) (S + 1))) * norm (w + -w')) :=
    R.le_trans (lg_lip h0' h0) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (norm_respects (sc_shift_alg _ _ _))))
  have hP := plip (X := wk w 0 + -ofR (R.ofQ qhalf)) (D' := lzk w' hd' 0) hD hX
  refine R.le_of_eqv_of_le (norm_respects (sc_ph_alg _ _ _ _ _ _)) (R.le_trans (norm_add_le _ _) ?_)
  refine R.le_trans (R.add_le_add (R.le_trans hP (R.add_le_add (R.le_of_eqv (R.mul_respects (norm_respects (xxn_alg _ _ _ _))
    (R.eqv_refl _))) (R.mul_le_mul_left' (R.add_nn (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) hl)))
    (R.le_of_eqv (R.eqv_trans (norm_neg _) (norm_respects (sc_shift_alg _ _ _))))) (R.le_of_eqv ?_)
  exact RE.eqv [norm (w + -w')]
    (e1 := .add (.add (.mul (.var 0) (.mul (.const (mq (lgK (2 * j + 1) (S + 1)))) (.add (.const (mq (S + 1))) (.const (mq 1)))))
      (.mul (.add (.const (mq (S + 1))) (.const (mq 1))) (.mul (.const (mq (lgK (2 * j + 1) (S + 1)))) (.var 0)))) (.var 0))
    (e2 := .mul (.const (mq (phC j S))) (.var 0)) fun v => by
      unfold phC; generalize lgK (2 * j + 1) (S + 1) = L; generalize S + 1 = T; qringc

/-- **The modulus of Stirling's exponent `Sx = φ + ρ`.** -/
abbrev SxW (j S k : Nat) : Nat := phC j S * (2 * k + 1 + 1) + rhoW j S (2 * k + 1)

/-- **`Sx = φ + ρ` is uniformly continuous** on `Re w ≥ 1/(2j+2)`, `Z₀ ≤ ‖w‖ ≤ S`. -/
theorem Sx_close {j S : Nat} {w w' : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd' : R.Le (R.ofQ (invSucc (2 * j + 1))) w'.re) (hZ : R.Le (R.ofQ (mq Z0)) (norm w))
    (hZ' : R.Le (R.ofQ (mq Z0)) (norm w')) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : R.Le (norm w') (R.ofQ (mq S))) (k : Nat) (h : R.Le (norm (w + -w')) (R.ofQ (invSucc (SxW j S k)))) :
    R.Le (norm (Sx w hd hZ + -Sx w' hd' hZ')) (R.ofQ (invSucc k)) := by
  have hp := R.le_trans (phk_lip hd hd' hS hS') (small_mul (S := phC j S) (W := 2 * k + 1)
    (R.le_trans h (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))))
  have hr := rhoS_close hd hd' hZ hZ' hS hS' (2 * k + 1) (R.le_trans h (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))
  exact R.le_of_eqv_of_le (norm_respects (sx_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add hp hr) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (invSucc_double k))))))

end Cx

end TDLean.Constructive
