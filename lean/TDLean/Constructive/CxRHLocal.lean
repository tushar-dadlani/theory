/-
  TDLean.Constructive.CxRHLocal -- **W441: pointwise RH gives a uniform rate on a small square**.

  Around a rational centre `z₀ = σ + iy₀` with `1/2 + 1/(m+1) ≤ σ ≤ 5/2`, take `G = (s−1)ζ` made total on the strip piece
  `Reg(σ_L, y₀)`, `σ_L = 1/2 + 1/(2m+2)` (`Cx.Gz`), and the Taylor disc of index `m' = 8m + 7`, which lies in it
  (`Cx.db_reg`).  `G` is differentiable there with bounded derivative (`Cx.Gz_der`), hence uniformly continuous on the
  disc.  The pointwise Riemann hypothesis gives apartness at every point of the strip piece, which lies at distance
  `≥ 1/(2m+2)` from the critical line.  So the library theorem `Cx.holo_local` applies:
  **`‖(s−1)ζ(s)‖ ≥ 1/(k+1)` on the square `|Re s − σ|, |Im s − y₀| ≤ h_m`** with one `k` (`Cx.rh_local`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHoloUniform
import TDLean.Constructive.CxZetaChain
import TDLean.Constructive.CxRH
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `σ_L = 1/2 + 1/(2m+2)`. -/
abbrev lσL (m : Nat) : Q := invSucc 1 + invSucc (2 * m + 1)
/-- The half-width `h_m = (1/5)/(16(8m+8))` of the square. -/
abbrev lh (m : Nat) : Q := q15 * invSucc (16 * (8 * m + 7) + 15)

theorem q4rho (m : Nat) : Q.Eqv (mq 4 * rho (8 * m + 7)) (invSucc (2 * m + 1)) := by
  unfold rho; qeq

def rq52 : Q := ⟨5, 2, by decide⟩

/-- **The Taylor disc lies in the strip piece.** -/
theorem db_reg {m : Nat} {σ y0 : Q} (hσ1 : Q.Le (invSucc 1 + invSucc m) σ) (hσ2 : Q.Le σ rq52) {w : Cx}
    (hw : DB (ctr σ y0) (8 * m + 7) w) : Reg (lσL m) y0 w := by
  have hn : R.Le (norm (w + -ctr σ y0)) (R.ofQ (invSucc (2 * m + 1))) := R.le_trans hw (R.le_of_eqv (R.ofQ_eqv (q4rho m)))
  have hre : R.Le (R.abs (w.re + -R.ofQ σ)) (R.ofQ (invSucc (2 * m + 1))) := R.le_trans (abs_re_le (w + -ctr σ y0)) hn
  have him : R.Le (R.abs (w.im + -R.ofQ y0)) (R.ofQ (invSucc (2 * m + 1))) := R.le_trans (abs_im_le (w + -ctr σ y0)) hn
  refine ⟨?_, ?_, R.le_trans him (R.ofQ_le (invSucc_le_one _))⟩
  · have e : Q.Eqv ((invSucc 1 + invSucc m) + -invSucc (2 * m + 1)) (lσL m) := by unfold lσL; qeq
    have q1 : Q.Le (lσL m) ((invSucc 1 + invSucc m) + -invSucc (2 * m + 1)) := Q.le_of_eqv_of_le e (Q.le_refl _)
    have q2 : Q.Le ((invSucc 1 + invSucc m) + -invSucc (2 * m + 1)) (σ + -invSucc (2 * m + 1)) := Q.add_le_add hσ1 (Q.le_refl _)
    have r1 : R.Eqv (R.ofQ (σ + -invSucc (2 * m + 1))) (R.ofQ σ + -R.ofQ (invSucc (2 * m + 1))) :=
      RE.eqv [] (e1 := .const (σ + -invSucc (2 * m + 1))) (e2 := .add (.const σ) (.neg (.const (invSucc (2 * m + 1))))) fun _ => Q.eqv_refl _
    exact R.le_trans (R.ofQ_le (Q.le_trans q1 q2)) (R.le_trans (R.le_of_eqv r1) (lo_absR hre))
  · refine R.le_trans (hi_absR hre) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const σ) (.const _))
      (e2 := .const (σ + invSucc (2 * m + 1))) fun _ => Q.eqv_refl _)) (R.ofQ_le ?_))
    exact Q.le_trans (Q.add_le_add hσ2 (invSucc_anti (by omega : 1 ≤ 2 * m + 1))) (by unfold rq52 Q.Le invSucc; decide)

theorem lσL_j (m : Nat) : Q.Le (invSucc 2) (lσL m) :=
  Q.le_trans (by unfold Q.Le invSucc; decide) (Q.le_add_of_nonneg_right (invSucc_nonneg _))

theorem lσL_0 (m : Nat) : Q.Le 0 (lσL m) := Q.add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)

theorem lσL_3 (m : Nat) : Q.Le (lσL m) 3 :=
  Q.le_trans (Q.add_le_add (invSucc_le_one 1) (invSucc_le_one _)) (by decide)

/-- A Lipschitz bound gives uniform continuity with modulus `L(k+1) + k`. -/
theorem lip_uc {L k : Nat} {a b : R} (h : R.Le a (R.ofQ (mq L) * b)) (hb : R.Le b (R.ofQ (invSucc (L * (k + 1) + k)))) :
    R.Le a (R.ofQ (invSucc k)) :=
  R.le_trans h (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hb) (R.le_trans (R.le_of_eqv (ofQ_mulE _ _))
    (R.ofQ_le (by
      unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
      have e : ((L : Int) * ((k : Int) + 1) + (k : Int) + 1) = ((L : Int) + 1) * ((k : Int) + 1) := by iring
      rw [e]
      have h0 : (0 : Int) ≤ (L : Int) * ((k : Int) + 1) := Int.mul_nonneg (by omega) (by omega)
      have e2 : (L : Int) * 1 * ((k : Int) + 1) = (L : Int) * ((k : Int) + 1) := by iring
      have e3 : (1 : Int) * (1 * (((L : Int) + 1) * ((k : Int) + 1))) = (L : Int) * ((k : Int) + 1) + ((k : Int) + 1) := by iring
      rw [e2, e3]; omega))))

/-- The Lipschitz constant of `G` on the strip piece. -/
abbrev gzL (Sy : Nat) : Nat := 0 + (1 * etaB 2 (Sy + 4) + (Sy + 4 + 1) * etaDB 2 (Sy + 4)) + 1

theorem rescale_back (m : Nat) (z0 s : Cx) :
    Eqv (z0 + ofR (R.ofQ (invSucc (16 * (8 * m + 7) + 15))) * (ofR (R.ofQ (mq (16 * (8 * m + 7) + 15 + 1))) * (s + -z0))) s := by
  have e : R.Eqv (R.ofQ (invSucc (16 * (8 * m + 7) + 15)) * R.ofQ (mq (16 * (8 * m + 7) + 15 + 1))) (R.ofQ 1) :=
    R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (by qeq))
  exact ⟨RE.eqv [R.ofQ (invSucc (16 * (8 * m + 7) + 15)), R.ofQ (mq (16 * (8 * m + 7) + 15 + 1)), z0.re, z0.im, s.re, s.im]
      (e1 := .add (.var 2) (.add (.mul (.var 0) (.add (.mul (.var 1) (.add (.var 4) (.neg (.var 2))))
        (.neg (.mul (.const 0) (.add (.var 5) (.neg (.var 3))))))) (.neg (.mul (.const 0)
        (.add (.mul (.var 1) (.add (.var 5) (.neg (.var 3)))) (.mul (.const 0) (.add (.var 4) (.neg (.var 2)))))))))
      (e2 := .add (.var 2) (.mul (.mul (.var 0) (.var 1)) (.add (.var 4) (.neg (.var 2))))) (fun v => by qrc) |>
      fun h => R.eqv_trans h (by
        refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects e (R.eqv_refl _))) ?_
        exact RE.eqv [z0.re, s.re] (e1 := .add (.var 0) (.mul (.const 1) (.add (.var 1) (.neg (.var 0))))) (e2 := .var 1)
          fun v => by qrc),
    RE.eqv [R.ofQ (invSucc (16 * (8 * m + 7) + 15)), R.ofQ (mq (16 * (8 * m + 7) + 15 + 1)), z0.re, z0.im, s.re, s.im]
      (e1 := .add (.var 3) (.add (.mul (.var 0) (.add (.mul (.var 1) (.add (.var 5) (.neg (.var 3))))
        (.mul (.const 0) (.add (.var 4) (.neg (.var 2)))))) (.mul (.const 0)
        (.add (.mul (.var 1) (.add (.var 4) (.neg (.var 2)))) (.neg (.mul (.const 0) (.add (.var 5) (.neg (.var 3)))))))))
      (e2 := .add (.var 3) (.mul (.mul (.var 0) (.var 1)) (.add (.var 5) (.neg (.var 3))))) (fun v => by qrc) |>
      fun h => R.eqv_trans h (by
        refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects e (R.eqv_refl _))) ?_
        exact RE.eqv [z0.im, s.im] (e1 := .add (.var 0) (.mul (.const 1) (.add (.var 1) (.neg (.var 0))))) (e2 := .var 1)
          fun v => by qrc)⟩

theorem margin_of {m : Nat} {y : R} (h : R.Le (R.ofQ (lσL m)) y) : R.Le (R.ofQ (invSucc (2 * m + 1))) (R.abs (y + -R.ofQ (invSucc 1))) :=
  R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * m + 1)))
    (e2 := .add (.const (lσL m)) (.neg (.const (invSucc 1)))) fun _ => by simp only [RE.ev]; unfold lσL; qeq))
    (R.add_le_add h (R.le_refl _))) (R.le_abs_self' _)

theorem sq_db {m : Nat} {σ y0 : Q} {s : Cx} (h1 : R.Le (R.abs (s.re + -R.ofQ σ)) (R.ofQ (lh m)))
    (h2 : R.Le (R.abs (s.im + -R.ofQ y0)) (R.ofQ (lh m))) : DB (ctr σ y0) (8 * m + 7) s :=
  R.le_trans (R.add_le_add h1 h2) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (lh m)) (.const (lh m)))
    (e2 := .const (lh m + lh m)) fun _ => Q.eqv_refl _)) (R.ofQ_le (by
      unfold lh q15 rho Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one, Int.cast_ofNat_Int, Int.one_mul, Int.mul_one]
      have e1 : (5 * (16 * (8 * (m : Int) + 7) + 15 + 1) + 5 * (16 * (8 * (m : Int) + 7) + 15 + 1)) * (8 * (m : Int) + 7 + 1) =
          10240 * (((m : Int) + 1) * ((m : Int) + 1)) := by iring
      have e2 : 4 * (5 * (16 * (8 * (m : Int) + 7) + 15 + 1) * (5 * (16 * (8 * (m : Int) + 7) + 15 + 1))) =
          1638400 * (((m : Int) + 1) * ((m : Int) + 1)) := by iring
      rw [e1, e2]
      have h0 : (0 : Int) ≤ ((m : Int) + 1) * ((m : Int) + 1) := Int.mul_nonneg (by omega) (by omega)
      omega)))


/-- **Pointwise RH ⇒ one rate on a small square.** -/
theorem rh_local (hRH : RiemannHypothesis) (m Sy : Nat) {σ y0 : Q} (hσ1 : Q.Le (invSucc 1 + invSucc m) σ) (hσ2 : Q.Le σ rq52)
    (hy : Q.Le (Q.abs y0) (mq Sy)) :
    ∃ k, ∀ s : Cx, R.Le (R.abs (s.re + -R.ofQ σ)) (R.ofQ (lh m)) → R.Le (R.abs (s.im + -R.ofQ y0)) (R.ofQ (lh m)) →
      ∀ (j' S' : Nat) (hs : ZStrip j' s) (hS : R.Le (norm s) (R.ofQ (mq S'))),
        R.Le (R.ofQ (invSucc k)) (norm (zeta1 j' S' s hs hS)) := by
  have hj := lσL_j m
  have h0 := lσL_0 m
  have h3 := lσL_3 m
  obtain ⟨ω, hd⟩ := zeta1_hasDerivE 2 (Sy + 4)
  have hder := Gz_der hj h0 h3 hy hd
  have lip : ∀ w w', Reg (lσL m) y0 w → Reg (lσL m) y0 w' →
      R.Le (norm (Gz hj h0 h3 hy w + -Gz hj h0 h3 hy w')) (R.ofQ (mq (gzL Sy)) * norm (w + -w')) :=
    fun w w' hw hw' => reg_lip h0 (fun h => Gz_resp hj h0 h3 hy h)
      (fun a b ha hb hab => deriv_lip (fun h ha => reg_resp h ha) hder (fun z _ => Gz'_bd hj h0 h3 hy z)
        (fun h => Gz_resp hj h0 h3 hy h) ha hb hab) hw hw'
  have hpt : ∀ w, Reg (lσL m) y0 w → ∃ k, R.Le (R.ofQ (invSucc k)) (norm (Gz hj h0 h3 hy w)) := fun w hw => by
    have he := reg_edom hj h0 h3 hy hw
    obtain ⟨k, hk⟩ := hRH 2 (Sy + 4) w he.1 he.2 (2 * m + 1) (margin_of hw.1)
    exact ⟨k, R.le_trans hk (R.le_of_eqv (norm_respects (eqv_symm (Gz_eq hj h0 h3 hy hw _ _))))⟩
  obtain ⟨k, hk⟩ := holo_local hder (fun h => Gz_resp hj h0 h3 hy h) (fun h => Gz'_resp hj h0 h3 hy h)
    (fun w _ => Gz_bd hj h0 h3 hy w) (fun w _ => Gz'_bd hj h0 h3 hy w)
    (ωu := fun k => gzL Sy * (k + 1) + k) (fun k z w hz hw hzw => lip_uc (lip z w hz hw) hzw)
    (Nat.le_add_right _ _) hpt (m' := 8 * m + 7) (fun w hw => db_reg hσ1 hσ2 hw)
  exact ⟨k, fun s hs1 hs2 j' S' hs hS => R.le_trans (hk s hs1 hs2)
    (R.le_of_eqv (norm_respects (Gz_eq hj h0 h3 hy (db_reg hσ1 hσ2 (sq_db hs1 hs2)) hs hS)))⟩

end Cx

end TDLean.Constructive
