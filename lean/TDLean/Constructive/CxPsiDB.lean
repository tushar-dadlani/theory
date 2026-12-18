/-
  TDLean.Constructive.CxPsiDB -- **W901: the four term series of `wPsi` and their sums** (Move 10, digamma identity,
  stage D, part 2).

  * `Cx.dbq`: a nonnegative rational sequence `t k ≤ K/(k+1)²` gives `DBound (ofR ∘ t) K 0`; instances `Cx.db1`
    (`sqT`, `K = 3`), `Cx.db2` (`hqT 2`, `256`), `Cx.db3` (`hqT 1`, `64`) and `Cx.db4` (the exponential terms, `1280`,
    from `0 ≤ e^{p_k}, e^{2p_k} ≤ 1`);
  * **`Cx.tser_dlim`**: for a `TSer` `S`, `dLim (ofR ∘ S.t) ≈ ofR S.toR` (lower bound `TSer.le_lo` with `T = 0`, upper
    bound `TSer.le_up` with `T = 2/(j+1)`);
  * **`Cx.dlim_real`**: the sum of a real series is real; **`Cx.wG`** `= Σ_k (k+¼)^{−4}(4e^{−2(k+¼)} − e^{−4(k+¼)})`
    (`≈ 527.0438`), `Cx.wG_eqv : dLim wf4 db4 ≈ ofR wG`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiReal
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qk3N" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (-1 : Q).num = -1 from rfl, show (-1 : Q).den = 1 from rfl]; (try iring)))


local macro "qk3" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (-1 : Q).num = -1 from rfl, show (-1 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

/-! ## DBounds -/

theorem dbq {t : Nat → Q} (K : Nat) (h0 : ∀ k, Q.Le 0 (t k)) (h : ∀ k, Q.Le (t k) (mq K * (invSucc k * invSucc k))) :
    DBound (fun k => ofR (R.ofQ (t k))) K 0 := fun k =>
  R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (h0 k))))
    (R.le_trans (R.ofQ_le (h k)) (R.le_of_eqv (R.eqv_trans (ofQ_mul2 _ _)
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (r2_eqv k)))))))

theorem psq_db (k : Nat) : Q.Le (sqS.t k) (mq 3 * (invSucc k * invSucc k)) := by
  show Q.Le (sqT k) _
  unfold Q.Le; simp only [sqT, mul_num, mul_den, mq, ofInt, invSucc]
  apply le_of_sub_eq_nat (9 * k * k + 9 * k); push_cast; iring

theorem h2_db (k : Nat) : Q.Le ((hqS 2).t k) (mq 256 * (invSucc k * invSucc k)) := by
  show Q.Le (hqT 2 k) _
  unfold Q.Le; simp only [hqT, mul_num, mul_den, mq, ofInt, invSucc]
  apply le_of_sub_eq_nat (256 * (256 * k * k * k * k + 256 * k * k * k + 95 * k * k + 14 * k)); iring

theorem h1_db (k : Nat) : Q.Le ((hqS 1).t k) (mq 64 * (invSucc k * invSucc k)) := by
  show Q.Le (hqT 1 k) _
  unfold Q.Le; simp only [hqT, mul_num, mul_den, mq, ofInt, invSucc]
  apply le_of_sub_eq_nat (64 * (64 * k * k * k + 47 * k * k + 10 * k)); push_cast; iring

theorem db1 : DBound wf1 3 0 := dbq 3 sqS.nonneg psq_db
theorem db2 : DBound wf2 256 0 := dbq 256 (hqS 2).nonneg h2_db
theorem db3 : DBound wf3 64 0 := dbq 64 (hqS 1).nonneg h1_db

theorem pyk_np (k : Nat) : Q.Le (pyk k) 0 := by
  unfold Q.Le; simp only [neg_num, neg_den, add_num, add_den, mq, ofInt, invSucc, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; omega

theorem e1_arg (k : Nat) : R.Le (-(R.ofQ (-1) * pR k)) (R.ofQ 0) :=
  R.le_trans (R.le_of_eqv (RE.eqv [pR k] (e1 := .neg (.mul (.const (-1)) (.var 0))) (e2 := .var 0) fun v => by qk3))
    (R.ofQ_le (pyk_np k))

theorem e2_arg (k : Nat) : R.Le (-(R.ofQ (-mq 2) * pR k)) (R.ofQ 0) :=
  R.le_trans (R.le_of_eqv (RE.eqv [pR k] (e1 := .neg (.mul (.const (-mq 2)) (.var 0))) (e2 := .add (.var 0) (.var 0))
    fun v => by qk3)) (R.le_trans (R.add_le_add (R.ofQ_le (pyk_np k)) (R.ofQ_le (pyk_np k)))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by qk3)))

theorem exp_le1 {x : R} (h : R.Le x (R.ofQ 0)) : R.Le (R.exp x) (R.ofQ 1) :=
  R.le_trans (R.exp_mono h) (R.le_of_eqv R.exp_zero)

theorem exp_abs1 {x : R} (h : R.Le x (R.ofQ 0)) : R.Le (R.abs (R.exp x)) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (R.abs_of_nonneg (R.exp_nonneg _)) (R.le_trans (exp_le1 h) (R.ofQ_le (by unfold Q.Le; decide)))

theorem wD_bd (k : Nat) : R.Le (R.abs (R.ofQ (mq 4) * wE1 k + -wE2 k)) (R.ofQ (mq 5)) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (rmul_le2 (abs_ofQ_mq 4) (exp_abs1 (e1_arg k))
      (R.ofQ_le (ofInt_nonneg _)) (R.abs_nonneg _)))
    (R.le_of_eqv_of_le (R.abs_neg_eqv _) (exp_abs1 (e2_arg k))))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (mq 4)) (.const (mq 1))) (.const (mq 1))) (e2 := .const (mq 5))
      fun v => by qk3)))

theorem pdb4_alg (k : Nat) : R.Eqv (R.ofQ (mq 256 * (invSucc k * invSucc k)) * R.ofQ (mq 5))
    (R.ofQ (mq 1280) * r2 k) :=
  R.eqv_trans (RE.eqv [] (e1 := .mul (.const (mq 256 * (invSucc k * invSucc k))) (.const (mq 5)))
    (e2 := .mul (.const (mq 1280)) (.const (invSucc k * invSucc k))) fun v => by qk3N)
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm (r2_eqv k)))

theorem db4 : DBound wf4 1280 0 := fun k =>
  R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans
    (rmul_le2 (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le ((hqS 2).nonneg k)))) (R.ofQ_le (h2_db k)))
      (wD_bd k) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))))
      (R.abs_nonneg _)) (R.le_of_eqv (pdb4_alg k))))

/-! ## Sums of `TSer` and real series -/

theorem dsum_tq (S : TSer) : ∀ N, Eqv (dsum (fun k => ofR (R.ofQ (S.t k))) N) (ofR (R.ofQ (tqsum S.t N)))
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (rq_add (dsum_tq S N) (rq_refl _))
      (ofR_respR (RE.eqv [] (e1 := .add (.const (tqsum S.t N)) (.const (S.t (N + 1))))
        (e2 := .const (tqsum S.t N + S.t (N + 1))) fun v => Q.eqv_refl _))

theorem nrm_rr (x y : R) : R.Le (norm (ofR x + -ofR y)) (R.abs (x + -y)) := by
  change R.Le (R.abs (x + -y) + R.abs (R.ofQ 0 + -R.ofQ 0)) _
  exact R.le_trans (R.add_le_add (R.le_refl _) (R.le_of_eqv (abs_self_sub 0)))
    (R.le_of_eqv (RE.eqv [R.abs (x + -y)] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qk3))

theorem pabsdiff_le {x y : R} {w : Q} (h1 : R.Le x y) (h2 : R.Le y (x + R.ofQ w)) (hw : Q.Le 0 w) :
    R.Le (R.abs (x + -y)) (R.ofQ w) :=
  R.abs_le_of_both
    (R.le_trans (R.add_le_add h1 (R.le_refl (-y))) (R.le_trans (R.le_of_eqv (RE.eqv [y]
      (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qk3)) (R.ofQ_le hw)))
    (R.le_trans (R.le_of_eqv (RE.eqv [x, y] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qk3)) (R.le_trans (R.add_le_add h2 (R.le_refl _))
        (R.le_of_eqv (RE.eqv [x] (e1 := .add (.add (.var 0) (.const w)) (.neg (.var 0))) (e2 := .const w)
          fun v => by qk3))))

theorem tq0 (a : Q) : Q.Eqv (a + 0) a := by glq

theorem q0frac (m : Nat) : Q.Le 0 ⟨0, m + 1, Nat.succ_pos m⟩ := by
  unfold Q.Le; exact Int.le_of_eq (show (0 : Int) * _ = 0 * _ by rw [Int.zero_mul, Int.zero_mul])

theorem wtw_le {k N : Nat} (h : k ≤ N) : Q.Le (wtw N) (ofInt ((2 : Nat) : Int) * invSucc k) :=
  Q.le_trans (Q.le_of_eqv (show Q.Eqv (wtw N) (ofInt ((2 : Nat) : Int) * invSucc N) by unfold wtw; glq))
    (Q.mul_le_mul_left' (ofInt_nonneg _) (invSucc_anti h))

/-- **The sum of a `TSer` as a `dLim`.** -/
theorem tser_dlim (S : TSer) {K j : Nat} (hf : DBound (fun k => ofR (R.ofQ (S.t k))) K j) :
    Eqv (dLim _ hf) (ofR S.toR) :=
  dLim_eqv_of hf (C := 2) (fun k => k) fun k N hN => by
    have lo : R.Le (R.ofQ (tqsum S.t N)) S.toR :=
      R.le_trans (R.ofQ_le (Q.le_of_eqv (Q.eqv_symm (tq0 _))))
        (S.le_lo (N := N) (C := 0) (T := fun _ => 0) (fun m => Q.le_trans (S.nonneg _) (Q.le_of_eqv (Q.eqv_symm (tq0 _))))
          (fun m => q0frac m))
    have up : R.Le S.toR (R.ofQ (tqsum S.t N) + R.ofQ (wtw N)) :=
      R.le_trans (S.le_up (N := N) (T := wtw) (fun m => S.crude (N + m)) (fun m => wtw_nonneg _))
        (R.le_of_eqv (R.eqv_symm R.ofQ_add))
    refine R.le_of_eqv_of_le (norm_respects (add_respects (dsum_tq S N) (eqv_refl _)))
      (R.le_trans (nrm_rr _ _) (R.le_trans (pabsdiff_le lo up (wtw_nonneg N)) (R.ofQ_le (wtw_le hN))))

theorem pdsum_im {f : Nat → Cx} (hr : ∀ n, R.Eqv (f n).im (R.ofQ 0)) : ∀ N, R.Eqv (dsum f N).im (R.ofQ 0)
  | 0 => hr 0
  | N + 1 => R.eqv_trans (R.add_respects (pdsum_im hr N) (hr _))
      (RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by qk3)

theorem nrm_re {Z D : Cx} (hZ : R.Eqv Z.im (R.ofQ 0)) : R.Le (norm (Z + -ofR D.re)) (norm (Z + -D)) := by
  change R.Le (R.abs (Z.re + -D.re) + R.abs (Z.im + -R.ofQ 0)) (R.abs (Z.re + -D.re) + R.abs (Z.im + -D.im))
  exact R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (R.add_respects hZ
    (R.eqv_refl _))) (abs_self_sub 0))) (R.abs_nonneg _))

/-- **A real series has a real sum.** -/
theorem dlim_real {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) (hr : ∀ n, R.Eqv (f n).im (R.ofQ 0)) :
    Eqv (dLim f hf) (ofR (dLim f hf).re) :=
  dLim_eqv_of hf (C := 2) (fun k => dμ K j k) fun k N hN =>
    R.le_trans (nrm_re (pdsum_im hr N)) (R.le_trans (dLim_spec hf k N hN) (R.le_of_eqv (two_k_eqv k)))

/-- **`G = Σ_k (k+¼)^{−4}(4e^{−2(k+¼)} − e^{−4(k+¼)})`.** -/
def wG : R := (dLim wf4 db4).re

theorem wG_eqv : Eqv (dLim wf4 db4) (ofR wG) := dlim_real db4 fun _ => R.eqv_refl _

end Cx

end TDLean.Constructive
