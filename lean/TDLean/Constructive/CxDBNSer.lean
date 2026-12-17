/-
  TDLean.Constructive.CxDBNSer -- **W1214: geometric series and the heat-polynomial coefficient bound** (de Bruijn
  plan, Part B, second module).

  * `Cx.dbG f B hf`: the sum `Σ f n` of a series with `‖f n‖ ≤ B·2^{−n}` (an explicit Cauchy modulus `B(k+1)`);
    `Cx.dbg_tail`, `Cx.dbg_close`, `Cx.dbG_spec`, `Cx.dbG_eqv_of` (a sum is identified by partial sums converging
    to it at any rate `C/(k+1)`), `Cx.dbG_congr` (termwise equal series have equal sums, for any bounds),
    `Cx.dbG_le` (a bound on all partial sums bounds the sum);
  * `Cx.dbs_nfact`, `Cx.dbs_fact_split`: `(a+b)! ≤ 2^{a+b}·a!·b!` (from Pascal's `bin`, `Cx`-free);
  * **`Cx.dbs_coef`**: for `k ≤ m`, `T ≤ V`, `U² ≤ V`:
    `(2m)!·Tᵏ·U^{2m−2k} ≤ (16·V·(m+1))ᵐ·(2m−2k)!·k!` — the coefficient of `z^{2m−2k}tᵏ` in the backward heat
    polynomial `v_m(z,t) = Σ_k (2m)!/((2m−2k)!k!)·z^{2m−2k}(−t)ᵏ` is at most `(16V(m+1))ᵐ` on `|z|² ≤ V`, `|t| ≤ V`.

  Tools for the series of the heat flow `H_t`. Nothing here concerns zeros of `ξ`; RH is open.
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDBNMom
import TDLean.Constructive.Chebyshev
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Geometric series -/

theorem dbg_q0 (B : Nat) (l : Q) : Q.Eqv 0 (mq B * (l + -l)) := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring

theorem dbg_q1 (B : Nat) (a b : Q) : Q.Eqv (mq B * (a + -b) + mq B * (b * invSucc 1))
    (mq B * (a + -(b * invSucc 1))) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    Int.natCast_mul]; push_cast; iring

theorem dbg_tail0 (f : Nat → Cx) (B N : Nat) :
    R.Le (norm (dsum f N + -dsum f N)) (R.ofQ (mq B * (liPq (invSucc 1) N + -liPq (invSucc 1) N))) :=
  R.le_of_eqv_of_le (norm_zero_eqv ⟨R.sub_self_eqv _, R.sub_self_eqv _⟩) (R.le_of_eqv (R.ofQ_eqv (dbg_q0 _ _)))

theorem dbg_tail1 {f : Nat → Cx} {B N d : Nat}
    (ih : R.Le (norm (dsum f (N + d) + -dsum f N)) (R.ofQ (mq B * (liPq (invSucc 1) N + -liPq (invSucc 1) (N + d)))))
    (ht : R.Le (norm (f (N + d + 1))) (R.ofQ (mq B * (liPq (invSucc 1) (N + d) * invSucc 1)))) :
    R.Le (norm (dsum f (N + d) + f (N + d + 1) + -dsum f N))
      (R.ofQ (mq B * (liPq (invSucc 1) N + -(liPq (invSucc 1) (N + d) * invSucc 1)))) :=
  R.le_of_eqv_of_le (norm_respects (psum_step_eqv _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add ih ht) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (dbg_q1 _ _ _))))))

theorem dbg_tail {f : Nat → Cx} {B : Nat}
    (hf : ∀ n, R.Le (norm (f n)) (R.ofQ (mq B * liPq (invSucc 1) n))) (N : Nat) : ∀ d,
    R.Le (norm (dsum f (N + d) + -dsum f N))
      (R.ofQ (mq B * (liPq (invSucc 1) N + -liPq (invSucc 1) (N + d))))
  | 0 => dbg_tail0 f B N
  | d + 1 => dbg_tail1 (dbg_tail hf N d) (hf (N + d + 1))

theorem dbg_close {f : Nat → Cx} {B : Nat}
    (hf : ∀ n, R.Le (norm (f n)) (R.ofQ (mq B * liPq (invSucc 1) n))) {N L : Nat} (hNL : N ≤ L) :
    R.Le (norm (dsum f L + -dsum f N)) (R.ofQ (mq B * invSucc N)) := by
  obtain ⟨d, rfl⟩ : ∃ d, L = N + d := ⟨L - N, by omega⟩
  refine R.le_trans (dbg_tail hf N d) ?_
  have h0 := ls_pq_nonneg (invSucc_nonneg 1) (N + d)
  have hB : Q.Le 0 (mq B) := ofInt_nonneg _
  refine R.le_trans (R.ofQ_le (Q.mul_le_mul_left' hB (sub_le_self' h0))) ?_
  exact R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hB)
    (jg_pq_half N)) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))

/-- The Cauchy modulus `B(k+1)`. -/
def dbgμ (B k : Nat) : Nat := B * (k + 1)

theorem dbg_mod {B k N : Nat} (h : dbgμ B k ≤ N) : Q.Le (mq B * invSucc N) (invSucc k) :=
  ofInt_mul_invSucc_le (by unfold dbgμ at h; omega)

/-- Partial sums of a series dominated by `B·2^{−n}`, as a Cauchy sequence. -/
def dbgSeq (f : Nat → Cx) (B : Nat) (hf : ∀ n, R.Le (norm (f n)) (R.ofQ (mq B * liPq (invSucc 1) n))) :
    CauchySeq where
  zs := dsum f
  μ := dbgμ B
  cauchy k i j hi hj := by
    cases Nat.decLe j i with
    | isTrue h => exact R.le_trans (dbg_close hf h) (R.ofQ_le (dbg_mod hj))
    | isFalse h =>
      exact R.le_of_eqv_of_le (norm_sub_comm _ _) (R.le_trans (dbg_close hf
        (Nat.le_of_lt (Nat.lt_of_not_le h))) (R.ofQ_le (dbg_mod hi)))

/-- **`Σ f n`** for `‖f n‖ ≤ B·2^{−n}`. -/
def dbG (f : Nat → Cx) (B : Nat) (hf : ∀ n, R.Le (norm (f n)) (R.ofQ (mq B * liPq (invSucc 1) n))) : Cx :=
  (dbgSeq f B hf).lim

theorem dbG_spec {f : Nat → Cx} {B : Nat} (hf : ∀ n, R.Le (norm (f n)) (R.ofQ (mq B * liPq (invSucc 1) n)))
    (k N : Nat) (hN : dbgμ B k ≤ N) : R.Le (norm (dsum f N + -dbG f B hf)) (R.ofQ (invSucc k + invSucc k)) :=
  (dbgSeq f B hf).lim_spec k N hN

/-- **A sum is identified by any partial-sum rate `C/(k+1)`.** -/
theorem dbG_eqv_of {f : Nat → Cx} {B : Nat} (hf : ∀ n, R.Le (norm (f n)) (R.ofQ (mq B * liPq (invSucc 1) n)))
    {X : Cx} {C : Nat} (φ : Nat → Nat)
    (h : ∀ k N, φ k ≤ N → R.Le (norm (dsum f N + -X)) (R.ofQ (ofInt (C : Int) * invSucc k))) :
    Eqv (dbG f B hf) X := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := C + 2) fun k => ?_)
  have e := dbG_spec hf k (dbgμ B k + φ k) (Nat.le_add_right _ _)
  have h2 := h k (dbgμ B k + φ k) (Nat.le_add_left _ _)
  refine R.le_of_eqv_of_le (norm_respects (dlim_alg _ (dsum f (dbgμ B k + φ k)) _))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) e)
      h2) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc k + invSucc k))
      (.const (ofInt (C : Int) * invSucc k)))
    (e2 := .add (.const 0) (.const (ofInt ((C + 2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl, Int.natCast_add]; push_cast; iring

/-- **Termwise equal series have equal sums** (for any two bounds). -/
theorem dbG_congr {f g : Nat → Cx} {B B' : Nat}
    (hf : ∀ n, R.Le (norm (f n)) (R.ofQ (mq B * liPq (invSucc 1) n)))
    (hg : ∀ n, R.Le (norm (g n)) (R.ofQ (mq B' * liPq (invSucc 1) n))) (h : ∀ n, Eqv (f n) (g n)) :
    Eqv (dbG f B hf) (dbG g B' hg) :=
  CauchySeq.lim_eqv _ _ (dsum_respects h)

/-- **A bound on all partial sums bounds the sum.** -/
theorem dbG_le {f : Nat → Cx} {B : Nat} (hf : ∀ n, R.Le (norm (f n)) (R.ofQ (mq B * liPq (invSucc 1) n)))
    {G : R} (h : ∀ N, R.Le (norm (dsum f N)) G) : R.Le (norm (dbG f B hf)) G := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := dbG_spec hf k (dbgμ B k) (Nat.le_refl _)
  have e2 : Eqv (dbG f B hf) (dsum f (dbgμ B k) + -(dsum f (dbgμ B k) + -dbG f B hf)) :=
    CE.eqv [dbG f B hf, dsum f (dbgμ B k)] (e1 := .var 0)
      (e2 := .add (.var 1) (.neg (.add (.var 1) (.neg (.var 0))))) (fun v => by cering) (fun v => by cering)
  refine R.le_of_eqv_of_le (norm_respects e2) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (h _)
    (R.le_of_eqv_of_le (norm_neg _) e)) (R.le_of_eqv (R.add_respects (R.eqv_refl _) (R.ofQ_eqv ?_)))))
  unfold Q.Eqv ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-! ## Factorials -/

theorem dbs_nfact : ∀ n, nfact n = fact n
  | 0 => rfl
  | n + 1 => by show (n + 1) * nfact n = (n + 1) * fact n; rw [dbs_nfact n]

/-- **`(a+b)! ≤ 2^{a+b}·a!·b!`.** -/
theorem dbs_fact_split (a b : Nat) : fact (a + b) ≤ 2 ^ (a + b) * fact a * fact b := by
  have e := bin_mul_fact a b
  rw [dbs_nfact, dbs_nfact, dbs_nfact] at e
  rw [← e]
  exact Nat.mul_le_mul (Nat.mul_le_mul (bin_le_two_pow _ _) (Nat.le_refl _)) (Nat.le_refl _)

/-- **The heat-polynomial coefficient bound**: for `k ≤ m`, `T ≤ V`, `U² ≤ V`,
`(2m)!·Tᵏ·U^{2m−2k} ≤ (16·V·(m+1))ᵐ·(2m−2k)!·k!`. -/
theorem dbs_coef (m k V T U : Nat) (hk : k ≤ m) (hT : T ≤ V) (hU : U ^ 2 ≤ V) :
    fact (2 * m) * T ^ k * U ^ (2 * m - 2 * k) ≤ (4 * 4 * V * (m + 1)) ^ m * fact (2 * m - 2 * k) * fact k := by
  have s1 : fact (2 * m) ≤ 2 ^ (2 * m) * fact (2 * m - 2 * k) * fact (2 * k) := by
    have := dbs_fact_split (2 * m - 2 * k) (2 * k)
    rwa [show 2 * m - 2 * k + 2 * k = 2 * m from by omega] at this
  have s2 : fact (2 * k) ≤ 2 ^ (2 * k) * fact k * fact k := by
    have := dbs_fact_split k k
    rwa [show k + k = 2 * k from by omega] at this
  have s3 : fact k ≤ (m + 1) ^ m :=
    Nat.le_trans (dbm_fact_le k) (Nat.le_trans (Nat.pow_le_pow_left (by omega) k)
      (Nat.pow_le_pow_right (Nat.succ_pos m) hk))
  have s4 : 2 ^ (2 * k) ≤ 4 ^ m := by
    rw [Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) hk
  have s5 : T ^ k * U ^ (2 * m - 2 * k) ≤ V ^ m := by
    rw [show 2 * m - 2 * k = 2 * (m - k) from by omega, Nat.pow_mul]
    calc T ^ k * (U ^ 2) ^ (m - k) ≤ V ^ k * V ^ (m - k) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hT k) (Nat.pow_le_pow_left hU _)
      _ = V ^ m := by rw [← Nat.pow_add]; congr 1; omega
  have s6 : 2 ^ (2 * m) = 4 ^ m := by rw [Nat.pow_mul]
  have hfa := fact_pos (2 * m - 2 * k)
  have hfk := fact_pos k
  -- assemble
  have t1 : fact (2 * m) * T ^ k * U ^ (2 * m - 2 * k) ≤
      (2 ^ (2 * m) * fact (2 * m - 2 * k) * (2 ^ (2 * k) * fact k * fact k)) * (T ^ k * U ^ (2 * m - 2 * k)) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.le_trans s1 (Nat.mul_le_mul_left _ s2)) (Nat.le_refl _)
  have t2 : (2 ^ (2 * m) * fact (2 * m - 2 * k) * (2 ^ (2 * k) * fact k * fact k)) * (T ^ k * U ^ (2 * m - 2 * k)) =
      (2 ^ (2 * m) * 2 ^ (2 * k) * fact k * (T ^ k * U ^ (2 * m - 2 * k))) * (fact (2 * m - 2 * k) * fact k) := by
    ac_rfl
  have t3 : 2 ^ (2 * m) * 2 ^ (2 * k) * fact k * (T ^ k * U ^ (2 * m - 2 * k)) ≤ 4 ^ m * 4 ^ m * (m + 1) ^ m * V ^ m := by
    rw [s6]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ s4) s3) s5
  have t4 : (4 * 4 * V * (m + 1)) ^ m = 4 ^ m * 4 ^ m * (m + 1) ^ m * V ^ m := by
    simp only [Nat.mul_pow]; ac_rfl
  rw [t2] at t1
  refine Nat.le_trans t1 ?_
  rw [Nat.mul_assoc ((4 * 4 * V * (m + 1)) ^ m), t4]
  exact Nat.mul_le_mul t3 (Nat.le_refl _)

end Cx

end TDLean.Constructive
