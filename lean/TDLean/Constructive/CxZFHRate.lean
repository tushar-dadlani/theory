/-
  TDLean.Constructive.CxZFHRate -- **W403: a zero-free half-plane gives a power saving**.

  * `Cx.exp_xlog`, `Cx.expc_le`, `Cx.expσ_le`: `x = N + 3/2`, `x^c ≤ (N+2)²` for `c ≤ 2`, `x^σ ≤ 2(N+1)^σ` for `σ ≤ 1`;
  * `Cx.log2_cube`: the bit lengths of `T = (N+1)³` and its neighbours are `≤ 3b+1`, `b = ⌊log₂(N+1)⌋ + 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFHPsi
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`x = N + 3/2`.** -/
theorem exp_xlog (N : Nat) : R.Eqv (R.exp (xlog N)) (R.ofQ (mq (2 * N + 3) * invSucc 1)) := by
  unfold xlog
  refine R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_lnat _) (R.exp_neg_lnat 1)) ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq (2 * N + 2 + 1))) (.const (invSucc 1)))
    (e2 := .const (mq (2 * N + 3) * invSucc 1)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]

/-- **`x^c ≤ (N+2)²`** for `0 ≤ c ≤ 2`. -/
theorem expc_le (N : Nat) {c : Q} (hc0 : Q.Le 0 c) (hc2 : Q.Le c 2) :
    R.Le (R.exp (R.ofQ c * xlog N)) (R.ofQ (mq ((N + 2) * (N + 2)))) := by
  have hx0 := xlog_nonneg N
  have e2 : R.Eqv (R.exp (R.ofQ 2 * xlog N)) (R.exp (xlog N) * R.exp (xlog N)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [xlog N] (e1 := .mul (.const 2) (.var 0))
      (e2 := .add (.var 0) (.var 0)) fun v => by qr2)) (R.exp_add _ _)
  refine R.le_trans (R.exp_mono (R.mul_le_mul_nonneg (R.ofQ_le hc2) hx0)) (R.le_of_eqv_of_le e2 ?_)
  refine R.le_of_eqv_of_le (R.mul_respects (exp_xlog N) (exp_xlog N)) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (mq (2 * N + 3) * invSucc 1)) (.const (mq (2 * N + 3) * invSucc 1)))
    (e2 := .const (mq (2 * N + 3) * invSucc 1 * (mq (2 * N + 3) * invSucc 1))) fun _ => Q.eqv_refl _)) (R.ofQ_le ?_))
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

/-- `log x ≤ log 2 + log(N+1)`. -/
theorem xlog_le (N : Nat) : R.Le (xlog N) (R.lnat 1 + R.lnat N) := by
  refine R.le_of_exp_le (R.le_of_eqv_of_le (exp_xlog N) (R.le_trans (R.ofQ_le ?_)
    (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_lnat 1)
      (R.exp_lnat N)) (RE.eqv [] (e1 := .mul (.const (mq (1 + 1))) (.const (mq (N + 1))))
        (e2 := .const (mq (1 + 1) * mq (N + 1))) fun _ => Q.eqv_refl _)))))))
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega

/-- **`x^σ ≤ 2(N+1)^σ`** for `0 ≤ σ ≤ 1`. -/
theorem expσ_le (N : Nat) {σ : Q} (h0 : Q.Le 0 σ) (h1 : Q.Le σ 1) :
    R.Le (R.exp (R.ofQ σ * xlog N)) (R.ofQ 2 * R.exp (R.ofQ σ * R.lnat N)) := by
  have hl1 : R.Le (R.ofQ σ * R.lnat 1) (R.lnat 1) :=
    R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le h1) (R.lnat_nonneg 1)) (R.le_of_eqv (RE.eqv [R.lnat 1]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qr2))
  refine R.le_trans (R.exp_mono (R.mul_le_mul_left' (R.ofQ_le h0) (xlog_le N))) (R.le_trans (R.le_of_eqv
    (R.eqv_trans (R.exp_respects (RE.eqv [R.lnat 1, R.lnat N] (e1 := .mul (.const σ) (.add (.var 0) (.var 1)))
      (e2 := .add (.mul (.const σ) (.var 0)) (.mul (.const σ) (.var 1))) fun v => by qr2)) (R.exp_add _ _)))
    (R.mul_le_mul_nonneg (R.le_trans (R.exp_mono hl1) (R.le_of_eqv (R.eqv_trans (R.exp_lnat 1)
      (RE.eqv [] (e1 := .const (mq (1 + 1))) (e2 := .const 2) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide)))) (R.exp_nonneg _)))

/-! ### Bit lengths -/

theorem log2_le_of {x k : Nat} (hx : x < 2 ^ (k + 1)) : Nat.log2 x ≤ k := by
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h; rw [Nat.log2_zero]; exact Nat.zero_le _
  · have := (Nat.log2_lt (Nat.ne_of_gt h)).mpr hx; omega

/-- `(N+1)³ + c < 2^{3b+2}` for `c ≤ 8`, so its bit length is at most `3b+1`. -/
theorem log2_cube (N c : Nat) (hc : c ≤ 8) : Nat.log2 ((N + 1) ^ 3 + c) ≤ 3 * (Nat.log2 (N + 1) + 1) + 1 := by
  apply log2_le_of
  have hb : N + 1 ≤ 2 ^ (Nat.log2 (N + 1) + 1) := Nat.le_of_lt Nat.lt_log2_self
  have hb1 : 1 ≤ Nat.log2 (N + 1) + 1 := by omega
  generalize Nat.log2 (N + 1) + 1 = b at hb hb1 ⊢
  have h3 : (N + 1) ^ 3 ≤ (2 ^ b) ^ 3 := Nat.pow_le_pow_left hb 3
  rw [← Nat.pow_mul] at h3
  have h8 : 8 ≤ 2 ^ (b * 3) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 3 ≤ b * 3 by omega)
    simpa using this
  have e : 2 ^ (3 * b + 1 + 1) = 4 * 2 ^ (b * 3) := by
    rw [show 3 * b + 1 + 1 = b * 3 + 2 by omega, Nat.pow_add]; iring
  rw [e]; omega

/-! ### The terms of `Cx.ZFC.psi_bd` at `T = (N+1)³` -/

theorem q_mul_le_r {a b c : Q} (hc : Q.Le 0 c) (h : Q.Le a b) : Q.Le (a * c) (b * c) :=
  Q.le_of_eqv_of_le (Q.mul_comm c a) (Q.le_of_le_of_eqv (Q.mul_le_mul_left' hc h) (Q.mul_comm c b))

theorem q_kT (T : Nat) : Q.Le (mq 2 * Q.inv (mq (T + 2)) (mq_pos (T + 2) (by omega))) 1 :=
  Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg 2) (Q.le_of_eqv (inv_mq_eqv (T + 2) (by omega)))) (by
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega)

theorem q_EkT (N : Nat) :
    Q.Le (mq 2 * mq ((N + 2) * (N + 2)) * (mq 2 * Q.inv (mq ((N + 1) ^ 3 + 2)) (mq_pos _ (by omega)))) 16 := by
  refine Q.le_trans (Q.mul_le_mul_left' (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))
    (Q.mul_le_mul_left' (ofInt_nonneg 2) (Q.le_of_eqv (inv_mq_eqv _ (by omega))))) ?_
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (16 : Q).num = 16 from rfl,
    show (16 : Q).den = 1 from rfl]
  have e : (N + 1) ^ 3 + 2 - 1 + 1 = (N + 1) ^ 3 + 2 := by omega
  rw [e]; push_cast
  have hN : (0 : Int) ≤ (N : Int) := Int.natCast_nonneg N
  have h2 := Int.mul_nonneg hN hN
  have h3 := Int.mul_nonneg h2 hN
  iring_nf at h2 h3 ⊢; omega

theorem q_EkT' (T N : Nat) (hT : T = (N + 1) ^ 3) :
    Q.Le (mq 2 * mq ((N + 2) * (N + 2)) * (mq 2 * Q.inv (mq (T + 2)) (mq_pos (T + 2) (by omega)))) 16 := by
  subst hT; exact q_EkT N

/-- `eHz ≤ 16(2L+1)` at `T = (N+1)³`. -/
theorem eHz_le (P : ZFC) (N L : Nat) (hT : P.T = (N + 1) ^ 3) : R.Le (P.eHz N L) (R.ofQ (mq (16 * (2 * L + 1)))) := by
  have hE := expc_le N (Q.le_trans (by decide) (Q.le_of_lt (cj_gt P.jc))) (cj_le2 P.jc)
  have hk := ZFC.k2T_nonneg P.T
  have hA : R.Le (R.ofQ (mq L) * R.ofQ 2 + R.ofQ (mq 2 * Q.inv (mq (P.T + 2)) (mq_pos (P.T + 2) (by omega))))
      (R.ofQ (mq (2 * L + 1))) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (q_kT P.T))) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.mul (.const (mq L)) (.const 2)) (.const 1)) (e2 := .const (mq (2 * L + 1))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
          show (2 : Q).den = 1 from rfl]; push_cast; iring))
  have hB : R.Le (R.ofQ (mq 2) * R.exp (R.ofQ (cj P.jc) * xlog N) *
      R.ofQ (mq 2 * Q.inv (mq (P.T + 2)) (mq_pos (P.T + 2) (by omega)))) (R.ofQ 16) := by
    refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_ofQ (ofInt_nonneg _) hE) (R.ofQ_le hk)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const (mq 2)) (.const (mq ((N + 2) * (N + 2)))))
      (.const (mq 2 * Q.inv (mq (P.T + 2)) (mq_pos (P.T + 2) (by omega)))))
      (e2 := .const (mq 2 * mq ((N + 2) * (N + 2)) * (mq 2 * Q.inv (mq (P.T + 2)) (mq_pos (P.T + 2) (by omega)))))
      fun _ => Q.eqv_refl _)) (R.ofQ_le ?_)
    exact q_EkT' P.T N hT
  refine R.le_trans (rmul_le2 hA hB (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.mul_nonneg (R.ofQ_le
    (ofInt_nonneg _)) (R.exp_nonneg _)) (R.ofQ_le hk))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (2 * L + 1))) (.const 16)) (e2 := .const (mq (16 * (2 * L + 1)))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (16 : Q).num = 16 from rfl,
          show (16 : Q).den = 1 from rfl]; push_cast; iring))

theorem rP_width_le (P : ZFC) : Q.Le (Q.abs (P.rP.x2 - P.rP.x1)) 2 := by
  have h0 : Q.Le 0 (P.rP.x2 - P.rP.x1) := Q.le_trans (Q.le_of_eqv (by
    unfold Q.Eqv; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; iring)) (Q.add_le_add (Q.le_of_lt P.rP.hx) (Q.le_refl (-P.rP.x1)))
  refine Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_of_nonneg h0)) (Q.le_trans (Q.add_le_add (cj_le2 P.jc)
    (Q.neg_le_neg' P.σ1_nonneg)) (by decide))

/-- `16(W+6)/(T+1) · (N+2)² ≤ 256(t+3)` at `T = (N+1)³`, `W = t(2N+4)`. -/
theorem q_perr (N t : Nat) :
    Q.Le (mq (16 * (t * (2 * N + 4) + 6)) * invSucc ((N + 1) ^ 3) * mq ((N + 2) * (N + 2))) (mq (256 * (t + 3))) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one, Int.cast_ofNat_Int, Int.one_mul, Int.mul_one]
  have hN : (0 : Int) ≤ (N : Int) := Int.natCast_nonneg N
  have ht : (0 : Int) ≤ (t : Int) := Int.natCast_nonneg t
  have a1 := Int.mul_nonneg hN hN
  have a2 := Int.mul_nonneg a1 hN
  have a3 := Int.mul_nonneg ht hN
  have a4 := Int.mul_nonneg a3 hN
  have a5 := Int.mul_nonneg a4 hN
  iring_nf at a1 a2 a3 a4 a5 ⊢; omega

/-- The integer `S(j) = 2(8j+8)(2j+3)`. -/
abbrev SBk (j : Nat) : Nat := 2 * (8 * j + 8) * (2 * j + 3)

theorem SB_eqv (j : Nat) : Q.Eqv (SB j) (mq (SBk j)) := by
  unfold SB SBk mq ofInt; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- The Perron term `≤ 256(t+3)S(j_c)` at `T = (N+1)³`, `W = t(2N+4)`. -/
theorem perr_le (P : ZFC) (N t : Nat) (hT : P.T = (N + 1) ^ 3) :
    R.Le (pB1 N (cj P.jc) P.T (t * (2 * N + 4)) * R.ofQ (SB P.jc)) (R.ofQ (mq (256 * (t + 3) * SBk P.jc))) := by
  have hE := expc_le N (Q.le_trans (by decide) (Q.le_of_lt (cj_gt P.jc))) (cj_le2 P.jc)
  refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_ofQ (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) hE)
    (R.ofQ_le (Q.le_of_le_of_eqv (ofInt_nonneg _) (Q.eqv_symm (SB_eqv _))))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const (mq (16 * (t * (2 * N + 4) + 6)) * invSucc P.T))
      (.const (mq ((N + 2) * (N + 2))))) (.const (SB P.jc)))
    (e2 := .const (mq (16 * (t * (2 * N + 4) + 6)) * invSucc P.T * mq ((N + 2) * (N + 2)) * SB P.jc))
    fun _ => Q.eqv_refl _)) (R.ofQ_le ?_)
  rw [hT]
  refine Q.le_trans (Q.le_of_le_of_eqv (Q.le_refl _) (Q.mul_respects (Q.eqv_refl _) (SB_eqv _)))
    (Q.le_trans (q_mul_le_r (ofInt_nonneg _) (q_perr N t)) (Q.le_of_eqv ?_))
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; iring

/-! ### `4|ψ(N+1) − x| ≤ M(b)·x^{σ₁}` -/

/-- The polynomial `M(b)`. -/
abbrev Mb (K' E1 j b : Nat) : Nat :=
  128 * (2 * (K' * (3 * b + 3)) + 1) + 256 * (2 * (3 * b + 2) + 3) * SBk j +
    (16 * (3 * b + 2) + 24) * (2 * (2 * (K' * (3 * b + 3)) + 2 * (E1 + 1)))

theorem mq_mono {a c : Nat} (h : a ≤ c) : R.Le (R.ofQ (mq a)) (R.ofQ (mq c)) := R.ofQ_le (ofInt_le (Int.ofNat_le.mpr h))

theorem comb_gen {x1 x2 x3 E : R} (h1 : R.Le (R.ofQ 0) x1) (h3 : R.Le (R.ofQ 0) x3) (hE : R.Le (R.ofQ 1) E)
    (h2 : R.Le (R.ofQ 0) x2) : R.Le (x1 + x2 * E + x3) ((x1 + x3 + x2) * E) := by
  have a1 : R.Le x1 (x1 * E) := R.le_trans (R.le_of_eqv (RE.eqv [x1] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
    fun v => by qr2)) (R.mul_le_mul_left' h1 hE)
  have a3 : R.Le x3 (x3 * E) := R.le_trans (R.le_of_eqv (RE.eqv [x3] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
    fun v => by qr2)) (R.mul_le_mul_left' h3 hE)
  exact R.le_trans (R.add_le_add (R.add_le_add a1 (R.le_refl _)) a3) (R.le_of_eqv (RE.eqv [x1, x2, x3, E]
    (e1 := .add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 3))) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.add (.add (.var 0) (.var 2)) (.var 1)) (.var 3)) fun v => by qr2))

theorem exp_ge_one {u : R} (h : R.Le (R.ofQ 0) u) : R.Le (R.ofQ 1) (R.exp u) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm R.exp_zero)) (R.exp_mono h)

/-- **`4|ψ(N+1) − x| ≤ M(b)·x^{σ₁}`**, `b = ⌊log₂(N+1)⌋ + 1`, under a uniformly zero-free half-plane. -/
theorem psi_rate_b {σ0 : Q} {m0 j m : Nat} (hh : Q.Le (invSucc 1) (sLo σ0 m0 m)) (h3 : Q.Le (sLo σ0 m0 m) 3)
    (K0 : Nat)
    (hK0 : ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo σ0 m0 m)) s.re → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (R.ofQ (invSucc (K0 + kCov j m T))) (norm (zeta1 j' S' s hs' hS')))
    (K' : Nat)
    (hK' : ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo σ0 m0 m)) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (norm (zeta1D j' S' s hs' hS')) (R.ofQ (mq (K' * (Nat.log2 (T + 6) + 1 + 1))) * norm (zeta1 j' S' s hs' hS')))
    (mP jc E1 : Nat) (hσc : Q.Lt (σ1 (sLo σ0 m0 m) mP) (cj jc))
    (hw1 : Q.Le (mq 4 * rho mP + invSucc (32 * mP + 31)) 1)
    (hE1a : Q.Lt (σ1 (sLo σ0 m0 m) mP) (1 + -invSucc E1)) (hE1b : Q.Lt (1 + invSucc E1) (cj jc)) (N : Nat) :
    R.Le (R.ofQ 4 * R.abs (R.exp (xlog N) + -psiN N))
      (R.ofQ (mq (Mb K' E1 jc (Nat.log2 (N + 1) + 1))) * R.exp (R.ofQ (σ1 (sLo σ0 m0 m) mP) * xlog N)) := by
  let P := mkZFC hh h3 K0 hK0 mP jc ((N + 1) ^ 3) E1 hσc hw1 hE1a hE1b
  have hT : P.T = (N + 1) ^ 3 := rfl
  have hL := ldHyp_of (j := j) P rfl K' hK'
  have hcube := fun c (hc : c ≤ 8) => log2_cube N c hc
  generalize hb : Nat.log2 (N + 1) + 1 = b at hcube
  have ht : (P.T + 1) * (P.T + 1) ≤ 2 ^ (2 * (Nat.log2 ((N + 1) ^ 3 + 1) + 1)) := by
    have h := Nat.le_of_lt (Nat.lt_log2_self (n := (N + 1) ^ 3 + 1))
    rw [show 2 * (Nat.log2 ((N + 1) ^ 3 + 1) + 1) = (Nat.log2 ((N + 1) ^ 3 + 1) + 1) + (Nat.log2 ((N + 1) ^ 3 + 1) + 1)
      by omega, Nat.pow_add]
    exact Nat.mul_le_mul h h
  have hK : P.T + 2 ≤ 2 ^ (Nat.log2 ((N + 1) ^ 3 + 2) + 1) := Nat.le_of_lt Nat.lt_log2_self
  have hp := P.psi_bd N _ _ _ _ hL (Nat.le_succ _) ht hK
  refine R.le_trans hp ?_
  -- the Nat facts
  have l1 := hcube 8 (Nat.le_refl 8)
  have l2 := hcube 1 (by omega)
  have l3 := hcube 2 (by omega)
  have hLb : K' * (Nat.log2 ((N + 1) ^ 3 + 2 + 6) + 1 + 1) ≤ K' * (3 * b + 3) :=
    Nat.mul_le_mul_left _ (by rw [show (N + 1) ^ 3 + 2 + 6 = (N + 1) ^ 3 + 8 by omega]; omega)
  -- the pieces
  have hE0 := R.exp_nonneg (R.ofQ (σ1 (sLo σ0 m0 m) mP) * xlog N)
  have hE1 := exp_ge_one (R.mul_nonneg (R.ofQ_le P.σ1_nonneg) (xlog_nonneg N))
  have hw := R.ofQ_le (rP_width_le P)
  have he : R.Le (P.eHz N (K' * (Nat.log2 ((N + 1) ^ 3 + 2 + 6) + 1 + 1)) * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1)))
      (R.ofQ (mq (32 * (2 * (K' * (3 * b + 3)) + 1)))) :=
    R.le_trans (rmul_le2 (eHz_le P N _ hT) hw (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (Q.abs_nonneg _)))
      (R.le_trans (R.mul_le_mul_nonneg (mq_mono (Nat.mul_le_mul_left 16 (Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 hLb) 1))) (R.ofQ_le (by decide))) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq (16 * (2 * (K' * (3 * b + 3)) + 1)))) (.const 2))
        (e2 := .const (mq (32 * (2 * (K' * (3 * b + 3)) + 1)))) fun _ => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl,
            show (2 : Q).den = 1 from rfl]; push_cast; iring)))
  have hpe := perr_le P N (2 * (Nat.log2 ((N + 1) ^ 3 + 1) + 1)) hT
  have ha : R.Le (R.ofQ (mq (16 * (Nat.log2 ((N + 1) ^ 3 + 2) + 1) + 24)) * P.aL N (K' * (Nat.log2 ((N + 1) ^ 3 + 2 + 6) + 1 + 1)))
      (R.ofQ (mq ((16 * (3 * b + 2) + 24) * (2 * (2 * (K' * (3 * b + 3)) + 2 * (P.E1 + 1))))) *
        R.exp (R.ofQ (σ1 (sLo σ0 m0 m) mP) * xlog N)) := by
    have hA : R.Le (R.ofQ (mq (K' * (Nat.log2 ((N + 1) ^ 3 + 2 + 6) + 1 + 1))) * R.ofQ 2 +
        R.ofQ (mq 2 * Q.inv (invSucc P.E1) (invSucc_num_pos _))) (R.ofQ (mq (2 * (K' * (3 * b + 3)) + 2 * (P.E1 + 1)))) :=
      R.le_trans (R.add_le_add (R.mul_le_mul_nonneg (mq_mono hLb) (R.ofQ_le (by decide)))
        (R.ofQ_le (Q.mul_le_mul_left' (ofInt_nonneg 2) (Q.le_of_eqv (inv_invSucc_eqv _))))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.mul (.const (mq (K' * (3 * b + 3)))) (.const 2)) (.const (mq 2 * mq (P.E1 + 1))))
        (e2 := .const (mq (2 * (K' * (3 * b + 3)) + 2 * (P.E1 + 1)))) fun _ => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den,
            show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring))
    refine R.le_trans (rmul_le2 (mq_mono (show 16 * (Nat.log2 ((N + 1) ^ 3 + 2) + 1) + 24 ≤ 16 * (3 * b + 2) + 24 by omega))
      (rmul_le2 hA (R.le_refl _) (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hE0))
      (R.ofQ_le (ofInt_nonneg _)) (P.aL_nonneg N _)) (R.le_of_eqv ?_)
    exact RE.eqv [R.exp (R.ofQ (σ1 (sLo σ0 m0 m) mP) * xlog N)]
      (e1 := .mul (.const (mq (16 * (3 * b + 2) + 24))) (.mul (.const (mq (2 * (K' * (3 * b + 3)) + 2 * (P.E1 + 1))))
        (.mul (.const (mq 2)) (.var 0))))
      (e2 := .mul (.const (mq ((16 * (3 * b + 2) + 24) * (2 * (2 * (K' * (3 * b + 3)) + 2 * (P.E1 + 1)))))) (.var 0))
      fun v => by
        simp only [RE.ev]; generalize v 0 = y
        unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
  have hp3 : R.Le (pB1 N (cj P.jc) P.T (2 * (Nat.log2 ((N + 1) ^ 3 + 1) + 1) * (2 * N + 4)) * R.ofQ (SB P.jc))
      (R.ofQ (mq (256 * (2 * (3 * b + 2) + 3) * SBk P.jc))) :=
    R.le_trans hpe (mq_mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))))
  have e4 : R.Le (((P.eHz N (K' * (Nat.log2 ((N + 1) ^ 3 + 2 + 6) + 1 + 1)) * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1)) +
      P.eHz N (K' * (Nat.log2 ((N + 1) ^ 3 + 2 + 6) + 1 + 1)) * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1))) +
      (P.eHz N (K' * (Nat.log2 ((N + 1) ^ 3 + 2 + 6) + 1 + 1)) * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1)) +
      P.eHz N (K' * (Nat.log2 ((N + 1) ^ 3 + 2 + 6) + 1 + 1)) * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1)))))
      (R.ofQ (mq (128 * (2 * (K' * (3 * b + 3)) + 1)))) :=
    R.le_trans (R.add_le_add (R.add_le_add he he) (R.add_le_add he he)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.add (.const (mq (32 * (2 * (K' * (3 * b + 3)) + 1)))) (.const (mq (32 * (2 * (K' * (3 * b + 3)) + 1)))))
        (.add (.const (mq (32 * (2 * (K' * (3 * b + 3)) + 1)))) (.const (mq (32 * (2 * (K' * (3 * b + 3)) + 1))))))
      (e2 := .const (mq (128 * (2 * (K' * (3 * b + 3)) + 1)))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring))
  refine R.le_trans (R.add_le_add (R.add_le_add e4 ha) hp3) (R.le_trans (comb_gen (R.ofQ_le (ofInt_nonneg _))
    (R.ofQ_le (ofInt_nonneg _)) hE1 (R.ofQ_le (ofInt_nonneg _))) (R.mul_le_mul_nonneg (R.le_of_eqv ?_) hE0))
  exact RE.eqv [] (e1 := .add (.add (.const (mq (128 * (2 * (K' * (3 * b + 3)) + 1))))
      (.const (mq (256 * (2 * (3 * b + 2) + 3) * SBk P.jc))))
      (.const (mq ((16 * (3 * b + 2) + 24) * (2 * (2 * (K' * (3 * b + 3)) + 2 * (P.E1 + 1)))))))
    (e2 := .const (mq (Mb K' E1 jc b))) fun _ => by
      have e1 : P.jc = jc := rfl
      have e2 : P.E1 = E1 := rfl
      simp only [RE.ev]; rw [e1, e2]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring

end Cx

end TDLean.Constructive
