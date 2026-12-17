/-
  TDLean.Constructive.CxLineReal -- **invariance of `∫_ℝ` under real translations**.

  For real `0 ≤ L ≤ 1`: a rational `0 < q < 1` near `L` gives `∫_ℝ f(u + q) du = ∫_ℝ f`, and
  `∫_ℝ (f(u + L) − f(u + q)) du` is small: on `|u| ≤ N` by local uniform continuity, beyond `N` by
  decay.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLineFull
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-! ## Rationals near a real in `[0, 1]` -/

theorem R.abs_between {L : R} {a b q c : Q} (hb : R.Le (R.ofQ b) L) (ha : R.Le L (R.ofQ a))
    (h1 : Q.Le (a + -q) c) (h2 : Q.Le (q + -b) c) : R.Le (R.abs (L + -R.ofQ q)) (R.ofQ c) :=
  R.abs_le_of_both (R.le_trans (R.add_le_add ha (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const a) (.neg (.const q))) (e2 := .const (a + -q)) fun _ => Q.eqv_refl _))
    (R.ofQ_le h1)))
    (R.le_trans (R.le_of_eqv (RE.eqv [L] (e1 := .neg (.add (.var 0) (.neg (.const q))))
      (e2 := .add (.const q) (.neg (.var 0))) fun v => by qring)) (R.le_trans (R.add_le_add
        (R.le_refl _) (R.neg_le_neg hb)) (R.le_trans (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const q) (.neg (.const b))) (e2 := .const (q + -b)) fun _ => Q.eqv_refl _))
          (R.ofQ_le h2))))

theorem R.le_of_abs_sub {L : R} {p e : Q} (h : R.Le (R.abs (L + -R.ofQ p)) (R.ofQ e)) :
    R.Le L (R.ofQ (p + e)) ∧ R.Le (R.ofQ (p + -e)) L := by
  constructor
  · refine R.le_trans (R.le_of_eqv (RE.eqv [L] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.const p))) (.const p)) fun v => by qring))
      (R.le_trans (R.add_le_add (R.le_trans (R.le_abs_self' _) h) (R.le_refl _))
        (R.le_of_eqv (RE.eqv [] (e1 := .add (.const e) (.const p)) (e2 := .const (p + e))
          fun v => by qr2)))
  · refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (p + -e))
      (e2 := .add (.const p) (.neg (.const e))) fun _ => Q.eqv_refl _)) (R.le_trans (R.add_le_add
        (R.le_refl _) (R.neg_le_neg (R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv
          (R.abs_neg_eqv _))) h))) (R.le_of_eqv (RE.eqv [L]
            (e1 := .add (.const p) (.neg (.neg (.add (.var 0) (.neg (.const p))))))
            (e2 := .var 0) fun v => by qring)))

theorem q_e_facts (m : Nat) :
    Q.Le (invSucc (4 * m + 3) + invSucc (4 * m + 3) + invSucc (4 * m + 3)) (invSucc m) ∧
    Q.Le (invSucc (4 * m + 3) + invSucc (4 * m + 3)) (invSucc m) ∧
    Q.Le (invSucc (4 * m + 3)) (invSucc m) ∧ Q.Lt 0 (invSucc (4 * m + 3)) ∧
    Q.Lt (invSucc (4 * m + 3)) 1 ∧ Q.Lt (invSucc (4 * m + 3) + invSucc (4 * m + 3)) 1 := by
  refine ⟨?_, ?_, invSucc_anti (by omega), ?_, ?_, ?_⟩
  · refine Q.le_of_eqv_of_le (a := ofInt ((3 : Nat) : Int) * invSucc (4 * m + 3)) ?_
      (ofInt_mul_invSucc_le (by omega))
    unfold Q.Eqv ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)
  · refine Q.le_of_eqv_of_le (a := ofInt ((2 : Nat) : Int) * invSucc (4 * m + 3)) ?_
      (ofInt_mul_invSucc_le (by omega))
    unfold Q.Eqv ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)
  · unfold Q.Lt invSucc; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
    push_cast; omega
  · unfold Q.Lt invSucc; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; omega
  · have q : Q.Eqv (invSucc (2 * m + 1)) (invSucc (4 * m + 3) + invSucc (4 * m + 3)) := by
      unfold Q.Eqv invSucc; simp only [add_num, add_den]; first | iring | (push_cast; iring)
    refine Q.lt_of_le_of_lt (Q.le_of_eqv (Q.eqv_symm q)) ?_
    unfold Q.Lt invSucc; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; omega

/-- **A rational `0 < q < 1` within `1/(m+1)` of a real `L ∈ [0, 1]`.** -/
theorem R.exists_rat_near {L : R} (hL0 : R.Le (R.ofQ 0) L) (hL1 : R.Le L (R.ofQ 1)) (m : Nat) :
    ∃ q : Q, Q.Lt 0 q ∧ Q.Lt q 1 ∧ R.Le (R.abs (L + -R.ofQ q)) (R.ofQ (invSucc m)) := by
  have hp := R.abs_sub_seq L (4 * m + 3)
  obtain ⟨f3, f2, f1, e0, e1, e21⟩ := q_e_facts m
  generalize L.seq (4 * m + 3) = p at hp
  generalize invSucc (4 * m + 3) = e at hp f3 f2 f1 e0 e1 e21
  obtain ⟨hup, hlo⟩ := R.le_of_abs_sub hp
  have ee : Q.Le 0 e := Q.le_of_lt e0
  by_cases c1 : Q.Le p (e + e)
  · refine ⟨e, e0, e1, R.abs_between hL0 hup ?_ ?_⟩
    · have q1 : Q.Eqv p (p + e + -e) := by
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; first | iring | (push_cast; iring)
      exact Q.le_trans (Q.le_of_eqv_of_le q1 c1) f2
    · have q1 : Q.Eqv e (e + -0) := by
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
      exact Q.le_of_eqv_of_le q1 f1
  · by_cases c2 : Q.Le (1 + -(e + e)) p
    · refine ⟨1 + -e, ?_, ?_, R.abs_between hlo hL1 ?_ ?_⟩
      · unfold Q.Lt at e1 ⊢; simp only [add_num, add_den, neg_num, neg_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at e1 ⊢; push_cast at e1 ⊢
        omega
      · unfold Q.Lt at e0 ⊢; simp only [add_num, add_den, neg_num, neg_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at e0 ⊢; push_cast at e0 ⊢
        omega
      · have q1 : Q.Eqv e (1 + -(1 + -e)) := by
          unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
            show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
        exact Q.le_of_eqv_of_le q1 f1
      · have s1 := Q.add_le_add c2 (Q.le_refl (-p + (e + e)))
        have q1 : Q.Eqv (1 + -(e + e) + (-p + (e + e))) (1 + -e + -(p + -e)) := by
          unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; first | iring | (push_cast; iring)
        have q2 : Q.Eqv (p + (-p + (e + e))) (e + e) := by
          unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; first | iring | (push_cast; iring)
        exact Q.le_trans (Q.le_of_eqv_of_le q1 (Q.le_of_le_of_eqv s1 q2)) f2
    · have l1 := Q.lt_of_not_le c1
      have l2 := Q.lt_of_not_le c2
      have z : Q.Le 0 (e + e) := Q.le_trans ee (Q.le_of_eqv_of_le (by
        unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring) (Q.add_le_add (Q.le_refl e) ee))
      refine ⟨p, Q.lt_of_le_of_lt z l1, Q.lt_of_lt_of_le l2 ?_, R.abs_between hlo hup ?_ ?_⟩
      · have q0 : Q.Eqv (1 + -0) 1 := by unfold Q.Eqv; decide
        exact Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl 1) (Q.neg_le_neg' z)) q0
      · have q1 : Q.Eqv e (p + e + -p) := by
          unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; first | iring | (push_cast; iring)
        exact Q.le_of_eqv_of_le q1 f1
      · have q1 : Q.Eqv e (p + -(p + -e)) := by
          unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; first | iring | (push_cast; iring)
        exact Q.le_of_eqv_of_le q1 f1

namespace Cx

theorem dsum_norm_const {g : Nat → Cx} {c : R} : ∀ N, (∀ n, n ≤ N → R.Le (norm (g n)) c) →
    R.Le (norm (dsum g N)) (R.ofQ (mq (N + 1)) * c)
  | 0, h => R.le_trans (h 0 (Nat.le_refl 0)) (R.le_of_eqv (RE.eqv [c] (e1 := .var 0)
      (e2 := .mul (.const (mq (0 + 1))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]
        first | iring | (push_cast; iring)))
  | N + 1, h => R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (dsum_norm_const N fun n hn => h n (by omega)) (h (N + 1) (Nat.le_refl _)))
      (R.le_of_eqv (RE.eqv [c] (e1 := .add (.mul (.const (mq (N + 1))) (.var 0)) (.var 0))
        (e2 := .mul (.const (mq (N + 1 + 1))) (.var 0)) fun v => by
          simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
          simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring))))

theorem close_alg (X Y DF DG : Cx) :
    Eqv (X + -Y) (-(DF + -X) + ((DF + -DG) + (DG + -Y))) :=
  ⟨RE.eqv [X.re, Y.re, DF.re, DG.re] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.neg (.add (.var 2) (.neg (.var 0)))) (.add (.add (.var 2) (.neg (.var 3)))
        (.add (.var 3) (.neg (.var 1))))) fun v => by qring,
   RE.eqv [X.im, Y.im, DF.im, DG.im] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.neg (.add (.var 2) (.neg (.var 0)))) (.add (.add (.var 2) (.neg (.var 3)))
        (.add (.var 3) (.neg (.var 1))))) fun v => by qring⟩

/-- **Close functions have close half-line integrals**: within `c` on `[0, N+1]` gives
  `‖∫F − ∫G‖ ≤ 2(N+1)c + 4/(k+1)`. -/
theorem HInt_close {F G : R → Cx} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC F ω)
    (hD : RDecay F K) (hU' : LocUC G ω') (hD' : RDecay G K') (k : Nat) {c : R}
    (hc : R.Le (R.ofQ 0) c)
    (h : ∀ u, R.Le (R.abs u) (R.ofQ (mq (dμ (2 * K) 0 k + dμ (2 * K') 0 k + 1))) →
      R.Le (norm (F u + -G u)) c) :
    R.Le (norm (HInt F hU hD + -HInt G hU' hD'))
      (R.ofQ (invSucc k + invSucc k) + (R.ofQ (mq (dμ (2 * K) 0 k + dμ (2 * K') 0 k + 1)) *
        (R.ofQ (mq 2) * c) + R.ofQ (invSucc k + invSucc k))) := by
  generalize hN : dμ (2 * K) 0 k + dμ (2 * K') 0 k = N at h ⊢
  have sF := dLim_spec (hpiece_bound hU hD) k N (by omega)
  have sG := dLim_spec (hpiece_bound hU' hD') k N (by omega)
  have hd := dsum_sub (hpiece F hU) (hpiece G hU') N
  have hp : ∀ n, n ≤ N → R.Le (norm (hpiece F hU n + -hpiece G hU' n)) (R.ofQ (mq 2) * c) := by
    intro n hn
    have u1 := pc_uc hU (argR_abs n)
    have u2 := pc_uc hU' (argR_abs n)
    have u2n := uci_neg u2
    have u12 := uci_add u1 u2n
    have e1 := intI_add u1 u2n u12 q_abs0 q_abs1
    have e2 := intI_neg u2 u2n q_abs0 q_abs1
    have hb := intI_bound_R u12 q_abs0 q_abs1 hc fun τ _ => h _ (R.le_trans (argR_abs n τ)
      (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (by omega)))))
    exact R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_refl _) e2))))
      (R.le_trans hb (R.le_of_eqv (q10_eqv _)))
  have hs := dsum_norm_const N hp
  refine R.le_of_eqv_of_le (norm_respects (close_alg _ _ (dsum (hpiece F hU) N)
    (dsum (hpiece G hU') N))) ?_
  exact R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) sF)
    (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (norm_respects hd) hs) sG)))

/-- **Real translations**: `∫_ℝ f(u + L) du = ∫_ℝ f` for real `0 ≤ L ≤ 1`. -/
theorem LInt_shiftR {f : R → Cx} {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC f ω)
    (hD : TDecay f K) {L : R} (hL0 : R.Le (R.ofQ 0) L) (hL1 : R.Le L (R.ofQ 1))
    {ω' : Nat → Nat → Nat} {K' : Nat} (hU' : LocUC (fun u => f (u + L)) ω')
    (hD' : TDecay (fun u => f (u + L)) K') :
    Eqv (LInt (fun u => f (u + L)) hU' hD') (LInt f hU hD) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 10) fun k => ?_)
  obtain ⟨N, hN⟩ : ∃ N, dμ (2 * K') 0 k + dμ (2 * (4 * K)) 0 k = N := ⟨_, rfl⟩
  obtain ⟨q, h0, h1, hq⟩ := R.exists_rat_near hL0 hL1 (ω (N + 1 + 1) (2 * (N + 1) * (k + 1)))
  have hqa : R.Le (R.abs (R.ofQ q)) (R.ofQ (mq 1)) := R.abs_ofQ_le (q_abs_q h0 h1)
  have hLa : R.Le (R.abs L) (R.ofQ (mq 1)) := R.abs_le_of_both
    (R.le_trans hL1 (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))
    (R.le_trans (R.neg_le_neg hL0) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0))
      (e2 := .const 0) fun v => by qr2)) (R.ofQ_le (ofInt_nonneg _))))
  have hUq := locuc_shift hU hqa
  have hDq := decay_shift hD hqa
  have eq := LInt_shiftQ hU h0 h1 hD hUq hDq
  have bnd : ∀ u c, R.Le (R.abs u) (R.ofQ (mq (N + 1))) → R.Le (R.abs c) (R.ofQ (mq 1)) →
      R.Le (R.abs (u + c)) (R.ofQ (mq (N + 1 + 1))) := fun u c hu hc =>
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hu hc) (R.le_of_eqv (mq_add _ _)))
  have pw : ∀ u, R.Le (R.abs u) (R.ofQ (mq (N + 1))) →
      R.Le (norm (f (u + L) + -f (u + R.ofQ q))) (R.ofQ (invSucc (2 * (N + 1) * (k + 1)))) :=
    fun u hu => hU (N + 1 + 1) _ _ _ (bnd u L hu hLa) (bnd u _ hu hqa)
      (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [u, L, R.ofQ q]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2))))
        (e2 := .add (.var 1) (.neg (.var 2))) fun v => by qring)) hq)
  have hc : R.Le (R.ofQ 0) (R.ofQ (invSucc (2 * (N + 1) * (k + 1)))) := R.ofQ_le (invSucc_nonneg _)
  have cR := HInt_close hU' (rdecay_of hD') hUq (rdecay_of hDq) k hc fun u hu =>
    pw u (by rw [hN] at hu; exact hu)
  have hUL : LocUC (fun u => f (-u + L)) ω' := fun A k x y hx hy h => locuc_neg hU' A k x y hx hy h
  have hDL : RDecay (fun u => f (-u + L)) K' := fun n u hu => rdecay_neg hD' n u hu
  have hUqL : LocUC (fun u => f (-u + R.ofQ q)) (fun A k => ω (A + 1) k) :=
    fun A k x y hx hy h => locuc_neg hUq A k x y hx hy h
  have hDqL : RDecay (fun u => f (-u + R.ofQ q)) (4 * K) := fun n u hu => rdecay_neg hDq n u hu
  have cL := HInt_close hUL hDL hUqL hDqL k hc fun u hu =>
    pw (-u) (R.le_of_eqv_of_le (R.abs_neg_eqv u) (by rw [hN] at hu; exact hu))
  rw [hN] at cR cL
  have hsm : R.Le (R.ofQ (mq (N + 1)) * (R.ofQ (mq 2) * R.ofQ (invSucc (2 * (N + 1) * (k + 1)))))
      (R.ofQ (invSucc k)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (N + 1))) (.mul (.const (mq 2))
      (.const (invSucc (2 * (N + 1) * (k + 1))))))
      (e2 := .const (ofInt ((2 * (N + 1) : Nat) : Int) * invSucc (2 * (N + 1) * (k + 1))))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
        simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)))
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects
    (eqv_symm eq)))) ?_
  unfold LInt
  refine R.le_of_eqv_of_le (norm_respects (addsub4_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add cR (by exact cL)) ?_))
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.add_le_add hsm (R.le_refl _)))
    (R.add_le_add (R.le_refl _) (R.add_le_add hsm (R.le_refl _)))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.add (.const (invSucc k + invSucc k)) (.add (.const (invSucc k))
      (.const (invSucc k + invSucc k)))) (.add (.const (invSucc k + invSucc k))
      (.add (.const (invSucc k)) (.const (invSucc k + invSucc k)))))
    (e2 := .add (.const 0) (.const (ofInt ((10 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

theorem decay_congr {F G : R → Cx} {K : Nat} (h : ∀ u, Eqv (F u) (G u)) (hF : TDecay F K) :
    TDecay G K := fun n u hu => R.le_of_eqv_of_le (norm_respects (eqv_symm (h u))) (hF n u hu)

theorem mq_pow_succ (j : Nat) : R.Eqv (R.ofQ (mq (2 ^ (j + 1))))
    (R.ofQ (mq (2 ^ j)) + R.ofQ (mq (2 ^ j))) :=
  RE.eqv [] (e1 := .const (mq (2 ^ (j + 1)))) (e2 := .add (.const (mq (2 ^ j))) (.const (mq (2 ^ j))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, Nat.pow_succ]
      first | iring | (push_cast; iring)

/-- **Translations by `0 ≤ L ≤ 2^j`**, given decay of all the translates. -/
theorem LInt_shift_pow : ∀ (j : Nat) {f : R → Cx} {ω : Nat → Nat → Nat} {K : Nat}
    (hU : LocUC f ω) (hD : TDecay f K) {Kj : Nat}
    (_hDall : ∀ c, R.Le (R.ofQ 0) c → R.Le c (R.ofQ (mq (2 ^ j))) →
      TDecay (fun u => f (u + c)) Kj) {L : R} (_hL0 : R.Le (R.ofQ 0) L)
    (_hL1 : R.Le L (R.ofQ (mq (2 ^ j)))) {ω' : Nat → Nat → Nat} {K' : Nat}
    (hU' : LocUC (fun u => f (u + L)) ω') (hD' : TDecay (fun u => f (u + L)) K'),
    Eqv (LInt (fun u => f (u + L)) hU' hD') (LInt f hU hD)
  | 0, f, ω, K, hU, hD, Kj, hDall, L, hL0, hL1, ω', K', hU', hD' =>
    LInt_shiftR hU hD hL0 (R.le_trans hL1 (R.ofQ_le (by unfold Q.Le mq ofInt; decide))) hU' hD'
  | j + 1, f, ω, K, hU, hD, Kj, hDall, L, hL0, hL1, ω', K', hU', hD' => by
    have hP := R.ofQ_le (ofInt_nonneg (2 ^ j))
    have hH0 : R.Le (R.ofQ 0) (L * R.ofQ (invSucc 1)) :=
      R.mul_nonneg hL0 (R.ofQ_le (invSucc_nonneg 1))
    have hH1 : R.Le (L * R.ofQ (invSucc 1)) (R.ofQ (mq (2 ^ j))) :=
      R.le_trans (R.mul_le_mul_nonneg (R.le_trans hL1 (R.le_of_eqv (mq_pow_succ j)))
        (R.ofQ_le (invSucc_nonneg 1))) (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.add (.const (mq (2 ^ j))) (.const (mq (2 ^ j)))) (.const (invSucc 1)))
          (e2 := .const (mq (2 ^ j))) fun v => by
            simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
            simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)))
    have hHa : R.Le (R.abs (L * R.ofQ (invSucc 1))) (R.ofQ (mq (2 ^ j))) :=
      R.le_of_eqv_of_le (R.abs_of_nonneg hH0) hH1
    generalize hH : L * R.ofQ (invSucc 1) = H at hH0 hH1 hHa
    have hLH : R.Eqv L (H + H) := by
      rw [← hH]; exact RE.eqv [L] (e1 := .var 0) (e2 := .add (.mul (.var 0) (.const (invSucc 1)))
        (.mul (.var 0) (.const (invSucc 1)))) fun v => by
          simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv invSucc
          simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)
    have up : ∀ c, R.Le c (R.ofQ (mq (2 ^ j))) → R.Le c (R.ofQ (mq (2 ^ (j + 1)))) := fun c hc =>
      R.le_trans hc (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (2 ^ j)))
        (e2 := .add (.const (mq (2 ^ j))) (.const 0)) fun v => by qr2)) (R.le_trans
          (R.add_le_add (R.le_refl _) hP) (R.le_of_eqv (R.eqv_symm (mq_pow_succ j)))))
    -- `g = f(· + H)`
    have hUg := locuc_shift hU hHa
    have hDg := hDall H hH0 (up H hH1)
    have hDgall : ∀ c, R.Le (R.ofQ 0) c → R.Le c (R.ofQ (mq (2 ^ j))) →
        TDecay (fun u => (fun v => f (v + H)) (u + c)) Kj := fun c hc0 hc1 =>
      decay_congr (fun u => locuc_respects hU (RE.eqv [u, c, H]
          (e1 := .add (.var 0) (.add (.var 2) (.var 1)))
          (e2 := .add (.add (.var 0) (.var 1)) (.var 2)) fun v => by qring))
        (hDall (H + c) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
          (e2 := .add (.const 0) (.const 0)) fun v => by qr2)) (R.add_le_add hH0 hc0))
          (R.le_trans (R.add_le_add hH1 hc1) (R.le_of_eqv (R.eqv_symm (mq_pow_succ j)))))
    have hUgg := locuc_shift hUg hHa
    have hDgg : TDecay (fun u => (fun v => f (v + H)) (u + H)) K' :=
      decay_congr (fun u => locuc_respects hU (R.eqv_trans (R.add_respects (R.eqv_refl _) hLH)
        (RE.eqv [u, H] (e1 := .add (.var 0) (.add (.var 1) (.var 1)))
          (e2 := .add (.add (.var 0) (.var 1)) (.var 1)) fun v => by qring))) hD'
    have eA : Eqv (LInt (fun u => f (u + L)) hU' hD') (LInt _ hUgg hDgg) :=
      LInt_congr _ _ _ _ fun u => locuc_respects hU (R.eqv_trans (R.add_respects (R.eqv_refl _) hLH)
        (RE.eqv [u, H] (e1 := .add (.var 0) (.add (.var 1) (.var 1)))
          (e2 := .add (.add (.var 0) (.var 1)) (.var 1)) fun v => by qring))
    have eB := LInt_shift_pow j hUg hDg hDgall hH0 hH1 hUgg hDgg
    have eC := LInt_shift_pow j hU hD (fun c hc0 hc1 => hDall c hc0 (up c hc1)) hH0 hH1 hUg hDg
    exact eqv_trans eA (eqv_trans eB eC)

end Cx

end TDLean.Constructive
