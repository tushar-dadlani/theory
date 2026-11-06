/-
  TDLean.PureReal.CLineReal -- **H37: invariance of `∫_ℝ` under real translations, with no axioms at all** (the parts of
  `TDLean.Constructive.CxLineReal` the RH chain uses).

  For real `0 ≤ L ≤ 1`: a rational `0 < q < 1` near `L` (`R.exists_rat_near`) gives `∫_ℝ f(u + q) du = ∫_ℝ f`, and
  `∫_ℝ (f(u + L) − f(u + q)) du` is small: on `|u| ≤ N` by local uniform continuity, beyond `N` by decay
  (`C.HInt_close`): **`C.LInt_shiftR`**; by halving, translations by `0 ≤ L ≤ 2^j` (**`C.LInt_shift_pow`**).

  Guards: `TDLean/Audit/PureRealWave75.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CLineFull

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Rationals near a real in `[0, 1]` -/

theorem R.abs_between {L : R} {a b q c : Q} (hb : R.Le (R.ofQ b) L) (ha : R.Le L (R.ofQ a)) (h1 : Q.Le (a + -q) c)
    (h2 : Q.Le (q + -b) c) : R.Le (R.abs (L + -R.ofQ q)) (R.ofQ c) :=
  R.abs_le_of_two
    (R.le_trans (R.ofQ_le (Q.le_trans (Q.neg_le_neg' h2) (Q.le_of_eqv' (show Q.Eqv (-(q + -b)) (b + -q) by
        generalize q = x; generalize b = y; pring))))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (b + -q)) (e2 := .add (.const b) (.neg (.const q))) fun _ => Q.eqv_refl' _))
        (R.add_le_add hb (R.le_refl _))))
    (R.le_trans (R.add_le_add ha (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const a) (.neg (.const q)))
      (e2 := .const (a + -q)) fun _ => Q.eqv_refl' _)) (R.ofQ_le h1)))

theorem R.le_of_abs_sub {L : R} {p e : Q} (h : R.Le (R.abs (L + -R.ofQ p)) (R.ofQ e)) :
    R.Le L (R.ofQ (p + e)) ∧ R.Le (R.ofQ (p + -e)) L :=
  ⟨R.le_trans (R.le_of_eqv (RE.eqv [L] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.const p))) (.const p)) fun v => by
      show Q.Eqv (v 0) (v 0 + -p + p)
      generalize v 0 = a; generalize p = b; pring))
    (R.le_trans (R.add_le_add (R.le_trans (R.le_abs_self' _) h) (R.le_refl _))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const e) (.const p)) (e2 := .const (p + e)) fun _ => by
        show Q.Eqv (e + p) (p + e)
        generalize e = a; generalize p = b; pring))),
   R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (p + -e)) (e2 := .add (.const p) (.neg (.const e))) fun _ => Q.eqv_refl' _))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) h)))
      (R.le_of_eqv (RE.eqv [L] (e1 := .add (.const p) (.neg (.neg (.add (.var 0) (.neg (.const p)))))) (e2 := .var 0) fun v => by
        show Q.Eqv (p + -(-(v 0 + -p))) (v 0)
        generalize v 0 = a; generalize p = b; pring)))⟩

theorem qlt_congr {a b a' b' : Q} (h : Q.Lt a b) (ea : Q.Eqv a' a) (eb : Q.Eqv b b') : Q.Lt a' b' :=
  Q.lt_of_le_of_lt (Q.le_of_eqv' ea) (Q.lt_of_lt_of_le h (Q.le_of_eqv' eb))

theorem q_half_lt : Q.Lt (invSucc 1) 1 := qlt_congr (Q.invSucc_lt_double 1) (Q.eqv_refl' _) (by decide)

theorem q_e_facts (m : Nat) :
    Q.Le (invSucc (4 * m + 3) + invSucc (4 * m + 3) + invSucc (4 * m + 3)) (invSucc m) ∧
    Q.Le (invSucc (4 * m + 3) + invSucc (4 * m + 3)) (invSucc m) ∧
    Q.Le (invSucc (4 * m + 3)) (invSucc m) ∧ Q.Lt 0 (invSucc (4 * m + 3)) ∧
    Q.Lt (invSucc (4 * m + 3)) 1 ∧ Q.Lt (invSucc (4 * m + 3) + invSucc (4 * m + 3)) 1 := by
  have n3 : 3 * (m + 1) ≤ 4 * m + 3 + 1 := by
    have e : 4 * m + 3 + 1 = 3 * (m + 1) + (m + 1) := by nring
    rw [e]; exact Nat.le_add_right _ _
  have n2 : 2 * (m + 1) ≤ 4 * m + 3 + 1 := by
    have e : 4 * m + 3 + 1 = 2 * (m + 1) + (2 * m + 2) := by nring
    rw [e]; exact Nat.le_add_right _ _
  have n1 : m ≤ 4 * m + 3 := Nat.le_trans (Nat.le_add_left m (3 * m)) (Nat.le_trans (Nat.le_of_eq (by nring)) (Nat.le_add_right _ 3))
  refine ⟨Q.le_of_eqv_of_le (show Q.Eqv (qn 3 * invSucc (4 * m + 3)) (invSucc (4 * m + 3) + invSucc (4 * m + 3) + invSucc (4 * m + 3)) by
      generalize invSucc (4 * m + 3) = i; pring) (Q.ofNat_mul_invSucc_le n3),
    Q.le_of_eqv_of_le (show Q.Eqv (qn 2 * invSucc (4 * m + 3)) (invSucc (4 * m + 3) + invSucc (4 * m + 3)) by
      generalize invSucc (4 * m + 3) = i; pring) (Q.ofNat_mul_invSucc_le n2),
    Q.invSucc_anti n1, Q.invSucc_pos _,
    Q.lt_of_le_of_lt (Q.invSucc_anti (Nat.le_add_left 1 (4 * m + 2))) q_half_lt, ?_⟩
  exact Q.lt_of_le_of_lt (Q.le_trans (Q.le_of_eqv' (show Q.Eqv (invSucc (4 * m + 3) + invSucc (4 * m + 3)) (invSucc (2 * m + 1)) by pring))
    (Q.invSucc_anti (Nat.le_add_left 1 (2 * m)))) q_half_lt

/-- **A rational `0 < q < 1` within `1/(m+1)` of a real `L ∈ [0, 1]`.** -/
theorem R.exists_rat_near {L : R} (hL0 : R.Le (R.ofQ 0) L) (hL1 : R.Le L (R.ofQ 1)) (m : Nat) :
    ∃ q : Q, Q.Lt 0 q ∧ Q.Lt q 1 ∧ R.Le (R.abs (L + -R.ofQ q)) (R.ofQ (invSucc m)) := by
  have hp := R.near_seq L (4 * m + 3)
  obtain ⟨f3, f2, f1, e0, e1, e21⟩ := q_e_facts m
  generalize L.seq (4 * m + 3) = p at hp
  generalize invSucc (4 * m + 3) = e at hp f3 f2 f1 e0 e1 e21
  obtain ⟨hup, hlo⟩ := R.le_of_abs_sub hp
  have ee : Q.Le 0 e := Q.le_of_lt e0
  cases Q.decLe p (e + e) with
  | isTrue c1 =>
    refine ⟨e, e0, e1, R.abs_between hL0 hup ?_ ?_⟩
    · exact Q.le_trans (Q.le_of_eqv_of_le (show Q.Eqv p (p + e + -e) by generalize p = x; generalize e = y; pring) c1) f2
    · exact Q.le_of_eqv_of_le (show Q.Eqv e (e + -0) by generalize e = y; pring) f1
  | isFalse c1 =>
    cases Q.decLe (1 + -(e + e)) p with
    | isTrue c2 =>
      refine ⟨1 + -e, ?_, ?_, R.abs_between hlo hL1 ?_ ?_⟩
      · exact qlt_congr (Q.add_lt_add_of_lt_of_le e1 (Q.le_refl (-e))) (show Q.Eqv 0 (e + -e) by generalize e = y; pring) (Q.eqv_refl' _)
      · exact qlt_congr (Q.add_lt_add_of_lt_of_le e0 (Q.le_refl (1 + -e))) (show Q.Eqv (1 + -e) (0 + (1 + -e)) by generalize e = y; pring)
          (show Q.Eqv (e + (1 + -e)) 1 by generalize e = y; pring)
      · exact Q.le_of_eqv_of_le (show Q.Eqv e (1 + -(1 + -e)) by generalize e = y; pring) f1
      · have s1 := Q.add_le_add c2 (Q.le_refl (-p + (e + e)))
        exact Q.le_trans (Q.le_of_eqv' (show Q.Eqv (1 + -e + -(p + -e)) (1 + -(e + e) + (-p + (e + e))) by
            generalize p = x; generalize e = y; pring))
          (Q.le_trans s1 (Q.le_trans (Q.le_of_eqv' (show Q.Eqv (p + (-p + (e + e))) (e + e) by generalize p = x; generalize e = y; pring)) f2))
    | isFalse c2 =>
      have l1 := Q.lt_of_not_le c1
      have l2 := Q.lt_of_not_le c2
      have z : Q.Le 0 (e + e) := Q.le_trans (by decide : Q.Le 0 (0 + 0)) (Q.add_le_add ee ee)
      refine ⟨p, Q.lt_of_le_of_lt z l1, Q.lt_of_lt_of_le l2 ?_, R.abs_between hlo hup ?_ ?_⟩
      · exact Q.le_trans (Q.add_le_add (Q.le_refl 1) (Q.neg_le_neg' z)) (by decide : Q.Le (1 + -0) 1)
      · exact Q.le_of_eqv_of_le (show Q.Eqv e (p + e + -p) by generalize p = x; generalize e = y; pring) f1
      · exact Q.le_of_eqv_of_le (show Q.Eqv e (p + -(p + -e)) by generalize p = x; generalize e = y; pring) f1

namespace C

def close_algL : CE := (.add (.var 0) (.neg (.var 1)))
def close_algR : CE := (.add (.neg (.add (.var 2) (.neg (.var 0)))) (.add (.add (.var 2) (.neg (.var 3))) (.add (.var 3) (.neg (.var 1)))))

theorem close_alg (X Y DF DG : C) : Eqv (X + (-Y)) ((-((DF + (-X)))) + ((DF + (-DG)) + (DG + (-Y)))) := by
  have e : Eqv (close_algL.toC [X, Y, DF, DG]) (close_algR.toC [X, Y, DF, DG]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


theorem dsum_subL (f g : Nat → C) : ∀ N, Eqv (dsum f N + -dsum g N) (dsum (fun n => f n + -g n) N)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (addsub4_alg _ _ _ _) (add_respects (dsum_subL f g N) (eqv_refl _))

theorem dsum_norm_const {g : Nat → C} {c : R} : ∀ N, (∀ n, n ≤ N → R.Le (n1 (g n)) c) → R.Le (n1 (dsum g N)) (R.ofQ (qn (N + 1)) * c)
  | 0, h => R.le_trans (h 0 (Nat.le_refl 0)) (R.le_of_eqv (RE.eqv [c] (e1 := .var 0) (e2 := .mul (.const (qn (0 + 1))) (.var 0)) fun v => by
      show Q.Eqv (v 0) (qn (0 + 1) * v 0)
      generalize v 0 = x; pring))
  | N + 1, h => R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (dsum_norm_const N fun n hn => h n (Nat.le_succ_of_le hn))
      (h (N + 1) (Nat.le_refl _))) (R.le_of_eqv (RE.eqv [c] (e1 := .add (.mul (.const (qn (N + 1))) (.var 0)) (.var 0))
        (e2 := .mul (.const (qn (N + 1 + 1))) (.var 0)) fun v => by
          show Q.Eqv (qn (N + 1) * v 0 + v 0) (qn (N + 1 + 1) * v 0)
          generalize v 0 = x; pring)))

/-- **Close functions have close half-line integrals**: within `c` on `[0, N+1]` gives `n1 (∫F − ∫G) ≤ 2(N+1)c + 4/(k+1)`. -/
theorem HInt_close {F G : R → C} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC F ω) (hD : RDecay F K) (hU' : LocUC G ω')
    (hD' : RDecay G K') (k : Nat) {c : R} (hc : R.Le (R.ofQ 0) c)
    (h : ∀ u, R.Le (R.abs u) (R.ofQ (qn (dμ (2 * K) 0 k + dμ (2 * K') 0 k + 1))) → R.Le (n1 (F u + -G u)) c) :
    R.Le (n1 (HInt F hU hD + -HInt G hU' hD'))
      (R.ofQ (invSucc k + invSucc k) + (R.ofQ (qn (dμ (2 * K) 0 k + dμ (2 * K') 0 k + 1)) * (R.ofQ (qn 2) * c) +
        R.ofQ (invSucc k + invSucc k))) := by
  generalize hN : dμ (2 * K) 0 k + dμ (2 * K') 0 k = N at h ⊢
  have sF := dLim_spec (hpiece_bound hU hD) k N (hN ▸ Nat.le_add_right _ _)
  have sG := dLim_spec (hpiece_bound hU' hD') k N (hN ▸ Nat.le_add_left _ _)
  have hd := dsum_subL (hpiece F hU) (hpiece G hU') N
  have hp : ∀ n, n ≤ N → R.Le (n1 (hpiece F hU n + -hpiece G hU' n)) (R.ofQ (qn 2) * c) := by
    intro n hn
    have u1 := pc_uc hU (argR_abs n)
    have u2 := pc_uc hU' (argR_abs n)
    have u2n := uci_neg u2
    have u12 := uci_add u1 u2n
    have e1 := intI_add u1 u2n u12 q_abs0 q_abs1
    have e2 := intI_neg u2 u2n q_abs0 q_abs1
    have hb := intI_bound_R u12 q_abs0 q_abs1 hc fun τ _ => h _ (R.le_trans (argR_abs n τ)
      (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.succ_le_succ hn)))))
    exact R.le_of_eqv_of_le (n1_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_refl _) e2)))) (R.le_trans hb (R.le_of_eqv (q10_eqv _)))
  have hs := dsum_norm_const N hp
  refine R.le_of_eqv_of_le (n1_respects (close_alg _ _ (dsum (hpiece F hU) N) (dsum (hpiece G hU') N))) ?_
  exact R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (n1_neg _) sF)
    (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (n1_respects hd) hs) sG)))

theorem lint_err (k : Nat) :
    Q.Eqv (invSucc k + invSucc k + (invSucc k + (invSucc k + invSucc k)) + (invSucc k + invSucc k + (invSucc k + (invSucc k + invSucc k))))
      (0 + qn 10 * invSucc k) := by
  generalize invSucc k = i; pring

/-- **Real translations**: `∫_ℝ f(u + L) du = ∫_ℝ f` for real `0 ≤ L ≤ 1`. -/
theorem LInt_shiftR {f : R → C} {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC f ω) (hD : TDecay f K) {L : R} (hL0 : R.Le (R.ofQ 0) L)
    (hL1 : R.Le L (R.ofQ 1)) {ω' : Nat → Nat → Nat} {K' : Nat} (hU' : LocUC (fun u => f (u + L)) ω') (hD' : TDecay (fun u => f (u + L)) K') :
    Eqv (LInt (fun u => f (u + L)) hU' hD') (LInt f hU hD) := by
  refine eqv_of_n1_sub (R.le_of_le_add_small (c := 10) fun k => ?_)
  obtain ⟨N, hN⟩ : ∃ N, dμ (2 * K') 0 k + dμ (2 * (4 * K)) 0 k = N := ⟨_, rfl⟩
  obtain ⟨q, h0, h1, hq⟩ := R.exists_rat_near hL0 hL1 (ω (N + 1 + 1) (2 * (N + 1) * (k + 1)))
  have hqa : R.Le (R.abs (R.ofQ q)) (R.ofQ (qn 1)) := R.abs_ofQ_le (q_abs_q h0 h1)
  have hLa : R.Le (R.abs L) (R.ofQ (qn 1)) :=
    R.abs_le_of_two (R.le_trans (R.ofQ_le (by decide : Q.Le (-qn 1) 0)) hL0) (R.le_trans hL1 (R.ofQ_le (by decide)))
  have hUq := locuc_shift hU hqa
  have hDq := decay_shift hD hqa
  have eq := LInt_shiftQ hU h0 h1 hD hUq hDq
  have bnd : ∀ u c, R.Le (R.abs u) (R.ofQ (qn (N + 1))) → R.Le (R.abs c) (R.ofQ (qn 1)) → R.Le (R.abs (u + c)) (R.ofQ (qn (N + 1 + 1))) :=
    fun u c hu hc => R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hu hc) (R.le_of_eqv (qnR_add _ _)))
  have pw : ∀ u, R.Le (R.abs u) (R.ofQ (qn (N + 1))) → R.Le (n1 (f (u + L) + -f (u + R.ofQ q))) (R.ofQ (invSucc (2 * (N + 1) * (k + 1)))) :=
    fun u hu => hU (N + 1 + 1) _ _ _ (bnd u L hu hLa) (bnd u _ hu hqa) (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [u, L, R.ofQ q]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2)))) (e2 := .add (.var 1) (.neg (.var 2))) fun v => by
        show Q.Eqv (v 0 + v 1 + -(v 0 + v 2)) (v 1 + -v 2)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; pring)) hq)
  have hc : R.Le (R.ofQ 0) (R.ofQ (invSucc (2 * (N + 1) * (k + 1)))) := R.ofQ_le (Q.invSucc_nonneg _)
  have cR := HInt_close hU' (rdecay_of hD') hUq (rdecay_of hDq) k hc fun u hu => pw u (by rw [hN] at hu; exact hu)
  have hUL : LocUC (fun u => f (-u + L)) ω' := fun A k x y hx hy h => locuc_neg hU' A k x y hx hy h
  have hDL : RDecay (fun u => f (-u + L)) K' := fun n u hu => rdecay_neg hD' n u hu
  have hUqL : LocUC (fun u => f (-u + R.ofQ q)) (fun A k => ω (A + 1) k) := fun A k x y hx hy h => locuc_neg hUq A k x y hx hy h
  have hDqL : RDecay (fun u => f (-u + R.ofQ q)) (4 * K) := fun n u hu => rdecay_neg hDq n u hu
  have cL := HInt_close hUL hDL hUqL hDqL k hc fun u hu => pw (-u) (R.le_of_eqv_of_le (R.abs_neg_eqv u) (by rw [hN] at hu; exact hu))
  rw [hN] at cR cL
  have hsm : R.Le (R.ofQ (qn (N + 1)) * (R.ofQ (qn 2) * R.ofQ (invSucc (2 * (N + 1) * (k + 1))))) (R.ofQ (invSucc k)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qn (N + 1))) (.mul (.const (qn 2)) (.const (invSucc (2 * (N + 1) * (k + 1))))))
      (e2 := .const (qn (2 * (N + 1)) * invSucc (2 * (N + 1) * (k + 1)))) fun _ => by
        show Q.Eqv (qn (N + 1) * (qn 2 * invSucc (2 * (N + 1) * (k + 1)))) (qn (2 * (N + 1)) * invSucc (2 * (N + 1) * (k + 1)))
        generalize invSucc (2 * (N + 1) * (k + 1)) = i; pring))
      (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))
  refine R.le_of_eqv_of_le (n1_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm eq)))) ?_
  unfold LInt
  refine R.le_of_eqv_of_le (n1_respects (addsub4_alg _ _ _ _)) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add cR (by exact cL)) ?_))
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.add_le_add hsm (R.le_refl _)))
    (R.add_le_add (R.le_refl _) (R.add_le_add hsm (R.le_refl _)))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.add (.const (invSucc k + invSucc k)) (.add (.const (invSucc k)) (.const (invSucc k + invSucc k))))
      (.add (.const (invSucc k + invSucc k)) (.add (.const (invSucc k)) (.const (invSucc k + invSucc k)))))
    (e2 := .add (.const 0) (.const (qn 10 * invSucc k))) fun _ => lint_err k

theorem decay_congr {F G : R → C} {K : Nat} (h : ∀ u, Eqv (F u) (G u)) (hF : TDecay F K) : TDecay G K :=
  fun n u hu => R.le_of_eqv_of_le (n1_respects (eqv_symm (h u))) (hF n u hu)

theorem mq_pow_succ (j : Nat) : R.Eqv (R.ofQ (qn (2 ^ (j + 1)))) (R.ofQ (qn (2 ^ j)) + R.ofQ (qn (2 ^ j))) := by
  rw [Nat.pow_succ]
  exact RE.eqv [] (e1 := .const (qn (2 ^ j * 2))) (e2 := .add (.const (qn (2 ^ j))) (.const (qn (2 ^ j)))) fun _ => by
    show Q.Eqv (qn (2 ^ j * 2)) (qn (2 ^ j) + qn (2 ^ j))
    generalize 2 ^ j = P; pring

/-- **Translations by `0 ≤ L ≤ 2^j`**, given decay of all the translates. -/
theorem LInt_shift_pow (j : Nat) : ∀ {f : R → C} {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC f ω) (hD : TDecay f K) {Kj : Nat}
    (_hDall : ∀ c, R.Le (R.ofQ 0) c → R.Le c (R.ofQ (qn (2 ^ j))) → TDecay (fun u => f (u + c)) Kj) {L : R} (_hL0 : R.Le (R.ofQ 0) L)
    (_hL1 : R.Le L (R.ofQ (qn (2 ^ j)))) {ω' : Nat → Nat → Nat} {K' : Nat} (hU' : LocUC (fun u => f (u + L)) ω')
    (hD' : TDecay (fun u => f (u + L)) K'), Eqv (LInt (fun u => f (u + L)) hU' hD') (LInt f hU hD) := by
  induction j with
  | zero =>
    intro f ω K hU hD Kj hDall L hL0 hL1 ω' K' hU' hD'
    exact LInt_shiftR hU hD hL0 (R.le_trans hL1 (R.ofQ_le (show Q.Le (qn 1) 1 by decide))) hU' hD'
  | succ j ih =>
    intro f ω K hU hD Kj hDall L hL0 hL1 ω' K' hU' hD'
    have hP := R.ofQ_le (Q.ofNat_nonneg (2 ^ j))
    have hH0 : R.Le (R.ofQ 0) (L * R.ofQ (invSucc 1)) := R.mul_nonneg hL0 (R.ofQ_le (Q.invSucc_nonneg 1))
    have hH1 : R.Le (L * R.ofQ (invSucc 1)) (R.ofQ (qn (2 ^ j))) :=
      R.le_trans (R.mul_le_mul_right_r (R.le_trans hL1 (R.le_of_eqv (mq_pow_succ j))) (R.ofQ_le (Q.invSucc_nonneg 1)))
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.add (.const (qn (2 ^ j))) (.const (qn (2 ^ j)))) (.const (invSucc 1)))
          (e2 := .const (qn (2 ^ j))) fun _ => by
            show Q.Eqv ((qn (2 ^ j) + qn (2 ^ j)) * invSucc 1) (qn (2 ^ j))
            generalize qn (2 ^ j) = P; pring))
    have hHa : R.Le (R.abs (L * R.ofQ (invSucc 1))) (R.ofQ (qn (2 ^ j))) := R.le_of_eqv_of_le (R.abs_of_nonneg' hH0) hH1
    generalize hH : L * R.ofQ (invSucc 1) = H at hH0 hH1 hHa
    have hLH : R.Eqv L (H + H) := by
      rw [← hH]
      exact RE.eqv [L] (e1 := .var 0) (e2 := .add (.mul (.var 0) (.const (invSucc 1))) (.mul (.var 0) (.const (invSucc 1)))) fun v => by
        show Q.Eqv (v 0) (v 0 * invSucc 1 + v 0 * invSucc 1)
        generalize v 0 = x; pring
    have up : ∀ c, R.Le c (R.ofQ (qn (2 ^ j))) → R.Le c (R.ofQ (qn (2 ^ (j + 1)))) := fun c hc =>
      R.le_trans hc (R.le_trans (R.le_of_eqv (R.eqv_symm (add_zero_r _))) (R.le_trans (R.add_le_add (R.le_refl _) hP)
        (R.le_of_eqv (R.eqv_symm (mq_pow_succ j)))))
    have hUg := locuc_shift hU hHa
    have hDg := hDall H hH0 (up H hH1)
    have hDgall : ∀ c, R.Le (R.ofQ 0) c → R.Le c (R.ofQ (qn (2 ^ j))) → TDecay (fun u => (fun v => f (v + H)) (u + c)) Kj := fun c hc0 hc1 =>
      decay_congr (fun u => locuc_respects hU (RE.eqv [u, c, H] (e1 := .add (.var 0) (.add (.var 2) (.var 1)))
          (e2 := .add (.add (.var 0) (.var 1)) (.var 2)) fun v => by
            show Q.Eqv (v 0 + (v 2 + v 1)) (v 0 + v 1 + v 2)
            generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; pring))
        (hDall (H + c) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => show Q.Eqv 0 (0 + 0) by decide))
          (R.add_le_add hH0 hc0)) (R.le_trans (R.add_le_add hH1 hc1) (R.le_of_eqv (R.eqv_symm (mq_pow_succ j)))))
    have hUgg := locuc_shift hUg hHa
    have hH2 : ∀ u, R.Eqv (u + L) (u + H + H) := fun u => R.eqv_trans (R.add_respects (R.eqv_refl _) hLH)
      (RE.eqv [u, H] (e1 := .add (.var 0) (.add (.var 1) (.var 1))) (e2 := .add (.add (.var 0) (.var 1)) (.var 1)) fun v => by
        show Q.Eqv (v 0 + (v 1 + v 1)) (v 0 + v 1 + v 1)
        generalize v 0 = a; generalize v 1 = b; pring)
    have hDgg : TDecay (fun u => (fun v => f (v + H)) (u + H)) K' := decay_congr (fun u => locuc_respects hU (hH2 u)) hD'
    have eA : Eqv (LInt (fun u => f (u + L)) hU' hD') (LInt _ hUgg hDgg) := LInt_congr _ _ _ _ fun u => locuc_respects hU (hH2 u)
    have eB := ih hUg hDg hDgall hH0 hH1 hUgg hDgg
    have eC := ih hU hD (fun c hc0 hc1 => hDall c hc0 (up c hc1)) hH0 hH1 hUg hDg
    exact eqv_trans eA (eqv_trans eB eC)

end C

end TDLean.PureReal
