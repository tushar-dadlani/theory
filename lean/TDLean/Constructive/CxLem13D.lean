/-
  TDLean.Constructive.CxLem13D -- **A5g (Selberg): Lemma 13 — `|Σ α_S(k) k^{ε−1}(1 − (k(E+1)/(N+1))^η)| ≪ λ e^{2ℓ_y}`**.

  The Perron integrand `f(t) = F_S(w(t))·g(t)` on `[−4^K, 4^K]` (`T = 4^K − 2`): continuity (`fI_uci`); the centre
  `[−1, 1]`; near annuli `‖f‖ ≤ λ2^{k+1}·2e^{2ℓ}(2/4ᵏ)²`, far annuli `‖f‖ ≤ λ(m+1)·2e^{2ℓ}(2/4ᵏ)²`, summed
  geometrically (`fI_int_le`); then W480's Perron formula with `T → ∞` (`lemma13`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLem13C
import TDLean.Constructive.CxPiCert
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

macro "qeqB" : tactic => `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl, show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl, show (5 : Q).num = 5 from rfl, show (5 : Q).den = 1 from rfl, show (6 : Q).num = 6 from rfl, show (6 : Q).den = 1 from rfl]; push_cast; iring))

/-- `qeqB` without `push_cast` (core `push_cast` loops here). -/
macro "qeqBN" : tactic => `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl, show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl, show (5 : Q).num = 5 from rfl, show (5 : Q).den = 1 from rfl, show (6 : Q).num = 6 from rfl, show (6 : Q).den = 1 from rfl]; iring))

namespace Cx

/-- `Σ_{i<n} v(a+i)` in `Q`. -/
def sumQv (v : Nat → Q) (a : Nat) : Nat → Q
  | 0 => 0
  | n + 1 => sumQv v a n + v (a + n)

theorem dsumC_le (C : Nat → R) (len : Nat → Q) (hlen : ∀ k, len k = mq (4 * (4 ^ (k + 1) - 4 ^ k))) {X : R}
    (hX : R.Le (R.ofQ 0) X) (v : Nat → Q) (a : Nat) :
    ∀ n, (∀ i, i < n → R.Le (C (a + i) * R.ofQ (len (a + i))) (X * R.ofQ (v (a + i)))) →
      R.Le (dsumC C a n) (X * R.ofQ (sumQv v a n))
  | 0, _ => R.le_of_eqv (RE.eqv [X] (e1 := .const 0) (e2 := .mul (.var 0) (.const 0)) fun _ => by simp only [RE.ev]; qeqA)
  | n + 1, h => by
    have ih := dsumC_le C len hlen hX v a n (fun i hi => h i (by omega))
    have hn := h n (Nat.lt_succ_self n)
    rw [hlen] at hn
    refine R.le_trans (R.add_le_add ih hn) (R.le_of_eqv ?_)
    exact R.eqv_trans (RE.eqv [X] (e1 := .add (.mul (.var 0) (.const (sumQv v a n))) (.mul (.var 0) (.const (v (a + n)))))
      (e2 := .mul (.var 0) (.add (.const (sumQv v a n)) (.const (v (a + n))))) fun _ => by simp only [RE.ev]; qeqA)
      (R.mul_respects (R.eqv_refl _) (RE.eqv [] (e1 := .add (.const (sumQv v a n)) (.const (v (a + n))))
        (e2 := .const (sumQv v a n + v (a + n))) fun _ => Q.eqv_refl _))

/-- `192/2ᵏ`. -/
def vN13 (k : Nat) : Q := ⟨192, 2 ^ k, Nat.two_pow_pos k⟩

theorem sum_vN : ∀ n, Q.Eqv (sumQv vN13 0 n + ⟨384, 2 ^ n, Nat.two_pow_pos n⟩) 384
  | 0 => by decide
  | n + 1 => by
    refine Q.eqv_trans ?_ (sum_vN n)
    show Q.Eqv (sumQv vN13 0 n + vN13 (0 + n) + ⟨384, 2 ^ (n + 1), _⟩) (sumQv vN13 0 n + ⟨384, 2 ^ n, _⟩)
    unfold Q.Eqv vN13; simp only [add_num, add_den, Nat.zero_add]; push_cast; iring

theorem sum_vN_le (n : Nat) : Q.Le (sumQv vN13 0 n) 384 := by
  refine Q.le_trans ?_ (Q.le_of_eqv (sum_vN n))
  refine Q.le_add_of_nonneg_right ?_
  unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

/-- `96(m+1)/4ᵏ`. -/
def vF (m k : Nat) : Q := ⟨96 * (m + 1), 4 ^ k, pow4_pos k⟩

theorem sum_vF (m a : Nat) : ∀ n, Q.Eqv (sumQv (vF m) a n + ⟨128 * (m + 1), 4 ^ (a + n), pow4_pos _⟩) ⟨128 * (m + 1), 4 ^ a, pow4_pos _⟩
  | 0 => by
    show Q.Eqv (0 + ⟨128 * (m + 1), 4 ^ (a + 0), pow4_pos _⟩) ⟨128 * (m + 1), 4 ^ a, pow4_pos _⟩
    unfold Q.Eqv; simp only [add_num, add_den, Nat.add_zero, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring
  | n + 1 => by
    refine Q.eqv_trans ?_ (sum_vF m a n)
    show Q.Eqv (sumQv (vF m) a n + vF m (a + n) + ⟨128 * (m + 1), 4 ^ (a + (n + 1)), _⟩) (sumQv (vF m) a n + ⟨128 * (m + 1), 4 ^ (a + n), _⟩)
    unfold Q.Eqv vF; simp only [add_num, add_den]; push_cast
    rw [show a + (n + 1) = (a + n) + 1 by omega]; iring

theorem sum_vF_le (m a n : Nat) : Q.Le (sumQv (vF m) a n) ⟨128 * (m + 1), 4 ^ a, pow4_pos _⟩ := by
  refine Q.le_trans ?_ (Q.le_of_eqv (sum_vF m a n))
  refine Q.le_add_of_nonneg_right ?_
  unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

/-- `NEAR k`: `2^{2k+5}·η_B ≤ m + 1`. -/
abbrev NEARk (m k : Nat) : Prop := 2 ^ (2 * k + 5) * etaB 0 2 ≤ m + 1

/-- The first index `< n` that is not near (or `n`). -/
def ffar (m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if ffar m n = n ∧ NEARk m n then n + 1 else ffar m n

theorem ffar_spec (m : Nat) : ∀ n, ffar m n ≤ n ∧ (∀ k, k < ffar m n → NEARk m k) ∧ (ffar m n < n → ¬ NEARk m (ffar m n))
  | 0 => ⟨Nat.le_refl _, fun k hk => absurd hk (Nat.not_lt_zero k), fun h => absurd h (Nat.lt_irrefl 0)⟩
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := ffar_spec m n
    by_cases hc : ffar m n = n ∧ NEARk m n
    · have e : ffar m (n + 1) = n + 1 := by show (if ffar m n = n ∧ NEARk m n then n + 1 else ffar m n) = n + 1; rw [if_pos hc]
      rw [e]
      refine ⟨Nat.le_refl _, fun k hk => ?_, fun h => absurd h (Nat.lt_irrefl _)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
      · exact h2 k (by rw [hc.1]; exact h)
      · rw [h]; exact hc.2
    · have e : ffar m (n + 1) = ffar m n := by show (if ffar m n = n ∧ NEARk m n then n + 1 else ffar m n) = ffar m n; rw [if_neg hc]
      rw [e]
      refine ⟨Nat.le_succ_of_le h1, h2, fun _ => ?_⟩
      by_cases hlt : ffar m n < n
      · exact h3 hlt
      · have heq : ffar m n = n := by omega
        intro hn; exact hc ⟨heq, heq ▸ hn⟩

theorem two_pow_gt (m : Nat) : m + 1 < 2 ^ (2 * m + 5) := by
  have := lt_two_pow (2 * m + 5); omega

theorem ffar_lt (m : Nat) : ffar m (m + 1) ≤ m ∧ ¬ NEARk m (ffar m (m + 1)) := by
  obtain ⟨h1, h2, h3⟩ := ffar_spec m (m + 1)
  have hnm : ¬ NEARk m m := fun h => by
    have := two_pow_gt m
    have hE := E0_pos
    have : 2 ^ (2 * m + 5) ≤ 2 ^ (2 * m + 5) * etaB 0 2 := Nat.le_mul_of_pos_right _ hE
    unfold NEARk at h; omega
  by_cases hlt : ffar m (m + 1) < m + 1
  · exact ⟨by omega, h3 hlt⟩
  · exact absurd (h2 m (by omega)) hnm

/-- `(m+1)/4^{k₁} < 32η_B` at the first far index. -/
theorem far_q (m : Nat) : Q.Le ⟨128 * (m + 1), 4 ^ ffar m (m + 1), pow4_pos _⟩ (mq (4096 * etaB 0 2)) := by
  have h := (ffar_lt m).2
  unfold NEARk at h
  have e : 2 ^ (2 * ffar m (m + 1) + 5) = 32 * 4 ^ ffar m (m + 1) := by
    rw [Nat.pow_add, Nat.pow_mul]; iring
  rw [e] at h
  unfold Q.Le mq ofInt; simp only
  have h' : ((m + 1 : Nat) : Int) < ((32 * 4 ^ ffar m (m + 1) * etaB 0 2 : Nat) : Int) := Int.ofNat_lt.mpr (by omega)
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one, Int.cast_ofNat_Int] at h' ⊢
  have : (128 : Int) * ((m : Int) + 1) * 1 ≤ 4096 * (etaB 0 2 : Int) * ((4 : Int) ^ ffar m (m + 1)) := by
    have := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h') (show (0 : Int) ≤ 128 by decide)
    calc (128 : Int) * ((m : Int) + 1) * 1 = 128 * ((m : Int) + 1) := by iring
      _ ≤ 128 * (32 * 4 ^ ffar m (m + 1) * (etaB 0 2 : Int)) := this
      _ = _ := by iring
  exact this

section
variable (S : Nat → Bool) {L : Nat} (hL : ∀ i, L ≤ i → S i = false) {m : Nat} {ε : Q} (hε0 : Q.Le 0 ε)
  (hε : Q.Le (ε + ε) (invSucc m)) (N E T : Nat)

/-- **The Perron integrand** `f(t) = F_S(w(t))·g(t)`. -/
def fI (t : R) : Cx := alSer S (wL m ε T t) (wL_half hε0 hε T t) * gAl (invSucc m) N E 2 T t

theorem pz_resp (c : Q) (T : Nat) {t t' : R} (h : R.Eqv t t') : Eqv (pz c T t) (pz c T t') :=
  ⟨R.eqv_refl _, R.clampQ_respects _ _ h⟩

theorem fI_resp : ∀ x y, R.Eqv x y → Eqv (fI S hε0 hε N E T x) (fI S hε0 hε N E T y) := fun x y h =>
  mul_respects (alSer_resp S _ _ (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (pz_resp 2 T h))))
    (mul_respects (mul_respects (ePow_respects _ (pz_resp 2 T h)) (pk_respects (pz_resp 2 T h))) (eqv_refl _))

theorem exp2ℓY_le {η : Q} (hη0 : Q.Le 0 η) (hη1 : Q.Le η 1) {N E : Nat} (hEN : E ≤ N) :
    R.Le (R.exp (R.ofQ 2 * ℓY η N E)) (R.ofQ (mq ((N + 1) * (N + 1)))) := by
  have hX0 : R.Le (R.ofQ 0) (R.lnat N + -R.lnat E) := R.sub_nonneg (R.lnat_le hEN)
  have hXN : R.Le (R.lnat N + -R.lnat E) (R.lnat N) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.neg_le_neg (R.lnat_nonneg E)) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; decide)))) (R.le_of_eqv (RE.eqv [R.lnat N]
        (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA))
  have h1 : R.Le (R.ofQ η * (R.lnat N + -R.lnat E)) (R.lnat N) :=
    R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le hη1) hX0) (R.le_trans (R.le_of_eqv (RE.eqv [R.lnat N + -R.lnat E]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA)) hXN)
  have h2 : R.Le (R.ofQ 2 * ℓY η N E) (R.lnat N + R.lnat N) :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ η * (R.lnat N + -R.lnat E)] (e1 := .mul (.const 2) (.var 0))
      (e2 := .add (.var 0) (.var 0)) fun _ => by simp only [RE.ev]; qeqB)) (R.add_le_add h1 h1)
  have qe : Q.Eqv (mq (N + 1) * mq (N + 1)) (mq ((N + 1) * (N + 1))) := by
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
  refine R.le_trans (R.exp_mono h2) (R.le_of_eqv ?_)
  exact R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_lnat N) (R.exp_lnat N))
    (R.eqv_trans (R.eqv_symm (ofQ_mulA _ _)) (R.ofQ_eqv qe)))

theorem pgBA_le {η : Q} (hη0 : Q.Le 0 η) (hη1 : Q.Le η 1) {N E : Nat} (hEN : E ≤ N) :
    R.Le (pgBA η 2 N E) (R.ofQ (mq (4 * ((N + 1) * (N + 1))))) := by
  have he := exp2ℓY_le hη0 hη1 hEN
  have hc : R.Le (R.ofQ (mq 2 * Q.inv (mq 1) (mq_pos 1 (Nat.le_refl 1))) * R.ofQ (mq 2 * Q.inv (mq 2) (mq_pos 2 (by decide))))
      (R.ofQ (mq 2)) := R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulA _ _))) (R.ofQ_le (by decide))
  refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) he)
    (R.mul_nonneg (R.ofQ_le (by decide)) (R.ofQ_le (by decide)))) (R.le_trans (R.mul_le_mul_left'
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.ofQ_le (ofInt_nonneg _))) hc) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.mul (.const (mq 2)) (.const (mq ((N + 1) * (N + 1))))) (.const (mq 2)))
    (e2 := .const (mq (4 * ((N + 1) * (N + 1))))) fun _ => by simp only [RE.ev]; qeqB

theorem invSucc_le_one' (m : Nat) : Q.Le (invSucc m) 1 := by
  unfold Q.Le invSucc; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem fI_uci (hEN : E ≤ N) :
    ∃ ω, UCI (fI S hε0 hε N E T) (pM T T) ω := by
  obtain ⟨ω2, h2⟩ := pI_uci (ℓY (invSucc m) N E) (show Q.Lt 1 2 by decide) (Q.le_refl 2) T
  have h1 := uci_alLine S (hj_line hε hε0) (invSucc_nonneg m) (invSucc_le_one' m) T (pM T T)
  exact ⟨_, uci_mul h1 h2 (B1 := 2 * (m + 2) + 2) (B2 := 4 * ((N + 1) * (N + 1)))
    (fun t => dLim_bd (alT_dbound S (wzA_half (hj_line hε hε0) T t)))
    (fun t => R.le_trans (gAl_bd (invSucc m) N E (show Q.Lt 1 2 by decide) T t)
      (pgBA_le (invSucc_nonneg m) (invSucc_le_one' m) hEN))⟩

/-- The kernel bound on the `k`-th annulus: `2e^{2ℓ}(2/4ᵏ)²`. -/
abbrev G4 (k : Nat) : R := R.ofQ (mq 2) * R.exp (R.ofQ 2 * ℓY (invSucc m) N E) *
  (R.ofQ (mq 2 * Q.inv (mq (4 ^ k)) (mq_pos (4 ^ k) (pow4_pos k))) * R.ofQ (mq 2 * Q.inv (mq (4 ^ k)) (mq_pos (4 ^ k) (pow4_pos k))))

theorem G4_nonneg (k : Nat) : R.Le (R.ofQ 0) (G4 (m := m) N E k) :=
  R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.exp_nonneg _))
    (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 2) (qinv_nonneg _))) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 2) (qinv_nonneg _))))

theorem qle_mq_of_le {a b : Nat} (h : a ≤ b) : Q.Le (mq a) (mq b) := by
  unfold Q.Le mq ofInt; show (a : Int) * ((1 : Nat) : Int) ≤ (b : Int) * ((1 : Nat) : Int); push_cast; omega

include hL in
theorem fI_near (k : Nat) (hnear : 2 ^ (2 * k + 5) * etaB 0 2 ≤ m + 1) (hkT : 4 ^ (k + 1) ≤ T + 2) (y : R)
    (h1 : R.Le (R.ofQ (mq (4 ^ k))) (R.abs y)) (h2 : R.Le (R.abs y) (R.ofQ (mq (4 ^ (k + 1))))) :
    R.Le (norm (fI S hε0 hε N E T y)) ((lam S L m * R.ofQ (mq (2 ^ (k + 1) - 1 + 1))) * G4 (m := m) N E k) := by
  have hT : R.Le (R.abs y) (R.ofQ (mq (T + 2))) := R.le_trans h2 (R.ofQ_le (qle_mq_of_le hkT))
  exact R.le_trans (norm_mul_le _ _) (rmul_le2 (Phi_near S hL hε0 hε T k hnear y h2)
    (gAl_far (invSucc m) N E T (pow4_pos k) y h1 hT) (R.mul_nonneg (lamS_nonneg S L m) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _))

include hL in
theorem fI_far (k : Nat) (hkT : 4 ^ (k + 1) ≤ T + 2) (y : R)
    (h1 : R.Le (R.ofQ (mq (4 ^ k))) (R.abs y)) (h2 : R.Le (R.abs y) (R.ofQ (mq (4 ^ (k + 1))))) :
    R.Le (norm (fI S hε0 hε N E T y)) ((lam S L m * R.ofQ (mq (m + 1))) * G4 (m := m) N E k) := by
  have hT : R.Le (R.abs y) (R.ofQ (mq (T + 2))) := R.le_trans h2 (R.ofQ_le (qle_mq_of_le hkT))
  exact R.le_trans (norm_mul_le _ _) (rmul_le2 (Phi_far S hL hε0 hε T y)
    (gAl_far (invSucc m) N E T (pow4_pos k) y h1 hT) (R.mul_nonneg (lamS_nonneg S L m) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _))

/-- The annulus length factor `4(4^{k+1} − 4ᵏ)`. -/
abbrev lenA (k : Nat) : Q := mq (4 * (4 ^ (k + 1) - 4 ^ k))

theorem len_eq (k : Nat) : 4 * (4 ^ (k + 1) - 4 ^ k) = 12 * 4 ^ k := by
  rw [Nat.pow_succ]; have := pow4_pos k; omega

theorem invmq_eq (D : Nat) (h : 0 < (mq D).num) : Q.inv (mq D) h = ⟨1, D, by unfold mq ofInt at h; simp only at h; omega⟩ := by
  unfold Q.inv; congr 1

theorem near_term (k : Nat) :
    R.Eqv (((lam S L m * R.ofQ (mq (2 ^ (k + 1) - 1 + 1))) * G4 (m := m) N E k) * R.ofQ (lenA k))
      ((lam S L m * R.exp (R.ofQ 2 * ℓY (invSucc m) N E)) * R.ofQ (vN13 k)) := by
  iset e := R.exp (R.ofQ 2 * ℓY (invSucc m) N E)
  iset lamv := lam S L m
  refine R.eqv_trans (RE.eqv [lamv, e]
    (e1 := .mul (.mul (.mul (.var 0) (.const (mq (2 ^ (k + 1) - 1 + 1)))) (.mul (.mul (.const (mq 2)) (.var 1))
      (.mul (.const (mq 2 * Q.inv (mq (4 ^ k)) (mq_pos (4 ^ k) (pow4_pos k)))) (.const (mq 2 * Q.inv (mq (4 ^ k)) (mq_pos (4 ^ k) (pow4_pos k)))))))
      (.const (lenA k)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.const (mq (2 ^ (k + 1) - 1 + 1) * mq 2 *
      (mq 2 * Q.inv (mq (4 ^ k)) (mq_pos (4 ^ k) (pow4_pos k)) * (mq 2 * Q.inv (mq (4 ^ k)) (mq_pos (4 ^ k) (pow4_pos k)))) * lenA k)))
    fun _ => by simp only [RE.ev]; qeqB) (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv ?_))
  rw [invmq_eq]
  unfold Q.Eqv vN13 lenA; rw [len_eq, Nat.sub_add_cancel Nat.one_le_two_pow]
  unfold mq ofInt; simp only [mul_num, mul_den]; push_cast
  have h4 : (4 : Int) ^ k = 2 ^ k * 2 ^ k := Int.mul_pow (a := 2) (b := 2) (n := k)
  rw [h4]; iring

theorem far_term (k : Nat) :
    R.Eqv (((lam S L m * R.ofQ (mq (m + 1))) * G4 (m := m) N E k) * R.ofQ (lenA k))
      ((lam S L m * R.exp (R.ofQ 2 * ℓY (invSucc m) N E)) * R.ofQ (vF m k)) := by
  iset e := R.exp (R.ofQ 2 * ℓY (invSucc m) N E)
  iset lamv := lam S L m
  refine R.eqv_trans (RE.eqv [lamv, e]
    (e1 := .mul (.mul (.mul (.var 0) (.const (mq (m + 1)))) (.mul (.mul (.const (mq 2)) (.var 1))
      (.mul (.const (mq 2 * Q.inv (mq (4 ^ k)) (mq_pos (4 ^ k) (pow4_pos k)))) (.const (mq 2 * Q.inv (mq (4 ^ k)) (mq_pos (4 ^ k) (pow4_pos k)))))))
      (.const (lenA k)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.const (mq (m + 1) * mq 2 *
      (mq 2 * Q.inv (mq (4 ^ k)) (mq_pos (4 ^ k) (pow4_pos k)) * (mq 2 * Q.inv (mq (4 ^ k)) (mq_pos (4 ^ k) (pow4_pos k)))) * lenA k)))
    fun _ => by simp only [RE.ev]; qeqB) (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv ?_))
  rw [invmq_eq]
  unfold Q.Eqv vF lenA; rw [len_eq]
  unfold mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

theorem intI_eq_of_eq {f : R → Cx} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) {a a' b b' : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (ha' : Q.Le (Q.abs a') (mq M)) (hb' : Q.Le (Q.abs b') (mq M))
    (h1 : a = a') (h2 : b = b') : intI f hf ha hb = intI f hf ha' hb' := by subst h1; subst h2; rfl

theorem pgBA_eq (η : Q) (N E : Nat) : R.Eqv (pgBA η 2 N E) (R.exp (R.ofQ 2 * ℓY η N E) * R.ofQ (mq 4)) := by
  refine R.eqv_trans (RE.eqv [R.exp (R.ofQ 2 * ℓY η N E)]
    (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2 * Q.inv (mq 1) (mq_pos 1 (Nat.le_refl 1))))
      (.const (mq 2 * Q.inv (mq 2) (mq_pos 2 (by decide))))))
    (e2 := .mul (.var 0) (.const (mq 2 * (mq 2 * Q.inv (mq 1) (mq_pos 1 (Nat.le_refl 1)) * (mq 2 * Q.inv (mq 2) (mq_pos 2 (by decide)))))))
    fun _ => by simp only [RE.ev]; qeqB) (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (by decide)))

include hL in
/-- **The centre**: `‖f(y)‖ ≤ λ·32η_B·4e^{2ℓ}` on `|y| ≤ 1`. -/
theorem fI_center (y : R) (hy : R.Le (R.abs y) (R.ofQ (mq 1))) :
    R.Le (norm (fI S hε0 hε N E T y))
      ((lam S L m * R.ofQ (mq (32 * etaB 0 2))) * (R.exp (R.ofQ 2 * ℓY (invSucc m) N E) * R.ofQ (mq 4))) := by
  have hE := E0_pos
  have hΦ : R.Le (norm (alSer S (wL m ε T y) (wL_half hε0 hε T y))) (lam S L m * R.ofQ (mq (32 * etaB 0 2))) := by
    by_cases hn : NEARk m 0
    · refine R.le_trans (Phi_near S hL hε0 hε T 0 hn y (R.le_trans hy (R.ofQ_le (qle_mq_of_le (by decide)))))
        (R.mul_le_mul_left' (lamS_nonneg S L m) (R.ofQ_le (qle_mq_of_le (by simp; omega))))
    · have hm : m + 1 ≤ 32 * etaB 0 2 := by unfold NEARk at hn; simp at hn; omega
      exact R.le_trans (Phi_far S hL hε0 hε T y) (R.mul_le_mul_left' (lamS_nonneg S L m) (R.ofQ_le (qle_mq_of_le hm)))
  exact R.le_trans (norm_mul_le _ _) (rmul_le2 hΦ (R.le_trans (gAl_bd (invSucc m) N E (show Q.Lt 1 2 by decide) T y)
    (R.le_of_eqv (pgBA_eq _ _ _))) (R.mul_nonneg (lamS_nonneg S L m) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _))

include hL in
theorem fI_center_int {ω : Nat → Nat} (hf : UCI (fI S hε0 hε N E T) (pM T T) ω) (h1M : 1 ≤ pM T T) :
    R.Le (norm (intI (fI S hε0 hε N E T) hf (absQ_negmq 1 (pM T T) h1M) (absQ_mq 1 (pM T T) h1M)))
      ((lam S L m * R.exp (R.ofQ 2 * ℓY (invSucc m) N E)) * R.ofQ (mq (512 * etaB 0 2))) := by
  have hc := intI_bound_on hf (absQ_negmq 1 (pM T T) h1M) (absQ_mq 1 (pM T T) h1M) (Q.le_of_lt (qlt_negmq_mq (by decide)))
    (R.mul_nonneg (R.mul_nonneg (lamS_nonneg S L m) (R.ofQ_le (ofInt_nonneg _))) (R.mul_nonneg (R.exp_nonneg _) (R.ofQ_le (ofInt_nonneg _))))
    fun y h1 h2 => fI_center S hL hε0 hε N E T y (R.abs_le_of_both h2 (R.le_trans (R.neg_le_neg h1) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const (-mq 1))) (e2 := .const (mq 1)) fun _ => by simp only [RE.ev]; decide))))
  refine R.le_trans hc (R.le_of_eqv ?_)
  have q : Q.Eqv (Q.abs (mq 1 - -mq 1)) 2 := by decide
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv q)) (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv q))) ?_
  exact RE.eqv [lam S L m, R.exp (R.ofQ 2 * ℓY (invSucc m) N E)]
    (e1 := .add (.mul (.mul (.mul (.var 0) (.const (mq (32 * etaB 0 2)))) (.mul (.var 1) (.const (mq 4)))) (.const 2))
      (.mul (.mul (.mul (.var 0) (.const (mq (32 * etaB 0 2)))) (.mul (.var 1) (.const (mq 4)))) (.const 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.const (mq (512 * etaB 0 2)))) fun _ => by simp only [RE.ev]; qeqBN

theorem near_sum_le (k1 : Nat) :
    R.Le (dsumC (fun k => (lam S L m * R.ofQ (mq (2 ^ (k + 1) - 1 + 1))) * G4 (m := m) N E k) 0 k1)
      ((lam S L m * R.exp (R.ofQ 2 * ℓY (invSucc m) N E)) * R.ofQ (mq 384)) :=
  R.le_trans (dsumC_le _ lenA (fun _ => rfl) (R.mul_nonneg (lamS_nonneg S L m) (R.exp_nonneg _)) vN13 0 k1
    (fun i _ => R.le_of_eqv (near_term S N E (0 + i)))) (R.mul_le_mul_left' (R.mul_nonneg (lamS_nonneg S L m) (R.exp_nonneg _))
      (R.ofQ_le (Q.le_trans (sum_vN_le k1) (by decide))))

theorem far_sum_le (n : Nat) :
    R.Le (dsumC (fun k => (lam S L m * R.ofQ (mq (m + 1))) * G4 (m := m) N E k) (ffar m (m + 1)) n)
      ((lam S L m * R.exp (R.ofQ 2 * ℓY (invSucc m) N E)) * R.ofQ (mq (4096 * etaB 0 2))) :=
  R.le_trans (dsumC_le _ lenA (fun _ => rfl) (R.mul_nonneg (lamS_nonneg S L m) (R.exp_nonneg _)) (vF m) (ffar m (m + 1)) n
    (fun i _ => R.le_of_eqv (far_term S N E (ffar m (m + 1) + i)))) (R.mul_le_mul_left' (R.mul_nonneg (lamS_nonneg S L m) (R.exp_nonneg _))
      (R.ofQ_le (Q.le_trans (sum_vF_le m _ n) (far_q m))))

include hL in
/-- **The Perron integral is `≪ λ e^{2ℓ}`**: `‖∫_{−(T+2)}^{T+2} f‖ ≤ λe^{2ℓ}(4608η_B + 384)` for `T + 2 = 4^K`, `K > m`. -/
theorem fI_int_le (K : Nat) (hK : m + 1 ≤ K) (hT : T + 2 = 4 ^ K) {ω : Nat → Nat} (hf : UCI (fI S hε0 hε N E T) (pM T T) ω) :
    R.Le (norm (intI (fI S hε0 hε N E T) hf (pI_ha T) (pI_hb T)))
      ((lam S L m * R.exp (R.ofQ 2 * ℓY (invSucc m) N E)) * R.ofQ (mq (4608 * etaB 0 2 + 384))) := by
  have hfe := fI_resp S hε0 hε N E T
  have hk1 : ffar m (m + 1) ≤ m := (ffar_lt m).1
  have hM : 4 ^ K ≤ pM T T := by unfold pM; omega
  have hMa : 4 ^ (ffar m (m + 1) + (K - ffar m (m + 1))) ≤ pM T T := by
    rw [show ffar m (m + 1) + (K - ffar m (m + 1)) = K by omega]; exact hM
  have hMb : 4 ^ (0 + ffar m (m + 1)) ≤ pM T T := Nat.le_trans (pow4_mono (by omega)) hM
  have h1M : 1 ≤ pM T T := by unfold pM; omega
  have hnear := sym_sum hf hfe (fun k => (lam S L m * R.ofQ (mq (2 ^ (k + 1) - 1 + 1))) * G4 (m := m) N E k)
    (fun k => R.mul_nonneg (R.mul_nonneg (lamS_nonneg S L m) (R.ofQ_le (ofInt_nonneg _))) (G4_nonneg N E k)) 0 (ffar m (m + 1)) hMb
    (fun k _ hk y h1 h2 => fI_near S hL hε0 hε N E T k ((ffar_spec m (m + 1)).2.1 k (by omega)) (by
      have := pow4_mono (show k + 1 ≤ K by omega); omega) y h1 h2)
  have hfarS := sym_sum hf hfe (fun k => (lam S L m * R.ofQ (mq (m + 1))) * G4 (m := m) N E k)
    (fun k => R.mul_nonneg (R.mul_nonneg (lamS_nonneg S L m) (R.ofQ_le (ofInt_nonneg _))) (G4_nonneg N E k)) (ffar m (m + 1))
    (K - ffar m (m + 1)) hMa
    (fun k _ hk y h1 h2 => fI_far S hL hε0 hε N E T k (by have := pow4_mono (show k + 1 ≤ K by omega); omega) y h1 h2)
  have hc := fI_center_int S hL hε0 hε N E T hf h1M
  have sN := near_sum_le S N E (m := m) (L := L) (ffar m (m + 1))
  have sF := far_sum_le S N E (m := m) (L := L) (K - ffar m (m + 1))
  rw [intI_eq_of_eq hf (pI_ha T) (pI_hb T) (absQ_negmq _ (pM T T) hMa) (absQ_mq _ (pM T T) hMa)
    (by rw [show ffar m (m + 1) + (K - ffar m (m + 1)) = K by omega, ← hT]) (by rw [show ffar m (m + 1) + (K - ffar m (m + 1)) = K by omega, ← hT])]
  refine R.le_trans hfarS (R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (by
    rw [intI_eq_of_eq hf _ _ (absQ_negmq _ (pM T T) hMb) (absQ_mq _ (pM T T) hMb) (by rw [Nat.zero_add]) (by rw [Nat.zero_add])]
    exact R.eqv_refl _)) (R.le_trans hnear (R.add_le_add (R.le_of_eqv_of_le (by
      rw [intI_eq_of_eq hf _ _ (absQ_negmq 1 (pM T T) h1M) (absQ_mq 1 (pM T T) h1M) rfl rfl]; exact R.eqv_refl _) hc) sN))) sF) ?_)
  exact R.le_of_eqv (RE.eqv [lam S L m * R.exp (R.ofQ 2 * ℓY (invSucc m) N E)]
    (e1 := .add (.add (.mul (.var 0) (.const (mq (512 * etaB 0 2)))) (.mul (.var 0) (.const (mq 384)))) (.mul (.var 0) (.const (mq (4096 * etaB 0 2)))))
    (e2 := .mul (.var 0) (.const (mq (4608 * etaB 0 2 + 384)))) fun _ => by simp only [RE.ev]; qeqBN)

end

/-- `6|x| ≤ ‖2πi·x‖`. -/
theorem six_abs_le (x : R) : R.Le (R.ofQ 6 * R.abs x) (norm (c2pi * ofR x)) := by
  have hpi : R.Le (R.ofQ 3) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) pi_ge_cert
  have him : R.Eqv (c2pi * ofR x).im ((R.ofQ 2 * R.pi) * x) :=
    RE.eqv [R.pi, x] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.mul (.const 2) (.var 0)) (.var 1)))
      (e2 := .mul (.mul (.const 2) (.var 0)) (.var 1)) fun _ => by simp only [RE.ev]; qeqB
  have h2pi : R.Le (R.ofQ 6) (R.ofQ 2 * R.pi) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 6) (e2 := .mul (.const 2) (.const 3)) fun _ => by simp only [RE.ev]; decide))
      (R.mul_le_mul_left' (R.ofQ_le (by decide)) hpi)
  have hp0 : R.Le (R.ofQ 0) (R.ofQ 2 * R.pi) := R.le_trans (R.ofQ_le (by decide)) h2pi
  refine R.le_trans (R.mul_le_mul_nonneg h2pi (R.abs_nonneg _)) (R.le_trans ?_ (abs_im_le _))
  refine R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.abs_respects him) (R.eqv_trans (R.abs_mul_eqv _ _)
    (R.mul_respects (R.abs_of_nonneg hp0) (R.eqv_refl _)))))

/-- **Lemma 13 (Titchmarsh)**: `|Σ_{k(E+1) ≤ N+1, (k,S)=1} α(k) k^{ε−1}(1 − (k(E+1)/(N+1))^η)| ≤ λ e^{2ℓ_y}·(4608η_B + 384)`,
  `λ = √(64 B_S η)`, `η = 1/(m+1)`, `0 ≤ 2ε ≤ η`, `ℓ_y = η log((N+1)/(E+1))`. -/
theorem lemma13 (S : Nat → Bool) {L : Nat} (hL : ∀ i, L ≤ i → S i = false) {m : Nat} {ε : Q} (hε0 : Q.Le 0 ε)
    (hε : Q.Le (ε + ε) (invSucc m)) {N E : Nat} (hEN : E ≤ N) :
    R.Le (R.abs (alTarget S (w0e ε) (invSucc m) N E))
      ((lam S L m * R.exp (R.ofQ 2 * ℓY (invSucc m) N E)) * R.ofQ (mq (4608 * etaB 0 2 + 384))) := by
  iset Y := (lam S L m * R.exp (R.ofQ 2 * ℓY (invSucc m) N E)) * R.ofQ (mq (4608 * etaB 0 2 + 384))
  iset x := alTarget S (w0e ε) (invSucc m) N E
  have h6 : R.Le (R.ofQ 6 * R.abs x) Y := by
    refine R.le_of_le_add_small (c := 128 * ((N + 1) * (N + 1)) * (1 + (m + 1))) fun n => ?_
    iset K := m + 1 + n
    have hK4 : 4 ≤ 4 ^ K := by
      have := pow4_mono (show 1 ≤ K by omega); simpa using this
    iset T := 4 ^ K - 2
    have hT : T + 2 = 4 ^ K := by omega
    obtain ⟨ω, hf⟩ := fI_uci S hε0 hε N E T hEN
    have p := al_perron S (invSucc_nonneg m) (show Q.Lt 1 2 by decide) (Q.le_refl 2) (hj_line hε hε0) N E T
      (fun t => alSer S (wL m ε T t) (wL_half hε0 hε T t)) (fun _ => eqv_refl _) hf
    have hI := fI_int_le S hL hε0 hε N E T K (by omega) hT hf
    have hsplit : R.Le (norm (c2pi * ofR x)) (norm (intI (fI S hε0 hε N E T) hf (pI_ha T) (pI_hb T)) +
        norm (intI (fI S hε0 hε N E T) hf (pI_ha T) (pI_hb T) + -(c2pi * ofR x))) := by
      refine R.le_of_eqv_of_le (norm_respects (eqv_symm (split_algQ (intI (fI S hε0 hε N E T) hf (pI_ha T) (pI_hb T)) _)))
        (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_sub_comm _ _))))
    -- the Perron error
    have ha0 : Q.Le 0 (mq 128 * mq ((N + 1) * (N + 1)) * (1 + mq (m + 1))) := Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))
      (by unfold Q.Le mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega)
    have hpB : R.Le (pBA (invSucc m) 2 N E T * R.ofQ (1 + mq (m + 1)))
        (R.ofQ (ofInt ((128 * ((N + 1) * (N + 1)) * (1 + (m + 1)) : Nat) : Int) * invSucc n)) := by
      have he := exp2ℓY_le (invSucc_nonneg m) (invSucc_le_one' m) hEN
      have h4 : Q.Le (invSucc (T + 1)) (invSucc n) := by
        refine invSucc_anti ?_
        have h2 : 2 ^ K ≤ 4 ^ K := Nat.pow_le_pow_left (by decide) K
        have := lt_two_pow K
        omega
      have hone : Q.Le 0 (1 + mq (m + 1)) := by
        unfold Q.Le mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
      refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) he)
        (R.ofQ_le hone)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const (mq 128 * invSucc (T + 1))) (.const (mq ((N + 1) * (N + 1)))))
          (.const (1 + mq (m + 1)))) (e2 := .const ((mq 128 * mq ((N + 1) * (N + 1)) * (1 + mq (m + 1))) * invSucc (T + 1))) fun _ => by simp only [RE.ev]; qeqB))
          (R.le_trans (R.ofQ_le (Q.mul_le_mul_left' ha0 h4)) (R.le_of_eqv (R.ofQ_eqv ?_))))
      unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring
    exact R.le_trans (six_abs_le x) (R.le_trans hsplit (R.add_le_add hI (R.le_trans p hpB)))
  refine R.le_trans ?_ h6
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs x] (e1 := .var 0) (e2 := .add (.mul (.const 1) (.var 0)) (.const 0))
    fun _ => by simp only [RE.ev]; qeqA)) (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_nonneg (R.ofQ_le (show Q.Le 0 5 by decide)) (R.abs_nonneg x)))
      (R.le_of_eqv ?_))
  exact RE.eqv [R.abs x] (e1 := .add (.mul (.const 1) (.var 0)) (.mul (.const 5) (.var 0))) (e2 := .mul (.const 6) (.var 0))
    fun _ => by simp only [RE.ev]; qeqB

end Cx










end TDLean.Constructive
