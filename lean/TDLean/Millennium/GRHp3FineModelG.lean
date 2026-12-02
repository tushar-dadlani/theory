/-
  TDLean.Millennium.GRHp3FineModelG -- **GRH for `E_3`, counting to height 9.4: the polynomial model of `I(w)`** (choice-free).

  The construction of `GRHp3ModelG` on the 1000-piece grid of half-width `1/400` (`Cx.kMid`, `Cx.kEnd`), whose
  quadrature error is about 16 times smaller; every name carries the suffix `F` in place of `G`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.GRHp3FineEvalG

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false


/-! ## `I(w)` as a midpoint sum, `Re w ≤ 2` -/

section Sum

variable (c : Nat → Int) (hc : CBd c 6) (hct : ∀ k, k ≤ 95 → c (k + 1) = ct3 k)

include hct in
set_option maxRecDepth 20000 in
/-- **`I(w)` is the midpoint sum on 1000 pieces**, within `E_tr + Σ e_j`, for every `Re w ≤ 2`, `‖w‖ ≤ N`. -/
theorem lam3I2F {N : Q} {w : Cx} (hv : R.Le w.re (R.ofQ 2)) (hN : R.Le (norm w) (R.ofQ N))
    (psE : List (Nat × Int)) (hE : runE2F N psE 0 = true) (hlE : psE.length = 1000) :
    R.Le (norm (IvCP 3 c hc w + -TFsum c w 0 1000)) (R.ofQ (Etr32G + qS (sumE psE))) := by
  have t := IvP3_trunc2G c hc hv
  have hne : psE ≠ [] := by intro h0; rw [h0] at hlE; exact absurd hlE (by decide)
  have h5 : 0 + psE.length ≤ 1000 := by rw [hlE]
  have r := runEG_int2F c hct hv hN psE 0 hne h5 hE
  have eL : Q.Eqv (mq 5) (kEnd (0 + psE.length)) := by rw [hlE]; decide
  have eI := intI_endpoints (gP_uci c w) (gP_uci c w) (gP_respG c w)
    (show Q.Eqv 0 (kEnd 0) by decide) eL (zero_abs_le 5) (mq_abs_le 5)
    (kEnd_abs (Nat.le_trans (Nat.le_add_right 0 _) h5)) (kEnd_abs h5)
  have eT : TFsum c w 0 psE.length = TFsum c w 0 1000 := by rw [hlE]
  rw [eT] at r
  exact R.le_of_eqv_of_le (norm_respects (tri2K_alg _ _ _ _ eI)) (normAddB t r)

end Sum

/-! ## The centre values and the factorisation -/

/-- The weights `2δ` and `δ³/3` of the 1000-piece grid. -/
abbrev gW2F : Q := kdel + kdel
abbrev gW3F : Q := kdel * kdel * kdel * invSucc 2

section Fac

variable (c : Nat → Int)

/-- The three centre values at `w₀ = 1 + ib`. -/
abbrev G0F (b m : Q) : Cx := gPv c (vG b) (R.ofQ m)
abbrev G1F (b m : Q) : Cx := L1G c (vG b) m
abbrev G2F (b m : Q) : Cx := L2G c (vG b) m

/-- `X(h) = 2δ G₀ + (δ³/3)(G₂ + 2hG₁ + h²G₀)`. -/
abbrev XpF (b : Q) (h : Cx) (m : Q) : Cx :=
  ofR (R.ofQ gW2F) * G0F c b m + ofR (R.ofQ gW3F) * (G2F c b m + (h + h) * G1F c b m + h * h * G0F c b m)

theorem lMid_le5F {j : Nat} (h : j < 1000) : Q.Le (kMid j) 5 := by
  show ((2 * j + 1 : Nat) : Int) * 1 ≤ 5 * 400
  omega

/-- `Φ_{w₀+h}(x) = Φ_{w₀}(x)·e^{hx}`, weighted. -/
theorem wphi_shiftF (b : Q) (h : Cx) (k : Nat) (x : R) :
    Eqv (wtG c k * ΦG (vG b + h) k x) ((wtG c k * ΦG (vG b) k x) * exp (h * ofR x)) := by
  have e : Eqv (ΦG (vG b + h) k x) (ΦG (vG b) k x * exp (h * ofR x)) :=
    eqv_trans (exp_respects (shift_algT _ _ _ _)) (exp_add _ _)
  refine eqv_trans (mul_respects (eqv_refl _) e) ?_
  exact CE.eqv [wtG c k, ΦG (vG b) k x, exp (h * ofR x)] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (fun v => by cering) (fun v => by cering)

/-- **The midpoint term factors**: `T_j(w₀ + h) = e^{h m} X(h)`. -/
theorem TLG_factorF (b : Q) (h : Cx) (j : Nat) :
    Eqv (TLF c (vG b + h) j) (exp (h * ofR (R.ofQ (kMid j))) * XpF c b h (kMid j)) := by
  have hm0 : R.Le (R.ofQ 0) (R.ofQ (kMid j)) := R.ofQ_le (kMid_nonneg j)
  generalize hE : exp (h * ofR (R.ofQ (kMid j))) = E
  have eg : Eqv (gPv c (vG b + h) (R.ofQ (kMid j))) (G0F c b (kMid j) * E) := by
    refine eqv_trans (gP_phiG c _ hm0) ?_
    refine eqv_trans (dsum_congr_le 95 fun k _ => (hE ▸ wphi_shiftF c b h k (R.ofQ (kMid j)))) ?_
    exact eqv_trans (dsum_mulr _ _ 95) (mul_respects (eqv_symm (gP_phiG c _ hm0)) (eqv_refl _))
  have eL : Eqv (L2G c (vG b + h) (kMid j))
      ((G2F c b (kMid j) + (G1F c b (kMid j) * (h + h) + G0F c b (kMid j) * (h * h))) * E) := by
    have pc : ∀ k, k ≤ 95 → Eqv (wtG c k * e2G (vG b + h) k (kMid j))
        ((wtG c k * e2G (vG b) k (kMid j) + ((wtG c k * e1G (vG b) k (kMid j)) * (h + h) +
          (wtG c k * ΦG (vG b) k (R.ofQ (kMid j))) * (h * h))) * E) := by
      intro k _
      have e : Eqv (ΦG (vG b + h) k (R.ofQ (kMid j))) (ΦG (vG b) k (R.ofQ (kMid j)) * E) :=
        hE ▸ eqv_trans (exp_respects (shift_algT _ _ _ _)) (exp_add _ _)
      exact eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) e)) (e2_shift_alg _ _ _ _ _ _)
    refine eqv_trans (dsum_congr_le 95 pc) (eqv_trans (dsum_mulr _ _ 95) (mul_respects ?_ (eqv_refl _)))
    refine eqv_trans (dsum_add' _ _ 95) (add_respects (eqv_refl _) ?_)
    refine eqv_trans (dsum_add' _ _ 95) (add_respects (dsum_mulr _ _ 95) ?_)
    exact eqv_trans (dsum_mulr _ _ 95) (mul_respects (eqv_symm (gP_phiG c _ hm0)) (eqv_refl _))
  exact eqv_trans (add_respects (mul_respects eg (eqv_refl _)) (mul_respects eL (eqv_refl _))) (tlk_alg _ _ _ _ _ _ _)

end Fac

/-! ## Balls of the centre values and the stored form -/

/-- The weighted first Taylor datum of term `k`; zero coefficients skipped. -/
def bPF (b m : Q) (k : Nat) : Bl :=
  if ct3 k = 0 then (0, 0, 0) else bRnd (bMul (ofInt (ct3 k), 0, 0) (bMul (bAG b m k) (bPhiG b m k)))

abbrev bG0F (b m : Q) : Bl := bdsum (bGG b m) 95
abbrev bG1F (b m : Q) : Bl := bdsum (bPF b m) 95
abbrev bG2F (b m : Q) : Bl := bdsum (bQG b m) 95

section Balls

variable (c : Nat → Int) (hct : ∀ k, k ≤ 95 → c (k + 1) = ct3 k)

include hct in
/-- **The three balls.** -/
theorem ballsF {b m : Q} (ha : angOKG b m = true) (hn : nodeOK m = true) :
    InBl (G0F c b m) (bG0F b m) ∧ InBl (G1F c b m) (bG1F b m) ∧ InBl (G2F c b m) (bG2F b m) := by
  have hm0 := (nodeOK_parts hn).1
  have hg : ∀ k, k ≤ 95 → InBl (wtG c k * ΦG (vG b) k (R.ofQ m)) (bGG b m k) := by
    intro k hk
    show InBl (ofZ (c (k + 1)) * _) _
    rw [hct k hk]
    unfold bGG
    split
    · rename_i h0; rw [h0]; exact ball_zeroG _
    · exact ball_rnd (ball_mul (ball_cq _ 0) (ball_PhiG hn ha k))
  have hp : ∀ k, k ≤ 95 → InBl (wtG c k * e1G (vG b) k m) (bPF b m k) := by
    intro k hk
    show InBl (ofZ (c (k + 1)) * _) _
    rw [hct k hk]
    unfold bPF
    split
    · rename_i h0; rw [h0]; exact ball_zeroG _
    · have by5 := ball_yG hn k
      have ba5 : InBl (aG (vG b) k m) (bAG b m k) := ball_add (ball_cq 1 b) (ball_neg by5)
      exact ball_rnd (ball_mul (ball_cq _ 0) (ball_mul ba5 (ball_PhiG hn ha k)))
  have hq : ∀ k, k ≤ 95 → InBl (wtG c k * e2G (vG b) k m) (bQG b m k) := by
    intro k hk
    show InBl (ofZ (c (k + 1)) * _) _
    rw [hct k hk]
    unfold bQG
    split
    · rename_i h0; rw [h0]; exact ball_zeroG _
    · have by5 := ball_yG hn k
      have ba5 : InBl (aG (vG b) k m) (bAG b m k) := ball_add (ball_cq 1 b) (ball_neg by5)
      exact ball_rnd (ball_mul (ball_cq _ 0) (ball_mul (ball_add (ball_mul ba5 ba5) (ball_neg by5)) (ball_PhiG hn ha k)))
  exact ⟨InB_respects (eqv_symm (gP_phiG c (vG b) (R.ofQ_le hm0))) (bsum_spec 95 hg), bsum_spec 95 hp, bsum_spec 95 hq⟩

end Balls

/-- The storing tolerances `10⁻¹⁴, 10⁻¹², 10⁻¹⁰` of `G₀, G₁, G₂` (beyond `m ≈ 4.7`, `e^{−λeᵐ}` is only bounded above). -/
abbrev sG0F : Q := ⟨1, 10 ^ 14, by decide⟩
abbrev sG1F : Q := ⟨1, 10 ^ 12, by decide⟩
abbrev sG2F : Q := ⟨1, 10 ^ 10, by decide⟩

/-- **The check of one piece** at the centre `1 + ib`. -/
def chkF (b : Q) (p : PD) : Bool :=
  angOKG b (kMid p.1) && nodeOK (kMid p.1) && near (bG0F b (kMid p.1)) p.2.1 sG0F &&
    near (bG1F b (kMid p.1)) p.2.2.1 sG1F && near (bG2F b (kMid p.1)) p.2.2.2 sG2F

section Chk

variable (c : Nat → Int) (hct : ∀ k, k ≤ 95 → c (k + 1) = ct3 k)

include hct in
theorem chkG_specF {b : Q} {p : PD} (h : chkF b p = true) :
    InB (G0F c b (kMid p.1)) (qS p.2.1.1) (qS p.2.1.2) sG0F ∧ InB (G1F c b (kMid p.1)) (qS p.2.2.1.1) (qS p.2.2.1.2) sG1F ∧
      InB (G2F c b (kMid p.1)) (qS p.2.2.2.1) (qS p.2.2.2.2) sG2F := by
  unfold chkF at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hn⟩, n0⟩, n1⟩, n2⟩ := h
  obtain ⟨g0, g1, g2⟩ := ballsF c hct ha hn
  exact ⟨near_spec g0 n0, near_spec g1 n1, near_spec g2 n2⟩

end Chk

/-! ## Runs -/

/-- **A run**: consecutive pieces `a, a+1, …`, each checked. -/
def runKF (b : Q) (ps : List PD) : Nat → Bool :=
  List.rec (fun _ => true) (fun p _ ih a => decide (p.1 = a) && chkF b p && ih (a + 1)) ps

theorem runKG_consF {b : Q} {p : PD} {ps : List PD} {a : Nat} (h1 : p.1 = a) (h2 : chkF b p = true)
    (h3 : runKF b ps (a + 1) = true) : runKF b (p :: ps) a = true := by
  show (decide (p.1 = a) && chkF b p && runKF b ps (a + 1)) = true
  rw [h2, h3]
  simp only [h1, decide_true, Bool.and_self]

theorem runKG_appendF (b : Q) (l1 l2 : List PD) : ∀ a, runKF b l1 a = true → runKF b l2 (a + l1.length) = true →
    runKF b (l1 ++ l2) a = true := by
  induction l1 with
  | nil => intro a _ h2; simpa using h2
  | cons p ps ih =>
    intro a h1 h2
    have h1' : (decide (p.1 = a) && chkF b p && runKF b ps (a + 1)) = true := h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1'
    obtain ⟨⟨he, hc⟩, hr⟩ := h1'
    refine runKG_consF he hc (ih (a + 1) hr ?_)
    have e : a + 1 + ps.length = a + (p :: ps).length := by simp only [List.length_cons]; omega
    rw [e]; exact h2

/-! ## Sums over a run -/

/-- `Σ_{p ∈ ps} f(m_p)` on the 1000-piece grid. -/
def lsumF (f : Q → Cx) : List PD → Cx
  | [] => ofR (R.ofQ 0)
  | p :: ps => f (kMid p.1) + lsumF f ps

theorem lsumG_congrF {f g : Q → Cx} (h : ∀ m, Eqv (f m) (g m)) : ∀ ps, Eqv (lsumF f ps) (lsumF g ps)
  | [] => eqv_refl _
  | p :: ps => add_respects (h _) (lsumG_congrF h ps)

theorem lsumG_addF (f g : Q → Cx) : ∀ ps, Eqv (lsumF (fun m => f m + g m) ps) (lsumF f ps + lsumF g ps)
  | [] => eqv_symm (zero_add' _)
  | p :: ps => eqv_trans (add_respects (eqv_refl _) (lsumG_addF f g ps)) (add4_algT _ _ _ _)

section Exp

variable (c : Nat → Int)

/-- `Σ_{p ∈ ps} e^{h m_p} X_p(h)`. -/
abbrev SsumF (b : Q) (h : Cx) (ps : List PD) : Cx := lsumF (fun m => exp (h * ofR (R.ofQ m)) * XpF c b h m) ps

/-- **For a checked run, the midpoint sum at `w₀ + h` is `Σ e^{hm} X(h)`.** -/
theorem TG_eq_SsumF (b : Q) (h : Cx) : ∀ (ps : List PD) (a : Nat), runKF b ps a = true →
    Eqv (TFsum c (vG b + h) a ps.length) (SsumF c b h ps)
  | [], _, _ => eqv_refl _
  | p :: ps, a, hr => by
    have h' : (decide (p.1 = a) && chkF b p && runKF b ps (a + 1)) = true := hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨he, _⟩, hr'⟩ := h'
    show Eqv (TLF c (vG b + h) a + TFsum c (vG b + h) (a + 1) ps.length) (_ + SsumF c b h ps)
    rw [← he]
    exact add_respects (TLG_factorF c b h p.1) (TG_eq_SsumF b h ps (p.1 + 1) (by rw [he]; exact hr'))

/-- The `k`-th coefficient term. -/
abbrev cfF (a P h M0 M1 M2 : Cx) : Cx :=
  a * P * (ofR (R.ofQ gW2F) * M0 + ofR (R.ofQ gW3F) * (M2 + (h + h) * M1 + h * h * M0))

/-- The moment `Σ mⱼᵏ G(mⱼ)` on the 1000-piece grid. -/
def momCF (k : Nat) (G : Q → Q → Cx) (b : Q) : List PD → Cx
  | [] => ofR (R.ofQ 0)
  | p :: ps => ofR (R.ofQ (Cx.qpw (kMid p.1) k)) * G b (kMid p.1) + momCF k G b ps

/-- **The polynomial with the exact moments.** -/
abbrev PexF (b : Q) (h : Cx) (K : Nat) (ps : List PD) : Cx :=
  psumK (fun k => cfF (ecoef k) (pow h k) h (momCF k (G0F c) b ps) (momCF k (G1F c) b ps) (momCF k (G2F c) b ps)) K

theorem lsum_psumF (b : Q) (h : Cx) (K : Nat) : ∀ ps : List PD,
    Eqv (lsumF (fun m => psumN ecoef (h * ofR (R.ofQ m)) K * XpF c b h m) ps) (PexF c b h K ps)
  | [] => eqv_symm (psumK_zero (fun k => zero_algT _ _ _ _ _) K)
  | p :: ps => by
    refine eqv_trans (add_respects (psumN_mul _ _ _ K) (lsum_psumF b h K ps)) ?_
    refine eqv_trans (add_respects (psumK_congr (fun k => eqv_trans (mul_respects (mul_respects (eqv_refl _)
      (pow_ofRT h (kMid p.1) k)) (eqv_refl _)) (dist_algT _ _ _ _ _ _ _ _ _)) K) (eqv_refl _)) ?_
    refine eqv_trans (eqv_symm (psumK_add _ _ K)) (psumK_congr (fun k => eqv_symm (lin_algT _ _ _ _ _ _ _ _ _ _ _)) K)

/-- **The split**: `Σ e^{hm} X = P_ex + Σ (e^{hm} − Σ_{k≤K}) X`. -/
theorem Ssum_splitF (b : Q) (h : Cx) (K : Nat) (ps : List PD) :
    Eqv (SsumF c b h ps) (PexF c b h K ps + lsumF (fun m => (exp (h * ofR (R.ofQ m)) +
      -psumN ecoef (h * ofR (R.ofQ m)) K) * XpF c b h m) ps) :=
  eqv_trans (lsumG_congrF (fun m => split_algT _ (psumN ecoef (h * ofR (R.ofQ m)) K) _) ps)
    (eqv_trans (lsumG_addF _ _ ps) (add_respects (lsum_psumF c b h K ps) (eqv_refl _)))

end Exp

/-! ## The moments as rationals -/

theorem pos400F : ∀ k, 0 < 400 ^ k
  | 0 => by decide
  | k + 1 => Nat.mul_pos (pos400F k) (by decide)

/-- `(2j + 1)^k / 400^k`. -/
def mpwF (j k : Nat) : Q := ⟨(((2 * j + 1) ^ k : Nat) : Int), 400 ^ k, pos400F k⟩

theorem qpw_lMidF (j : Nat) : ∀ k, Q.Eqv (Cx.qpw (kMid j) k) (mpwF j k)
  | 0 => by unfold Q.Eqv mpwF Cx.qpw; simp only [Nat.pow_zero]; decide
  | k + 1 => by
    have ih := qpw_lMidF j k
    unfold Q.Eqv at ih ⊢
    unfold mpwF at ih ⊢
    show (Cx.qpw (kMid j) k * kMid j).num * ((400 ^ (k + 1) : Nat) : Int) =
      (((2 * j + 1) ^ (k + 1) : Nat) : Int) * ((Cx.qpw (kMid j) k * kMid j).den : Int)
    simp only [mul_num, mul_den, Nat.pow_succ, Int.natCast_mul] at ih ⊢
    unfold kMid
    simp only []
    push_cast at ih ⊢
    have e : (Cx.qpw (kMid j) k).num * ((400 ^ k : Nat) : Int) =
        (((2 * j + 1) ^ k : Nat) : Int) * ((Cx.qpw (kMid j) k).den : Int) := ih
    push_cast at e
    calc (Cx.qpw (kMid j) k).num * (2 * (j : Int) + 1) * ((400 : Int) ^ k * 400)
        = ((Cx.qpw (kMid j) k).num * (400 : Int) ^ k) * ((2 * (j : Int) + 1) * 400) := by ring
      _ = ((2 * (j : Int) + 1) ^ k * ((Cx.qpw (kMid j) k).den : Int)) * ((2 * (j : Int) + 1) * 400) := by rw [e]
      _ = (2 * (j : Int) + 1) ^ k * (2 * (j : Int) + 1) * (((Cx.qpw (kMid j) k).den : Int) * 400) := by ring

/-- The stored moment as a rational. -/
def momQF (k : Nat) (s : Int) : Q := ⟨s, 400 ^ k * sSC, Nat.mul_pos (pos400F k) (by decide)⟩

theorem qG_termF (j k : Nat) (n s : Int) :
    Q.Eqv (Cx.qpw (kMid j) k * qS n + momQF k s) (momQF k ((((2 * j + 1) ^ k : Nat) : Int) * n + s)) := by
  have e := qpw_lMidF j k
  unfold Q.Eqv mpwF at e
  unfold Q.Eqv momQF qS
  simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul] at e ⊢
  push_cast at e ⊢
  generalize (Cx.qpw (kMid j) k).num = A at e ⊢
  generalize ((Cx.qpw (kMid j) k).den : Int) = B at e ⊢
  generalize ((2 * (j : Int) + 1) ^ k) = P at e ⊢
  generalize ((400 : Int) ^ k) = T at e ⊢
  calc (A * n * (T * 10 ^ 20) + s * (B * 10 ^ 20)) * (T * 10 ^ 20)
      = (A * T) * n * (T * 10 ^ 20 * 10 ^ 20) + s * (B * 10 ^ 20) * (T * 10 ^ 20) := by ring
    _ = (P * B) * n * (T * 10 ^ 20 * 10 ^ 20) + s * (B * 10 ^ 20) * (T * 10 ^ 20) := by rw [e]
    _ = (P * n + s) * (B * 10 ^ 20 * (T * 10 ^ 20)) := by ring

theorem qG_zeroF (k : Nat) : Q.Eqv 0 (momQF k 0) := by
  unfold Q.Eqv momQF; simp only [show (0 : Q).num = 0 from rfl, Int.zero_mul]

/-- **The moment ball**: under a checked run, `Σ mⱼᵏ G(mⱼ)` is within `ε·5ᵏ·len` of the stored moment. -/
theorem mom_ballF (G : Q → Q → Cx) {b ε : Q} (hε : Q.Le 0 ε) (fr fi : PD → Int)
    (hG : ∀ p : PD, chkF b p = true → InB (G b (kMid p.1)) (qS (fr p)) (qS (fi p)) ε) (k : Nat) :
    ∀ (ps : List PD) (a : Nat), runKF b ps a = true → a + ps.length ≤ 1000 →
      InB (momCF k G b ps) (momQF k (momSK k fr ps)) (momQF k (momSK k fi ps)) (ε * Cx.qpw 5 k * mq ps.length) := by
  intro ps
  induction ps with
  | nil =>
    intro _ _ _
    refine InB_congr (ball_cq 0 0) (qG_zeroF k) (qG_zeroF k) ?_
    show Q.Le 0 (ε * Cx.qpw 5 k * mq 0)
    exact Q.le_of_eqv (by
      unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
      push_cast; ring)
  | cons p ps ih =>
    intro a h hl
    have h' : (decide (p.1 = a) && chkF b p && runKF b ps (a + 1)) = true := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨he, hc⟩, hr⟩ := h'
    have hl' : a + 1 + ps.length ≤ 1000 := by simp only [List.length_cons] at hl; omega
    have hj : p.1 < 1000 := by simp only [List.length_cons] at hl; omega
    have t := ball_mul (ball_cq (Cx.qpw (kMid p.1) k) 0) (hG p hc)
    have rest := ih (a + 1) hr hl'
    have sum := ball_add t rest
    have m0 := qpw_nonneg (kMid_nonneg p.1) k
    have m5 := qpw_le (kMid_nonneg p.1) (lMid_le5F hj) k
    refine InB_congr sum ?_ ?_ ?_
    · show Q.Eqv (Cx.qpw (kMid p.1) k * qS (fr p) + -(0 * qS (fi p)) + momQF k (momSK k fr ps))
        (momQF k ((((2 * p.1 + 1) ^ k : Nat) : Int) * fr p + momSK k fr ps))
      exact Q.eqv_trans (Q.add_respects (show Q.Eqv (Cx.qpw (kMid p.1) k * qS (fr p) + -(0 * qS (fi p)))
        (Cx.qpw (kMid p.1) k * qS (fr p)) by qrc0) (Q.eqv_refl _)) (qG_termF _ _ _ _)
    · show Q.Eqv (Cx.qpw (kMid p.1) k * qS (fi p) + 0 * qS (fr p) + momQF k (momSK k fi ps))
        (momQF k ((((2 * p.1 + 1) ^ k : Nat) : Int) * fi p + momSK k fi ps))
      exact Q.eqv_trans (Q.add_respects (show Q.Eqv (Cx.qpw (kMid p.1) k * qS (fi p) + 0 * qS (fr p))
        (Cx.qpw (kMid p.1) k * qS (fi p)) by qrc0) (Q.eqv_refl _)) (qG_termF _ _ _ _)
    · show Q.Le ((Q.abs (Cx.qpw (kMid p.1) k) + Q.abs 0) * ε + (Q.abs (qS (fr p)) + Q.abs (qS (fi p))) * 0 + 0 * ε +
          ε * Cx.qpw 5 k * mq ps.length) (ε * Cx.qpw 5 k * mq (ps.length + 1))
      have e1 : Q.Eqv ((Q.abs (Cx.qpw (kMid p.1) k) + Q.abs 0) * ε + (Q.abs (qS (fr p)) + Q.abs (qS (fi p))) * 0 + 0 * ε)
          (Cx.qpw (kMid p.1) k * ε) := by
        refine Q.eqv_trans ?_ (Q.mul_respects (Q.abs_of_nonneg m0) (Q.eqv_refl _))
        generalize Q.abs (Cx.qpw (kMid p.1) k) = X; generalize Q.abs (qS (fr p)) + Q.abs (qS (fi p)) = Y
        show Q.Eqv ((X + Q.abs 0) * ε + Y * 0 + 0 * ε) (X * ε)
        rw [show Q.abs 0 = 0 from rfl]
        qrc0
      refine Q.le_trans (Q.add_le_add (Q.le_of_eqv e1) (Q.le_refl _)) ?_
      refine Q.le_trans (Q.add_le_add (Q.mul_le_mul m0 m5 hε (Q.le_refl ε)) (Q.le_refl _)) (Q.le_of_eqv ?_)
      generalize Cx.qpw 5 k = c
      unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den]
      push_cast
      ring

section Cert

variable (c : Nat → Int) (hct : ∀ k, k ≤ 95 → c (k + 1) = ct3 k)

include hct in
/-- **The moments of a certified run of 1000 pieces**, for `G₀, G₁, G₂`. -/
theorem mom_certF {b : Q} {ps : List PD} (h : runKF b ps 0 = true) (hl : ps.length = 1000) (k : Nat) :
    InB (momCF k (G0F c) b ps) (momQF k (momSK k (fun p => p.2.1.1) ps)) (momQF k (momSK k (fun p => p.2.1.2) ps))
        (sG0F * Cx.qpw 5 k * mq 1000) ∧
      InB (momCF k (G1F c) b ps) (momQF k (momSK k (fun p => p.2.2.1.1) ps)) (momQF k (momSK k (fun p => p.2.2.1.2) ps))
        (sG1F * Cx.qpw 5 k * mq 1000) ∧
      InB (momCF k (G2F c) b ps) (momQF k (momSK k (fun p => p.2.2.2.1) ps)) (momQF k (momSK k (fun p => p.2.2.2.2) ps))
        (sG2F * Cx.qpw 5 k * mq 1000) := by
  have hl' : 0 + ps.length ≤ 1000 := by omega
  have r0 := mom_ballF (G0F c) (by decide) _ _ (fun p hp => (chkG_specF c hct hp).1) k ps 0 h hl'
  have r1 := mom_ballF (G1F c) (by decide) _ _ (fun p hp => (chkG_specF c hct hp).2.1) k ps 0 h hl'
  have r2 := mom_ballF (G2F c) (by decide) _ _ (fun p hp => (chkG_specF c hct hp).2.2) k ps 0 h hl'
  rw [hl] at r0 r1 r2
  exact ⟨r0, r1, r2⟩

/-- The bounds of the stored values, and of `X(h)`. -/
abbrev gbG0F (p : PD) : Q := sG0F + (Q.abs (qS p.2.1.1) + Q.abs (qS p.2.1.2))
abbrev gbG1F (p : PD) : Q := sG1F + (Q.abs (qS p.2.2.1.1) + Q.abs (qS p.2.2.1.2))
abbrev gbG2F (p : PD) : Q := sG2F + (Q.abs (qS p.2.2.2.1) + Q.abs (qS p.2.2.2.2))
abbrev XBpF (ρ : Q) (p : PD) : Q := gW2F * gbG0F p + gW3F * (gbG2F p + (ρ + ρ) * gbG1F p + ρ * ρ * gbG0F p)

def XBsumF (ρ : Q) : List PD → Q
  | [] => 0
  | p :: ps => XBpF ρ p + XBsumF ρ ps

include hct in
theorem xb_leF {b : Q} {p : PD} (hc : chkF b p = true) {h : Cx} {ρ : Q} (hρ : R.Le (norm h) (R.ofQ ρ)) :
    R.Le (norm (XpF c b h (kMid p.1))) (R.ofQ (XBpF ρ p)) := by
  obtain ⟨g0, g1, g2⟩ := chkG_specF c hct hc
  have n0 := normG_le g0
  have n1 := normG_le g1
  have n2 := normG_le g2
  exact normAddB (normMulB (normWq (by decide)) n0) (normMulB (normWq (by decide))
    (normAddB (normAddB n2 (normMulB (normAddB hρ hρ) n1)) (normMulB (normMulB hρ hρ) n0)))

include hct in
/-- **The tail**: `‖Σⱼ (e^{hm_j} − Σ_{k≤K})X_j‖ ≤ T_K(ρ)·Σⱼ X̄ⱼ`. -/
theorem tail_boundF (b : Q) {h : Cx} {ρ eR : Q} (hρ : R.Le (norm h) (R.ofQ ρ))
    (heR : R.Le (R.exp (R.ofQ (ρ * 5))) (R.ofQ eR)) (K : Nat) (hT : Q.Le 0 (TBk ρ eR K)) :
    ∀ (ps : List PD) (a : Nat), runKF b ps a = true → a + ps.length ≤ 1000 →
      R.Le (norm (lsumF (fun m => (exp (h * ofR (R.ofQ m)) + -psumN ecoef (h * ofR (R.ofQ m)) K) * XpF c b h m) ps))
        (R.ofQ (TBk ρ eR K * XBsumF ρ ps)) := by
  intro ps
  induction ps with
  | nil =>
    intro _ _ _
    refine R.le_trans (normWq (Q.le_refl 0)) (R.ofQ_le (Q.le_of_eqv ?_))
    show Q.Eqv 0 (TBk ρ eR K * 0); qrc0
  | cons p ps ih =>
    intro a hr hl
    have h' : (decide (p.1 = a) && chkF b p && runKF b ps (a + 1)) = true := hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨he, hc⟩, hr'⟩ := h'
    have hl' : a + 1 + ps.length ≤ 1000 := by simp only [List.length_cons] at hl; omega
    have hj : p.1 < 1000 := by simp only [List.length_cons] at hl; omega
    have t := normMulB (rem_boundK hρ heR (kMid_nonneg p.1) (lMid_le5F hj) K) (xb_leF c hct hc hρ)
    refine R.le_trans (normAddB t (ih (a + 1) hr' hl')) (R.ofQ_le (Q.le_of_eqv ?_))
    show Q.Eqv (TBk ρ eR K * XBpF ρ p + TBk ρ eR K * XBsumF ρ ps) (TBk ρ eR K * (XBpF ρ p + XBsumF ρ ps))
    generalize TBk ρ eR K = T; generalize XBpF ρ p = x; generalize XBsumF ρ ps = y
    qrc0

end Cert

/-! ## The rational polynomial and the model -/

/-- The `k`-th moment error. -/
abbrev mErrF (ρ r0 r1 r2 : Q) (k : Nat) : Q :=
  tm (mq 1) k * Cx.qpw ρ k * (gW2F * r0 + gW3F * (r2 + (ρ + ρ) * r1 + ρ * ρ * r0))

/-- The radii of the certified moments at degree `k`. -/
abbrev radG0F (k : Nat) : Q := sG0F * Cx.qpw 5 k * mq 1000
abbrev radG1F (k : Nat) : Q := sG1F * Cx.qpw 5 k * mq 1000
abbrev radG2F (k : Nat) : Q := sG2F * Cx.qpw 5 k * mq 1000

/-- **The rational polynomial** `P_b(h)`. -/
abbrev PratF (h : Cx) (K : Nat) (ps : List PD) : Cx :=
  psumK (fun k => cfF (ecoef k) (pow h k) h
    (cq (momQF k (momSK k (fun p => p.2.1.1) ps)) (momQF k (momSK k (fun p => p.2.1.2) ps)))
    (cq (momQF k (momSK k (fun p => p.2.2.1.1) ps)) (momQF k (momSK k (fun p => p.2.2.1.2) ps)))
    (cq (momQF k (momSK k (fun p => p.2.2.2.1) ps)) (momQF k (momSK k (fun p => p.2.2.2.2) ps)))) K

/-- The moment error of the whole polynomial. -/
abbrev MomErrF (ρ : Q) (K : Nat) : Q := qsumK (fun k => mErrF ρ (radG0F k) (radG1F k) (radG2F k) k) K

section Model

variable (c : Nat → Int) (hc : CBd c 6) (hct : ∀ k, k ≤ 95 → c (k + 1) = ct3 k)

include hct in
/-- **Replacing the moments by the stored rationals.** -/
theorem mom_errF {b : Q} {ps : List PD} (hr : runKF b ps 0 = true) (hl : ps.length = 1000) {h : Cx} {ρ : Q}
    (hρ : R.Le (norm h) (R.ofQ ρ)) (K : Nat) :
    R.Le (norm (PexF c b h K ps + -PratF h K ps)) (R.ofQ (MomErrF ρ K)) := by
  refine R.le_of_eqv_of_le (norm_respects (psumK_sub _ _ K)) (norm_psumK (fun k => ?_) K)
  obtain ⟨m0, m1, m2⟩ := mom_certF c hct hr hl k
  refine R.le_of_eqv_of_le (norm_respects (cflin_alg _ _ _ _ _ _ _ _ _ _ _)) ?_
  exact normMulB (normMulB (normWq (tm_nonneg 1 k)) (norm_pow_le hρ k))
    (normAddB (normMulB (normWq (by decide)) m0) (normMulB (normWq (by decide))
      (normAddB (normAddB m2 (normMulB (normAddB hρ hρ) m1)) (normMulB (normMulB hρ hρ) m0))))

/-- The model error of an error run and a value run. -/
abbrev EmF (psE : List (Nat × Int)) (ps : List PD) (ρ eR : Q) (K : Nat) : Q :=
  (Etr32G + qS (sumE psE)) + (TBk ρ eR K * XBsumF ρ ps + MomErrF ρ K)

include hct in
/-- **The model of `I(w)` around a centre `1 + ib`**, from an error run `psE` and a value run `ps` of 1000 pieces. -/
theorem I_modelF {N b : Q} {ps : List PD} (hr : runKF b ps 0 = true) (hl : ps.length = 1000)
    (psE : List (Nat × Int)) (hE : runE2F N psE 0 = true) (hlE : psE.length = 1000) {h : Cx} {ρ eR : Q}
    (hρ : R.Le (norm h) (R.ofQ ρ)) (heR : R.Le (R.exp (R.ofQ (ρ * 5))) (R.ofQ eR))
    (hv : R.Le (vG b + h).re (R.ofQ 2)) (hN : R.Le (norm (vG b + h)) (R.ofQ N)) (K : Nat)
    (hT : Q.Le 0 (TBk ρ eR K)) :
    R.Le (norm (IvCP 3 c hc (vG b + h) + -PratF h K ps)) (R.ofQ (EmF psE ps ρ eR K)) := by
  have t1 := lam3I2F c hc hct hv hN psE hE hlE
  have eT : TFsum c (vG b + h) 0 1000 = TFsum c (vG b + h) 0 ps.length := by rw [hl]
  have eS := TG_eq_SsumF c b h ps 0 hr
  have t1' : R.Le (norm (IvCP 3 c hc (vG b + h) + -SsumF c b h ps)) (R.ofQ (Etr32G + qS (sumE psE))) := by
    rw [eT] at t1
    exact R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm eS)))) t1
  have t3 : R.Le (norm (SsumF c b h ps + -PexF c b h K ps)) (R.ofQ (TBk ρ eR K * XBsumF ρ ps)) :=
    R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (Ssum_splitF c b h K ps) (eqv_refl _)) (spt_alg _ _)))
      (tail_boundF c hct b hρ heR K hT ps 0 hr (by rw [hl]))
  have t4 := mom_errF c hct hr hl hρ K
  exact R.le_of_eqv_of_le (norm_respects (chainL_alg _ _ _ _)) (normAddB t1' (normAddB t3 t4))

end Model

end TDLean.Millennium.BSD.MCx
