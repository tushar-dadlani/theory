/-
  TDLean.Constructive.CxLamModel -- **W1401a: `I(w)` for `Λ(s, χ₅)` as an explicit polynomial on a disc** (move 21,
  explicit formula, step E7c-ii-5).

  UNCONDITIONAL. The `ξ` model of W280–W281 (`Cx.CxThetaSeries`, `Cx.CxThetaCoef`, `Cx.CxThetaModel`), redone for the
  six weighted theta terms of `χ₅` on the 1000-piece grid of W1400. For a centre `w₀ = 1/4 + ib` and `w = w₀ + h`:
  * **`Cx.TLk_factor`**: every theta term factors as `Φ_{w₀+h}(m) = Φ_{w₀}(m) e^{hm}`, so the midpoint term of piece
    `j` is `T_j(w₀ + h) = e^{h m_j} X_j(h)`, `X_j(h) = 2δ G₀ + (δ³/3)(G₂ + 2hG₁ + h²G₀)` with the centre values
    `G₀ = gL_{w₀}(m)`, `G₁ = L₁(w₀, m)`, `G₂ = L₂(w₀, m)` (`Cx.G0L`, `Cx.G1L`, `Cx.G2L`);
  * the stored data of a piece, `(j, G₀, G₁, G₂)` at scale `10²⁰`, checked against certified balls (`Cx.chkK`,
    `Cx.chkK_spec`), and runs of checked pieces (`Cx.runK`); **`Cx.Tk_eq_Ssum`**: for a checked run the midpoint
    sum at `w₀ + h` is `Σⱼ e^{h m_j} X_j(h)`;
  * expanding `e^{hm}` to degree `K` (`Cx.Ssum_splitK`), the moments `Σⱼ m_jᵏ G_i(m_j)` within `ε·5ᵏ·1000` of the
    stored rationals (`Cx.mom_certK`), the tail `T_K(ρ) = (5ρ)^{K+1}e^{5ρ}/(K+1)!` (`Cx.tail_boundK`);
  * **`Cx.I_modelK`**: `‖I(w₀ + h) − P_b(h)‖ ≤ 56·U28 + Σ e_j + T_K(ρ)·Σⱼ X̄ⱼ(ρ) + M_K(ρ)` for `‖h‖ ≤ ρ`,
    `Re(w₀ + h) ≤ 1`, `‖w₀ + h‖ ≤ 10`, where `P_b` (`Cx.PratK`) has rational coefficients computed from the stored
    integers.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLamEval1
import TDLean.Constructive.CxThetaModel
import TDLean.Core.Ring
import TDLean.Core.CompileRec

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The centre values and the factorisation -/

/-- The weights `2δ` and `δ³/3` of the 1000-piece grid. -/
abbrev kW2 : Q := kdel + kdel
abbrev kW3 : Q := kdel * kdel * kdel * invSucc 2

/-- The three centre values at `w₀ = 1/4 + ib`. -/
abbrev G0L (b m : Q) : Cx := gLv ch5 (vB b) (R.ofQ m)
abbrev G1L (b m : Q) : Cx := L1 (vB b) m
abbrev G2L (b m : Q) : Cx := L2 (vB b) m

/-- `X(h) = 2δ G₀ + (δ³/3)(G₂ + 2hG₁ + h²G₀)`. -/
abbrev XpL (b : Q) (h : Cx) (m : Q) : Cx :=
  ofR (R.ofQ kW2) * G0L b m + ofR (R.ofQ kW3) * (G2L b m + (h + h) * G1L b m + h * h * G0L b m)

theorem kMid_nonneg (j : Nat) : Q.Le 0 (kMid j) := by
  show (0 : Int) * 400 ≤ ((2 * j + 1 : Nat) : Int) * 1
  omega

theorem kMid_le5 {j : Nat} (h : j < 1000) : Q.Le (kMid j) 5 := by
  show ((2 * j + 1 : Nat) : Int) * 1 ≤ 5 * 400
  omega

/-- `Φ_{w₀+h}(x) = Φ_{w₀}(x)·e^{hx}`, weighted. -/
theorem wphi_shift (b : Q) (h : Cx) (c : Nat) (x : R) :
    Eqv (wt5 c * Φ5 (vB b + h) c x) ((wt5 c * Φ5 (vB b) c x) * exp (h * ofR x)) := by
  have e : Eqv (Φ5 (vB b + h) c x) (Φ5 (vB b) c x * exp (h * ofR x)) :=
    eqv_trans (exp_respects (shift_algT _ _ _ _)) (exp_add _ _)
  refine eqv_trans (mul_respects (eqv_refl _) e) ?_
  exact CE.eqv [wt5 c, Φ5 (vB b) c x, exp (h * ofR x)] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (fun v => by cering) (fun v => by cering)

theorem e2_shift_alg (W w0 h Y P E : Cx) :
    Eqv (W * ((((w0 + h) + -Y) * ((w0 + h) + -Y) + -Y) * (P * E)))
      ((W * (((w0 + -Y) * (w0 + -Y) + -Y) * P) + ((W * ((w0 + -Y) * P)) * (h + h) + (W * P) * (h * h))) * E) :=
  CE.eqv [W, w0, h, Y, P, E]
    (e1 := .mul (.var 0) (.mul (.add (.mul (.add (.add (.var 1) (.var 2)) (.neg (.var 3)))
      (.add (.add (.var 1) (.var 2)) (.neg (.var 3)))) (.neg (.var 3))) (.mul (.var 4) (.var 5))))
    (e2 := .mul (.add (.mul (.var 0) (.mul (.add (.mul (.add (.var 1) (.neg (.var 3))) (.add (.var 1) (.neg (.var 3))))
      (.neg (.var 3))) (.var 4))) (.add (.mul (.mul (.var 0) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4)))
      (.add (.var 2) (.var 2))) (.mul (.mul (.var 0) (.var 4)) (.mul (.var 2) (.var 2))))) (.var 5))
    (fun v => by cering) (fun v => by cering)

theorem tlk_alg (G0 G1 G2 E h W2 W3 : Cx) :
    Eqv ((G0 * E) * W2 + ((G2 + (G1 * (h + h) + G0 * (h * h))) * E) * W3)
      (E * (W2 * G0 + W3 * (G2 + (h + h) * G1 + h * h * G0))) :=
  CE.eqv [G0, G1, G2, E, h, W2, W3]
    (e1 := .add (.mul (.mul (.var 0) (.var 3)) (.var 5)) (.mul (.mul (.add (.var 2) (.add (.mul (.var 1)
      (.add (.var 4) (.var 4))) (.mul (.var 0) (.mul (.var 4) (.var 4))))) (.var 3)) (.var 6)))
    (e2 := .mul (.var 3) (.add (.mul (.var 5) (.var 0)) (.mul (.var 6) (.add (.add (.var 2)
      (.mul (.add (.var 4) (.var 4)) (.var 1))) (.mul (.mul (.var 4) (.var 4)) (.var 0))))))
    (fun v => by cering) (fun v => by cering)

/-- **The midpoint term factors**: `T_j(w₀ + h) = e^{h m} X(h)`. -/
theorem TLk_factor (b : Q) (h : Cx) (j : Nat) :
    Eqv (TLk (vB b + h) j) (exp (h * ofR (R.ofQ (kMid j))) * XpL b h (kMid j)) := by
  have hm0 : R.Le (R.ofQ 0) (R.ofQ (kMid j)) := R.ofQ_le (kMid_nonneg j)
  generalize hE : exp (h * ofR (R.ofQ (kMid j))) = E
  have eg : Eqv (gLv ch5 (vB b + h) (R.ofQ (kMid j))) (G0L b (kMid j) * E) := by
    refine eqv_trans (gL_g5 _ hm0) ?_
    refine eqv_trans (dsum_congr_le 5 fun c _ => (hE ▸ wphi_shift b h c (R.ofQ (kMid j)))) ?_
    exact eqv_trans (dsum_mulr _ _ 5) (mul_respects (eqv_symm (gL_g5 _ hm0)) (eqv_refl _))
  have eL : Eqv (L2 (vB b + h) (kMid j)) ((G2L b (kMid j) + (G1L b (kMid j) * (h + h) + G0L b (kMid j) * (h * h))) * E) := by
    have pc : ∀ c, c ≤ 5 → Eqv (wt5 c * e2T (vB b + h) c (kMid j))
        ((wt5 c * e2T (vB b) c (kMid j) + ((wt5 c * e1T (vB b) c (kMid j)) * (h + h) +
          (wt5 c * Φ5 (vB b) c (R.ofQ (kMid j))) * (h * h))) * E) := by
      intro c _
      have e : Eqv (Φ5 (vB b + h) c (R.ofQ (kMid j))) (Φ5 (vB b) c (R.ofQ (kMid j)) * E) :=
        hE ▸ eqv_trans (exp_respects (shift_algT _ _ _ _)) (exp_add _ _)
      exact eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) e)) (e2_shift_alg _ _ _ _ _ _)
    refine eqv_trans (dsum_congr_le 5 pc) (eqv_trans (dsum_mulr _ _ 5) (mul_respects ?_ (eqv_refl _)))
    refine eqv_trans (dsum_add' _ _ 5) (add_respects (eqv_refl _) ?_)
    refine eqv_trans (dsum_add' _ _ 5) (add_respects (dsum_mulr _ _ 5) ?_)
    exact eqv_trans (dsum_mulr _ _ 5) (mul_respects (eqv_symm (gL_g5 _ hm0)) (eqv_refl _))
  exact eqv_trans (add_respects (mul_respects eg (eqv_refl _)) (mul_respects eL (eqv_refl _))) (tlk_alg _ _ _ _ _ _ _)

/-! ## Balls of the centre values and the stored form -/

/-- The weighted first Taylor datum of term `c`; the zero weight is skipped. -/
abbrev bP5 (b m : Q) (c : Nat) : Bl :=
  if ch5 (c + 1) = 0 then (0, 0, 0) else bMul (bW5 c) (bMul (bA5 b c m) (bTm b m c))

abbrev bG0L (b m : Q) : Bl := bdsum (bG5 b m) 5
abbrev bG1L (b m : Q) : Bl := bdsum (bP5 b m) 5
abbrev bG2L (b m : Q) : Bl := bdsum (bQ5 b m) 5

/-- **The three balls.** -/
theorem ballsL {b m : Q} (ha : angOK b m = true) (hm0 : Q.Le 0 m) (ht : ∀ c, c ≤ 5 → tvOK m c = true) :
    InBl (G0L b m) (bG0L b m) ∧ InBl (G1L b m) (bG1L b m) ∧ InBl (G2L b m) (bG2L b m) := by
  have mo : ∀ c, c ≤ 5 → ch5 (c + 1) ≠ 0 → mOK (c5L c) (c5U c) m = true := by
    intro c hc h0; have := ht c hc; unfold tvOK at this; simpa [h0] using this
  have hg : ∀ c, c ≤ 5 → InBl (wt5 c * Φ5 (vB b) c (R.ofQ m)) (bG5 b m c) := by
    intro c hc
    show InBl _ (if ch5 (c + 1) = 0 then (0, 0, 0) else _)
    split
    · rename_i h0; exact ball_zero_w h0 _
    · rename_i h0
      obtain ⟨cl, cu⟩ := C5_bounds c
      have e := g_enc cl cu (mo c hc h0) ha
      exact ball_mul (ball_cq _ 0) (ball_of_box e.1.1 e.1.2 e.2.1 e.2.2)
  have hp : ∀ c, c ≤ 5 → InBl (wt5 c * e1T (vB b) c m) (bP5 b m c) := by
    intro c hc
    show InBl _ (if ch5 (c + 1) = 0 then (0, 0, 0) else _)
    split
    · rename_i h0; exact ball_zero_w h0 _
    · rename_i h0
      obtain ⟨cl, cu⟩ := C5_bounds c
      have e := g_enc cl cu (mo c hc h0) ha
      have y := gy_bounds cl cu (mo c hc h0)
      have by5 : InBl (ofR (y5 c m)) (bY5 c m) := ball_real y.1 y.2
      have ba5 : InBl (a5 (vB b) c m) (bA5 b c m) := ball_add (ball_cq (invSucc 3) b) (ball_neg by5)
      exact ball_mul (ball_cq _ 0) (ball_mul ba5 (ball_of_box e.1.1 e.1.2 e.2.1 e.2.2))
  have hq : ∀ c, c ≤ 5 → InBl (wt5 c * e2T (vB b) c m) (bQ5 b m c) := by
    intro c hc
    show InBl _ (if ch5 (c + 1) = 0 then (0, 0, 0) else _)
    split
    · rename_i h0; exact ball_zero_w h0 _
    · rename_i h0
      obtain ⟨cl, cu⟩ := C5_bounds c
      have e := g_enc cl cu (mo c hc h0) ha
      have y := gy_bounds cl cu (mo c hc h0)
      have by5 : InBl (ofR (y5 c m)) (bY5 c m) := ball_real y.1 y.2
      have ba5 : InBl (a5 (vB b) c m) (bA5 b c m) := ball_add (ball_cq (invSucc 3) b) (ball_neg by5)
      exact ball_mul (ball_cq _ 0) (ball_mul (ball_add (ball_mul ba5 ba5) (ball_neg by5))
        (ball_of_box e.1.1 e.1.2 e.2.1 e.2.2))
  exact ⟨InB_respects (eqv_symm (gL_g5 (vB b) (R.ofQ_le hm0))) (bsum_spec 5 hg), bsum_spec 5 hp, bsum_spec 5 hq⟩

/-- The storing tolerances `10⁻¹⁶, 10⁻¹², 10⁻⁹` of `G₀, G₁, G₂` (the radii of `G₁`, `G₂` reach `7·10⁻¹⁴`, `1.6·10⁻¹⁰` near `m = 5`, where `e^{−Ce^m}` is only bounded above; they enter with the weight `δ³/3 ≈ 5·10⁻⁹`). -/
abbrev sL0 : Q := ⟨1, 10 ^ 16, by decide⟩
abbrev sL1 : Q := ⟨1, 10 ^ 12, by decide⟩
abbrev sL2 : Q := ⟨1, 10 ^ 9, by decide⟩

/-- **The check of one piece** at the centre `1/4 + ib`. -/
def chkK (b : Q) (p : PD) : Bool :=
  angOK b (kMid p.1) && all6 (tvOK (kMid p.1)) && near (bG0L b (kMid p.1)) p.2.1 sL0 &&
    near (bG1L b (kMid p.1)) p.2.2.1 sL1 && near (bG2L b (kMid p.1)) p.2.2.2 sL2

theorem chkK_spec {b : Q} {p : PD} (h : chkK b p = true) :
    InB (G0L b (kMid p.1)) (qS p.2.1.1) (qS p.2.1.2) sL0 ∧ InB (G1L b (kMid p.1)) (qS p.2.2.1.1) (qS p.2.2.1.2) sL1 ∧
      InB (G2L b (kMid p.1)) (qS p.2.2.2.1) (qS p.2.2.2.2) sL2 := by
  unfold chkK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, ht⟩, n0⟩, n1⟩, n2⟩ := h
  obtain ⟨g0, g1, g2⟩ := ballsL ha (kMid_nonneg _) (all6_spec ht)
  exact ⟨near_spec g0 n0, near_spec g1 n1, near_spec g2 n2⟩

/-! ## Runs -/

/-- **A run**: consecutive pieces `a, a+1, …`, each checked. -/
def runK (b : Q) (ps : List PD) : Nat → Bool :=
  List.rec (fun _ => true) (fun p _ ih a => decide (p.1 = a) && chkK b p && ih (a + 1)) ps

theorem runK_nil (b : Q) (a : Nat) : runK b [] a = true := rfl

theorem runK_cons {b : Q} {p : PD} {ps : List PD} {a : Nat} (h1 : p.1 = a) (h2 : chkK b p = true)
    (h3 : runK b ps (a + 1) = true) : runK b (p :: ps) a = true := by
  show (decide (p.1 = a) && chkK b p && runK b ps (a + 1)) = true
  rw [h2, h3]
  simp only [h1, decide_true, Bool.and_self]

theorem runK_append (b : Q) (l1 l2 : List PD) : ∀ a, runK b l1 a = true → runK b l2 (a + l1.length) = true →
    runK b (l1 ++ l2) a = true := by
  induction l1 with
  | nil => intro a _ h2; simpa using h2
  | cons p ps ih =>
    intro a h1 h2
    have h1' : (decide (p.1 = a) && chkK b p && runK b ps (a + 1)) = true := h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1'
    obtain ⟨⟨he, hc⟩, hr⟩ := h1'
    refine runK_cons he hc (ih (a + 1) hr ?_)
    have e : a + 1 + ps.length = a + (p :: ps).length := by simp only [List.length_cons]; omega
    rw [e]; exact h2

/-! ## Sums over a run -/

/-- `Σ_{p ∈ ps} f(m_p)` on the 1000-piece grid. -/
def lsumK (f : Q → Cx) : List PD → Cx
  | [] => ofR (R.ofQ 0)
  | p :: ps => f (kMid p.1) + lsumK f ps

theorem lsumK_congr {f g : Q → Cx} (h : ∀ m, Eqv (f m) (g m)) : ∀ ps, Eqv (lsumK f ps) (lsumK g ps)
  | [] => eqv_refl _
  | p :: ps => add_respects (h _) (lsumK_congr h ps)

theorem lsumK_add (f g : Q → Cx) : ∀ ps, Eqv (lsumK (fun m => f m + g m) ps) (lsumK f ps + lsumK g ps)
  | [] => eqv_symm (zero_add' _)
  | p :: ps => eqv_trans (add_respects (eqv_refl _) (lsumK_add f g ps)) (add4_algT _ _ _ _)

/-- `Σ_{p ∈ ps} e^{h m_p} X_p(h)`. -/
abbrev SsumK (b : Q) (h : Cx) (ps : List PD) : Cx := lsumK (fun m => exp (h * ofR (R.ofQ m)) * XpL b h m) ps

/-- **For a checked run, the midpoint sum at `w₀ + h` is `Σ e^{hm} X(h)`.** -/
theorem Tk_eq_Ssum (b : Q) (h : Cx) : ∀ (ps : List PD) (a : Nat), runK b ps a = true →
    Eqv (Tksum (vB b + h) a ps.length) (SsumK b h ps)
  | [], _, _ => eqv_refl _
  | p :: ps, a, hr => by
    have h' : (decide (p.1 = a) && chkK b p && runK b ps (a + 1)) = true := hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨he, _⟩, hr'⟩ := h'
    show Eqv (TLk (vB b + h) a + Tksum (vB b + h) (a + 1) ps.length) (_ + SsumK b h ps)
    rw [← he]
    exact add_respects (TLk_factor b h p.1) (Tk_eq_Ssum b h ps (p.1 + 1) (by rw [he]; exact hr'))

/-! ## The degree expansion -/

/-- The `k`-th coefficient term. -/
abbrev cfL (a P h M0 M1 M2 : Cx) : Cx :=
  a * P * (ofR (R.ofQ kW2) * M0 + ofR (R.ofQ kW3) * (M2 + (h + h) * M1 + h * h * M0))

/-- The moment `Σ mⱼᵏ G(mⱼ)` on the 1000-piece grid. -/
def momCK (k : Nat) (G : Q → Q → Cx) (b : Q) : List PD → Cx
  | [] => ofR (R.ofQ 0)
  | p :: ps => ofR (R.ofQ (qpw (kMid p.1) k)) * G b (kMid p.1) + momCK k G b ps

/-- **The polynomial with the exact moments.** -/
abbrev PexK (b : Q) (h : Cx) (K : Nat) (ps : List PD) : Cx :=
  psumK (fun k => cfL (ecoef k) (pow h k) h (momCK k G0L b ps) (momCK k G1L b ps) (momCK k G2L b ps)) K

theorem lsum_psumK (b : Q) (h : Cx) (K : Nat) : ∀ ps : List PD,
    Eqv (lsumK (fun m => psumN ecoef (h * ofR (R.ofQ m)) K * XpL b h m) ps) (PexK b h K ps)
  | [] => eqv_symm (psumK_zero (fun k => zero_algT _ _ _ _ _) K)
  | p :: ps => by
    refine eqv_trans (add_respects (psumN_mul _ _ _ K) (lsum_psumK b h K ps)) ?_
    refine eqv_trans (add_respects (psumK_congr (fun k => eqv_trans (mul_respects (mul_respects (eqv_refl _)
      (pow_ofRT h (kMid p.1) k)) (eqv_refl _)) (dist_algT _ _ _ _ _ _ _ _ _)) K) (eqv_refl _)) ?_
    refine eqv_trans (eqv_symm (psumK_add _ _ K)) (psumK_congr (fun k => eqv_symm (lin_algT _ _ _ _ _ _ _ _ _ _ _)) K)

/-- **The split**: `Σ e^{hm} X = P_ex + Σ (e^{hm} − Σ_{k≤K}) X`. -/
theorem Ssum_splitK (b : Q) (h : Cx) (K : Nat) (ps : List PD) :
    Eqv (SsumK b h ps) (PexK b h K ps + lsumK (fun m => (exp (h * ofR (R.ofQ m)) +
      -psumN ecoef (h * ofR (R.ofQ m)) K) * XpL b h m) ps) :=
  eqv_trans (lsumK_congr (fun m => split_algT _ (psumN ecoef (h * ofR (R.ofQ m)) K) _) ps)
    (eqv_trans (lsumK_add _ _ ps) (add_respects (lsum_psumK b h K ps) (eqv_refl _)))

/-! ## The moments as rationals -/

theorem pos400 : ∀ k, 0 < 400 ^ k
  | 0 => by decide
  | k + 1 => Nat.mul_pos (pos400 k) (by decide)

/-- `(2j + 1)^k / 400^k`. -/
def mpwK (j k : Nat) : Q := ⟨(((2 * j + 1) ^ k : Nat) : Int), 400 ^ k, pos400 k⟩

set_option maxRecDepth 8000 in
theorem qpw_kMid (j : Nat) : ∀ k, Q.Eqv (qpw (kMid j) k) (mpwK j k)
  | 0 => by unfold Q.Eqv mpwK qpw; simp only [Nat.pow_zero]; decide
  | k + 1 => by
    have ih := qpw_kMid j k
    unfold Q.Eqv at ih ⊢
    unfold mpwK at ih ⊢
    show (qpw (kMid j) k * kMid j).num * ((400 ^ (k + 1) : Nat) : Int) =
      (((2 * j + 1) ^ (k + 1) : Nat) : Int) * ((qpw (kMid j) k * kMid j).den : Int)
    simp only [mul_num, mul_den, Nat.pow_succ, Int.natCast_mul] at ih ⊢
    unfold kMid
    simp only []
    push_cast at ih ⊢
    have e : (qpw (kMid j) k).num * ((400 ^ k : Nat) : Int) =
        (((2 * j + 1) ^ k : Nat) : Int) * ((qpw (kMid j) k).den : Int) := ih
    push_cast at e
    calc (qpw (kMid j) k).num * (2 * (j : Int) + 1) * ((400 : Int) ^ k * 400)
        = ((qpw (kMid j) k).num * (400 : Int) ^ k) * ((2 * (j : Int) + 1) * 400) := by iring
      _ = ((2 * (j : Int) + 1) ^ k * ((qpw (kMid j) k).den : Int)) * ((2 * (j : Int) + 1) * 400) := by rw [e]
      _ = (2 * (j : Int) + 1) ^ k * (2 * (j : Int) + 1) * (((qpw (kMid j) k).den : Int) * 400) := by iring

/-- The integer moment `Σ (2j+1)^k f(p)`. -/
def momSK (k : Nat) (f : PD → Int) : List PD → Int
  | [] => 0
  | p :: ps => (((2 * p.1 + 1) ^ k : Nat) : Int) * f p + momSK k f ps

/-- The stored moment as a rational. -/
def momQK (k : Nat) (s : Int) : Q := ⟨s, 400 ^ k * sSC, Nat.mul_pos (pos400 k) (by decide)⟩

theorem qK_termK (j k : Nat) (n s : Int) :
    Q.Eqv (qpw (kMid j) k * qS n + momQK k s) (momQK k ((((2 * j + 1) ^ k : Nat) : Int) * n + s)) := by
  have e := qpw_kMid j k
  unfold Q.Eqv mpwK at e
  unfold Q.Eqv momQK qS
  simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul] at e ⊢
  simp only [sSC, Int.natCast_pow, Int.natCast_mul, Int.natCast_add, Int.natCast_one, -Nat.reducePow, -Int.reducePow] at e ⊢
  generalize (qpw (kMid j) k).num = A at e ⊢
  generalize ((qpw (kMid j) k).den : Int) = B at e ⊢
  generalize ((2 * (j : Int) + 1) ^ k) = P at e ⊢
  generalize ((400 : Int) ^ k) = T at e ⊢
  calc (A * n * (T * 10 ^ 20) + s * (B * 10 ^ 20)) * (T * 10 ^ 20)
      = (A * T) * n * (T * 10 ^ 20 * 10 ^ 20) + s * (B * 10 ^ 20) * (T * 10 ^ 20) := by iring
    _ = (P * B) * n * (T * 10 ^ 20 * 10 ^ 20) + s * (B * 10 ^ 20) * (T * 10 ^ 20) := by rw [e]
    _ = (P * n + s) * (B * 10 ^ 20 * (T * 10 ^ 20)) := by iring

theorem qK_zeroK (k : Nat) : Q.Eqv 0 (momQK k 0) := by
  unfold Q.Eqv momQK; simp only [show (0 : Q).num = 0 from rfl, Int.zero_mul]

/-- **The moment ball**: under a checked run, `Σ mⱼᵏ G(mⱼ)` is within `ε·5ᵏ·len` of the stored moment. -/
theorem mom_ballK (G : Q → Q → Cx) {b ε : Q} (hε : Q.Le 0 ε) (fr fi : PD → Int)
    (hG : ∀ p : PD, chkK b p = true → InB (G b (kMid p.1)) (qS (fr p)) (qS (fi p)) ε) (k : Nat) :
    ∀ (ps : List PD) (a : Nat), runK b ps a = true → a + ps.length ≤ 1000 →
      InB (momCK k G b ps) (momQK k (momSK k fr ps)) (momQK k (momSK k fi ps)) (ε * qpw 5 k * mq ps.length) := by
  intro ps
  induction ps with
  | nil =>
    intro _ _ _
    refine InB_congr (ball_cq 0 0) (qK_zeroK k) (qK_zeroK k) ?_
    show Q.Le 0 (ε * qpw 5 k * mq 0)
    exact Q.le_of_eqv (by
      unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
      push_cast; iring)
  | cons p ps ih =>
    intro a h hl
    have h' : (decide (p.1 = a) && chkK b p && runK b ps (a + 1)) = true := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨he, hc⟩, hr⟩ := h'
    have hl' : a + 1 + ps.length ≤ 1000 := by simp only [List.length_cons] at hl; omega
    have hj : p.1 < 1000 := by simp only [List.length_cons] at hl; omega
    have t := ball_mul (ball_cq (qpw (kMid p.1) k) 0) (hG p hc)
    have rest := ih (a + 1) hr hl'
    have sum := ball_add t rest
    have m0 := qpw_nonneg (kMid_nonneg p.1) k
    have m5 := qpw_le (kMid_nonneg p.1) (kMid_le5 hj) k
    refine InB_congr sum ?_ ?_ ?_
    · show Q.Eqv (qpw (kMid p.1) k * qS (fr p) + -(0 * qS (fi p)) + momQK k (momSK k fr ps))
        (momQK k ((((2 * p.1 + 1) ^ k : Nat) : Int) * fr p + momSK k fr ps))
      exact Q.eqv_trans (Q.add_respects (show Q.Eqv (qpw (kMid p.1) k * qS (fr p) + -(0 * qS (fi p)))
        (qpw (kMid p.1) k * qS (fr p)) by qrc0) (Q.eqv_refl _)) (qK_termK _ _ _ _)
    · show Q.Eqv (qpw (kMid p.1) k * qS (fi p) + 0 * qS (fr p) + momQK k (momSK k fi ps))
        (momQK k ((((2 * p.1 + 1) ^ k : Nat) : Int) * fi p + momSK k fi ps))
      exact Q.eqv_trans (Q.add_respects (show Q.Eqv (qpw (kMid p.1) k * qS (fi p) + 0 * qS (fr p))
        (qpw (kMid p.1) k * qS (fi p)) by qrc0) (Q.eqv_refl _)) (qK_termK _ _ _ _)
    · show Q.Le ((Q.abs (qpw (kMid p.1) k) + Q.abs 0) * ε + (Q.abs (qS (fr p)) + Q.abs (qS (fi p))) * 0 + 0 * ε +
          ε * qpw 5 k * mq ps.length) (ε * qpw 5 k * mq (ps.length + 1))
      have e1 : Q.Eqv ((Q.abs (qpw (kMid p.1) k) + Q.abs 0) * ε + (Q.abs (qS (fr p)) + Q.abs (qS (fi p))) * 0 + 0 * ε)
          (qpw (kMid p.1) k * ε) := by
        refine Q.eqv_trans ?_ (Q.mul_respects (Q.abs_of_nonneg m0) (Q.eqv_refl _))
        generalize Q.abs (qpw (kMid p.1) k) = X; generalize Q.abs (qS (fr p)) + Q.abs (qS (fi p)) = Y
        show Q.Eqv ((X + Q.abs 0) * ε + Y * 0 + 0 * ε) (X * ε)
        rw [show Q.abs 0 = 0 from rfl]
        qrc0
      refine Q.le_trans (Q.add_le_add (Q.le_of_eqv e1) (Q.le_refl _)) ?_
      refine Q.le_trans (Q.add_le_add (Q.mul_le_mul m0 m5 hε (Q.le_refl ε)) (Q.le_refl _)) (Q.le_of_eqv ?_)
      generalize qpw 5 k = c
      unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den]
      push_cast
      iring

/-- **The moments of a certified run of 1000 pieces**, for `G₀, G₁, G₂`. -/
theorem mom_certK {b : Q} {ps : List PD} (h : runK b ps 0 = true) (hl : ps.length = 1000) (k : Nat) :
    InB (momCK k G0L b ps) (momQK k (momSK k (fun p => p.2.1.1) ps)) (momQK k (momSK k (fun p => p.2.1.2) ps))
        (sL0 * qpw 5 k * mq 1000) ∧
      InB (momCK k G1L b ps) (momQK k (momSK k (fun p => p.2.2.1.1) ps)) (momQK k (momSK k (fun p => p.2.2.1.2) ps))
        (sL1 * qpw 5 k * mq 1000) ∧
      InB (momCK k G2L b ps) (momQK k (momSK k (fun p => p.2.2.2.1) ps)) (momQK k (momSK k (fun p => p.2.2.2.2) ps))
        (sL2 * qpw 5 k * mq 1000) := by
  have hl' : 0 + ps.length ≤ 1000 := by omega
  have r0 := mom_ballK G0L (by decide) _ _ (fun p hp => (chkK_spec hp).1) k ps 0 h hl'
  have r1 := mom_ballK G1L (by decide) _ _ (fun p hp => (chkK_spec hp).2.1) k ps 0 h hl'
  have r2 := mom_ballK G2L (by decide) _ _ (fun p hp => (chkK_spec hp).2.2) k ps 0 h hl'
  rw [hl] at r0 r1 r2
  exact ⟨r0, r1, r2⟩

/-! ## The tail of `e^{hm}`, `0 ≤ m ≤ 5` -/

/-- `T_K(ρ) = ρ'^{K+1} e^{ρ'}/(K+1)!`, `ρ' = 5ρ`. -/
abbrev TBk (ρ eR : Q) (K : Nat) : Q := tm (mq 1) (K + 1) * (qpw (ρ * 5) (K + 1) * eR)

theorem rem_boundK {h : Cx} {ρ eR : Q} (hρ : R.Le (norm h) (R.ofQ ρ)) (heR : R.Le (R.exp (R.ofQ (ρ * 5))) (R.ofQ eR))
    {m : Q} (hm0 : Q.Le 0 m) (hm5 : Q.Le m 5) (K : Nat) :
    R.Le (norm (exp (h * ofR (R.ofQ m)) + -psumN ecoef (h * ofR (R.ofQ m)) K)) (R.ofQ (TBk ρ eR K)) := by
  have hz : R.Le (norm (h * ofR (R.ofQ m))) (R.ofQ (ρ * 5)) :=
    normMulB hρ (R.le_trans (normWq hm0) (R.ofQ_le hm5))
  refine R.le_trans (exp_remKs _ K) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (tm_nonneg 1 _))
    (prod_hi (pw_le (norm_nonneg _) hz (K + 1)) (R.le_trans (R.exp_mono hz) heR) (R.pw_nonneg (norm_nonneg _) _)
      (R.exp_nonneg _))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (tm (mq 1) (K + 1))) (.const (qpw (ρ * 5) (K + 1) * eR)))
    (e2 := .const (TBk ρ eR K)) fun _ => Q.eqv_refl _

/-- The bounds of the stored values, and of `X(h)`. -/
abbrev gbL0 (p : PD) : Q := sL0 + (Q.abs (qS p.2.1.1) + Q.abs (qS p.2.1.2))
abbrev gbL1 (p : PD) : Q := sL1 + (Q.abs (qS p.2.2.1.1) + Q.abs (qS p.2.2.1.2))
abbrev gbL2 (p : PD) : Q := sL2 + (Q.abs (qS p.2.2.2.1) + Q.abs (qS p.2.2.2.2))
abbrev XBpL (ρ : Q) (p : PD) : Q := kW2 * gbL0 p + kW3 * (gbL2 p + (ρ + ρ) * gbL1 p + ρ * ρ * gbL0 p)

def XBsumL (ρ : Q) : List PD → Q
  | [] => 0
  | p :: ps => XBpL ρ p + XBsumL ρ ps

theorem xb_leK {b : Q} {p : PD} (hc : chkK b p = true) {h : Cx} {ρ : Q} (hρ : R.Le (norm h) (R.ofQ ρ)) :
    R.Le (norm (XpL b h (kMid p.1))) (R.ofQ (XBpL ρ p)) := by
  obtain ⟨g0, g1, g2⟩ := chkK_spec hc
  have n0 := normG_le g0
  have n1 := normG_le g1
  have n2 := normG_le g2
  exact normAddB (normMulB (normWq (by decide)) n0) (normMulB (normWq (by decide))
    (normAddB (normAddB n2 (normMulB (normAddB hρ hρ) n1)) (normMulB (normMulB hρ hρ) n0)))

/-- **The tail**: `‖Σⱼ (e^{hm_j} − Σ_{k≤K})X_j‖ ≤ T_K(ρ)·Σⱼ X̄ⱼ`. -/
theorem tail_boundK (b : Q) {h : Cx} {ρ eR : Q} (hρ : R.Le (norm h) (R.ofQ ρ))
    (heR : R.Le (R.exp (R.ofQ (ρ * 5))) (R.ofQ eR)) (K : Nat) (hT : Q.Le 0 (TBk ρ eR K)) :
    ∀ (ps : List PD) (a : Nat), runK b ps a = true → a + ps.length ≤ 1000 →
      R.Le (norm (lsumK (fun m => (exp (h * ofR (R.ofQ m)) + -psumN ecoef (h * ofR (R.ofQ m)) K) * XpL b h m) ps))
        (R.ofQ (TBk ρ eR K * XBsumL ρ ps)) := by
  intro ps
  induction ps with
  | nil =>
    intro _ _ _
    refine R.le_trans (normWq (Q.le_refl 0)) (R.ofQ_le (Q.le_of_eqv ?_))
    show Q.Eqv 0 (TBk ρ eR K * 0); qrc0
  | cons p ps ih =>
    intro a hr hl
    have h' : (decide (p.1 = a) && chkK b p && runK b ps (a + 1)) = true := hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨he, hc⟩, hr'⟩ := h'
    have hl' : a + 1 + ps.length ≤ 1000 := by simp only [List.length_cons] at hl; omega
    have hj : p.1 < 1000 := by simp only [List.length_cons] at hl; omega
    have t := normMulB (rem_boundK hρ heR (kMid_nonneg p.1) (kMid_le5 hj) K) (xb_leK hc hρ)
    refine R.le_trans (normAddB t (ih (a + 1) hr' hl')) (R.ofQ_le (Q.le_of_eqv ?_))
    show Q.Eqv (TBk ρ eR K * XBpL ρ p + TBk ρ eR K * XBsumL ρ ps) (TBk ρ eR K * (XBpL ρ p + XBsumL ρ ps))
    generalize TBk ρ eR K = T; generalize XBpL ρ p = x; generalize XBsumL ρ ps = y
    qrc0

/-! ## The rational polynomial and the model -/

/-- The `k`-th moment error. -/
abbrev mErrL (ρ r0 r1 r2 : Q) (k : Nat) : Q :=
  tm (mq 1) k * qpw ρ k * (kW2 * r0 + kW3 * (r2 + (ρ + ρ) * r1 + ρ * ρ * r0))

/-- The radii of the certified moments at degree `k`. -/
abbrev radL0 (k : Nat) : Q := sL0 * qpw 5 k * mq 1000
abbrev radL1 (k : Nat) : Q := sL1 * qpw 5 k * mq 1000
abbrev radL2 (k : Nat) : Q := sL2 * qpw 5 k * mq 1000

/-- **The rational polynomial** `P_b(h)`. -/
abbrev PratK (h : Cx) (K : Nat) (ps : List PD) : Cx :=
  psumK (fun k => cfL (ecoef k) (pow h k) h
    (cq (momQK k (momSK k (fun p => p.2.1.1) ps)) (momQK k (momSK k (fun p => p.2.1.2) ps)))
    (cq (momQK k (momSK k (fun p => p.2.2.1.1) ps)) (momQK k (momSK k (fun p => p.2.2.1.2) ps)))
    (cq (momQK k (momSK k (fun p => p.2.2.2.1) ps)) (momQK k (momSK k (fun p => p.2.2.2.2) ps)))) K

/-- The moment error of the whole polynomial. -/
abbrev MomErrK (ρ : Q) (K : Nat) : Q := qsumK (fun k => mErrL ρ (radL0 k) (radL1 k) (radL2 k) k) K

/-- **Replacing the moments by the stored rationals.** -/
theorem mom_errK {b : Q} {ps : List PD} (hr : runK b ps 0 = true) (hl : ps.length = 1000) {h : Cx} {ρ : Q}
    (hρ : R.Le (norm h) (R.ofQ ρ)) (K : Nat) :
    R.Le (norm (PexK b h K ps + -PratK h K ps)) (R.ofQ (MomErrK ρ K)) := by
  refine R.le_of_eqv_of_le (norm_respects (psumK_sub _ _ K)) (norm_psumK (fun k => ?_) K)
  obtain ⟨m0, m1, m2⟩ := mom_certK hr hl k
  refine R.le_of_eqv_of_le (norm_respects (cflin_alg _ _ _ _ _ _ _ _ _ _ _)) ?_
  exact normMulB (normMulB (normWq (tm_nonneg 1 k)) (norm_pow_le hρ k))
    (normAddB (normMulB (normWq (by decide)) m0) (normMulB (normWq (by decide))
      (normAddB (normAddB m2 (normMulB (normAddB hρ hρ) m1)) (normMulB (normMulB hρ hρ) m0))))

theorem chainL_alg (Iw S Pe Pr : Cx) : Eqv (Iw + -Pr) ((Iw + -S) + ((S + -Pe) + (Pe + -Pr))) :=
  CE.eqv [Iw, S, Pe, Pr] (e1 := .add (.var 0) (.neg (.var 3)))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.add (.var 1) (.neg (.var 2))) (.add (.var 2) (.neg (.var 3)))))
    (fun v => by cering) (fun v => by cering)

/-- **The model of `I(w)` around a centre**, from an error run `psE` and a value run `ps` of 1000 pieces each. -/
theorem I_modelK {b : Q} {ps : List PD} (hr : runK b ps 0 = true) (hl : ps.length = 1000)
    (psE : List (Nat × Int)) (hE : runEk psE 0 = true) (hlE : psE.length = 1000) {h : Cx} {ρ eR : Q}
    (hρ : R.Le (norm h) (R.ofQ ρ)) (heR : R.Le (R.exp (R.ofQ (ρ * 5))) (R.ofQ eR))
    (hv : R.Le (vB b + h).re (R.ofQ 1)) (hN : R.Le (norm (vB b + h)) (R.ofQ wNk)) (K : Nat)
    (hT : Q.Le 0 (TBk ρ eR K)) :
    R.Le (norm (IvC ch5 hc5 4 (vB b + h) + -PratK h K ps))
      (R.ofQ (((mq 16 * U28 + mq 40 * U28) + qS (sumE psE)) + (TBk ρ eR K * XBsumL ρ ps + MomErrK ρ K))) := by
  have t1 := lamI_runK hv hN psE hE hlE
  have eT : Tksum (vB b + h) 0 1000 = Tksum (vB b + h) 0 ps.length := by rw [hl]
  have eS := Tk_eq_Ssum b h ps 0 hr
  have t1' : R.Le (norm (IvC ch5 hc5 4 (vB b + h) + -SsumK b h ps))
      (R.ofQ ((mq 16 * U28 + mq 40 * U28) + qS (sumE psE))) := by
    rw [eT] at t1
    exact R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm eS)))) t1
  have t3 : R.Le (norm (SsumK b h ps + -PexK b h K ps)) (R.ofQ (TBk ρ eR K * XBsumL ρ ps)) :=
    R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (Ssum_splitK b h K ps) (eqv_refl _)) (spt_alg _ _)))
      (tail_boundK b hρ heR K hT ps 0 hr (by rw [hl]))
  have t4 := mom_errK hr hl hρ K
  exact R.le_of_eqv_of_le (norm_respects (chainL_alg _ _ _ _)) (normAddB t1' (normAddB t3 t4))

/-- The three centres `w₀ = 1/4 + ib` of the zero count: `b = 3/2, 9/2, 15/2`. -/
def lc0 : Q := ⟨3, 2, by decide⟩
def lc1 : Q := ⟨9, 2, by decide⟩
def lc2 : Q := ⟨15, 2, by decide⟩

end Cx

end TDLean.Constructive
