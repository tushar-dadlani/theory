/-
  TDLean.Millennium.GRHp3ModelG -- **GRH for `E_3`, counting, step 3: `I(w)` as an explicit polynomial on a disc**
  (choice-free).

  The model of `Cx.CxLamModel` (W1401) for the theta integral of `Λ_3`, on the 500-piece grid of `GRHp3EvalG`. For
  a centre `w₀ = 1 + ib` (`vG b`) and `w = w₀ + h`:
  * **`lam3I2G`**: `‖I(w) − Σ_{j<500} T_j(w)‖ ≤ E_tr + Σ e_j` for `Re w ≤ 2`, `‖w‖ ≤ N` (truncation `GRHp3Trunc2G`,
    error run `GRHp3Eval2G`);
  * **`TLG_factor`**: `T_j(w₀ + h) = e^{h m_j} X_j(h)`, `X_j(h) = 2δ G₀ + (δ³/3)(G₂ + 2hG₁ + h²G₀)` with the centre
    values `G₀, G₁, G₂` (`G0G`, `G1G`, `G2G`), checked against stored integers (`chkG`, runs `runKG`);
  * the moments `Σⱼ m_jᵏ G_i(m_j)` within `ε·5ᵏ·500` of the stored rationals (`mom_certG`), the tail of `e^{hm}`
    (`tail_boundG`), and **`I_modelG`**: `‖I(w₀ + h) − P_b(h)‖ ≤ E_tr + Σ e_j + T_K(ρ)·Σⱼ X̄ⱼ(ρ) + M_K(ρ)` for
    `‖h‖ ≤ ρ`, `Re(w₀ + h) ≤ 2`, `‖w₀ + h‖ ≤ N`, with `P_b` (`PratG`) of rational coefficients.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.GRHp3Eval2G
import TDLean.Constructive.CxLamMom

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## `I(w)` as a midpoint sum, `Re w ≤ 2` -/

section Sum

variable (c : Nat → Int) (hc : CBd c 6) (hct : ∀ k, k ≤ 95 → c (k + 1) = ct3 k)

include hct in
set_option maxRecDepth 20000 in
/-- **`I(w)` is the midpoint sum on 500 pieces**, within `E_tr + Σ e_j`, for every `Re w ≤ 2`, `‖w‖ ≤ N`. -/
theorem lam3I2G {N : Q} {w : Cx} (hv : R.Le w.re (R.ofQ 2)) (hN : R.Le (norm w) (R.ofQ N))
    (psE : List (Nat × Int)) (hE : runE2G N psE 0 = true) (hlE : psE.length = 500) :
    R.Le (norm (IvCP 3 c hc w + -TGsum c w 0 500)) (R.ofQ (Etr32G + qS (sumE psE))) := by
  have t := IvP3_trunc2G c hc hv
  have hne : psE ≠ [] := by intro h0; rw [h0] at hlE; exact absurd hlE (by decide)
  have h5 : 0 + psE.length ≤ 500 := by rw [hlE]
  have r := runEG_int2 c hct hv hN psE 0 hne h5 hE
  have eL : Q.Eqv (mq 5) (lEnd (0 + psE.length)) := by rw [hlE]; decide
  have eI := intI_endpoints (gP_uci c w) (gP_uci c w) (gP_respG c w)
    (show Q.Eqv 0 (lEnd 0) by decide) eL (zero_abs_le 5) (mq_abs_le 5)
    (lEnd_abs (Nat.le_trans (Nat.le_add_right 0 _) h5)) (lEnd_abs h5)
  have eT : TGsum c w 0 psE.length = TGsum c w 0 500 := by rw [hlE]
  rw [eT] at r
  exact R.le_of_eqv_of_le (norm_respects (tri2K_alg _ _ _ _ eI)) (normAddB t r)

end Sum

/-! ## The centre values and the factorisation -/

/-- The weights `2δ` and `δ³/3` of the 500-piece grid. -/
abbrev gW2 : Q := ldel + ldel
abbrev gW3 : Q := ldel * ldel * ldel * invSucc 2

section Fac

variable (c : Nat → Int)

/-- The three centre values at `w₀ = 1 + ib`. -/
abbrev G0G (b m : Q) : Cx := gPv c (vG b) (R.ofQ m)
abbrev G1G (b m : Q) : Cx := L1G c (vG b) m
abbrev G2G (b m : Q) : Cx := L2G c (vG b) m

/-- `X(h) = 2δ G₀ + (δ³/3)(G₂ + 2hG₁ + h²G₀)`. -/
abbrev XpG (b : Q) (h : Cx) (m : Q) : Cx :=
  ofR (R.ofQ gW2) * G0G c b m + ofR (R.ofQ gW3) * (G2G c b m + (h + h) * G1G c b m + h * h * G0G c b m)

theorem lMid_le5G {j : Nat} (h : j < 500) : Q.Le (lMid j) 5 := by
  show ((2 * j + 1 : Nat) : Int) * 1 ≤ 5 * 200
  omega

/-- `Φ_{w₀+h}(x) = Φ_{w₀}(x)·e^{hx}`, weighted. -/
theorem wphi_shiftG (b : Q) (h : Cx) (k : Nat) (x : R) :
    Eqv (wtG c k * ΦG (vG b + h) k x) ((wtG c k * ΦG (vG b) k x) * exp (h * ofR x)) := by
  have e : Eqv (ΦG (vG b + h) k x) (ΦG (vG b) k x * exp (h * ofR x)) :=
    eqv_trans (exp_respects (shift_algT _ _ _ _)) (exp_add _ _)
  refine eqv_trans (mul_respects (eqv_refl _) e) ?_
  exact CE.eqv [wtG c k, ΦG (vG b) k x, exp (h * ofR x)] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (fun v => by cering) (fun v => by cering)

/-- **The midpoint term factors**: `T_j(w₀ + h) = e^{h m} X(h)`. -/
theorem TLG_factor (b : Q) (h : Cx) (j : Nat) :
    Eqv (TLG c (vG b + h) j) (exp (h * ofR (R.ofQ (lMid j))) * XpG c b h (lMid j)) := by
  have hm0 : R.Le (R.ofQ 0) (R.ofQ (lMid j)) := R.ofQ_le (lMid_nonneg j)
  generalize hE : exp (h * ofR (R.ofQ (lMid j))) = E
  have eg : Eqv (gPv c (vG b + h) (R.ofQ (lMid j))) (G0G c b (lMid j) * E) := by
    refine eqv_trans (gP_phiG c _ hm0) ?_
    refine eqv_trans (dsum_congr_le 95 fun k _ => (hE ▸ wphi_shiftG c b h k (R.ofQ (lMid j)))) ?_
    exact eqv_trans (dsum_mulr _ _ 95) (mul_respects (eqv_symm (gP_phiG c _ hm0)) (eqv_refl _))
  have eL : Eqv (L2G c (vG b + h) (lMid j))
      ((G2G c b (lMid j) + (G1G c b (lMid j) * (h + h) + G0G c b (lMid j) * (h * h))) * E) := by
    have pc : ∀ k, k ≤ 95 → Eqv (wtG c k * e2G (vG b + h) k (lMid j))
        ((wtG c k * e2G (vG b) k (lMid j) + ((wtG c k * e1G (vG b) k (lMid j)) * (h + h) +
          (wtG c k * ΦG (vG b) k (R.ofQ (lMid j))) * (h * h))) * E) := by
      intro k _
      have e : Eqv (ΦG (vG b + h) k (R.ofQ (lMid j))) (ΦG (vG b) k (R.ofQ (lMid j)) * E) :=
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
def bPG (b m : Q) (k : Nat) : Bl :=
  if ct3 k = 0 then (0, 0, 0) else bRnd (bMul (ofInt (ct3 k), 0, 0) (bMul (bAG b m k) (bPhiG b m k)))

abbrev bG0G (b m : Q) : Bl := bdsum (bGG b m) 95
abbrev bG1G (b m : Q) : Bl := bdsum (bPG b m) 95
abbrev bG2G (b m : Q) : Bl := bdsum (bQG b m) 95

section Balls

variable (c : Nat → Int) (hct : ∀ k, k ≤ 95 → c (k + 1) = ct3 k)

include hct in
/-- **The three balls.** -/
theorem ballsG {b m : Q} (ha : angOKG b m = true) (hn : nodeOK m = true) :
    InBl (G0G c b m) (bG0G b m) ∧ InBl (G1G c b m) (bG1G b m) ∧ InBl (G2G c b m) (bG2G b m) := by
  have hm0 := (nodeOK_parts hn).1
  have hg : ∀ k, k ≤ 95 → InBl (wtG c k * ΦG (vG b) k (R.ofQ m)) (bGG b m k) := by
    intro k hk
    show InBl (ofZ (c (k + 1)) * _) _
    rw [hct k hk]
    unfold bGG
    split
    · rename_i h0; rw [h0]; exact ball_zeroG _
    · exact ball_rnd (ball_mul (ball_cq _ 0) (ball_PhiG hn ha k))
  have hp : ∀ k, k ≤ 95 → InBl (wtG c k * e1G (vG b) k m) (bPG b m k) := by
    intro k hk
    show InBl (ofZ (c (k + 1)) * _) _
    rw [hct k hk]
    unfold bPG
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
abbrev sG0 : Q := ⟨1, 10 ^ 14, by decide⟩
abbrev sG1 : Q := ⟨1, 10 ^ 12, by decide⟩
abbrev sG2 : Q := ⟨1, 10 ^ 10, by decide⟩

/-- **The check of one piece** at the centre `1 + ib`. -/
def chkG (b : Q) (p : PD) : Bool :=
  angOKG b (lMid p.1) && nodeOK (lMid p.1) && near (bG0G b (lMid p.1)) p.2.1 sG0 &&
    near (bG1G b (lMid p.1)) p.2.2.1 sG1 && near (bG2G b (lMid p.1)) p.2.2.2 sG2

section Chk

variable (c : Nat → Int) (hct : ∀ k, k ≤ 95 → c (k + 1) = ct3 k)

include hct in
theorem chkG_spec {b : Q} {p : PD} (h : chkG b p = true) :
    InB (G0G c b (lMid p.1)) (qS p.2.1.1) (qS p.2.1.2) sG0 ∧ InB (G1G c b (lMid p.1)) (qS p.2.2.1.1) (qS p.2.2.1.2) sG1 ∧
      InB (G2G c b (lMid p.1)) (qS p.2.2.2.1) (qS p.2.2.2.2) sG2 := by
  unfold chkG at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hn⟩, n0⟩, n1⟩, n2⟩ := h
  obtain ⟨g0, g1, g2⟩ := ballsG c hct ha hn
  exact ⟨near_spec g0 n0, near_spec g1 n1, near_spec g2 n2⟩

end Chk

/-! ## Runs -/

/-- **A run**: consecutive pieces `a, a+1, …`, each checked. -/
def runKG (b : Q) (ps : List PD) : Nat → Bool :=
  List.rec (fun _ => true) (fun p _ ih a => decide (p.1 = a) && chkG b p && ih (a + 1)) ps

theorem runKG_cons {b : Q} {p : PD} {ps : List PD} {a : Nat} (h1 : p.1 = a) (h2 : chkG b p = true)
    (h3 : runKG b ps (a + 1) = true) : runKG b (p :: ps) a = true := by
  show (decide (p.1 = a) && chkG b p && runKG b ps (a + 1)) = true
  rw [h2, h3]
  simp only [h1, decide_true, Bool.and_self]

theorem runKG_append (b : Q) (l1 l2 : List PD) : ∀ a, runKG b l1 a = true → runKG b l2 (a + l1.length) = true →
    runKG b (l1 ++ l2) a = true := by
  induction l1 with
  | nil => intro a _ h2; simpa using h2
  | cons p ps ih =>
    intro a h1 h2
    have h1' : (decide (p.1 = a) && chkG b p && runKG b ps (a + 1)) = true := h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1'
    obtain ⟨⟨he, hc⟩, hr⟩ := h1'
    refine runKG_cons he hc (ih (a + 1) hr ?_)
    have e : a + 1 + ps.length = a + (p :: ps).length := by simp only [List.length_cons]; omega
    rw [e]; exact h2

/-! ## Sums over a run -/

/-- `Σ_{p ∈ ps} f(m_p)` on the 500-piece grid. -/
def lsumG (f : Q → Cx) : List PD → Cx
  | [] => ofR (R.ofQ 0)
  | p :: ps => f (lMid p.1) + lsumG f ps

theorem lsumG_congr {f g : Q → Cx} (h : ∀ m, Eqv (f m) (g m)) : ∀ ps, Eqv (lsumG f ps) (lsumG g ps)
  | [] => eqv_refl _
  | p :: ps => add_respects (h _) (lsumG_congr h ps)

theorem lsumG_add (f g : Q → Cx) : ∀ ps, Eqv (lsumG (fun m => f m + g m) ps) (lsumG f ps + lsumG g ps)
  | [] => eqv_symm (zero_add' _)
  | p :: ps => eqv_trans (add_respects (eqv_refl _) (lsumG_add f g ps)) (add4_algT _ _ _ _)

section Exp

variable (c : Nat → Int)

/-- `Σ_{p ∈ ps} e^{h m_p} X_p(h)`. -/
abbrev SsumG (b : Q) (h : Cx) (ps : List PD) : Cx := lsumG (fun m => exp (h * ofR (R.ofQ m)) * XpG c b h m) ps

/-- **For a checked run, the midpoint sum at `w₀ + h` is `Σ e^{hm} X(h)`.** -/
theorem TG_eq_Ssum (b : Q) (h : Cx) : ∀ (ps : List PD) (a : Nat), runKG b ps a = true →
    Eqv (TGsum c (vG b + h) a ps.length) (SsumG c b h ps)
  | [], _, _ => eqv_refl _
  | p :: ps, a, hr => by
    have h' : (decide (p.1 = a) && chkG b p && runKG b ps (a + 1)) = true := hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨he, _⟩, hr'⟩ := h'
    show Eqv (TLG c (vG b + h) a + TGsum c (vG b + h) (a + 1) ps.length) (_ + SsumG c b h ps)
    rw [← he]
    exact add_respects (TLG_factor c b h p.1) (TG_eq_Ssum b h ps (p.1 + 1) (by rw [he]; exact hr'))

/-- The `k`-th coefficient term. -/
abbrev cfG (a P h M0 M1 M2 : Cx) : Cx :=
  a * P * (ofR (R.ofQ gW2) * M0 + ofR (R.ofQ gW3) * (M2 + (h + h) * M1 + h * h * M0))

/-- The moment `Σ mⱼᵏ G(mⱼ)` on the 500-piece grid. -/
def momCG (k : Nat) (G : Q → Q → Cx) (b : Q) : List PD → Cx
  | [] => ofR (R.ofQ 0)
  | p :: ps => ofR (R.ofQ (Cx.qpw (lMid p.1) k)) * G b (lMid p.1) + momCG k G b ps

/-- **The polynomial with the exact moments.** -/
abbrev PexG (b : Q) (h : Cx) (K : Nat) (ps : List PD) : Cx :=
  psumK (fun k => cfG (ecoef k) (pow h k) h (momCG k (G0G c) b ps) (momCG k (G1G c) b ps) (momCG k (G2G c) b ps)) K

theorem lsum_psumG (b : Q) (h : Cx) (K : Nat) : ∀ ps : List PD,
    Eqv (lsumG (fun m => psumN ecoef (h * ofR (R.ofQ m)) K * XpG c b h m) ps) (PexG c b h K ps)
  | [] => eqv_symm (psumK_zero (fun k => zero_algT _ _ _ _ _) K)
  | p :: ps => by
    refine eqv_trans (add_respects (psumN_mul _ _ _ K) (lsum_psumG b h K ps)) ?_
    refine eqv_trans (add_respects (psumK_congr (fun k => eqv_trans (mul_respects (mul_respects (eqv_refl _)
      (pow_ofRT h (lMid p.1) k)) (eqv_refl _)) (dist_algT _ _ _ _ _ _ _ _ _)) K) (eqv_refl _)) ?_
    refine eqv_trans (eqv_symm (psumK_add _ _ K)) (psumK_congr (fun k => eqv_symm (lin_algT _ _ _ _ _ _ _ _ _ _ _)) K)

/-- **The split**: `Σ e^{hm} X = P_ex + Σ (e^{hm} − Σ_{k≤K}) X`. -/
theorem Ssum_splitG (b : Q) (h : Cx) (K : Nat) (ps : List PD) :
    Eqv (SsumG c b h ps) (PexG c b h K ps + lsumG (fun m => (exp (h * ofR (R.ofQ m)) +
      -psumN ecoef (h * ofR (R.ofQ m)) K) * XpG c b h m) ps) :=
  eqv_trans (lsumG_congr (fun m => split_algT _ (psumN ecoef (h * ofR (R.ofQ m)) K) _) ps)
    (eqv_trans (lsumG_add _ _ ps) (add_respects (lsum_psumG c b h K ps) (eqv_refl _)))

end Exp

/-! ## The moments as rationals -/

theorem pos200 : ∀ k, 0 < 200 ^ k
  | 0 => by decide
  | k + 1 => Nat.mul_pos (pos200 k) (by decide)

/-- `(2j + 1)^k / 200^k`. -/
def mpwG (j k : Nat) : Q := ⟨(((2 * j + 1) ^ k : Nat) : Int), 200 ^ k, pos200 k⟩

theorem qpw_lMid (j : Nat) : ∀ k, Q.Eqv (Cx.qpw (lMid j) k) (mpwG j k)
  | 0 => by unfold Q.Eqv mpwG Cx.qpw; simp only [Nat.pow_zero]; decide
  | k + 1 => by
    have ih := qpw_lMid j k
    unfold Q.Eqv at ih ⊢
    unfold mpwG at ih ⊢
    show (Cx.qpw (lMid j) k * lMid j).num * ((200 ^ (k + 1) : Nat) : Int) =
      (((2 * j + 1) ^ (k + 1) : Nat) : Int) * ((Cx.qpw (lMid j) k * lMid j).den : Int)
    simp only [mul_num, mul_den, Nat.pow_succ, Int.natCast_mul] at ih ⊢
    unfold lMid
    simp only []
    push_cast at ih ⊢
    have e : (Cx.qpw (lMid j) k).num * ((200 ^ k : Nat) : Int) =
        (((2 * j + 1) ^ k : Nat) : Int) * ((Cx.qpw (lMid j) k).den : Int) := ih
    push_cast at e
    calc (Cx.qpw (lMid j) k).num * (2 * (j : Int) + 1) * ((200 : Int) ^ k * 200)
        = ((Cx.qpw (lMid j) k).num * (200 : Int) ^ k) * ((2 * (j : Int) + 1) * 200) := by ring
      _ = ((2 * (j : Int) + 1) ^ k * ((Cx.qpw (lMid j) k).den : Int)) * ((2 * (j : Int) + 1) * 200) := by rw [e]
      _ = (2 * (j : Int) + 1) ^ k * (2 * (j : Int) + 1) * (((Cx.qpw (lMid j) k).den : Int) * 200) := by ring

/-- The stored moment as a rational. -/
def momQG (k : Nat) (s : Int) : Q := ⟨s, 200 ^ k * sSC, Nat.mul_pos (pos200 k) (by decide)⟩

theorem qG_termG (j k : Nat) (n s : Int) :
    Q.Eqv (Cx.qpw (lMid j) k * qS n + momQG k s) (momQG k ((((2 * j + 1) ^ k : Nat) : Int) * n + s)) := by
  have e := qpw_lMid j k
  unfold Q.Eqv mpwG at e
  unfold Q.Eqv momQG qS
  simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul] at e ⊢
  push_cast at e ⊢
  generalize (Cx.qpw (lMid j) k).num = A at e ⊢
  generalize ((Cx.qpw (lMid j) k).den : Int) = B at e ⊢
  generalize ((2 * (j : Int) + 1) ^ k) = P at e ⊢
  generalize ((200 : Int) ^ k) = T at e ⊢
  calc (A * n * (T * 10 ^ 20) + s * (B * 10 ^ 20)) * (T * 10 ^ 20)
      = (A * T) * n * (T * 10 ^ 20 * 10 ^ 20) + s * (B * 10 ^ 20) * (T * 10 ^ 20) := by ring
    _ = (P * B) * n * (T * 10 ^ 20 * 10 ^ 20) + s * (B * 10 ^ 20) * (T * 10 ^ 20) := by rw [e]
    _ = (P * n + s) * (B * 10 ^ 20 * (T * 10 ^ 20)) := by ring

theorem qG_zeroG (k : Nat) : Q.Eqv 0 (momQG k 0) := by
  unfold Q.Eqv momQG; simp only [show (0 : Q).num = 0 from rfl, Int.zero_mul]

/-- **The moment ball**: under a checked run, `Σ mⱼᵏ G(mⱼ)` is within `ε·5ᵏ·len` of the stored moment. -/
theorem mom_ballG (G : Q → Q → Cx) {b ε : Q} (hε : Q.Le 0 ε) (fr fi : PD → Int)
    (hG : ∀ p : PD, chkG b p = true → InB (G b (lMid p.1)) (qS (fr p)) (qS (fi p)) ε) (k : Nat) :
    ∀ (ps : List PD) (a : Nat), runKG b ps a = true → a + ps.length ≤ 500 →
      InB (momCG k G b ps) (momQG k (momSK k fr ps)) (momQG k (momSK k fi ps)) (ε * Cx.qpw 5 k * mq ps.length) := by
  intro ps
  induction ps with
  | nil =>
    intro _ _ _
    refine InB_congr (ball_cq 0 0) (qG_zeroG k) (qG_zeroG k) ?_
    show Q.Le 0 (ε * Cx.qpw 5 k * mq 0)
    exact Q.le_of_eqv (by
      unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
      push_cast; ring)
  | cons p ps ih =>
    intro a h hl
    have h' : (decide (p.1 = a) && chkG b p && runKG b ps (a + 1)) = true := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨he, hc⟩, hr⟩ := h'
    have hl' : a + 1 + ps.length ≤ 500 := by simp only [List.length_cons] at hl; omega
    have hj : p.1 < 500 := by simp only [List.length_cons] at hl; omega
    have t := ball_mul (ball_cq (Cx.qpw (lMid p.1) k) 0) (hG p hc)
    have rest := ih (a + 1) hr hl'
    have sum := ball_add t rest
    have m0 := qpw_nonneg (lMid_nonneg p.1) k
    have m5 := qpw_le (lMid_nonneg p.1) (lMid_le5G hj) k
    refine InB_congr sum ?_ ?_ ?_
    · show Q.Eqv (Cx.qpw (lMid p.1) k * qS (fr p) + -(0 * qS (fi p)) + momQG k (momSK k fr ps))
        (momQG k ((((2 * p.1 + 1) ^ k : Nat) : Int) * fr p + momSK k fr ps))
      exact Q.eqv_trans (Q.add_respects (show Q.Eqv (Cx.qpw (lMid p.1) k * qS (fr p) + -(0 * qS (fi p)))
        (Cx.qpw (lMid p.1) k * qS (fr p)) by qrc0) (Q.eqv_refl _)) (qG_termG _ _ _ _)
    · show Q.Eqv (Cx.qpw (lMid p.1) k * qS (fi p) + 0 * qS (fr p) + momQG k (momSK k fi ps))
        (momQG k ((((2 * p.1 + 1) ^ k : Nat) : Int) * fi p + momSK k fi ps))
      exact Q.eqv_trans (Q.add_respects (show Q.Eqv (Cx.qpw (lMid p.1) k * qS (fi p) + 0 * qS (fr p))
        (Cx.qpw (lMid p.1) k * qS (fi p)) by qrc0) (Q.eqv_refl _)) (qG_termG _ _ _ _)
    · show Q.Le ((Q.abs (Cx.qpw (lMid p.1) k) + Q.abs 0) * ε + (Q.abs (qS (fr p)) + Q.abs (qS (fi p))) * 0 + 0 * ε +
          ε * Cx.qpw 5 k * mq ps.length) (ε * Cx.qpw 5 k * mq (ps.length + 1))
      have e1 : Q.Eqv ((Q.abs (Cx.qpw (lMid p.1) k) + Q.abs 0) * ε + (Q.abs (qS (fr p)) + Q.abs (qS (fi p))) * 0 + 0 * ε)
          (Cx.qpw (lMid p.1) k * ε) := by
        refine Q.eqv_trans ?_ (Q.mul_respects (Q.abs_of_nonneg m0) (Q.eqv_refl _))
        generalize Q.abs (Cx.qpw (lMid p.1) k) = X; generalize Q.abs (qS (fr p)) + Q.abs (qS (fi p)) = Y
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
/-- **The moments of a certified run of 500 pieces**, for `G₀, G₁, G₂`. -/
theorem mom_certG {b : Q} {ps : List PD} (h : runKG b ps 0 = true) (hl : ps.length = 500) (k : Nat) :
    InB (momCG k (G0G c) b ps) (momQG k (momSK k (fun p => p.2.1.1) ps)) (momQG k (momSK k (fun p => p.2.1.2) ps))
        (sG0 * Cx.qpw 5 k * mq 500) ∧
      InB (momCG k (G1G c) b ps) (momQG k (momSK k (fun p => p.2.2.1.1) ps)) (momQG k (momSK k (fun p => p.2.2.1.2) ps))
        (sG1 * Cx.qpw 5 k * mq 500) ∧
      InB (momCG k (G2G c) b ps) (momQG k (momSK k (fun p => p.2.2.2.1) ps)) (momQG k (momSK k (fun p => p.2.2.2.2) ps))
        (sG2 * Cx.qpw 5 k * mq 500) := by
  have hl' : 0 + ps.length ≤ 500 := by omega
  have r0 := mom_ballG (G0G c) (by decide) _ _ (fun p hp => (chkG_spec c hct hp).1) k ps 0 h hl'
  have r1 := mom_ballG (G1G c) (by decide) _ _ (fun p hp => (chkG_spec c hct hp).2.1) k ps 0 h hl'
  have r2 := mom_ballG (G2G c) (by decide) _ _ (fun p hp => (chkG_spec c hct hp).2.2) k ps 0 h hl'
  rw [hl] at r0 r1 r2
  exact ⟨r0, r1, r2⟩

/-- The bounds of the stored values, and of `X(h)`. -/
abbrev gbG0 (p : PD) : Q := sG0 + (Q.abs (qS p.2.1.1) + Q.abs (qS p.2.1.2))
abbrev gbG1 (p : PD) : Q := sG1 + (Q.abs (qS p.2.2.1.1) + Q.abs (qS p.2.2.1.2))
abbrev gbG2 (p : PD) : Q := sG2 + (Q.abs (qS p.2.2.2.1) + Q.abs (qS p.2.2.2.2))
abbrev XBpG (ρ : Q) (p : PD) : Q := gW2 * gbG0 p + gW3 * (gbG2 p + (ρ + ρ) * gbG1 p + ρ * ρ * gbG0 p)

def XBsumG (ρ : Q) : List PD → Q
  | [] => 0
  | p :: ps => XBpG ρ p + XBsumG ρ ps

include hct in
theorem xb_leG {b : Q} {p : PD} (hc : chkG b p = true) {h : Cx} {ρ : Q} (hρ : R.Le (norm h) (R.ofQ ρ)) :
    R.Le (norm (XpG c b h (lMid p.1))) (R.ofQ (XBpG ρ p)) := by
  obtain ⟨g0, g1, g2⟩ := chkG_spec c hct hc
  have n0 := normG_le g0
  have n1 := normG_le g1
  have n2 := normG_le g2
  exact normAddB (normMulB (normWq (by decide)) n0) (normMulB (normWq (by decide))
    (normAddB (normAddB n2 (normMulB (normAddB hρ hρ) n1)) (normMulB (normMulB hρ hρ) n0)))

include hct in
/-- **The tail**: `‖Σⱼ (e^{hm_j} − Σ_{k≤K})X_j‖ ≤ T_K(ρ)·Σⱼ X̄ⱼ`. -/
theorem tail_boundG (b : Q) {h : Cx} {ρ eR : Q} (hρ : R.Le (norm h) (R.ofQ ρ))
    (heR : R.Le (R.exp (R.ofQ (ρ * 5))) (R.ofQ eR)) (K : Nat) (hT : Q.Le 0 (TBk ρ eR K)) :
    ∀ (ps : List PD) (a : Nat), runKG b ps a = true → a + ps.length ≤ 500 →
      R.Le (norm (lsumG (fun m => (exp (h * ofR (R.ofQ m)) + -psumN ecoef (h * ofR (R.ofQ m)) K) * XpG c b h m) ps))
        (R.ofQ (TBk ρ eR K * XBsumG ρ ps)) := by
  intro ps
  induction ps with
  | nil =>
    intro _ _ _
    refine R.le_trans (normWq (Q.le_refl 0)) (R.ofQ_le (Q.le_of_eqv ?_))
    show Q.Eqv 0 (TBk ρ eR K * 0); qrc0
  | cons p ps ih =>
    intro a hr hl
    have h' : (decide (p.1 = a) && chkG b p && runKG b ps (a + 1)) = true := hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨he, hc⟩, hr'⟩ := h'
    have hl' : a + 1 + ps.length ≤ 500 := by simp only [List.length_cons] at hl; omega
    have hj : p.1 < 500 := by simp only [List.length_cons] at hl; omega
    have t := normMulB (rem_boundK hρ heR (lMid_nonneg p.1) (lMid_le5G hj) K) (xb_leG c hct hc hρ)
    refine R.le_trans (normAddB t (ih (a + 1) hr' hl')) (R.ofQ_le (Q.le_of_eqv ?_))
    show Q.Eqv (TBk ρ eR K * XBpG ρ p + TBk ρ eR K * XBsumG ρ ps) (TBk ρ eR K * (XBpG ρ p + XBsumG ρ ps))
    generalize TBk ρ eR K = T; generalize XBpG ρ p = x; generalize XBsumG ρ ps = y
    qrc0

end Cert

/-! ## The rational polynomial and the model -/

/-- The `k`-th moment error. -/
abbrev mErrG (ρ r0 r1 r2 : Q) (k : Nat) : Q :=
  tm (mq 1) k * Cx.qpw ρ k * (gW2 * r0 + gW3 * (r2 + (ρ + ρ) * r1 + ρ * ρ * r0))

/-- The radii of the certified moments at degree `k`. -/
abbrev radG0 (k : Nat) : Q := sG0 * Cx.qpw 5 k * mq 500
abbrev radG1 (k : Nat) : Q := sG1 * Cx.qpw 5 k * mq 500
abbrev radG2 (k : Nat) : Q := sG2 * Cx.qpw 5 k * mq 500

/-- **The rational polynomial** `P_b(h)`. -/
abbrev PratG (h : Cx) (K : Nat) (ps : List PD) : Cx :=
  psumK (fun k => cfG (ecoef k) (pow h k) h
    (cq (momQG k (momSK k (fun p => p.2.1.1) ps)) (momQG k (momSK k (fun p => p.2.1.2) ps)))
    (cq (momQG k (momSK k (fun p => p.2.2.1.1) ps)) (momQG k (momSK k (fun p => p.2.2.1.2) ps)))
    (cq (momQG k (momSK k (fun p => p.2.2.2.1) ps)) (momQG k (momSK k (fun p => p.2.2.2.2) ps)))) K

/-- The moment error of the whole polynomial. -/
abbrev MomErrG (ρ : Q) (K : Nat) : Q := qsumK (fun k => mErrG ρ (radG0 k) (radG1 k) (radG2 k) k) K

section Model

variable (c : Nat → Int) (hc : CBd c 6) (hct : ∀ k, k ≤ 95 → c (k + 1) = ct3 k)

include hct in
/-- **Replacing the moments by the stored rationals.** -/
theorem mom_errG {b : Q} {ps : List PD} (hr : runKG b ps 0 = true) (hl : ps.length = 500) {h : Cx} {ρ : Q}
    (hρ : R.Le (norm h) (R.ofQ ρ)) (K : Nat) :
    R.Le (norm (PexG c b h K ps + -PratG h K ps)) (R.ofQ (MomErrG ρ K)) := by
  refine R.le_of_eqv_of_le (norm_respects (psumK_sub _ _ K)) (norm_psumK (fun k => ?_) K)
  obtain ⟨m0, m1, m2⟩ := mom_certG c hct hr hl k
  refine R.le_of_eqv_of_le (norm_respects (cflin_alg _ _ _ _ _ _ _ _ _ _ _)) ?_
  exact normMulB (normMulB (normWq (tm_nonneg 1 k)) (norm_pow_le hρ k))
    (normAddB (normMulB (normWq (by decide)) m0) (normMulB (normWq (by decide))
      (normAddB (normAddB m2 (normMulB (normAddB hρ hρ) m1)) (normMulB (normMulB hρ hρ) m0))))

/-- The model error of an error run and a value run. -/
abbrev EmG (psE : List (Nat × Int)) (ps : List PD) (ρ eR : Q) (K : Nat) : Q :=
  (Etr32G + qS (sumE psE)) + (TBk ρ eR K * XBsumG ρ ps + MomErrG ρ K)

include hct in
/-- **The model of `I(w)` around a centre `1 + ib`**, from an error run `psE` and a value run `ps` of 500 pieces. -/
theorem I_modelG {N b : Q} {ps : List PD} (hr : runKG b ps 0 = true) (hl : ps.length = 500)
    (psE : List (Nat × Int)) (hE : runE2G N psE 0 = true) (hlE : psE.length = 500) {h : Cx} {ρ eR : Q}
    (hρ : R.Le (norm h) (R.ofQ ρ)) (heR : R.Le (R.exp (R.ofQ (ρ * 5))) (R.ofQ eR))
    (hv : R.Le (vG b + h).re (R.ofQ 2)) (hN : R.Le (norm (vG b + h)) (R.ofQ N)) (K : Nat)
    (hT : Q.Le 0 (TBk ρ eR K)) :
    R.Le (norm (IvCP 3 c hc (vG b + h) + -PratG h K ps)) (R.ofQ (EmG psE ps ρ eR K)) := by
  have t1 := lam3I2G c hc hct hv hN psE hE hlE
  have eT : TGsum c (vG b + h) 0 500 = TGsum c (vG b + h) 0 ps.length := by rw [hl]
  have eS := TG_eq_Ssum c b h ps 0 hr
  have t1' : R.Le (norm (IvCP 3 c hc (vG b + h) + -SsumG c b h ps)) (R.ofQ (Etr32G + qS (sumE psE))) := by
    rw [eT] at t1
    exact R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm eS)))) t1
  have t3 : R.Le (norm (SsumG c b h ps + -PexG c b h K ps)) (R.ofQ (TBk ρ eR K * XBsumG ρ ps)) :=
    R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (Ssum_splitG c b h K ps) (eqv_refl _)) (spt_alg _ _)))
      (tail_boundG c hct b hρ heR K hT ps 0 hr (by rw [hl]))
  have t4 := mom_errG c hct hr hl hρ K
  exact R.le_of_eqv_of_le (norm_respects (chainL_alg _ _ _ _)) (normAddB t1' (normAddB t3 t4))

end Model

end TDLean.Millennium.BSD.MCx
