/-
  TDLean.Constructive.CxSelInst -- **H4b (Selberg): the count, wired to the closed bounds** (W709).

  `selberg_cond` (W561) with every internal choice made here: the derivative moduli of the kernel on the big box and
  the small box (`HT_hasDeriv`), the uniform-continuity witnesses of `|K|²` and `|K·m_h|²` (`kk_uci`), the small-box
  mean squares from `Q2K_inst`, `PK_inst` replaced by their closed forms (`q2K_le`, `pKE_le`), the grid of W708 with
  `w` beyond the time-mesh modulus, the decision mesh `N_m`, the quadrature mesh `N_n + 1 = S′(T+1)P`, and the main
  term by `lowE_ge`. Given the four balance conditions in scale-free form, `race_abs` and `race_count` give
  **`¾·Lo ≤ ν·(2/(h_d+1))·ℓ`** for a `δ`-separated list of `ℓ` zeros of `ζ(½+it)`, `0 ≤ t ≤ T` (`selberg_wired`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSelGrid
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- `q2E` is monotone in its mean square. -/
theorem q2E_mono {S' Kq Ap : Nat} {X Y : R} (h : R.Le X Y) : R.Le (q2E S' Kq Ap X) (q2E S' Kq Ap Y) := by
  have c1 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.exp (R.ofQ 1)) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.exp_nonneg _)
  have c2 : R.Le (R.ofQ 0) (R.ofQ (mq 408) * R.exp (R.ofQ (invSucc 3)) + R.ofQ 1) :=
    R.add_nn (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 408)) (R.exp_nonneg _)) (R.ofQ_le (by decide))
  exact R.add_le_add (R.mul_le_mul_left' c1 (R.mul_le_mul_left' c2 (R.add_le_add h (R.le_refl _)))) (R.le_refl _)

/-- The closed lower bound of the main term. -/
abbrev selLo (T N0 N Λ : Nat) (Eb : R) : R :=
  R.ofQ (invSucc 3) * kap0 T * (R.ofQ (invSucc 3) * R.ofQ (mq Λ) +
    -(R.ofQ (mq 64) * (R.rpowNeg (-R.ofQ (invSucc 1)) N0 * R.ofQ (mq (N + 1))))) + -(Eb * R.ofQ (mq Λ))

/-- The closed bound of `B_k`. -/
abbrev selBb (N : Nat) : R := R.ofQ (mq ((N + 1) * ((N + 1) * (N + 1)))) + R.ofQ (mq ((N + 1) * (N + 1)))

/-- The threshold `τ` of the decisions, without the grid. -/
abbrev selτ (θ δl : Q) (kk n hd : Nat) : Q :=
  mq 2 * (θ + invSucc kk + invSucc kk) * invSucc hd + mq 2 * invSucc hd * invSucc kk + δl + invSucc n + invSucc n

theorem tauG_eq (θ δl δ : Q) (kk m' n hd : Nat) (ehq : Q.Eqv (invSucc hd) (mq (m' + 1) * δ)) :
    Q.Eqv (tauG θ δl δ kk m' + invSucc n + invSucc n) (selτ θ δl kk n hd) := by
  unfold tauG selτ
  refine Q.add_respects (Q.add_respects (Q.add_respects (Q.add_respects (Q.mul_respects (Q.eqv_refl _) (Q.eqv_symm ehq))
    (Q.mul_respects (Q.mul_respects (Q.eqv_refl _) (Q.eqv_symm ehq)) (Q.eqv_refl _))) (Q.eqv_refl _)) (Q.eqv_refl _)) (Q.eqv_refl _)

theorem invSucc_mul_le {a b : Q} {ca cb : Nat} (ha : Q.Le (invSucc ca) a) (hb : Q.Le (invSucc cb) b) :
    Q.Le (invSucc ((ca + 1) * (cb + 1) - 1)) (a * b) := by
  refine Q.le_trans (Q.le_of_eqv ?_) (Q.mul_le_mul (invSucc_nonneg _) ha (invSucc_nonneg _) hb)
  have h1 : 1 ≤ (ca + 1) * (cb + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  unfold Q.Eqv invSucc; simp only [mul_num, mul_den]
  have e : (ca + 1) * (cb + 1) - 1 + 1 = (ca + 1) * (cb + 1) := by omega
  rw [e]; push_cast; iring


theorem SbE_nn (m : Nat) : R.Le (R.ofQ 0) (SbE m) :=
  R.mul_nonneg (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 4)) (R.mul_self_nonneg _)) (R.exp_nonneg _))
    (R.ofQ_le (invSucc_nonneg _))

theorem selBb_nn (N : Nat) : R.Le (R.ofQ 0) (selBb N) := R.add_nn (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))

theorem blkU_nn {Sb E : R} (C0 N N1 : Nat) (hS : R.Le (R.ofQ 0) Sb) (hE : R.Le (R.ofQ 0) E) :
    R.Le (R.ofQ 0) (blkU (selBb N) Sb E C0 N N1) := by
  have hL0 : R.Le (R.ofQ 0) (R.ofQ 1 + R.lnat N1) := R.add_nn (R.ofQ_le (by decide)) (R.lnat_nonneg _)
  refine R.add_nn (R.add_nn (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.mul_self_nonneg _)) (R.mul_nonneg (R.exp_nonneg _) hS)) ?_
  exact R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.add_nn
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 8)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 12))
      (R.mul_nonneg hL0 hL0)))) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 10)) hE)))

theorem blkV_nn (N N1 : Nat) : R.Le (R.ofQ 0) (blkV N N1) := by
  have hL0 : R.Le (R.ofQ 0) (R.ofQ 1 + R.lnat N1) := R.add_nn (R.ofQ_le (by decide)) (R.lnat_nonneg _)
  exact R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.add_nn
    (R.add_nn (R.ofQ_le (by decide)) (R.ofQ_le (by decide))) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 8)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 12)) (R.mul_nonneg hL0 hL0))))))

theorem sgT0_nn {Tl hd w : Nat} (hw : 1 ≤ w) : Q.Le 0 (sgT0 Tl hd w) := by
  have h := g_mδ (hd := hd) hw
  have h0 : Q.Le 0 (mq (Tl + 1) + -1) := by
    unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  exact Q.le_trans h0 (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' h))

theorem mq_sym_le (S : Nat) : Q.Le (Q.abs (mq S - -mq S)) (mq (2 * S)) := by
  have e : Q.Eqv (mq S - -mq S) (mq (2 * S)) := by
    show Q.Eqv (mq S + - -mq S) (mq (2 * S))
    unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  exact Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg (Q.le_trans (ofInt_nonneg _) (Q.le_of_eqv (Q.eqv_symm e))))) (Q.le_of_eqv e)


theorem alg_c1 (l w X : R) : R.Eqv (l * (w * X)) (w * (l * X)) :=
  RE.eqv [l, w, X] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun v => by qringc

theorem alg_c2 (w Lo : R) : R.Eqv (w * (R.ofQ (invSucc 3) * Lo)) (R.ofQ (invSucc 3) * (Lo * w)) :=
  RE.eqv [w, Lo] (e1 := .mul (.var 0) (.mul (.const (invSucc 3)) (.var 1)))
    (e2 := .mul (.const (invSucc 3)) (.mul (.var 1) (.var 0))) fun v => by qringc

theorem alg_c3 (Y a w : R) : R.Eqv (Y * (a * w)) (Y * a * w) :=
  RE.eqv [Y, a, w] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qringc

theorem alg_c4 (l Lo w : R) : R.Eqv (R.ofQ (invSucc 3) * (l * Lo) * w) (R.ofQ (invSucc 3) * (l * (w * Lo))) :=
  RE.eqv [l, Lo, w] (e1 := .mul (.mul (.const (invSucc 3)) (.mul (.var 0) (.var 1))) (.var 2))
    (e2 := .mul (.const (invSucc 3)) (.mul (.var 0) (.mul (.var 2) (.var 1)))) fun v => by qringc

theorem alg_c5 (w X t : R) : R.Eqv (w * X * t) (w * (X * t)) :=
  RE.eqv [w, X, t] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qringc

theorem alg_c6 (w Lo : R) : R.Eqv (w * (R.ofQ (invSucc 7) * Lo)) (R.ofQ (invSucc 7) * (w * Lo)) :=
  RE.eqv [w, Lo] (e1 := .mul (.var 0) (.mul (.const (invSucc 7)) (.var 1)))
    (e2 := .mul (.const (invSucc 7)) (.mul (.var 0) (.var 1))) fun v => by qringc

set_option maxHeartbeats 4000000 in
/-- **Selberg's count, wired**: under the Hardy box, the side conditions on the parameters and the four balance
  conditions, `¾·Lo ≤ ν·(2/(h_d+1))·ℓ` for a `δ`-separated list of `ℓ` zeros of `ζ(½+it)` in `[0, T]`. -/
theorem selberg_wired (A AD : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
    (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
    (hy : Q.Le y0 2) {A' AD' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hAD : AD' + 1 ≤ AD)
    (hy1 : Q.Le (y1 + mq 4 * rho m) y0) (yq : Q) (hyq : Q.Le (Q.abs yq) y1) (hyq0 : Q.Le 0 yq) (hyp : Q.Lt 0 yq)
    (hyy : Q.Le yq y1) (hy10 : Q.Le 0 y1) (hy2 : Q.Le yq 2) (hyπ : R.Le (R.ofQ yq) R.piHalf)
    -- the mollifier
    {N mη k kc Rb jj N1 : Nat} (hNk : N + 1 ≤ 2 ^ k) (hC0 : C0 + 1 ≤ 2 ^ kc) (hRb : kc + 8 * k ≤ Rb)
    (hηN : R.Le (R.ofQ 1) (R.ofQ (invSucc mη) * R.lnat N)) (hNj : (N + 1) * (N + 1) + 1 ≤ 2 ^ jj) (hj : jj ≤ 3 * (mη + 1))
    (hN1 : (N + 1) * (N + 1) ≤ N1 + 1) (hW1 : 1 ≤ (N1 + 1) / ((N + 1) * (N + 1)))
    -- the height
    {T : Nat} (hT1 : 1 ≤ T) (hpi : R.Le R.piHalf (R.ofQ yq + R.ofQ (invSucc T))) (hNT8 : 2 * (N + 1) ^ 8 ≤ T + 1)
    -- the big box and the kernel cut-offs
    {S' M U D Dt c0 qq : Nat} (hSM : S' ≤ M) (hM : M + Rb ≤ A') (hD1 : 1 ≤ D) (hSR : 2 * Rb + 1 < U + 1 + D)
    (hSA : (U + 1 + D) + Rb + 1 + Rb ≤ A') (hS'1 : 1 ≤ S') (hDt1 : 1 ≤ Dt) (hSDt : S' + Dt = U + 1 + D)
    (hcS : c0 + Rb = S') (hTU : T ≤ U + 1) (hTM : T ≤ M) (hq1 : 1 ≤ qq) (hAq : T + 1 ≤ qq + 1)
    (hqP : 512 * E1 * S' ≤ (qq + 1) * (qq + 1)) (hNM : qq * (T + 1) + (T + 1) ≤ M)
    -- the small box
    (hS'D : S' + Rb ≤ AD') {S0 L4 e : Nat} (hSS0 : S' < S0) (hS0K : S0 < 4 * (L4 + 1)) (hS02 : 2 * Rb ≤ S0)
    (hS7 : 7 * Rb + 5 ≤ 4 * (L4 + 1)) (hSKA : 4 * (L4 + 1) + Rb ≤ AD') (hem : 2 * mη + 1 ≤ e) (hSe : S' ≤ 2 * (e + 1))
    (hWS : R.Le (R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (Q.abs (mq S0 - mq 0))) (R.ofQ (mq ((N1 + 1) / ((N + 1) * (N + 1))))))
    (hBkN1 : R.Le (R.ofQ (mq 2) * R.exp (R.ofQ (invSucc 3) * R.ofQ (mq (S0 + Rb))) * R.ofQ (mq (bK AD C0 + 1)))
      (R.ofQ (mq (N1 + 1))))
    {n1 I N0p J : Nat} (hN0p : (n1 + 1) * 2 ^ (I + 1) = N0p + 1) (hN0m : 2 * mη + 1 ≤ N0p)
    (hNTp : 2 * (N + 1) ^ 8 * E1 ^ (N0p + 1) ≤ T + 1) (hS'E : S' = Pmd N0p (J + 1) + 1)
    (hWN : R.Le (R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (mq (N0p + 1))) (R.ofQ (mq ((N1 + 1) / ((N + 1) * (N + 1))))))
    -- the window, the ζ-head, the range
    {hd : Nat} (hbS : Q.Le (Q.abs (invSucc hd)) (mq S')) {Tl N0 Mz Λ : Nat} (hN0 : N0 + 1 = Mz * Mz + 2 * Mz)
    (hTN : T + 1 ≤ N0) (hZT : R.Le (R.ofQ (mq Z0)) (R.ofQ (invSucc 3) + R.ofQ (invSucc 1) * R.ofQ (mq (Tl + 1))))
    (hΛ1 : 1 ≤ Λ) (hΛT : Tl + 1 + Λ + 1 ≤ T)
    -- the decisions
    (kk n kq Kq : Nat) {θ δl : Q} (hδl : Q.Lt 0 δl) (hθ0 : Q.Lt 0 θ)
    (hη : R.Le (ptE1 A C0 U D Rb c0 Dt (cMol (betaM (invSucc mη) N)) N +
      R.ofQ (mq (2 * (N + 1))) * R.ofQ (mq (2 * (N + 1))) * R.exp (R.ofQ (mq T)) * ptE2 A C0 T U yq + R.ofQ δl) (R.ofQ θ))
    {Eb : R} (hEb : R.Le (ptE1 A C0 U D Rb c0 Dt (cMol (betaM (invSucc mη) N)) N +
      R.ofQ (mq (2 * (N + 1))) * R.ofQ (mq (2 * (N + 1))) * R.exp (R.ofQ (mq T)) * ptE2 A C0 T U yq +
      R.ofQ (invSucc 1) * kap0 T * (R.ofQ (mq (2 * (N + 1))) * R.ofQ (mq (2 * (N + 1))) * zhE Tl T N0 Mz)) Eb)
    -- the race
    {ν lam : Q} {cnu clam : Nat} (hνc : Q.Le (invSucc cnu) ν) (hlamc : Q.Le (invSucc clam) lam)
    (h1 : R.Le (R.ofQ lam * R.ofQ (mq (1 + Λ * (hd + 1)))) (R.ofQ (invSucc 3) * selLo T N0 N Λ Eb))
    (h2 : R.Le ((q2E S' Kq (T + 1) (pKB (invSucc hd) (selBb N) (SbE mη) C0 N N1 n1 N0p S0 L4) +
      R.ofQ (invSucc kq * (mq Λ + 1))) * R.ofQ (mq (hd + 1))) (R.ofQ (invSucc 3) * (R.ofQ lam * selLo T N0 N Λ Eb)))
    (h3 : R.Le (R.ofQ (mq (1 + Λ * (hd + 1))) * R.ofQ (selτ θ δl kk n hd)) (R.ofQ (invSucc 7) * selLo T N0 N Λ Eb))
    (h4 : R.Le (q2E S' Kq (T + 1) (q2B e C0 N N1 S0 L4 (selBb N) (SbE mη)))
      (R.ofQ (invSucc 1) * (R.ofQ ν * selLo T N0 N Λ Eb))) :
    ∃ l : List R, (∀ γ ∈ l, Eqv (zLine γ) (ofR (R.ofQ 0)) ∧ R.Le (R.ofQ 0) γ ∧ R.Le γ (R.ofQ (mq T))) ∧
      (∃ δ : Q, Q.Lt 0 δ ∧ gapsDesc (R.ofQ δ) l) ∧
      R.Le (R.ofQ ⟨3, 4, by decide⟩ * selLo T N0 N Λ Eb) (R.ofQ ν * (R.ofQ (mq 2 * invSucc hd) * R.ofQ (mq l.length))) := by
  -- the kernels
  obtain ⟨ωH, hH⟩ := HT_hasDeriv A hy0 hcos hy
  obtain ⟨ωHD, hHD⟩ := HT_hasDeriv AD hy0 hcos hy
  have hη0 : Q.Le 0 (invSucc mη) := invSucc_nonneg mη
  have hβ : ∀ k, R.Le (R.abs (betaM (invSucc mη) N k)) (R.ofQ 1) := betaM_abs_le hη0 N
  have hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θab a b)) (R.ofQ (mq Rb)) := fun a b ha hb =>
    R.le_trans (θab_bits hNk a b ha hb) (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr (by omega))))
  have hcB : ∀ a b, R.Le (R.abs (cMol (betaM (invSucc mη) N) a b)) (R.ofQ (mq 1)) := cMol_betaM_bd hη0 N
  have hq0 : Q.Le 0 (invSucc hd) := invSucc_nonneg hd
  have hq1' : Q.Le (invSucc hd) 1 := Q.le_trans (invSucc_anti (Nat.zero_le hd)) (by decide)
  have hbM : Q.Le (Q.abs (invSucc hd)) (mq M) := Q.le_trans hbS (ofInt_le (Int.ofNat_le.mpr hSM))
  -- the small-box witnesses
  have hkD := uci_of_clamp (Kmol_uci AD hy0 hcos hy hHD hm hAD hy1 yq hyq (cMol (betaM (invSucc mη) N)) (fun a b => θab a b) N hθ
    (M := S') hS'D) S'
  have hBkD : ∀ u, R.Le (norm (kK AD hy0 hcos yq (cMol (betaM (invSucc mη) N)) (fun a b => θab a b) N S' u))
      (R.ofQ (mq ((N + 1) * ((N + 1) * (1 * bHT AD C0))))) := fun u =>
    Kmol_bd AD hy0 hcos hy hm hAD hy1 yq hyq (cMol (betaM (invSucc mη) N)) (fun a b => θab a b) N hθ hcB (M := S') hS'D _ (clM_abs S' u)
  have hkkD := kk_uci _ hkD hBkD
  have hkP := uci_of_clamp (kfun_uci AD hy0 hcos hy hHD hm hAD hy1 yq hyq (cMol (betaM (invSucc mη) N)) (fun a b => θab a b) N hθ hcB
    hS'D (invSucc hd) hbS hq0 hq1') S'
  have hBkP := kmol_bd AD hy0 hcos hy hm hAD hy1 yq hyq (cMol (betaM (invSucc mη) N)) (fun a b => θab a b) N hθ hcB hS'D
    (invSucc hd) hbS hq0 hq1'
  have hkkP := kk_uci _ hkP hBkP
  -- the small-box mean squares
  obtain ⟨ℓc, hℓc, -, hℓge, hQ2⟩ := Q2K_inst hy0 hcos hy hm hy1 yq hyq hyq0 hyy hAD N N1 hNk hC0 hRb hN1 hT1 hNT8 hyπ hpi
    hS'1 hSS0 hS0K hS02 hS7 hSKA hem hSe hNj hj (Nat.le_refl S') hkkD
  obtain ⟨ℓc', hℓc', -, hℓge', hPK⟩ := PK_inst hy0 hcos hy hm hy1 yq hyq hyq0 hyy hAD N N1 hNk hC0 hRb hN1 hT1 hyπ hpi
    hN0p hN0m hNTp hS'E hSS0 hS0K hS02 hS7 hSKA hNj hj (invSucc hd) hbS (Nat.le_refl S') hkkP
  have hcT := (cos_le_gap hyπ hpi).2.2
  have h8 := ellc_eight hℓc hcT hNT8
  have h8' := ellc_eight hℓc' hcT hNT8
  have hℓ0 : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (ellPP ℓc a b a' b') (R.ofQ 0) :=
    fun a b a' b' ha hb ha' hb' => R.le_trans (ellPP_le ℓc ha hb ha' hb') h8
  have hℓ0' : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (ellPP ℓc' a b a' b') (R.ofQ 0) :=
    fun a b a' b' ha hb ha' hb' => R.le_trans (ellPP_le ℓc' ha hb ha' hb') h8'
  have hL : R.Le (R.lnat ((N + 1) * (N + 1))) (R.ofQ (mq (3 * (mη + 1)))) :=
    R.le_trans (R.lnat_le (show (N + 1) * (N + 1) ≤ 2 ^ jj - 1 by omega)) (R.le_trans (lnat_bits_le jj)
      (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr hj))))
  have hS : R.Le (R.abs (Seps 0 (invSucc mη) N)) (SbE mη) := Seps_le (Q.le_refl 0)
    (Q.le_trans (Q.le_of_eqv (by decide : Q.Eqv (0 + 0) 0)) (invSucc_nonneg _)) N hL
  have hBk := BkE_le (η := invSucc mη) (N := N) hη0 hBkN1
  have hBk0 := BkE_nn AD C0 (invSucc mη) N N1 S0 Rb
  have hQ2b : R.Le (q2K e (BkE AD C0 (invSucc mη) N N1 S0 Rb) ℓc (invSucc mη) N N1 S0 L4 Rb (SbE mη))
      (q2B e C0 N N1 S0 L4 (selBb N) (SbE mη)) := q2K_le hη0 hℓge hS hℓ0 hBk0 hBk hW1 hWS
  have hPKb : R.Le (pKE (invSucc hd) (BkE AD C0 (invSucc mη) N N1 S0 Rb) ℓc' (invSucc mη) N N1 Rb n1 I N0p S0 L4 (SbE mη))
      (pKB (invSucc hd) (selBb N) (SbE mη) C0 N N1 n1 N0p S0 L4) :=
    pKE_le hη0 hN0p hBk0 hBk hℓge' hS hℓ0' hW1 hWN hWS (blkU_nn C0 N N1 (SbE_nn mη) (R.exp_nonneg _)) (blkV_nn N N1)
  -- the time mesh and the grid
  obtain ⟨ωmt, hωmt⟩ : ∃ x : Nat, x = (fun m => (fun m' => ωFkP M (Bkm A C0 N 1) (ωkm A C0 ωH (cMol (betaM (invSucc mη) N)) N 1 S') (4 * (M + 1) * (m' + 1)))
        (8 * Bkm A C0 N 1 * S' * (2 * m + 1 + 1)) + (fun m' => ωFkP M (Bkm A C0 N 1) (ωkm A C0 ωH (cMol (betaM (invSucc mη) N)) N 1 S')
        (4 * (M + 1) * (m' + 1))) (8 * Bkm A C0 N 1 * S' * (2 * m + 1 + 1))) (2 * kq + 1) := ⟨_, rfl⟩
  have hw : 1 ≤ ωmt + 1 := Nat.le_add_left 1 _
  have hδ := g_pos (hd := hd) hw
  have hmt : Q.Le (sgδ hd (ωmt + 1)) (invSucc ωmt) := g_le (hd := hd) hw
  have hι : Q.Le 0 (mq ((hd + 1) * (ωmt + 1))) := ofInt_nonneg _
  have hδι := g_iota (hd := hd) hw
  have ehq := g_hq (hd := hd) hw
  have hT0 : Q.Le 0 (sgT0 Tl hd (ωmt + 1)) := sgT0_nn hw
  have hQT : Q.Le (mq (Tl + 1) + mq Λ + 1) (mq T) := by
    unfold Q.Le mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; omega
  have hbT : ∀ j, Q.Le (tgc (sgT0 Tl hd (ωmt + 1)) (sgδ hd (ωmt + 1)) (sgJ hd Λ (ωmt + 1)) j) (mq T) := fun j =>
    Q.le_trans (g_top hw hΛ1 Tl j) hQT
  have hb : ∀ j, Q.Le (Q.abs (tgc (sgT0 Tl hd (ωmt + 1)) (sgδ hd (ωmt + 1)) (sgJ hd Λ (ωmt + 1)) j)) (mq M) := fun j =>
    Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg (g_nn hw Tl j))) (Q.le_trans (hbT j) (ofInt_le (Int.ofNat_le.mpr hTM)))
  have hT0l : Q.Le (mq (Tl + 1)) (tgc (sgT0 Tl hd (ωmt + 1)) (sgδ hd (ωmt + 1)) (sgJ hd Λ (ωmt + 1)) (sgm (ωmt + 1))) :=
    Q.le_of_eqv (Q.eqv_symm (g_tm hw Tl))
  have hTneg : Q.Le (-(mq T)) (sgT0 Tl hd (ωmt + 1)) := Q.le_trans (by
    unfold Q.Le mq ofInt; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
    push_cast; omega) hT0
  have hTA0 : Q.Lt (-mq (T + 1)) (sgT0 Tl hd (ωmt + 1)) := Q.lt_of_lt_of_le (by
    unfold Q.Lt mq ofInt; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
    push_cast; omega) hT0
  have hTA1 : Q.Lt (tgc (sgT0 Tl hd (ωmt + 1)) (sgδ hd (ωmt + 1)) (sgJ hd Λ (ωmt + 1)) (sgJ hd Λ (ωmt + 1))) (mq (T + 1)) :=
    Q.lt_of_le_of_lt (hbT _) (by unfold Q.Lt mq ofInt; simp only; push_cast; omega)
  -- the decision mesh
  have hmesh := g_mesh (hd := hd) (Λ := Λ) hw Tl (fun _ => ωG A C0 ωH (cMol (betaM (invSucc mη) N)) N 1 M 0 (4 * (M + 1) * (2 * kk + 1 + 1)))
  -- the quadrature mesh
  obtain ⟨ω1, hω1⟩ : ∃ x : Nat, x = ωFkP M ((N + 1) * ((N + 1) * (1 * bHT A C0))) (ωK A C0 ωH (cMol (betaM (invSucc mη) N)) N) (2 * Kq + 1) := ⟨_, rfl⟩
  obtain ⟨ω2, hω2⟩ : ∃ x : Nat, x = (fun m => ωK A C0 ωH (cMol (betaM (invSucc mη) N)) N ((N + 1) * ((N + 1) * (1 * bHT A C0)) * (2 * m + 1 + 1)) + ωK A C0 ωH (cMol (betaM (invSucc mη) N)) N
    ((N + 1) * ((N + 1) * (1 * bHT A C0)) * (2 * m + 1 + 1))) (2 * Kq + 1) := ⟨_, rfl⟩
  obtain ⟨ω3, hω3⟩ : ∃ x : Nat, x = ωFkP M (Bkm A C0 N 1) (ωkm A C0 ωH (cMol (betaM (invSucc mη) N)) N 1 S') (2 * Kq + 1) := ⟨_, rfl⟩
  obtain ⟨ω4, hω4⟩ : ∃ x : Nat, x = (fun m => ωkm A C0 ωH (cMol (betaM (invSucc mη) N)) N 1 S' (Bkm A C0 N 1 * (2 * m + 1 + 1)) + ωkm A C0 ωH (cMol (betaM (invSucc mη) N)) N 1 S'
    (Bkm A C0 N 1 * (2 * m + 1 + 1))) (2 * Kq + 1) := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ x : Nat, x = (2 * S' + 1) * (ω1 + ω2 + ω3 + ω4 + 1) := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hPd]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hNn1 : 1 ≤ S' * (T + 1) * P := Nat.mul_pos (Nat.mul_pos hS'1 (Nat.succ_pos _)) hP1
  have hNn : S' * (T + 1) * P - 1 + 1 = S' * (T + 1) * P := by omega
  have hPle : P ≤ S' * (T + 1) * P := Nat.le_mul_of_pos_left P (Nat.mul_pos hS'1 (Nat.succ_pos _))
  have hms : ∀ W, W ≤ ω1 + ω2 + ω3 + ω4 → Q.Le (Q.abs (R.step (-mq S') (mq S') (S' * (T + 1) * P - 1))) (invSucc W) :=
    fun W hW => step_small (mq_sym_le S') (by rw [hNn]; refine Nat.le_trans ?_ hPle; rw [hPd]; exact Nat.mul_le_mul_left _ (by omega))
  -- the conditional count
  have hν0 : Q.Le 0 ν := Q.le_trans (invSucc_nonneg _) hνc
  have hlam0 : Q.Le 0 lam := Q.le_trans (invSucc_nonneg _) hlamc
  have hmt' := Q.le_trans hmt (invSucc_anti (Nat.le_of_eq hωmt.symm))
  have hmQ := Q.le_trans (hms ω1 (by omega)) (invSucc_anti (Nat.le_of_eq hω1.symm))
  have hmQ2 := Q.le_trans (hms ω2 (by omega)) (invSucc_anti (Nat.le_of_eq hω2.symm))
  have hmP := Q.le_trans (hms ω3 (by omega)) (invSucc_anti (Nat.le_of_eq hω3.symm))
  have hmP2 := Q.le_trans (hms ω4 (by omega)) (invSucc_anti (Nat.le_of_eq hω4.symm))
  obtain ⟨l, hl, hgap, hineq⟩ := selberg_cond A hy0 hcos hy hH hm hA hy1 yq hyq (betaM (invSucc mη) N) N hθ hcB hSM hM
    hy10 hyp hyy (Yb := 2) hy2 hD1 hSR hSA hS'1 hDt1 hSDt hcS hTU hTM (fun t _ => molL_normSq_le hβ N t)
    (fun t ht => exp_ty_le hyq0 hy2 ht) hδl hθ0 hη hpi hN0 hTN hZT (by omega) hδ hι hδι (Nat.le_refl _) hb hT0l (hbT _)
    hTneg (ν := ν) (lam := lam) (n := n) hν0 hlam0 hmesh hAD hS'D (Nat.le_refl S') hkkD hQ2 (invSucc hd) hbS hbM hq0 hq1'
    ehq hkkP hPK (by omega) hP1 hq1 hAq hqP hNn hNM Kq hmQ hmQ2 hmP hmP2 hTA0 hTA1 kq hmt'
  -- the zeros lie in `[0, T]`
  have hJe := tgc_eq (sgT0 Tl hd (ωmt + 1)) (sgδ hd (ωmt + 1)) (Nat.le_refl (sgJ hd Λ (ωmt + 1)))
  have h0e : Q.Le 0 (sgT0 Tl hd (ωmt + 1) + mq 0 * sgδ hd (ωmt + 1)) :=
    Q.le_trans hT0 (Q.le_add_of_nonneg_right (Q.mul_nonneg (ofInt_nonneg 0) (Q.le_of_lt hδ)))
  refine ⟨l, fun γ hγ => ⟨(hl γ hγ).1, R.le_trans (R.ofQ_le h0e) (hl γ hγ).2.1, R.le_trans (hl γ hγ).2.2 (R.ofQ_le ?_)⟩,
    ⟨sgδ hd (ωmt + 1), hδ, hgap⟩, ?_⟩
  · have := hbT (sgJ hd Λ (ωmt + 1)); rw [hJe] at this; exact this
  -- the race
  have hw1 : sgm (ωmt + 1) + 1 = ωmt + 1 := by unfold sgm; omega
  have hpq := tgc_le (sgT0 Tl hd (ωmt + 1)) (Q.le_of_lt hδ) (sgJ hd Λ (ωmt + 1))
    (show sgm (ωmt + 1) ≤ sgm (ωmt + 1) + sgL hd Λ (ωmt + 1) + 1 by omega)
  have hlen : R.Eqv (R.ofQ (tgc (sgT0 Tl hd (ωmt + 1)) (sgδ hd (ωmt + 1)) (sgJ hd Λ (ωmt + 1))
      (sgm (ωmt + 1) + sgL hd Λ (ωmt + 1) + 1)) + -R.ofQ (tgc (sgT0 Tl hd (ωmt + 1)) (sgδ hd (ωmt + 1)) (sgJ hd Λ (ωmt + 1))
      (sgm (ωmt + 1)))) (R.ofQ (mq Λ)) := by
    refine R.eqv_trans (R.add_respects (R.ofQ_eqv (g_tend hw hΛ1 Tl)) (R.neg_respects (R.ofQ_eqv (g_tm hw Tl)))) ?_
    exact RE.eqv [] (e1 := .add (.add (.const (mq (Tl + 1))) (.const (mq Λ))) (.neg (.const (mq (Tl + 1)))))
      (e2 := .const (mq Λ)) fun _ => by qfm
  have hLo := lowE_ge A C0 U D Rb c0 Dt T Tl N0 Mz yq (R.ofQ (mq (2 * (N + 1))) * R.ofQ (mq (2 * (N + 1))))
    (R.exp (R.ofQ (mq T))) hpq hηN hEb
  have hLo' : R.Le (selLo T N0 N Λ Eb) (lowE A C0 U D Rb c0 Dt T Tl N0 Mz yq (betaM (invSucc mη) N) N
      (R.ofQ (mq (2 * (N + 1))) * R.ofQ (mq (2 * (N + 1)))) (R.exp (R.ofQ (mq T)))
      (tgc (sgT0 Tl hd (ωmt + 1)) (sgδ hd (ωmt + 1)) (sgJ hd Λ (ωmt + 1)) (sgm (ωmt + 1)))
      (tgc (sgT0 Tl hd (ωmt + 1)) (sgδ hd (ωmt + 1)) (sgJ hd Λ (ωmt + 1)) (sgm (ωmt + 1) + sgL hd Λ (ωmt + 1) + 1))) :=
    R.le_trans (R.le_of_eqv (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (R.eqv_refl _)
      (R.eqv_symm hlen)) (R.eqv_refl _))) (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm hlen))))) hLo
  -- the other bounds of the race
  have hQb : R.Le (q2E S' Kq (T + 1) (q2K e (BkE AD C0 (invSucc mη) N N1 S0 Rb) ℓc (invSucc mη) N N1 S0 L4 Rb (SbE mη)))
      (q2E S' Kq (T + 1) (q2B e C0 N N1 S0 L4 (selBb N) (SbE mη))) := q2E_mono hQ2b
  have hK1 : Q.Le (invSucc kq * (mq (sgm (ωmt + 1) + sgL hd Λ (ωmt + 1) + 1) * sgδ hd (ωmt + 1))) (invSucc kq * (mq Λ + 1)) :=
    Q.mul_le_mul (invSucc_nonneg _) (Q.le_refl _) (Q.mul_nonneg (ofInt_nonneg _) (Q.le_of_lt hδ)) (g_Kδ hw hΛ1)
  have hPw : R.Le (pEw S' Kq (T + 1) kq (sgm (ωmt + 1) + sgL hd Λ (ωmt + 1)) (sgδ hd (ωmt + 1))
      (pKE (invSucc hd) (BkE AD C0 (invSucc mη) N N1 S0 Rb) ℓc' (invSucc mη) N N1 Rb n1 I N0p S0 L4 (SbE mη)))
      (q2E S' Kq (T + 1) (pKB (invSucc hd) (selBb N) (SbE mη) C0 N N1 n1 N0p S0 L4) + R.ofQ (invSucc kq * (mq Λ + 1))) :=
    R.add_le_add (q2E_mono hPKb) (R.ofQ_le hK1)
  have hι0 : R.Le (R.ofQ 0) (R.ofQ (mq ((hd + 1) * (ωmt + 1)))) := R.ofQ_le hι
  have hP := R.mul_le_mul_nonneg hPw hι0
  have hτ : R.Le (R.ofQ (tauG θ δl (sgδ hd (ωmt + 1)) kk (sgm (ωmt + 1)) + invSucc n + invSucc n)) (R.ofQ (selτ θ δl kk n hd)) :=
    R.le_of_eqv (R.ofQ_eqv (tauG_eq θ δl _ kk _ n hd ehq))
  -- the balance conditions on the grid
  have hX0 : R.Le (R.ofQ 0) (R.ofQ (mq (1 + Λ * (hd + 1)))) := R.ofQ_le (ofInt_nonneg _)
  have hW0 : R.Le (R.ofQ 0) (R.ofQ (mq (ωmt + 1))) := R.ofQ_le (ofInt_nonneg _)
  have hLm : R.Le (R.ofQ (mq (sgm (ωmt + 1) + sgL hd Λ (ωmt + 1) + 1)))
      (R.ofQ (mq (ωmt + 1)) * R.ofQ (mq (1 + Λ * (hd + 1)))) :=
    R.le_trans (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr (g_Lm (hd := hd) (Λ := Λ) hw)))) (R.le_of_eqv (R.eqv_symm (mq_mulR _ _)))
  have hHh : R.Eqv (R.ofQ (mq (sgm (ωmt + 1) + 1))) (R.ofQ (mq (ωmt + 1))) := by rw [hw1]; exact R.eqv_refl _
  have hlam0' : R.Le (R.ofQ 0) (R.ofQ lam) := R.ofQ_le hlam0
  have r1 : R.Le (R.ofQ lam * R.ofQ (mq (sgm (ωmt + 1) + sgL hd Λ (ωmt + 1) + 1)))
      (R.ofQ (invSucc 3) * (selLo T N0 N Λ Eb * R.ofQ (mq (sgm (ωmt + 1) + 1)))) := by
    refine R.le_trans (R.mul_le_mul_left' hlam0' hLm) (R.le_trans (R.le_of_eqv (alg_c1 _ _ _))
      (R.le_trans (R.mul_le_mul_left' hW0 h1) (R.le_of_eqv ?_)))
    exact R.eqv_trans (alg_c2 _ _) (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm hHh)))
  have r2 : R.Le ((q2E S' Kq (T + 1) (pKB (invSucc hd) (selBb N) (SbE mη) C0 N N1 n1 N0p S0 L4) + R.ofQ (invSucc kq * (mq Λ + 1))) *
      R.ofQ (mq ((hd + 1) * (ωmt + 1))))
      (R.ofQ (invSucc 3) * (R.ofQ lam * (R.ofQ (mq (sgm (ωmt + 1) + 1)) * selLo T N0 N Λ Eb))) := by
    have e : R.Eqv (R.ofQ (mq ((hd + 1) * (ωmt + 1)))) (R.ofQ (mq (hd + 1)) * R.ofQ (mq (ωmt + 1))) := R.eqv_symm (mq_mulR _ _)
    refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) e)) (R.le_trans (R.le_of_eqv (alg_c3 _ _ _))
      (R.le_trans (R.mul_le_mul_nonneg h2 hW0) (R.le_of_eqv ?_)))
    exact R.eqv_trans (alg_c4 _ _ _)
      (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_symm hHh) (R.eqv_refl _))))
  have hτ0 : R.Le (R.ofQ 0) (R.ofQ (selτ θ δl kk n hd)) := R.ofQ_le (by
    unfold selτ
    have := Q.le_of_lt hθ0; have := Q.le_of_lt hδl
    refine Q.add_nonneg (Q.add_nonneg (Q.add_nonneg (Q.add_nonneg (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg 2)
      (Q.add_nonneg (Q.add_nonneg (Q.le_of_lt hθ0) (invSucc_nonneg _)) (invSucc_nonneg _))) (invSucc_nonneg _))
      (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg 2) (invSucc_nonneg _)) (invSucc_nonneg _))) (Q.le_of_lt hδl))
      (invSucc_nonneg _)) (invSucc_nonneg _))
  have r3 : R.Le (R.ofQ (mq (sgm (ωmt + 1) + sgL hd Λ (ωmt + 1) + 1)) * R.ofQ (selτ θ δl kk n hd))
      (R.ofQ (invSucc 7) * (R.ofQ (mq (sgm (ωmt + 1) + 1)) * selLo T N0 N Λ Eb)) := by
    refine R.le_trans (R.mul_le_mul_nonneg hLm hτ0) (R.le_trans (R.le_of_eqv (alg_c5 _ _ _))
      (R.le_trans (R.mul_le_mul_left' hW0 h3) (R.le_of_eqv ?_)))
    exact R.eqv_trans (alg_c6 _ _) (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_symm hHh) (R.eqv_refl _)))
  have hrace := race_abs (R.ofQ_le hν0) hlam0' (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _)) hLo' hP hτ hQb r1 r2 r3 h4 hineq
  -- dividing by `νλ(m′+1)`
  have hX : R.Le (R.ofQ (invSucc ((cnu + 1) * (((clam + 1) * (0 + 1) - 1) + 1) - 1)))
      (R.ofQ ν * (R.ofQ lam * R.ofQ (mq (sgm (ωmt + 1) + 1)))) := by
    have hw' : Q.Le (invSucc 0) (mq (sgm (ωmt + 1) + 1)) := by
      unfold Q.Le invSucc mq ofInt; simp only; push_cast; omega
    have hq := invSucc_mul_le hνc (invSucc_mul_le hlamc hw')
    exact R.le_trans (R.ofQ_le hq) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mulE _ _))
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (ofQ_mulE _ _)))))
  have hcnt := race_count hX (R.eqv_symm (ofQ_mulE _ _)) hrace
  refine R.le_trans hcnt (R.mul_le_mul_left' (R.ofQ_le hν0) ?_)
  have e : R.Eqv (R.ofQ (sgδ hd (ωmt + 1)) * R.ofQ (mq ((sgm (ωmt + 1) + 2) * l.length)))
      (R.ofQ (mq (sgm (ωmt + 1) + 2) * sgδ hd (ωmt + 1)) * R.ofQ (mq l.length)) := by
    refine R.eqv_trans (ofQ_mulE _ _) (R.eqv_trans (R.ofQ_eqv ?_) (R.eqv_symm (ofQ_mulE _ _)))
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
  exact R.le_trans (R.le_of_eqv e) (R.mul_le_mul_nonneg (R.ofQ_le (g_m2 hw)) (R.ofQ_le (ofInt_nonneg _)))

end Cx

end TDLean.Constructive
