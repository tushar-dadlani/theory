/-
  TDLean.Constructive.CxZetaJensenB -- **the Jensen route with Blaschke factors at height `T`** (W689, practical
  Turing constants, part 38).

  `Cx.poly_pt_exact4B` (W688) in the ζ geometry (`R₁ = 11/4`, `ρ = 7/4`, `R_s = 7/6`, `θ = 3/4`, `q = 26/27`):
  `1/R₁² = 16/121`, `n_a = 5/2`, `n_u = 5/3`, `δ = 3/10`, `D = 17/10` (**`Cx.holo_pt_exact4B`**). The `λ`
  inequality is `Cx.hlam_okJ` at `B = 0`, `m = 1`: `16G²X²·4 ≤ 4·2^{L₁}` with **`L₁ = blen(16G²X²)`** (`Cx.zL1B`;
  was `blen(16G²X²·2^{⌈13B/8⌉})`), `λ₀ = 7⌈(L₁ + 21)/20⌉` (`Cx.zL0B`). The near roots now cost `(ρ²D)^B` with
  `ρ²D = 833/160 ≤ 7 ≤ e²` (`Cx.hk'_okB`), so the integral bound keeps its `2B` (**`Cx.zeta_int_loB`**).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaJensen
import TDLean.Constructive.CxBlaschkeLow
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `1/R₁² = 16/121`. -/
def iRJ : Q := mq 16 * invSucc 120
/-- `n_a = 5/2 ≥ √2 ρ`. -/
def naJ : Q := mq 5 * invSucc 1
/-- `n_u = 5/3 ≥ √2 R_s`. -/
def nuJ : Q := mq 5 * invSucc 2
/-- `δ = 3/10 ≥ θ R_s n_a/R₁²`. -/
def δJ : Q := mq 3 * invSucc 9
/-- `D = 17/10 ≥ (1 + δ)²`. -/
def DJ : Q := mq 17 * invSucc 9

/-- **The `λ` inequality with Blaschke factors**: `Cx.hlam_okJ` at `B = 0`, `m = 1`. -/
theorem hlam_okB (z : Nat) {Kη X P L0 : Nat}
    (hN : 16 * ((2 * z + 2) * (2 * z + 2)) * (X * X) * 49 ^ 0 * (2 ^ 1 * 2 ^ 1) ≤ 16 ^ 0 * P)
    (hexp : R.Le (R.ofQ (mq P)) (R.exp (R.ofQ (mq L0)) * R.exp (R.ofQ (mq L0)))) :
    R.Le (R.ofQ (mq 2) * (R.ofQ (mq 2) * R.ofQ (mq 2) * R.ofQ (mq ((Kη + 1) * X * ((Kη + 1) * X)))))
      (R.ofQ (m0c z Kη) * (R.exp (R.ofQ (mq L0)) * R.exp (R.ofQ (mq L0)))) := by
  have h := hlam_okJ z (Kη := Kη) (B := 0) (m := 1) hN hexp
  have h' : R.Le (R.ofQ (mq 2) * (R.ofQ 1 * (R.ofQ (mq 2) * R.ofQ (mq 2) * R.ofQ (mq ((Kη + 1) * X * ((Kη + 1) * X))))))
      (R.ofQ (1 * m0c z Kη) * (R.exp (R.ofQ (mq L0)) * R.exp (R.ofQ (mq L0)))) := h
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h' (R.le_of_eqv (R.mul_respects (R.ofQ_eqv ?_) (R.eqv_refl _))))
  · exact RE.eqv [R.ofQ (mq ((Kη + 1) * X * ((Kη + 1) * X)))]
      (e1 := .mul (.const (mq 2)) (.mul (.mul (.const (mq 2)) (.const (mq 2))) (.var 0)))
      (e2 := .mul (.const (mq 2)) (.mul (.const 1) (.mul (.mul (.const (mq 2)) (.const (mq 2))) (.var 0)))) fun v => by qringc
  · unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- **`Cx.holo_pt_exact4` with Blaschke factors** (`Cx.poly_pt_exact4B`): the `λ` inequality without `ρ` and the
  conclusion with `(ρ²D)^B`. -/
theorem holo_pt_exact4B {p : List Cx} {n : Nat} (hlen : p.length = n + 1)
    (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1))) {Kη z Xb Ee B m K w L0 : Nat}
    (hup : ∀ jj, jj < 2 ^ m →
      R.Le (norm (ofR (R.ofQ (invSucc Kη)) * peval p (ofR (R.ofQ R1J) * pow (ωm m) jj))) (R.ofQ (mq Xb)))
    (hc0 : R.Le (R.ofQ (invSucc (2 * z + 1)) + -R.ofQ (invSucc Ee))
      (norm (ofR (R.ofQ (invSucc Kη)) * peval p (ofR (R.ofQ 0)))))
    (hE : 2 * (2 * z + 2) ≤ Ee + 1)
    (hBn : 8 * (2 * z + 2) * (2 * z + 2) * (Xb * Xb) * 49 ^ (B + 1) + 1 ≤ 121 ^ (B + 1))
    (hM : n + 1 ≤ 2 ^ m) (hKw : K + 1 = 19 * w) (hw : 3 * (n * (4 * eB (26 + 1))) ≤ 2 ^ w) (hK : 2 * K < 2 ^ m)
    (hlam : R.Le (R.ofQ (mq 2) * (R.ofQ (mq 2) * R.ofQ (mq 2) * R.ofQ (mq ((Kη + 1) * Xb * ((Kη + 1) * Xb)))))
      (R.ofQ (m0c z Kη) * (R.exp (R.ofQ (mq L0)) * R.exp (R.ofQ (mq L0))))) :
    ((pfactor n p hlen hlead).1.filter (nearB 15 τJ)).length ≤ B ∧
    ∀ x : Cx, R.Le (norm x) (R.ofQ θJ * R.ofQ RsJ) → R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cJn) →
      R.Le (normSq (prodLin ((pfactor n p hlen hlead).1.filter (nearB 15 τJ)) x) *
          (R.ofQ (m0c z Kη) * zκ (R.ofQ (mq L0)) 3))
        (R.pw (R.ofQ ρJ * R.ofQ ρJ * R.ofQ DJ) B * normSq (peval p x)) := by
  have hMb : ∀ jj, jj < 2 ^ m → R.Le (normSq (peval p (ofR (R.ofQ R1J) * pow (ωm m) jj)))
      (R.ofQ (mq ((Kη + 1) * Xb * ((Kη + 1) * Xb)))) := fun jj hjj => by
    exact R.le_trans (eta_up (hup jj hjj)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const (mq (Kη + 1))) (.const (mq Xb)))
      (.mul (.const (mq (Kη + 1))) (.const (mq Xb)))) (e2 := .const (mq ((Kη + 1) * Xb * ((Kη + 1) * Xb))))
      fun v => by simp only [RE.ev]; qeq))
  have hge := hge_ok z hE
  have hm0 : R.Le (R.ofQ (m0c z Kη)) (normSq (peval p (ofR (R.ofQ 0)))) :=
    R.le_trans (hm0r_ok z (Kη := Kη) hE) (eta_low (R.sub_nonneg hge) hc0)
  have P := poly_pt_exact4B (m := m) (K := K) (nθ := 3) (mq_ := 26) (k := 0) (N := 15) (B := B) (τ := τJ) (R1 := R1J)
    (ρn := ρJ) (Rs := RsJ2) (q := qJ2) (θ := θJ2) (c := cJn) (m0 := m0c z Kη) (iR := iRJ) (na := naJ) (nu := nuJ)
    (δ := δJ) (D := DJ) (lam0 := R.ofQ (mq L0))
    hlen hlead hM (by unfold R1J mq ofInt invSucc; decide) (by unfold ρJ mq ofInt invSucc; decide)
    (R.ofQ_le (by unfold ρJ R1J Q.Le mq ofInt invSucc; decide))
    (cle (a := 1) (b := ρJ * ρJ) (fun _ => rfl) (fun _ => rfl) (by unfold ρJ Q.Le mq ofInt invSucc; decide))
    (cle (a := τJ + invSucc 15) (b := ρJ * ρJ) (fun _ => rfl) (fun _ => rfl) (by unfold τJ ρJ Q.Le mq ofInt invSucc; decide))
    (cle (a := cJn) (b := τJ + -invSucc 15) (fun _ => rfl) (fun _ => rfl) (by unfold τJ cJn Q.Le mq ofInt invSucc; decide))
    (by unfold R1J iRJ Q.Eqv mq ofInt invSucc; decide) (by unfold iRJ Q.Le mq ofInt invSucc; decide)
    (by unfold RsJ2 Q.Le mq ofInt invSucc; decide)
    (cle (a := mq 2 * mq 2 * (RsJ2 * RsJ2)) (b := R1J * R1J) (fun _ => rfl) (fun _ => rfl)
      (by unfold RsJ2 R1J Q.Le mq ofInt invSucc; decide))
    (by unfold cJn mq ofInt invSucc; decide) (by unfold qJ2 mq ofInt invSucc; decide)
    (R.ofQ_le (by unfold cJn Q.Le mq ofInt invSucc; decide))
    (m0c_pos _ _)
    (R.ofQ_le (ofInt_nonneg _)) hMb hm0
    (hB_okJ z hBn)
    (by unfold qJ2 Q.Le mq ofInt invSucc; decide)
    (cle (a := qJ2 + invSucc 26) (b := 1) (fun _ => rfl) (fun _ => rfl) (by unfold qJ2 Q.Le mq ofInt invSucc; decide))
    (heps_okJ2 hKw hw)
    hK
    (by unfold θJ2 Q.Le mq ofInt invSucc; decide)
    (cle (a := θJ2 + invSucc 3) (b := 1) (fun _ => rfl) (fun _ => rfl) (by unfold θJ2 Q.Le mq ofInt invSucc; decide))
    (cle (a := mq 2 * (RsJ2 * RsJ2)) (b := qJ2 * qJ2 * cJn) (fun _ => rfl) (fun _ => rfl)
      (by unfold RsJ2 qJ2 cJn Q.Le mq ofInt invSucc; decide))
    (by unfold naJ Q.Le mq ofInt invSucc; decide) (by unfold naJ ρJ Q.Le mq ofInt invSucc; decide)
    (by unfold nuJ Q.Le mq ofInt invSucc; decide) (by unfold nuJ RsJ2 Q.Le mq ofInt invSucc; decide)
    (by unfold nuJ naJ iRJ qJ2 Q.Le mq ofInt invSucc; decide)
    (by unfold θJ2 RsJ2 naJ iRJ δJ Q.Le mq ofInt invSucc; decide)
    (by unfold δJ qJ2 Q.Le mq ofInt invSucc; decide)
    (by unfold δJ DJ Q.Le mq ofInt invSucc; decide) (by unfold DJ Q.Le mq ofInt invSucc; decide)
    (R.ofQ_le (ofInt_nonneg _))
    hlam
  refine ⟨P.1, fun x hx hxs => P.2 x (R.le_trans hx (cle (a := θJ * RsJ) (b := θJ2 * RsJ2) (fun _ => rfl)
    (fun _ => rfl) (by unfold θJ RsJ θJ2 RsJ2 Q.Le mq ofInt invSucc; decide)))
    (R.le_trans hxs (cle (a := q910 * q910 * cJn) (b := qJ2 * qJ2 * cJn) (fun _ => rfl) (fun _ => rfl)
      (by unfold q910 qJ2 cJn Q.Le mq ofInt invSucc; decide)))⟩

/-- **`L₁` with Blaschke factors**: `blen(16G²X²)` (no `2^{⌈13B/8⌉}`). -/
abbrev zL1B (T : Nat) : Nat := blen (16 * ((2 * zK 7 + 2) * (2 * zK 7 + 2)) * (zXs T * zXs T))
/-- `λ₀ = 7⌈(2 + L₁ + 19)/20⌉` for `Cx.zL1B`. -/
abbrev zL0B (T : Nat) : Nat := 7 * ((2 * 1 + zL1B T + 19) / 20)

theorem zL_hNB (T : Nat) : 16 * ((2 * zK 7 + 2) * (2 * zK 7 + 2)) * (zXs T * zXs T) * 49 ^ 0 * (2 ^ 1 * 2 ^ 1) ≤
    16 ^ 0 * (4 ^ 1 * 2 ^ zL1B T) := by
  have hY := lt_blen (16 * ((2 * zK 7 + 2) * (2 * zK 7 + 2)) * (zXs T * zXs T))
  show _ ≤ _ * (_ * 2 ^ blen _)
  generalize 16 * ((2 * zK 7 + 2) * (2 * zK 7 + 2)) * (zXs T * zXs T) = Y at hY ⊢
  generalize 2 ^ blen Y = Z at hY ⊢
  rw [show (49 : Nat) ^ 0 = 1 from rfl, show (16 : Nat) ^ 0 = 1 from rfl, show (2 : Nat) ^ 1 = 2 from rfl,
    show (4 : Nat) ^ 1 = 4 from rfl]
  omega

/-- **The model against its near roots, with Blaschke factors**: at most `B` near roots, and
  `|Π_{near}(x − a)|² m₀ ½(e^{−C}/4)² ≤ (ρ²D)^B |p(x)|²` with `λ₀ = Cx.zL0B`. -/
theorem zjensen_ptB {T : Nat} (hT : 5 ≤ T) :
    ((pfactor _ (zpT (zF T) T) (zp_len _ T) (zp_lead _ T)).1.filter (nearB 15 τJ)).length ≤ zB0 T ∧
    ∀ x : Cx, R.Le (norm x) (R.ofQ θJ * R.ofQ RsJ) → R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cJn) →
      R.Le (normSq (prodLin ((pfactor _ (zpT (zF T) T) (zp_len _ T) (zp_lead _ T)).1.filter (nearB 15 τJ)) x) *
          (R.ofQ (m0c (zK 7) (bpKη (zF T) (T + 6))) * zκ (R.ofQ (mq (zL0B T))) 3))
        (R.pw (R.ofQ ρJ * R.ofQ ρJ * R.ofQ DJ) (zB0 T) * normSq (peval (zpT (zF T) T) x)) := by
  have hE : 2 * (2 * zK 7 + 2) ≤ bpA (zF T) (T + 6) - 1 + 1 := by
    have h1 := bpA_ge (zF T) (T + 6); have h2 := bpA_succ (zF T) (T + 6)
    have h3 : zF T = zLB T + zK 7 := rfl
    omega
  exact holo_pt_exact4B (zp_len _ T) (zp_lead _ T) (Kη := bpKη (zF T) (T + 6)) (z := zK 7) (Xb := zXs T)
    (Ee := bpA (zF T) (T + 6) - 1) (B := zB0 T) (m := zmS2 T) (K := zKbJ2 T)
    (w := zwJ2 T) (L0 := zL0B T)
    (fun jj _ => zmodel_up_s (zF T) hT _ jj) (zmodel_c0 (zF T) hT) hE (zB0_hB T) (zmS2_hM T) (zKbJ2_hKw T)
    (zwJ2_hw T) (zKbJ2_hK T) (hlam_okB (zK 7) (zL_hNB T) (hP_ok20 1 _))

/-- `e² ≥ 7` (`e ≥ 2718/1000`). -/
theorem exp2_ge7 : R.Le (R.ofQ (mq 7)) (R.exp (R.ofQ (mq 2))) := by
  have h := exp1_ge
  have h0 : R.Le (R.ofQ 0) (R.ofQ (mq 2718 * invSucc 999)) := R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)
  refine R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide : Q.Le (mq 7) ((mq 2718 * invSucc 999) * (mq 2718 * invSucc 999))))
    (R.le_trans (R.le_of_eqv (Cx.ofQ_mul2 _ _)) (R.le_trans (rmul_le2 h h (R.exp_nonneg _) h0) (R.le_of_eqv ?_)))
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects ?_)
  exact RE.eqv [] (e1 := .add (.const 1) (.const 1)) (e2 := .const (mq 2)) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide

/-- **`(ρ²D)^B ≤ e^{2B}`** (`ρ²D = 833/160 ≤ 7 ≤ e²`). -/
theorem hk'_okB (B : Nat) : R.Le (R.pw (R.ofQ ρJ * R.ofQ ρJ * R.ofQ DJ) B) (R.exp (R.ofQ (mq (2 * B)))) := by
  have h7 : R.Le (R.ofQ ρJ * R.ofQ ρJ * R.ofQ DJ) (R.exp (R.ofQ (mq 2))) :=
    R.le_trans (cle (a := ρJ * ρJ * DJ) (b := mq 7) (fun _ => rfl) (fun _ => rfl)
      (by unfold ρJ DJ Q.Le mq ofInt invSucc; decide)) exp2_ge7
  have h0 : R.Le (R.ofQ 0) (R.ofQ ρJ * R.ofQ ρJ * R.ofQ DJ) :=
    R.mul_nonneg (R.mul_self_nonneg _) (R.ofQ_le (by unfold DJ Q.Le mq ofInt invSucc; decide))
  refine R.le_trans (R.pw_mono h0 h7 B) (R.le_of_eqv (R.eqv_trans (R.pw_exp _ B) (R.exp_respects ?_)))
  exact RE.eqv [] (e1 := .mul (.const (mq B)) (.const (mq 2))) (e2 := .const (mq (2 * B))) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-- The constant of the lower bound with Blaschke factors: `16(λ₀ + 2) + 2B + 11 + lg(T + 4)`, `λ₀ = Cx.zL0B`. -/
abbrev zKloB (T : Nat) : Nat := 16 * (zL0B T + 2) + 2 * zB0 T + 11 + lg2N (T + 1 + 2 + 1)

/-- **`Cx.zeta_int_lo` with Blaschke factors** (W689): `λ₀ = Cx.zL0B`; formerly: **`∫_{½}^{17/10} log |ζ(σ + ih)| dσ ≥ −2B − K_lo · 6/5`** on every line of `zC_line` (any `ζ` lower bound `1/(c+1)`
  there, here `c = zLB T`, only fixes the clamp): the near roots of the model cost `2` each, the far roots and the factor
  `s − 1` cost `K_lo = 40(λ₀ + 2) + 2B + 11 + lg(T + 4)` per unit length, with `B = B(z_K)` and
  `λ₀ = m(z_F) + 10⌈L₁(z_K)/27⌉` (natural units, W664) -- logarithmic in `T`, with no `e` or `lg c` of `zC_line` in it. -/
theorem zeta_int_loB {T iy : Nat} (hT : 5 ≤ T) (hiy : iy ≤ zKc T)
    (hl : ∀ x, R.Le (R.ofQ (invSucc (zLB T))) (norm (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy) x)))
    {M : Nat} (hM1 : Q.Le (Q.abs (invSucc 1)) (mq M)) (hM2 : Q.Le (Q.abs s17) (mq M)) {ω : Nat → Nat}
    (hU : R.UCOn (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy)) (zLB T)) M ω) :
    R.Le (-R.ofQ (mq (2 * zB0 T)) + -(R.ofQ (mq (zKloB T)) * R.ofQ (s17 + -invSucc 1))) (R.integral hU hM1 hM2) := by
  have hu := fun x => zseg_upper (zHt_ge hT) (zHt_abs hT hiy) x
  have hU5 := logAbsU_ucOn hl hu (zseg_uc (zHt_ge hT) (zHt_abs hT hiy)) 5
  have ha5 : Q.Le (Q.abs (invSucc 1)) (mq 5) := by unfold Q.abs invSucc Q.Le mq ofInt; decide
  have hb5 : Q.Le (Q.abs s17) (mq 5) := by unfold Q.abs s17 Q.Le mq ofInt; decide
  obtain ⟨hcount, hpt⟩ := zjensen_ptB hT
  have hA1 := bpA_ge (zF T) (T + 6)
  have hA2 := bpA_succ (zF T) (T + 6)
  have hzF : zF T = zLB T + zK 7 := rfl
  have hE2 : 2 * (2 * zLB T + 1) + 1 ≤ bpA (zF T) (T + 6) - 1 := by omega
  have hE1 : 2 * zLB T + 1 ≤ bpA (zF T) (T + 6) - 1 := by omega
  generalize hroots : (pfactor _ (zpT (zF T) T) (zp_len _ T) (zp_lead _ T)).1 = roots at hcount hpt
  have hp : ∀ x, Eqv (peval (zpT (zF T) T) x) (prodLin roots x) := fun x => by
    rw [← hroots]; exact (pfactor _ (zpT (zF T) T) (zp_len _ T) (zp_lead _ T)).2.2 x
  have hW : ∀ b, b ∈ roots → ∀ {x : Cx}, R.Le (norm x) (R.ofQ 1) →
      R.Le (normSq (x + -b)) (R.ofQ (mq ((4 * (pBd (zpT (zF T) T) + 1) + 1) * (4 * (pBd (zpT (zF T) T) + 1) + 1)))) :=
    fun b hb x hx => by rw [← hroots] at hb; exact roots_W (zp_len _ T) (zp_lead _ T) hx b hb
  generalize hWn : (4 * (pBd (zpT (zF T) T) + 1) + 1) * (4 * (pBd (zpT (zF T) T) + 1) + 1) = Wn at hW
  have hWn1 : 1 ≤ Wn := by rw [← hWn]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  generalize hMρ : 8 * (2 * zLB T + 1 + 1) * (2 * zLB T + 1 + 1) * Wn ^ roots.length = Mρ
  have hρ := hrho_ok (cg := 2 * zLB T + 1) (len := roots.length) hWn1 hE2
  rw [hMρ] at hρ
  have hρρ : Q.Le (invSucc (2 * Mρ + 1) + invSucc (2 * Mρ + 1)) (invSucc Mρ) :=
    Q.le_of_eqv (by unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring)
  have hτ : R.Le (R.ofQ τJ + R.ofQ (invSucc 15)) (R.ofQ ρJ * R.ofQ ρJ) := cle (a := τJ + invSucc 15) (b := ρJ * ρJ) (fun _ => rfl) (fun _ => rfl) (by unfold τJ ρJ Q.Le mq ofInt invSucc; decide)
  have hKc0 : R.Le (R.ofQ 0) (R.ofQ (m0c (zK 7) (bpKη (zF T) (T + 6))) * zκ (R.ofQ (mq (zL0B T))) 3) :=
    R.mul_nonneg (R.ofQ_le (qle_of_pos (m0c_pos _ _))) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1))
      (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) (R.exp_nonneg _))
        (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) (R.exp_nonneg _))))
  have hn1 : ∀ σ : Q, Q.Le (invSucc 1) σ → Q.Le σ s17 → R.Le (norm (mpt σc (zy T iy) σ)) (R.ofQ 1) := fun σ s1 s2 =>
    R.le_trans (zbox hT (mpt_box hiy s1 s2).1 (mpt_box hiy s1 s2).2).1
      (cle (a := θJ * RsJ) (b := 1) (fun _ => rfl) (fun _ => rfl) (by unfold θJ RsJ Q.Le mq ofInt invSucc; decide))
  have key := near_int_fac (g := zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy)) (G := zGs hT hiy)
    (cg := 2 * zLB T + 1) hU5 q_half_le_s17 ha5 hb5 (p := zpT (zF T) T) (roots := roots)
    (near := roots.filter (nearB 15 τJ)) (κ := invSucc (bpKη (zF T) (T + 6))) (ε := invSucc (bpA (zF T) (T + 6) - 1))
    (x0 := σc) (y := zy T iy) (ρ := invSucc Mρ) (ρ' := invSucc (2 * Mρ + 1)) (c := 2 * Mρ + 1) (N := 2 * Mρ + 1)
    (B := zB0 T) (W := R.ofQ (mq Wn)) (Kc := R.ofQ (m0c (zK 7) (bpKη (zF T) (T + 6))) * zκ (R.ofQ (mq (zL0B T))) 3)
    (ρB := R.pw (R.ofQ ρJ * R.ofQ ρJ * R.ofQ DJ) (zB0 T)) (k := -R.ofQ (mq (32 * (zL0B T + 2) + 2 * zB0 T + 22)))
    (k' := R.ofQ (mq (2 * zB0 T))) (F := R.ofQ (mq ((T + 1 + 2 + 1) * (T + 1 + 2 + 1))))
    (kF := R.ofQ (mq (2 * lg2N (T + 1 + 2 + 1))))
    hp (fun a ha => (mem_of_mem_filter ha).1) hcount (invSucc_nonneg _) (invSucc_le_one _)
    (fun σ s1 s2 => zG_model hT hiy s1 s2) (fun σ _ _ => zGs_low hT hiy hl _) (R.ofQ_le (invSucc_anti hE1))
    (fun σ s1 s2 => hpt _ (zbox hT (mpt_box hiy s1 s2).1 (mpt_box hiy s1 s2).2).1
      (zbox hT (mpt_box hiy s1 s2).1 (mpt_box hiy s1 s2).2).2.1)
    hKc0 (R.pw_nonneg (R.mul_nonneg (R.mul_self_nonneg _) (R.ofQ_le (by unfold DJ Q.Le mq ofInt invSucc; decide))) _)
    (one_le_mqR hWn1)
    (fun σ s1 s2 b' hb' => hW b' hb' (hn1 σ s1 s2)) hρ (invSucc_nonneg _) (invSucc_nonneg _) (invSucc_le_one _)
    (Q.le_refl _) hρρ (Q.le_refl _)
    (fun a' ha' => qr_le5 _ (near_bd hτ (mem_of_mem_filter ha').2))
    (hk_okJ2 _ _ _) (hk'_okB _) (fun σ _ _ => hl _) (fun σ _ _ => zGs_fac hT hiy _) (hF_ok _)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans key (R.le_of_eqv (R.integral_reM hU5 hU ha5 hb5 hM1 hM2)))
  refine RE.eqv [] (e1 := .add (.neg (.const (mq (2 * zB0 T)))) (.neg (.mul (.const (mq (zKloB T))) (.const (s17 + -invSucc 1)))))
    (e2 := .add (.neg (.const (mq (2 * zB0 T)))) (.mul (.mul (.const qhalf) (.add (.add
      (.neg (.const (mq (32 * (zL0B T + 2) + 2 * zB0 T + 22)))) (.neg (.const (mq (2 * zB0 T)))))
      (.neg (.const (mq (2 * lg2N (T + 1 + 2 + 1))))))) (.const (s17 + -invSucc 1)))) fun v => ?_
  simp only [RE.ev]; unfold Q.Eqv qhalf zKloB
  simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt]; push_cast; iring

end Cx

end TDLean.Constructive
