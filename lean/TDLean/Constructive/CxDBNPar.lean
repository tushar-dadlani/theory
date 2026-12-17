/-
  TDLean.Constructive.CxDBNPar -- **W1226: the parameter choice; polynomial models of `H_0` with roots in the
  strip** (de Bruijn plan, Part D, step 7 = the interface `(D*)` for Part E).

  The order-½ step in explicit natural-number arithmetic. Given `d` (strip `1 + 1/(d+1)`), the disc radius `ρ`
  and the accuracy `1/(k+1)`:
  * `V = 128·(ρ+1)²·(K_ρ+1)·(k+1)` with `K_ρ = hdK 0 ρ` (makes the outer product `θ` small);
  * `C = dbmC (4V) c₀` (the fixed tail constant of `dbt_H0`), `X = (C+1)²·(K_d+1)·(4k+4)` with `K_d = dbLK d`
    (the lower bound of `dbn_low`), `s = X + 7`, `U = 32·V·s`, model degree `N + 1 = 32·V·s² + 1`;
  * pigeonhole radius `r ∈ [256V²s², 256V²s² + 4(N+1)]`.
  Then `U² ≤ 32V(N+2)` (tail), `2r ≤ U²` (inner roots in the lower-bound disc), `C²(K_d 3888^U + 1) < 4^{N+1}`
  (tail beats lower bound: `log(1/|H_0|) = O(U)` against the tail exponent `≍ U²/V`), and the outer product is
  within `1/(16(K_ρ+1)(k+1)+1)` of `1` (`Cx.dbpa_nat`, `Cx.dbpa_geom`, `Cx.dbpa_theta_nat`, `Cx.dbpa_hs`,
  `Cx.dbpa_tau`, `Cx.dbpa_theta`, `Cx.dbpa_final`).

  **`Cx.dbn_model d ρ k`** `(D*)`: there are a real monic polynomial `V` (degree `n`) with all zeros in
  `(Im z)² ≤ (1 + 1/(d+1))²` and `κ : Cx` with `‖κ·V(z) − H_0(z)‖ ≤ 1/(k+1)` on `‖z‖ ≤ ρ`.

  Unconditional (about `H_0 = Ξ(z/2)/8`; its zeros are never data). RH is open. Nothing here uses
  `Classical.choice`.
-/
import TDLean.Constructive.CxDBNOuter
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Natural-number arithmetic -/

theorem dbpa_le_mul_self {a b : Nat} (hb : 1 ≤ b) : a ≤ a * b := Nat.le_mul_of_pos_right a hb

/-- **The tail beats the lower bound; the tail is small** (natural-number core). -/
theorem dbpa_nat {V C Kd k X : Nat} (hX : X = (C + 1) * (C + 1) * (Kd + 1) * (4 * k + 4)) (hV : 1 ≤ V) :
    C * C * (Kd * 3888 ^ (32 * V * (X + 7)) + 1) <
      2 ^ (32 * V * (X + 7) * (X + 7) + 1) * 2 ^ (32 * V * (X + 7) * (X + 7) + 1) ∧
    C * (4 * k + 4) ≤ 2 ^ (32 * V * (X + 7) * (X + 7) + 1) := by
  generalize hA : 32 * V * (X + 7) = A
  have hA1 : 1 ≤ A := by rw [← hA]; exact Nat.mul_pos (Nat.mul_pos (by decide) hV) (by omega)
  have hAX : X ≤ A * X := Nat.le_mul_of_pos_left X hA1
  have hAs : A * (X + 7) = A * X + 7 * A := by iring
  -- `3888^A ≤ 2^{12A}`
  have h3 : 3888 ^ A ≤ 2 ^ (12 * A) := by
    rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) A
  have hp1 : 1 ≤ 2 ^ (12 * A) := Nat.one_le_two_pow
  have hCC : C * C * (Kd + 1) ≤ X := by
    rw [hX]
    have a1 : C * C ≤ (C + 1) * (C + 1) := Nat.mul_le_mul (Nat.le_succ C) (Nat.le_succ C)
    exact Nat.le_trans (Nat.mul_le_mul_right _ a1) (Nat.le_mul_of_pos_right _ (by omega))
  have hC4 : C * (4 * k + 4) ≤ X := by
    rw [hX]
    have a1 : C ≤ (C + 1) * (C + 1) * (Kd + 1) :=
      Nat.le_trans (Nat.le_succ C) (Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega)))
    exact Nat.mul_le_mul_right _ a1
  have hX2 : X < 2 ^ X := Nat.lt_two_pow_self
  constructor
  · have s1 : C * C * (Kd * 3888 ^ A + 1) ≤ C * C * (Kd + 1) * 2 ^ (12 * A) := by
      rw [Nat.mul_assoc (C * C)]
      refine Nat.mul_le_mul_left _ ?_
      have := Nat.mul_le_mul_left Kd h3
      rw [Nat.add_mul, Nat.one_mul]; omega
    have s2 : C * C * (Kd + 1) * 2 ^ (12 * A) < 2 ^ X * 2 ^ (12 * A) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt hCC hX2) (by omega)
    refine Nat.lt_of_le_of_lt s1 (Nat.lt_of_lt_of_le s2 ?_)
    rw [← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · refine Nat.le_trans hC4 (Nat.le_trans (Nat.le_of_lt hX2) (Nat.pow_le_pow_right (by decide) ?_))
    omega

/-- The geometry of the parameters: tail range, lower-bound disc, and the pigeonhole window. -/
theorem dbpa_geom {Vv s i N : Nat} (hV : 1 ≤ Vv) (hs : 1 ≤ s) (hN : N = 32 * Vv * s * s) (hi : i ≤ 4 * (N + 1)) :
    (32 * Vv * s) * (32 * Vv * s) ≤ 2 * (4 * 4 * Vv * (N + 1 + 1)) ∧
    2 * (256 * Vv * Vv * s * s + i) ≤ (32 * Vv * s) * (32 * Vv * s) ∧ (32 * Vv * s ≥ 1) := by
  have hP1 : 1 ≤ Vv * s * s := Nat.mul_pos (Nat.mul_pos hV hs) hs
  have hPQ : Vv * s * s ≤ Vv * Vv * s * s := by
    have := Nat.mul_le_mul_right (s * s) (Nat.le_mul_of_pos_left Vv hV)
    rw [show Vv * s * s = Vv * (s * s) by iring, show Vv * Vv * s * s = Vv * Vv * (s * s) by iring]; exact this
  have e1 : (32 * Vv * s) * (32 * Vv * s) = 1024 * (Vv * Vv * s * s) := by iring
  have e2 : 2 * (4 * 4 * Vv * (32 * Vv * s * s + 1 + 1)) = 1024 * (Vv * Vv * s * s) + 64 * Vv := by iring
  have e3 : 2 * (256 * Vv * Vv * s * s + i) = 512 * (Vv * Vv * s * s) + 2 * i := by iring
  have e4 : 4 * (32 * Vv * s * s + 1) = 128 * (Vv * s * s) + 4 := by iring
  subst hN
  rw [e1, e2, e3]
  rw [e4] at hi
  refine ⟨by omega, by omega, Nat.mul_pos (Nat.mul_pos (by decide) hV) hs⟩

/-- The outer product is small at the pigeonhole radius. -/
theorem dbpa_theta_nat {ρ K k W Vv s N i : Nat} (hW : W = (ρ + 1) * (ρ + 1) * (K + 1) * (k + 1)) (hVv : Vv = 128 * W)
    (hs : 1 ≤ s) (hN : N = 32 * Vv * s * s) :
    2 * (N + 1) * (2 * ρ * ρ) * (16 * (K + 1) * (k + 1) + 1) ≤ 256 * Vv * Vv * s * s + i + 2 := by
  have hP : 1 ≤ (K + 1) * (k + 1) := Nat.mul_pos (by omega) (by omega)
  have hW1 : 1 ≤ W := by rw [hW]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have a1 : (2 * ρ * ρ) * (16 * (K + 1) * (k + 1) + 1) ≤ 34 * W := by
    have b1 : 16 * (K + 1) * (k + 1) + 1 ≤ 17 * ((K + 1) * (k + 1)) := by
      rw [show 16 * (K + 1) * (k + 1) = 16 * ((K + 1) * (k + 1)) by iring]; omega
    have b2 : ρ * ρ ≤ (ρ + 1) * (ρ + 1) := Nat.mul_le_mul (Nat.le_succ ρ) (Nat.le_succ ρ)
    have b3 := Nat.mul_le_mul b2 b1
    rw [hW]
    calc (2 * ρ * ρ) * (16 * (K + 1) * (k + 1) + 1) = 2 * (ρ * ρ * (16 * (K + 1) * (k + 1) + 1)) := by iring
      _ ≤ 2 * ((ρ + 1) * (ρ + 1) * (17 * ((K + 1) * (k + 1)))) := Nat.mul_le_mul_left 2 b3
      _ ≤ 34 * ((ρ + 1) * (ρ + 1) * (K + 1) * (k + 1)) := by
        rw [show 2 * ((ρ + 1) * (ρ + 1) * (17 * ((K + 1) * (k + 1)))) = 34 * ((ρ + 1) * (ρ + 1) * (K + 1) * (k + 1)) by iring]
  have a2 : 2 * (N + 1) * (2 * ρ * ρ) * (16 * (K + 1) * (k + 1) + 1) ≤ 2 * (N + 1) * (34 * W) := by
    rw [Nat.mul_assoc (2 * (N + 1))]; exact Nat.mul_le_mul_left _ a1
  have hV1 : 1 ≤ Vv := by omega
  have hPQ : Vv ≤ Vv * Vv * s * s := by
    have h1 : 1 ≤ Vv * s * s := Nat.mul_pos (Nat.mul_pos hV1 hs) hs
    have := Nat.mul_le_mul_left Vv h1
    rw [show Vv * (Vv * s * s) = Vv * Vv * s * s by iring] at this; omega
  have e1 : 2 * (N + 1) * (34 * W) = 68 * W * N + 68 * W := by iring
  have e2 : 128 * W * N = 32 * (Vv * Vv * s * s) := by rw [hN, ← hVv]; iring
  have e3 : 256 * Vv * Vv * s * s = 256 * (Vv * Vv * s * s) := by iring
  have hWN : 68 * W * N ≤ 128 * W * N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  rw [e3]
  omega

/-! ## Rational forms -/

theorem dbpa_half : ∀ n, (liPq (invSucc 1) n).num = 1 ∧ (liPq (invSucc 1) n).den = 2 ^ n
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := dbpa_half n
    show (liPq (invSucc 1) n * invSucc 1).num = 1 ∧ (liPq (invSucc 1) n * invSucc 1).den = 2 ^ (n + 1)
    refine ⟨?_, ?_⟩
    · show (liPq (invSucc 1) n).num * 1 = 1
      rw [h1]; rfl
    · show (liPq (invSucc 1) n).den * 2 = 2 ^ (n + 1)
      rw [h2, Nat.pow_succ]

/-- **`τ² < 1/(K+1)`** from `C²(K+1) < 4^{N₁}`. -/
theorem dbpa_hs {C K N1 : Nat} (h : C * C * (K + 1) < 2 ^ N1 * 2 ^ N1) :
    Q.Lt ((mq C * liPq (invSucc 1) N1) * (mq C * liPq (invSucc 1) N1)) (invSucc K) := by
  obtain ⟨h1, h2⟩ := dbpa_half N1
  unfold Q.Lt
  simp only [mul_num, mul_den, h1, h2]
  simp only [mq, ofInt, invSucc]
  have := Int.ofNat_lt.mpr h
  push_cast at this ⊢
  simpa only [Int.mul_one, Int.one_mul] using this

/-- **`τ ≤ 1/(4k+4)`** from `C(4k+4) ≤ 2^{N₁}`. -/
theorem dbpa_tau {C k N1 : Nat} (h : C * (4 * k + 4) ≤ 2 ^ N1) :
    Q.Le (mq C * liPq (invSucc 1) N1) (invSucc (4 * k + 3)) := by
  obtain ⟨h1, h2⟩ := dbpa_half N1
  unfold Q.Le
  simp only [mul_num, mul_den, h1, h2]
  simp only [mq, ofInt, invSucc]
  have := Int.ofNat_le.mpr h
  push_cast at this ⊢
  simpa only [Int.mul_one, Int.one_mul, show (4 * (k : Int) + 3 + 1) = 4 * (k : Int) + 4 by iring] using this

/-- **`θ ≤ 1/(M+1)`** from `a·b·(M+1) ≤ r + 2`. -/
theorem dbpa_theta {a b r M : Nat} (h : a * b * (M + 1) ≤ r + 2) :
    Q.Le (mq a * (mq b * invSucc (r + 1))) (invSucc M) := by
  unfold Q.Le
  simp only [mul_num, mul_den, mq, ofInt, invSucc]
  have := Int.ofNat_le.mpr h
  push_cast at this ⊢
  simpa only [Int.mul_one, Int.one_mul, Int.mul_assoc, show (r : Int) + 1 + 1 = r + 2 by iring] using this

/-- **The final accuracy**: `2(2K + τ)θ + τ ≤ 1/(k+1)` for `τ ≤ 1/(4k+4)`, `θ ≤ 1/(16(K+1)(k+1)+1)`. -/
theorem dbpa_final {K k : Nat} {τ θ : Q} (hτ0 : Q.Le 0 τ) (hτ : Q.Le τ (invSucc (4 * k + 3))) (hθ0 : Q.Le 0 θ)
    (hθ : Q.Le θ (invSucc (16 * (K + 1) * (k + 1)))) :
    Q.Le (mq 2 * (mq (2 * K) + τ) * θ + τ) (invSucc k) := by
  have hτ1 : Q.Le τ 1 := Q.le_trans hτ (invSucc_le_one _)
  have hG0 : Q.Le 0 (mq 2 * (mq (2 * K) + 1)) := Q.mul_nonneg (ofInt_nonneg 2) (Q.add_nonneg (ofInt_nonneg _) (by decide))
  have s1 : Q.Le (mq 2 * (mq (2 * K) + τ)) (mq 2 * (mq (2 * K) + 1)) :=
    Q.mul_le_mul_left' (ofInt_nonneg 2) (Q.add_le_add (Q.le_refl _) hτ1)
  have s2 : Q.Le (mq 2 * (mq (2 * K) + τ) * θ) (mq 2 * (mq (2 * K) + 1) * invSucc (16 * (K + 1) * (k + 1))) := by
    exact Q.mul_le_mul (Q.mul_nonneg (ofInt_nonneg 2) (Q.add_nonneg (ofInt_nonneg _) hτ0)) s1 hθ0 hθ
  have s3 : Q.Le (mq 2 * (mq (2 * K) + 1) * invSucc (16 * (K + 1) * (k + 1))) (invSucc (2 * k + 1)) := by
    unfold Q.Le
    simp only [mul_num, mul_den, add_num, add_den, mq, ofInt, invSucc, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]
    have hn : 2 * (2 * K + 1) * (2 * k + 2) ≤ 16 * (K + 1) * (k + 1) + 1 := by
      have : 2 * (2 * K + 1) * (2 * k + 2) = 4 * ((2 * K + 1) * (k + 1)) := by iring
      have h2 : (2 * K + 1) * (k + 1) ≤ (4 * K + 4) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
      have : 16 * (K + 1) * (k + 1) = 4 * ((4 * K + 4) * (k + 1)) := by iring
      omega
    have := Int.ofNat_le.mpr hn
    push_cast at this ⊢
    calc _ = (2 : Int) * (2 * K + 1) * (2 * k + 2) := by iring
      _ ≤ 16 * (K + 1) * (k + 1) + 1 := this
      _ = _ := by iring
  have s4 : Q.Le τ (invSucc (2 * k + 1)) := Q.le_trans hτ (invSucc_anti (by omega))
  exact Q.le_trans (Q.add_le_add (Q.le_trans s2 s3) s4) (Q.le_of_eqv (invSucc_double k))

/-! ## `(D*)`: polynomial models of `H_0` with roots in the strip -/

/-- **`(D*)`**: for every `d`, `ρ`, `k` there are a real monic polynomial `V` of degree `n` with all zeros in
  `(Im z)² ≤ (1 + 1/(d+1))²` and `κ` with `‖κ·V(z) − H_0(z)‖ ≤ 1/(k+1)` on `‖z‖ ≤ ρ`. -/
theorem dbn_model (d ρ k : Nat) : ∃ (V : List Cx) (n : Nat) (κ : Cx), V.length = n + 1 ∧
    Eqv (pcoef V n) (ofR (R.ofQ 1)) ∧ PReal V ∧ PStrip V (R.ofQ ((1 + invSucc d) * (1 + invSucc d))) ∧
    ∀ z, R.Le (norm z) (R.ofQ (mq ρ)) →
      R.Le (norm (κ * peval V z + -Hdb (R.ofQ 0) z)) (R.ofQ (invSucc k)) := by
  obtain ⟨W, hW⟩ : ∃ W, W = (ρ + 1) * (ρ + 1) * (hdK (R.bound (R.ofQ 0)) ρ + 1) * (k + 1) := ⟨_, rfl⟩
  obtain ⟨Vv, hVv⟩ : ∃ Vv, Vv = 128 * W := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by
    rw [hW]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (dbl_p1 _) (dbl_p1 _)) (dbl_p1 _)) (dbl_p1 _)
  have hWV : W ≤ Vv := by rw [hVv]; exact Nat.le_mul_of_pos_left W (by decide)
  have hV1 : 1 ≤ Vv := Nat.le_trans hW1 hWV
  obtain ⟨X, hX⟩ : ∃ X, X = (dbmC (4 * Vv) (cxM jq + 7) + 1) * (dbmC (4 * Vv) (cxM jq + 7) + 1) *
      (dbLK d + 1) * (4 * k + 4) := ⟨_, rfl⟩
  have hnat := dbpa_nat hX hV1
  have h7 : 1 ≤ X + 7 := Nat.le_add_left 1 (X + 6)
  obtain ⟨N, hN⟩ : ∃ N, N = 32 * Vv * (X + 7) * (X + 7) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := dbm_lead_pos N
  obtain ⟨i, hi, hav⟩ := dbs_pig (256 * Vv * Vv * (X + 7) * (X + 7)) (dbsL N e) (n := N + 1) (Nat.le_of_eq (dbsL_len N e))
  obtain ⟨hgN, hgr, -⟩ := dbpa_geom (i := i) hV1 h7 hN hi
  have hout : ∀ a, a ∈ dbsL N e → dbsIn (256 * Vv * Vv * (X + 7) * (X + 7) + i) a = false →
      R.Le (R.ofQ (mq (256 * Vv * Vv * (X + 7) * (X + 7) + i + 2))) (norm a) := fun a ha hf => by
    obtain ⟨h0, h1, h2, h3⟩ := hav a ha
    exact dbs_out hf h0 h1 h2 h3
  -- the tail beats the lower bound
  have hs := dbpa_hs (C := dbmC (4 * Vv) (cxM jq + 7)) (K := dbLK d * 3888 ^ (32 * Vv * (X + 7))) (N1 := N + 1)
    (by rw [hN]; exact hnat.1)
  have hin := dbs_inner (d := d) he hgN hgr hs hout
  -- the outer product
  have hθn := dbpa_theta_nat (i := i) hW hVv h7 hN
  have hθ := dbpa_theta (a := 2 * (N + 1)) (b := 2 * ρ * ρ) (r := 256 * Vv * Vv * (X + 7) * (X + 7) + i)
    (M := 16 * (hdK (R.bound (R.ofQ 0)) ρ + 1) * (k + 1)) hθn
  have hθ2 : Q.Le (mq (2 * (N + 1)) * (mq (2 * ρ * ρ) * invSucc (256 * Vv * Vv * (X + 7) * (X + 7) + i + 1)))
      (invSucc 1) := Q.le_trans hθ (invSucc_anti (Nat.le_trans (Nat.le_trans (by decide : 1 ≤ 16)
        (Nat.le_mul_of_pos_right 16 (dbl_p1 _))) (Nat.le_mul_of_pos_right _ (dbl_p1 _))))
  have hρU : ρ ≤ 32 * Vv * (X + 7) := by
    have : ρ ≤ W := by
      rw [hW]
      exact Nat.le_trans (Nat.le_succ ρ) (Nat.le_trans (Nat.le_mul_of_pos_right _ (dbl_p1 _))
        (Nat.le_trans (Nat.le_mul_of_pos_right _ (dbl_p1 _)) (Nat.le_mul_of_pos_right _ (dbl_p1 _))))
    have h2 : Vv ≤ 32 * Vv * (X + 7) := by
      rw [show 32 * Vv * (X + 7) = Vv * (32 * (X + 7)) by iring]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) h7)
    exact Nat.le_trans this (Nat.le_trans hWV h2)
  obtain ⟨κ, hκ⟩ := dbo_approx (V := Vv) he hgN hρU hθ2 hout
  have htau := dbpa_tau (C := dbmC (4 * Vv) (cxM jq + 7)) (k := k) (N1 := N + 1) (by rw [hN]; exact hnat.2)
  refine ⟨plin (dbrL (dbsLi N e (256 * Vv * Vv * (X + 7) * (X + 7) + i))),
    (dbrL (dbsLi N e (256 * Vv * Vv * (X + 7) * (X + 7) + i))).length, κ, dbr_plin_len _, dbr_plin_lead _,
    hin.1, hin.2, fun z hz => R.le_trans (hκ z hz) (R.ofQ_le ?_)⟩
  exact dbpa_final (Q.mul_nonneg (ofInt_nonneg _) (ls_pq_nonneg (invSucc_nonneg 1) _)) htau
    (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) hθ

end Cx

end TDLean.Constructive
