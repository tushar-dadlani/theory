/-
  TDLean.Constructive.CxKg -- **(Kg) from C1, `Cx.clsG_lim` and `cuspP` by uniqueness of limits**, choice-free.

  (Kg) (docs/c13_scoping.md §0, §3.2): for `n = q + 1`,

      κ(4a/n)·Φ̂ = Σ_{β mod g, β ≡ 1 (2+2i)} e(a·Nβ/n)·L_g(β),        g = (2+2i)n.

  C1 (§2) is the fixed-`t` identity `R(t − 4ai/n) = Σ_β e(aNβ/n)·Cls_g(β)(t/2)` (`R = RZ41 (CF.aN CF.W32) …`).
  This file proves (Kg) **from C1 as a hypothesis**, in a generic finite-family form:

  * **`kg_of_c1`**: for any finite family `(u, v) ∈ [0, n)²` of labels `B(u, v)` and weights `ph(u, v)` with
    `‖ph‖ ≤ C`, if for all `t ≥ 1/(k+1)` (and any `y`-bound `hy` for `t/2`)

        RZ41 … k (t − (4a/n) i) = Σ_{u,v<n} ph(u, v)·ClsG(B(u, v))(t/2)                  (C1)

    then `gZ41 κ(a, n) · PhZ41 = Σ_{u,v<n} ph(u, v)·LgG(B(u, v))`. Proof: `cuspP` at `1/(2i+2)`, the uniform class
    limit `clsG_lim_unif2` at `1/(n²C(2i+2))`, both at `t = 1/(T+1)`, `y = t/2`; the gap is `≤ 1/(i+1)` for all `i`.
  * **`kg_phi`**: the same with the labels `u + v i` lifted to `≡ 1 (mod 2+2i)` (`Cx.dlC1`, `Cx.dlC2`) at
    `n = p`, `M = 4p`, `d = 2p`, and the right side rewritten as the CRT table of (Dist) at `φ(u, v)`:
    `Σ_{u,v<p} ph(u, v)·eLab p r ((u + r v) mod p) ((u + (p − r) v) mod p)` (`Cx.lgG_phi`) — the shape of (K′)
    (`hK` of `HeckeC5Assembly.sixteen_dvd_Sp`, with `ph(u, v) = e(a(u² + v²)/p)` and before the C3 normalisation).

  What is NOT proved here: C1 itself (the rearrangement of the `N`-series of `RZ41` into the lattice series
  `Σ_α e(aNα/n) e^{−πNα t/2}/ᾱ` over primary `α`, then into classes mod `g`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxC1Cls
import TDLean.Millennium.BSDpZeroCx4
import TDLean.Core.Ring

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-- Uniform modulus for a doubly indexed finite family of class limits. -/
theorem clsG_lim_unif2 (P d : Nat) (B1 B2 : Nat → Nat → Nat) (e n : Nat) :
    ∀ N, ∃ T : Nat, ∀ u, u < N → ∀ v, v < n → ∀ (y : R) (k : Nat) (hy : R.Le (R.ofQ (invSucc k)) y),
      R.Le y (R.ofQ (invSucc T)) →
      R.Le (norm (ClsG P d (B1 u v) (B2 u v) hy + -LgG P d (B1 u v) (B2 u v))) (R.ofQ (invSucc e))
  | 0 => ⟨0, fun u hu => absurd hu (Nat.not_lt_zero u)⟩
  | N + 1 => by
    obtain ⟨T1, h1⟩ := clsG_lim_unif2 P d B1 B2 e n N
    obtain ⟨T2, h2⟩ := clsG_lim_unif P d (B1 N) (B2 N) e n
    refine ⟨T1 + T2, fun u hu v hv y k hy hT => ?_⟩
    by_cases hun : u < N
    · exact h1 u hun v hv y k hy (R.le_trans hT (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))))
    · have hu' : u = N := by omega
      subst hu'
      exact h2 v hv y k hy (R.le_trans hT (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))

/-- Closeness of double finite sums. -/
theorem esum_close2 (f g : Nat → Nat → Cx) (X : R) (hX : R.Le (R.ofQ 0) X) (n : Nat)
    (h : ∀ u, u < n → ∀ v, v < n → R.Le (norm (f u v + -g u v)) X) :
    R.Le (norm (esum (fun u => esum (fun v => f u v) n) n + -esum (fun u => esum (fun v => g u v) n) n))
      (R.ofQ (mq n) * (R.ofQ (mq n) * X)) :=
  esum_close (fun u => esum (fun v => f u v) n) (fun u => esum (fun v => g u v) n) (R.ofQ (mq n) * X)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hX) n
    (fun u hu => esum_close (fun v => f u v) (fun v => g u v) X hX n (fun v hv => h u hu v hv))

theorem kg_mul_sub (a X Y : Cx) : Eqv (a * X + -(a * Y)) (a * (X + -Y)) :=
  CE.eqv [a, X, Y] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
    (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering)

theorem kg_split (K Rt L : Cx) : Eqv (K + -L) ((K + -Rt) + (Rt + -L)) :=
  CE.eqv [K, Rt, L] (e1 := .add (.var 0) (.neg (.var 2)))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering)
    (fun v => by cering)

theorem kg_const (n C : Nat) (x : Q) :
    R.Eqv (R.ofQ (mq n) * (R.ofQ (mq n) * (R.ofQ (mq C) * R.ofQ x))) (R.ofQ (mq (n * n * C) * x)) :=
  RE.eqv [] (e1 := .mul (.const (mq n)) (.mul (.const (mq n)) (.mul (.const (mq C)) (.const x))))
    (e2 := .const (mq (n * n * C) * x)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem kg_zero_add (i : Nat) : R.Le (R.ofQ (invSucc i)) (R.ofQ (0 + invSucc i)) :=
  R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc i)) (e2 := .const (0 + invSucc i)) fun v => by qringc)

/-- **(Kg) from (C1)**, generic finite family: `κ(4a/n)·Φ̂ = Σ_{u,v<n} ph(u,v)·LgG(B(u,v))`. -/
theorem kg_of_c1 (q a0 P d n C : Nat) (B1 B2 : Nat → Nat → Nat) (ph : Nat → Nat → Cx)
    (hph : ∀ u v, u < n → v < n → R.Le (norm (ph u v)) (R.ofQ (mq C)))
    (hC1 : ∀ (t : R) (k L : Nat) (_hk : R.Le (R.ofQ (invSucc k)) t)
      (hy : R.Le (R.ofQ (invSucc L)) (R.ofQ (invSucc 1) * t)),
      Eqv (RZ41 (CF.aN CF.W32) aN_W32_bd k ⟨t, R.ofQ (-(mq (4 * a0) * invSucc q))⟩)
        (esum (fun u => esum (fun v => ph u v * ClsG P d (B1 u v) (B2 u v) hy) n) n)) :
    Eqv (gZ41 (K41.kappa a0 (q + 1)) * PhZ41)
      (esum (fun u => esum (fun v => ph u v * LgG P d (B1 u v) (B2 u v)) n) n) := by
  apply eqv_of_norm_sub
  apply R.le_of_le_add_all
  intro i
  obtain ⟨T1, h1⟩ := cuspP q a0 (2 * i + 1)
  obtain ⟨T2, h2⟩ := clsG_lim_unif2 P d B1 B2 (n * n * C * (2 * i + 1 + 1)) n n
  have ht : R.Le (R.ofQ (invSucc (T1 + T2))) (R.ofQ (invSucc (T1 + T2))) := R.le_refl _
  have hy := hY2 ht
  have c1 := hC1 _ _ _ ht hy
  -- the cusp side
  have bC := h1 _ _ ht (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
  -- the class side
  have bL : ∀ u, u < n → ∀ v, v < n →
      R.Le (norm (ph u v * ClsG P d (B1 u v) (B2 u v) hy + -(ph u v * LgG P d (B1 u v) (B2 u v))))
        (R.ofQ (mq C) * R.ofQ (invSucc (n * n * C * (2 * i + 1 + 1)))) := fun u hu v hv =>
    R.le_of_eqv_of_le (norm_respects (kg_mul_sub _ _ _)) (R.le_trans (norm_mul_le_of (hph u v hu hv))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (h2 u hu v hv _ _ hy
        (R.le_trans (y_le 1 _) (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _)))))))
  have bS := esum_close2 _ _ _ (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _))) n bL
  have bS' := R.le_trans bS (R.le_trans (R.le_of_eqv (kg_const n C _)) (R.ofQ_le (qfin _ _)))
  -- combine
  have bC' := R.le_of_eqv_of_le (norm_sub_comm _ _) bC
  refine R.le_of_eqv_of_le (norm_respects (kg_split _ (RZ41 (CF.aN CF.W32) aN_W32_bd (T1 + T2)
    ⟨R.ofQ (invSucc (T1 + T2)), R.ofQ (-(mq (4 * a0) * invSucc q))⟩) _)) (R.le_trans (norm_add_le _ _) ?_)
  refine R.le_trans (R.add_le_add bC' (R.le_of_eqv_of_le (norm_respects (add_respects c1 (eqv_refl _))) bS')) ?_
  exact R.le_trans (R.add_le_add (R.le_refl _) (R.le_of_eqv (RE.eqv [] (e1 := .const (0 + invSucc (2 * i + 1)))
    (e2 := .const (invSucc (2 * i + 1))) fun v => by qringc))) (R.le_trans (half_q8 i) (kg_zero_add i))

/-- **(Kg) from (C1) in the shape of (K′)**: `p = q + 1 ≡ 1 (mod 4)`, `p ∣ r² + 1`, labels `u + v i` lifted to
`≡ 1 (mod 2+2i)` (`dlC1`, `dlC2`); then `κ(4a/p)·Φ̂ = Σ_{u,v<p} ph(u,v)·e(φ(u,v))` with `e = eLab p r` the CRT
table of (Dist) and `φ(u, v) = ((u + r v) mod p, (u + (p − r) v) mod p)`. -/
theorem kg_phi {q r : Nat} {m : Int} (hm : ((q + 1 : Nat) : Int) = 4 * m + 1)
    (hr : ((q + 1 : Nat) : Int) ∣ (r : Int) * r + 1) (hrp : r ≤ q + 1) (a0 C : Nat) (ph : Nat → Nat → Cx)
    (hph : ∀ u v, u < q + 1 → v < q + 1 → R.Le (norm (ph u v)) (R.ofQ (mq C)))
    (hC1 : ∀ (t : R) (k L : Nat) (_hk : R.Le (R.ofQ (invSucc k)) t)
      (hy : R.Le (R.ofQ (invSucc L)) (R.ofQ (invSucc 1) * t)),
      Eqv (RZ41 (CF.aN CF.W32) aN_W32_bd k ⟨t, R.ofQ (-(mq (4 * a0) * invSucc q))⟩)
        (esum (fun u => esum (fun v => ph u v *
          ClsG (4 * (q + 1) - 1) (2 * (q + 1)) (dlC1 (q + 1) u) (dlC2 (q + 1) v) hy) (q + 1)) (q + 1))) :
    Eqv (gZ41 (K41.kappa a0 (q + 1)) * PhZ41)
      (esum (fun u => esum (fun v => ph u v *
        eLab (q + 1) r ((u + r * v) % (q + 1)) ((u + (q + 1 - r) * v) % (q + 1))) (q + 1)) (q + 1)) :=
  eqv_trans (kg_of_c1 q a0 (4 * (q + 1) - 1) (2 * (q + 1)) (q + 1) C (fun u _ => dlC1 (q + 1) u)
      (fun _ v => dlC2 (q + 1) v) ph hph hC1)
    (esum_respects' fun u _ => esum_respects' fun v _ => mul_respects (eqv_refl _) (lgG_phi hm hr hrp u v))

/-- **(Kg) from the lattice form of C1** (the open part, "C1b"): if `R(t − 4ai/p)` equals the primary lattice
series `Σ_α c1S(α)` at `y = t/2` (`Cx.c1S`, weight `ph(α mod p)`), then (Kg) in the shape of (K′). The finite
regrouping into classes mod `g` is `Cx.c1_classes`. -/
theorem kg_of_lattice {q r : Nat} {m : Int} (hm : ((q + 1 : Nat) : Int) = 4 * m + 1)
    (hr : ((q + 1 : Nat) : Int) ∣ (r : Int) * r + 1) (hrp : r ≤ q + 1) (a0 C : Nat) (ph : Nat → Nat → Cx)
    (hph : ∀ u v, R.Le (norm (ph u v)) (R.ofQ (mq C)))
    (hC1b : ∀ (t : R) (k L : Nat) (_hk : R.Le (R.ofQ (invSucc k)) t)
      (hy : R.Le (R.ofQ (invSucc L)) (R.ofQ (invSucc 1) * t)),
      Eqv (RZ41 (CF.aN CF.W32) aN_W32_bd k ⟨t, R.ofQ (-(mq (4 * a0) * invSucc q))⟩)
        (bzs (fun a => bzs (fun b => c1S (q + 1) ph (R.ofQ (invSucc 1) * t) a b) (pd_row (c1S_dom (q + 1) hph hy) a))
          (pd_R (c1S_dom (q + 1) hph hy)))) :
    Eqv (gZ41 (K41.kappa a0 (q + 1)) * PhZ41)
      (esum (fun u => esum (fun v => ph u v *
        eLab (q + 1) r ((u + r * v) % (q + 1)) ((u + (q + 1 - r) * v) % (q + 1))) (q + 1)) (q + 1)) :=
  kg_phi hm hr hrp a0 C ph (fun u v _ _ => hph u v)
    (fun t k L hk hy => eqv_trans (hC1b t k L hk hy) (c1_classes hm ph hph hy))

end TDLean.Millennium.BSD.MCx

