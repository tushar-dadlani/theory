/-
  TDLean.Constructive.CxC1Cls -- **C1, part 1: the primary lattice series as a finite sum of class sums mod `g`**,
  choice-free.

  Setting: `p = q + 1 ≡ 1 (mod 4)`, `M = 4p`, `d = 2p`, `g = (2+2i)p`; a weight table `ph : ℕ → ℕ → Cx` with
  `‖ph‖ ≤ C` (for C1: `ph(u, v) = e(a(u² + v²)/p)`, so that `ph(α mod p) = e(a·Nα/p)`).

  * **`Cx.c1S p ph y a b = [α ≡ 1 (mod 2+2i)] · ph(a mod p, b mod p) · e^{−π|α|²y}/ᾱ`** (`α = a + bi`), the summand of
    the primary lattice series `Σ_{α primary} e(aNα/p) e^{−πNα y}/ᾱ`, and its product domination `Cx.c1S_dom`.
  * **`Cx.c1_classes`**: for every `y ≥ 1/(L+1)`,

        Σ_{α ∈ ℤ[i]} c1S(α) = Σ_{u,v<p} ph(u, v) · ClsG(dlC(u, v))(y),

    where `dlC(u, v) = (dlC1 p u, dlC2 p v)` is `u + v i` lifted to `≡ 1 (mod 2+2i)` (`CxDistLabel`). Proof: each
    `ClsG` as a lattice sum (`Cx.ClsG_lat`), the weights inside (`bzs_cmul`), the finite sum inside both `bzs`
    (`Cx.bzs_esum`, after flattening `Σ_{u,v}` to `Σ_{j<p²}`, `Cx.esum_flat`), and pointwise exactly one class
    `(u, v) = (a mod p, b mod p)` contains a primary `α` (`Cx.cls_iff`, `Cx.c1_pt`).

  WHAT REMAINS for C1 (docs/c13_scoping.md §2): the identity of the `N`-series `RZ41(t − 4ai/p)` with
  `Σ_α c1S(α)` at `y = t/2` (steps 1–2 of §2: `a_N/N = Σ_{Nα = N primary} 1/ᾱ` choice-free, and the shell
  rearrangement of the `ℤ²` series into the `N`-series). With it, `CxKg.kg_phi` gives (Kg).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDistLabel
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The summand -/

/-- **The primary lattice summand** `[α ≡ 1 (2+2i)] · ph(a mod p, b mod p) · e^{−π|α|²y}/ᾱ`. -/
def c1S (p : Nat) (ph : Nat → Nat → Cx) (y : R) (a b : Int) : Cx :=
  ifc (cGc 4 (a - 1) b) * (ph ((a % (p : Int)).toNat) ((b % (p : Int)).toNat) * cgT y a b)

theorem c1_dom_alg (C A B : Nat) (r s : R) :
    R.Eqv (R.ofQ (mq C) * ((R.ofQ (mq A) * r) * (R.ofQ (mq B) * s)))
      ((R.ofQ (mq (C * A)) * r) * (R.ofQ (mq B) * s)) :=
  RE.eqv [r, s] (e1 := .mul (.const (mq C)) (.mul (.mul (.const (mq A)) (.var 0)) (.mul (.const (mq B)) (.var 1))))
    (e2 := .mul (.mul (.const (mq (C * A))) (.var 0)) (.mul (.const (mq B)) (.var 1))) fun v => by
      simp only [RE.ev]; generalize v 0 = x0; generalize v 1 = x1; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem c1S_dom (p : Nat) {ph : Nat → Nat → Cx} {C : Nat} (hph : ∀ u v, R.Le (norm (ph u v)) (R.ofQ (mq C)))
    {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y) (a b : Int) :
    R.Le (norm (c1S p ph y a b))
      ((R.ofQ (mq (C * (2 * (latKP L + 1)))) * bRp 0 (zi a)) * (R.ofQ (mq (latKP L + 1)) * bRp 0 (zi b))) :=
  R.le_trans (ifc_mul_le _ _) (R.le_trans (norm_mul_le_of (hph _ _))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (cgT_dom hy a b)) (R.le_of_eqv (c1_dom_alg _ _ _ _ _))))

/-- The weighted class summand, dominated uniformly in the label. -/
theorem wS_dom {ph : Cx} {C : Nat} (hph : R.Le (norm ph) (R.ofQ (mq C))) {L : Nat} {y : R}
    (hy : R.Le (R.ofQ (invSucc L)) y) (P d b1 b2 : Nat) (a b : Int) :
    R.Le (norm (ph * gSG P d b1 b2 y a b))
      ((R.ofQ (mq (C * (2 * (2 * (latKP L + 1))))) * bRp 0 (zi a)) * (R.ofQ (mq (latKP L + 1)) * bRp 0 (zi b))) :=
  R.le_trans (norm_mul_le_of hph) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (gS_dom hy P d b1 b2 a b))
    (R.le_of_eqv (c1_dom_alg _ _ _ _ _)))

/-! ## Flattening a double finite sum -/

theorem esum_flat (F : Nat → Nat → Cx) (n : Nat) : ∀ U,
    Eqv (esum (fun u => esum (fun v => F u v) n) U) (esum (fun j => F (j / n) (j % n)) (n * U))
  | 0 => eqv_refl _
  | U + 1 => by
    rw [Nat.mul_succ]
    refine eqv_trans (add_respects (esum_flat F n U) ?_) (eqv_symm (esum_add _ _ _))
    exact esum_respects' fun t ht => by
      have hn : 0 < n := by omega
      rw [show n * U + t = t + n * U by omega, Nat.add_mul_div_left _ _ hn, Nat.add_mul_mod_self_left,
        Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht, Nat.zero_add]
      exact eqv_refl _

/-! ## Which class contains a primary `α` -/

section Cls

variable {p : Nat} {m : Int} (hm : (p : Int) = 4 * m + 1)

include hm in
theorem toNat_emod_eq {a : Int} {u : Nat} (hu : u < p) : (a % (p : Int)).toNat = u ↔ (p : Int) ∣ a - u := by
  have hp : 0 < p := by omega
  constructor
  · intro h
    have e := tn_mod_eq a hp
    rw [h] at e
    exact dvd_of_eq_lin _ (dvd_sub_emod a (p : Int)) (by rw [e])
  · intro h
    have e2 : (((a % (p : Int)).toNat : Nat) : Int) = (u : Int) := by
      rw [tn_mod_eq a hp, emod_eq_iff_dvd.2 h]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    exact Int.ofNat.inj e2

include hm in
/-- **The class `dlC(u, v) mod g` is `{α primary, α ≡ u + vi (mod p)}`.** -/
theorem cls_iff {u v : Nat} (hu : u < p) (hv : v < p) (a b : Int) :
    cGc (4 * (p : Int)) (a - (dlC1 p u : Nat)) (b - (dlC2 p v : Nat)) ↔
      cGc 4 (a - 1) b ∧ (a % (p : Int)).toNat = u ∧ (b % (p : Int)).toNat = v := by
  have hp : 0 < p := by omega
  have e1 : ((dlC1 p u : Nat) : Int) = (u : Int) + (p : Int) * ((1 - (u : Int)) % 4) :=
    Int.toNat_of_nonneg (Int.add_nonneg (by omega) (Int.mul_nonneg (by omega) (Int.emod_nonneg _ (by decide))))
  have e2 : ((dlC2 p v : Nat) : Int) = (v : Int) + (p : Int) * ((0 - (v : Int)) % 4) :=
    Int.toNat_of_nonneg (Int.add_nonneg (by omega) (Int.mul_nonneg (by omega) (Int.emod_nonneg _ (by decide))))
  have m1 := lift_mod4 hm (u : Int) 1
  have m2 := lift_mod4 hm (v : Int) 0
  rw [toNat_emod_eq hm hu, toNat_emod_eq hm hv, e1, e2]
  generalize (1 - (u : Int)) % 4 = t1 at *
  generalize (0 - (v : Int)) % 4 = t2 at *
  unfold cGc
  rw [emz_iff, emz_iff, emz_iff, emz_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have s1 := dvd_four_p h1
    have s2 := dvd_four_p h2
    have f1 : (p : Int) ∣ a - (u + p * t1) := dvd_of_dvd_two hm (dvd_of_eq_lin _ (Int.dvd_sub s1 s2) (by iring))
    have f2 : (p : Int) ∣ b - (v + p * t2) := dvd_of_dvd_two hm (dvd_of_eq_lin _ (Int.dvd_add s1 s2) (by iring))
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact dvd_of_eq_lin _ (Int.dvd_add (dvd_four_p' h1) (Int.dvd_add m1 m2)) (by iring)
    · exact dvd_of_eq_lin _ (Int.dvd_add (dvd_four_p' h2) (Int.dvd_sub m2 m1)) (by iring)
    · exact dvd_of_eq_lin _ (Int.dvd_add f1 (Int.dvd_mul_right (p : Int) t1)) (by iring)
    · exact dvd_of_eq_lin _ (Int.dvd_add f2 (Int.dvd_mul_right (p : Int) t2)) (by iring)
  · rintro ⟨⟨g1, g2⟩, f1, f2⟩
    have f1' : (p : Int) ∣ a - (u + p * t1) := dvd_of_eq_lin _ (Int.dvd_sub f1 (Int.dvd_mul_right (p : Int) t1)) (by iring)
    have f2' : (p : Int) ∣ b - (v + p * t2) := dvd_of_eq_lin _ (Int.dvd_sub f2 (Int.dvd_mul_right (p : Int) t2)) (by iring)
    refine ⟨dvd_four_mul hm (Int.dvd_add f1' f2') ?_, dvd_four_mul hm (Int.dvd_sub f2' f1') ?_⟩
    · exact dvd_of_eq_lin _ (Int.dvd_sub g1 (Int.dvd_add m1 m2)) (by iring)
    · exact dvd_of_eq_lin _ (Int.dvd_sub g2 (Int.dvd_sub m2 m1)) (by iring)

end Cls

/-! ## The pointwise identity -/

theorem div_lt_sq {n j : Nat} (hj : j < n * n) : j / n < n := by
  have hn : 0 < n := by
    cases n with
    | zero => exact absurd hj (Nat.not_lt_zero _)
    | succ k => exact Nat.succ_pos k
  exact (Nat.div_lt_iff_lt_mul hn).2 hj


theorem mul_ifc_pos {P : Prop} [Decidable P] (h : P) (c T : Cx) : Eqv (c * (ifc P * T)) (c * T) :=
  mul_respects (eqv_refl _) (eqv_trans (mul_respects (ifc_pos h) (eqv_refl _)) (one_mul_eqv' T))

theorem mul_ifc_neg {P : Prop} [Decidable P] (h : ¬P) (c T : Cx) : Eqv (c * (ifc P * T)) (ofR (R.ofQ 0)) :=
  eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects (ifc_neg h) (eqv_refl _))
    (eqv_trans (mul_comm _ _) (mul_zero_eqv _)))) (mul_zero_eqv _)

/-- **Pointwise**: `Σ_{j<p²} ph(u_j, v_j)·gSG(dlC(u_j, v_j))(α) = c1S(α)` (`u_j = j/p`, `v_j = j mod p`). -/
theorem c1_pt {q : Nat} {m : Int} (hm : ((q + 1 : Nat) : Int) = 4 * m + 1) (ph : Nat → Nat → Cx) (y : R)
    (a b : Int) :
    Eqv (esum (fun j => ph (j / (q + 1)) (j % (q + 1)) *
        gSG (4 * (q + 1) - 1) (2 * (q + 1)) (dlC1 (q + 1) (j / (q + 1))) (dlC2 (q + 1) (j % (q + 1))) y a b)
        ((q + 1) * (q + 1)))
      (c1S (q + 1) ph y a b) := by
  have hP : 4 * (q + 1) - 1 + 1 = 4 * (q + 1) := by omega
  have hMI : ((4 * (q + 1) - 1 : Nat) : Int) + 1 = 4 * ((q + 1 : Nat) : Int) := by omega
  have hq : 0 < q + 1 := Nat.succ_pos q
  -- each term in indicator form
  have T : ∀ j, j < (q + 1) * (q + 1) → Eqv (ph (j / (q + 1)) (j % (q + 1)) *
      gSG (4 * (q + 1) - 1) (2 * (q + 1)) (dlC1 (q + 1) (j / (q + 1))) (dlC2 (q + 1) (j % (q + 1))) y a b)
      (ph (j / (q + 1)) (j % (q + 1)) * (ifc (cGc 4 (a - 1) b ∧ (a % ((q + 1 : Nat) : Int)).toNat = j / (q + 1) ∧
        (b % ((q + 1 : Nat) : Int)).toNat = j % (q + 1)) * cgT y a b)) := fun j hj => by
    have hu : j / (q + 1) < q + 1 := div_lt_sq hj
    have hv : j % (q + 1) < q + 1 := Nat.mod_lt _ hq
    refine mul_respects (eqv_refl _) (eqv_trans (gS_ifc hP _ _ y a b) (mul_respects (ifc_congr ?_) (eqv_refl _)))
    rw [hMI]
    exact cls_iff hm hu hv a b
  refine eqv_trans (esum_respects' T) ?_
  unfold c1S
  by_cases hpr : cGc 4 (a - 1) b
  · -- exactly the term `j₀ = (a mod p)·p + (b mod p)`
    have hu0 := tn_mod_lt a hq
    have hv0 := tn_mod_lt b hq
    generalize hU : (a % ((q + 1 : Nat) : Int)).toNat = u0 at hu0 ⊢
    generalize hV : (b % ((q + 1 : Nat) : Int)).toNat = v0 at hv0 ⊢
    have hj0 : u0 * (q + 1) + v0 < (q + 1) * (q + 1) := by
      have : u0 * (q + 1) + v0 < u0 * (q + 1) + (q + 1) := by omega
      have h2 : u0 * (q + 1) + (q + 1) = (u0 + 1) * (q + 1) := by rw [Nat.succ_mul]
      have h3 : (u0 + 1) * (q + 1) ≤ (q + 1) * (q + 1) := Nat.mul_le_mul_right _ hu0
      omega
    have hd : (u0 * (q + 1) + v0) / (q + 1) = u0 := by
      rw [show u0 * (q + 1) + v0 = v0 + (q + 1) * u0 by rw [Nat.mul_comm]; omega, Nat.add_mul_div_left _ _ hq,
        Nat.div_eq_of_lt hv0, Nat.zero_add]
    have hmd : (u0 * (q + 1) + v0) % (q + 1) = v0 := by
      rw [show u0 * (q + 1) + v0 = v0 + (q + 1) * u0 by rw [Nat.mul_comm]; omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hv0]
    refine eqv_trans (esum_one_term (l := u0 * (q + 1) + v0) hj0 fun k hk hkl => ?_) ?_
    · refine mul_ifc_neg ?_ _ _
      rintro ⟨-, h1, h2⟩
      apply hkl
      have := Nat.div_add_mod k (q + 1)
      rw [h1, h2, Nat.mul_comm]
      exact this.symm
    · rw [hd, hmd]
      exact eqv_trans (mul_ifc_pos ⟨hpr, rfl, rfl⟩ _ _) (eqv_symm (eqv_trans (mul_respects (ifc_pos hpr)
        (eqv_refl _)) (one_mul_eqv' _)))
  · refine eqv_trans (esum_zeroN _ fun j _ => mul_ifc_neg (fun h => hpr h.1) _ _) ?_
    exact eqv_symm (eqv_trans (mul_respects (ifc_neg hpr) (eqv_refl _)) (eqv_trans (mul_comm _ _) (mul_zero_eqv _)))

/-! ## C1, part 1 -/

/-- **The primary lattice series is a finite sum of class sums mod `g`**:
`Σ_{α} [α ≡ 1 (2+2i)] ph(α mod p) e^{−π|α|²y}/ᾱ = Σ_{u,v<p} ph(u, v)·ClsG(dlC(u, v))(y)`. -/
theorem c1_classes {q : Nat} {m : Int} (hm : ((q + 1 : Nat) : Int) = 4 * m + 1) (ph : Nat → Nat → Cx) {C : Nat}
    (hph : ∀ u v, R.Le (norm (ph u v)) (R.ofQ (mq C))) {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y) :
    Eqv (bzs (fun a => bzs (fun b => c1S (q + 1) ph y a b) (pd_row (c1S_dom (q + 1) hph hy) a))
        (pd_R (c1S_dom (q + 1) hph hy)))
      (esum (fun u => esum (fun v => ph u v *
        ClsG (4 * (q + 1) - 1) (2 * (q + 1)) (dlC1 (q + 1) u) (dlC2 (q + 1) v) hy) (q + 1)) (q + 1)) := by
  have dX := c1S_dom (q + 1) hph hy
  have tdom : ∀ j a b, R.Le (norm (ph (j / (q + 1)) (j % (q + 1)) * gSG (4 * (q + 1) - 1) (2 * (q + 1))
      (dlC1 (q + 1) (j / (q + 1))) (dlC2 (q + 1) (j % (q + 1))) y a b))
      ((R.ofQ (mq (C * (2 * (2 * (latKP L + 1))))) * bRp 0 (zi a)) * (R.ofQ (mq (latKP L + 1)) * bRp 0 (zi b))) :=
    fun j a b => wS_dom (hph _ _) hy _ _ _ _ a b
  -- flatten `Σ_{u,v}` to `Σ_{j<p²}`
  have F := esum_flat (fun u v => ph u v *
    ClsG (4 * (q + 1) - 1) (2 * (q + 1)) (dlC1 (q + 1) u) (dlC2 (q + 1) v) hy) (q + 1) (q + 1)
  -- each term as a lattice sum with the weight inside
  have T2 : ∀ j, Eqv (ph (j / (q + 1)) (j % (q + 1)) * ClsG (4 * (q + 1) - 1) (2 * (q + 1))
      (dlC1 (q + 1) (j / (q + 1))) (dlC2 (q + 1) (j % (q + 1))) hy)
      (bzs (fun a => bzs (fun b => ph (j / (q + 1)) (j % (q + 1)) * gSG (4 * (q + 1) - 1) (2 * (q + 1))
        (dlC1 (q + 1) (j / (q + 1))) (dlC2 (q + 1) (j % (q + 1))) y a b) (pd_row (tdom j) a)) (pd_R (tdom j))) :=
    fun j => by
      have hg := gS_dom hy (4 * (q + 1) - 1) (2 * (q + 1)) (dlC1 (q + 1) (j / (q + 1))) (dlC2 (q + 1) (j % (q + 1)))
      have c1 := mul_respects (eqv_refl (ph (j / (q + 1)) (j % (q + 1))))
        (ClsG_lat (4 * (q + 1) - 1) (2 * (q + 1)) (dlC1 (q + 1) (j / (q + 1))) (dlC2 (q + 1) (j % (q + 1))) hy)
      have c2 := bzs_cmul (ph (j / (q + 1)) (j % (q + 1))) (pd_R hg) (zd_cmul (ph (j / (q + 1)) (j % (q + 1))) (pd_R hg))
      have c3 := bzs_congr (zd_cmul (ph (j / (q + 1)) (j % (q + 1))) (pd_R hg)) (pd_R (tdom j))
        (fun a => eqv_symm (bzs_cmul (ph (j / (q + 1)) (j % (q + 1))) (pd_row hg a) (pd_row (tdom j) a)))
      have fin := eqv_trans c1 (eqv_trans (eqv_symm c2) c3)
      exact fin
  -- the finite sum inside both lattice sums
  have inner : ∀ a, Eqv (esum (fun j => bzs (fun b => ph (j / (q + 1)) (j % (q + 1)) *
      gSG (4 * (q + 1) - 1) (2 * (q + 1)) (dlC1 (q + 1) (j / (q + 1))) (dlC2 (q + 1) (j % (q + 1))) y a b)
      (pd_row (tdom j) a)) ((q + 1) * (q + 1))) (bzs (fun b => c1S (q + 1) ph y a b) (pd_row dX a)) := fun a => by
    have hS2 : BZD (fun b => esum (fun j => ph (j / (q + 1)) (j % (q + 1)) * gSG (4 * (q + 1) - 1) (2 * (q + 1))
        (dlC1 (q + 1) (j / (q + 1))) (dlC2 (q + 1) (j % (q + 1))) y a b) ((q + 1) * (q + 1))) _ _ :=
      zd_of_eqv (pd_row dX a) fun b => c1_pt hm ph y a b
    have s1 := bzs_esum (g := fun j b => ph (j / (q + 1)) (j % (q + 1)) * gSG (4 * (q + 1) - 1) (2 * (q + 1))
      (dlC1 (q + 1) (j / (q + 1))) (dlC2 (q + 1) (j % (q + 1))) y a b) (fun j => pd_row (tdom j) a) ((q + 1) * (q + 1)) hS2
    have s2 := bzs_congr hS2 (pd_row dX a) fun b => c1_pt hm ph y a b
    have fin := eqv_trans s1 s2
    exact fin
  have hS1 : BZD (fun a => esum (fun j => bzs (fun b => ph (j / (q + 1)) (j % (q + 1)) *
      gSG (4 * (q + 1) - 1) (2 * (q + 1)) (dlC1 (q + 1) (j / (q + 1))) (dlC2 (q + 1) (j % (q + 1))) y a b)
      (pd_row (tdom j) a)) ((q + 1) * (q + 1))) _ _ := zd_of_eqv (pd_R dX) inner
  have L2 := bzs_esum (g := fun j a => bzs (fun b => ph (j / (q + 1)) (j % (q + 1)) *
      gSG (4 * (q + 1) - 1) (2 * (q + 1)) (dlC1 (q + 1) (j / (q + 1))) (dlC2 (q + 1) (j % (q + 1))) y a b)
      (pd_row (tdom j) a)) (fun j => pd_R (tdom j)) ((q + 1) * (q + 1)) hS1
  have L3 := bzs_congr hS1 (pd_R dX) inner
  have fin := eqv_symm (eqv_trans F (eqv_trans (esum_respects' fun j _ => T2 j) (eqv_trans L2 L3)))
  exact fin

end Cx

end TDLean.Constructive

