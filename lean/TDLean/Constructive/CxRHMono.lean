/-
  TDLean.Constructive.CxRHMono -- **the test passes at every larger level once a lower bound is known, and the
  verified prefix as instances of an explicit Π⁰₁ sentence**.

  Plain Boolean monotonicity `rhTest n k = true → k ≤ k' → rhTest n k' = true` is not proved and need not hold for the
  definition: the mesh of level `k'` has points the mesh of level `k` never tested, and `apTest` compares a Cauchy
  approximant at index `k'`, which may dip below `2/(k'+1)` where the index-`k` approximant cleared `2/(k+1)`. A pass at
  level `k` certifies (`tgt_sound`) a lower bound on the box `Re s ≥ ½ + 1/(m+1)`, `‖s‖ ≤ S`, while completeness needs
  it on the larger box `Re s ≥ ½ + 1/(2m+2)`, `‖s‖ ≤ S + 4`. What holds, and is what the Π⁰₁ form needs, is the
  robust form: a lower bound `1/(k₀+1)` on the box gives a pass at **every** level `K ≥ 3k₀ + 2`
  (`Cx.mono_complete_ge`), and a band bound gives a pass at every level `K ≥ 3·modKbox KB + 2`
  (`Cx.rhTest_of_band_ge`); band bounds weaken (`Cx.mono_band`).

  The prefix of W751 (`rh_prefix_ext`, levels from the height-308 rectangle) and the Π⁰₁ sentence of W754 (levels from
  `kbX`) use different closed constants, whose order is not decided here (neither is evaluated). With the modulus
  `kbY n = kbX n + KB₃₀₈ n`, a closed formula dominating both: **`Cx.rh_iff_pi01Y`**: `RH ↔ ∀ n, rhTest n (3·modKbox
  (kbY n) + 2) = true`, and **`Cx.pi01_prefix`**: its first 303 instances hold unconditionally. For the original
  `kbX` sentence the prefix holds under the stated comparison `KB₃₀₈ n ≤ kbX n` (`Cx.pi01X_prefix_of_le`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHKB
import TDLean.Constructive.CxRHModulus308

namespace TDLean.Constructive

open Q

namespace Cx

/-- **Completeness of one test at every larger level**: `1/(k+1) ≤ y` makes `apTest y K` pass for every `K ≥ 3k+2`. -/
theorem mono_ap_ge {y : R} {k K : Nat} (h : R.Le (R.ofQ (invSucc k)) y) (hK : 3 * k + 2 ≤ K) :
    apTest y K = true := by
  have h1 : Q.Le (invSucc k) (y.seq K + invSucc K) := R.ofQ_le_reflect (R.le_trans h (seq_hi' y _))
  have ha : Q.Le (invSucc K) (invSucc (3 * k + 2)) := invSucc_anti hK
  have h3 : Q.Le (invSucc K + invSucc K + invSucc K) (invSucc k) :=
    Q.le_of_le_of_eqv (Q.add_le_add (Q.add_le_add ha ha) ha) (Q.eqv_symm (three_inv k))
  have h4 : Q.Le (invSucc K + invSucc K + invSucc K) (y.seq K + invSucc K) := Q.le_trans h3 h1
  have h5 : Q.Le (invSucc K + invSucc K) (y.seq K) := Q.le_of_add_le_add_right h4
  exact decide_eq_true h5

/-- **Quantitative completeness at every larger level**: a lower bound `1/(k₀+1)` on `‖(s−1)ζ(s)‖` on the box
  `(m, S)` gives a pass at every level `K ≥ 3k₀ + 2`. -/
theorem mono_complete_ge {m S k0 : Nat}
    (hk0 : ∀ (s : Cx) (hs : ZStrip 2 s) (hS : R.Le (norm s) (R.ofQ (mq (S + 4)))),
      R.Le (R.ofQ (invSucc 1) + R.ofQ (invSucc (2 * m + 1))) s.re → R.Le (R.ofQ (invSucc k0)) (norm (zeta1 2 (S + 4) s hs hS)))
    {K : Nat} (hK : 3 * k0 + 2 ≤ K) : rhTestMS m S K = true := by
  refine tgt_all_of _ _ (fun i _ => tgt_all_of _ _ (fun l _ => ?_))
  unfold tgt_pt
  by_cases hl : l ≤ tgt_Nl S K
  · rw [dif_pos hl]
    have hre : R.Le (R.ofQ (invSucc 1) + R.ofQ (invSucc (2 * m + 1))) (tgt_w m S K i l).re :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 1)) (.const (invSucc (2 * m + 1))))
        (e2 := .const (lσL m)) fun _ => Q.eqv_refl _)) (R.clampQ_lo _ _ _)
    exact mono_ap_ge (hk0 (tgt_w m S K i l) (tgt_hs m S K i l) (tgt_hS hl) hre) hK
  · rw [dif_neg hl]

/-- **Band bounds weaken**: a band bound at index `KB` is one at every larger index. -/
theorem mono_band {m S KB KB' : Nat} (hB : BandBound m S KB) (h : KB ≤ KB') : BandBound m S KB' :=
  fun s hs hS h1 h2 h3 => R.le_trans (R.ofQ_le (invSucc_anti h)) (hB s hs hS h1 h2 h3)

/-- **The robust monotonicity**: a band bound on box `(m, S)` makes the test pass at every level
  `K ≥ 3·modKbox KB + 2`. -/
theorem rhTest_of_band_ge {m S KB : Nat} (hB : BandBound m S KB) {K : Nat} (hK : 3 * modKbox KB + 2 ≤ K) :
    rhTestMS m S K = true :=
  mono_complete_ge (fun _ hs hS hre => mod_region hB hs hS hre) hK

/-- The index of the height-308 band bound at box `n`, for an edge index `c`. -/
def mono_KB308 (c n : Nat) : Nat := modKB (modMx 7 286 404 c n) 153

/-- A modulus dominating both `kbX` and the height-308 index, for an edge index `c`. -/
def mono_kbYc (c n : Nat) : Nat := kbX n + mono_KB308 c n

theorem mono_band_of_rh (c : Nat) (hRH : RiemannHypothesis) (n : Nat) : BandBound n n (mono_kbYc c n) :=
  mono_band (band_of_rh hRH n) (Nat.le_add_right _ _)

theorem mono_iff_gen (c : Nat) : RiemannHypothesis ↔ ∀ n, rhTest n (3 * modKbox (mono_kbYc c n) + 2) = true :=
  pi01_of_bands (mono_kbYc c) (mono_band_of_rh c)

theorem mono_prefix_gen {c : Nat} (hlow : BdLowF rW308 Xi c)
    (hcount : Eqv (xiCount rW308_bd c) (c2pi * ofR (R.ofQ (mq 286)))) :
    ∀ n, n ≤ 302 → rhTest n (3 * modKbox (mono_kbYc c n) + 2) = true :=
  fun _ hn => loc_modulus_gen (mono_band (mod308_band hlow hcount hn) (Nat.le_add_left _ _))

theorem mono_prefixX_gen {c : Nat} (hlow : BdLowF rW308 Xi c)
    (hcount : Eqv (xiCount rW308_bd c) (c2pi * ofR (R.ofQ (mq 286))))
    (hle : ∀ n, n ≤ 302 → mono_KB308 c n ≤ kbX n) :
    ∀ n, n ≤ 302 → rhTest n (3 * modKbox (kbX n) + 2) = true :=
  fun n hn => loc_modulus_gen (mono_band (mod308_band hlow hcount hn) (hle n hn))

/-- **The modulus `kbY`**: `kbX n` plus the index of the height-308 band bound; a closed formula. -/
def kbY (n : Nat) : Nat := mono_kbYc (cXW 0 (4 ^ 48 - 1) (GLA (173 + 173)) 3) n

/-- **RH as an explicit Π⁰₁ sentence with the modulus `kbY`**, unconditionally. -/
theorem rh_iff_pi01Y : RiemannHypothesis ↔ ∀ n, rhTest n (3 * modKbox (kbY n) + 2) = true :=
  mono_iff_gen _

/-- **The verified prefix as instances of the Π⁰₁ sentence**: its first 303 instances hold, unconditionally. -/
theorem pi01_prefix : ∀ n, n ≤ 302 → rhTest n (3 * modKbox (kbY n) + 2) = true :=
  mono_prefix_gen lowW308 count_exact_W308

/-- **The prefix for the `kbX` sentence of W754**, under the comparison of the two closed constants. -/
theorem pi01X_prefix_of_le
    (hle : ∀ n, n ≤ 302 → mono_KB308 (cXW 0 (4 ^ 48 - 1) (GLA (173 + 173)) 3) n ≤ kbX n) :
    ∀ n, n ≤ 302 → rhTest n (3 * modKbox (kbX n) + 2) = true :=
  mono_prefixX_gen lowW308 count_exact_W308 hle

end Cx

end TDLean.Constructive
