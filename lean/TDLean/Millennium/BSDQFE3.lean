import TDLean.Millennium.BSDQFE2

/-!
# Quartic twists, functional equation III: the dual weights of `Λ_D` in closed form, choice-free

For `D ≠ 0` fourth-power-free, `N = NQ D = P + 1 = 4p`, the two-table theta transformation
(`PhiU_feq`) has dual weights `κ_{kl} = K_c Û(k, l)` with `Û` the finite Fourier transform of the theta
table `TQ D` mod `N`. Here, in `Cx`:

* `eQM_val`: `e(n/M₀) = X + ζ₈ Y` with `X, Y ∈ ℤ[i]` from `EXz`, `EYz`; hence
  `dftM_P2D`: the 2-adic Gauss sum is the Gaussian integer `QXz` (its `ζ₈` part `QYz` vanishes);
* `gN_dft`: `P̂_D(k, l) = gN(k, l)` (from `gaussD`);
* `Uh_TQ`: **`2 Û(k, l) = u2N(k, l)`** (`TQ = Re P_D − Im P_D ∘ swap`, `P_D(x, −y) = conj P_D(x, y)`,
  a reflection of the box, Fubini);
* **`kap_csI`** (the finite identity): for every `n`,
  `2 Σ_{k,l<N} κ_{kl} c_{kl}(n) = ε_D K c_K(n)`, where `c_{kl} = cUP N 1_{(k,l)}` (`csI`), from
  `cUP_ind_lin` and `dual_main` (`BSDQFE2`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.QG

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.QT
open TDLean.Millennium.BSD.QTh (Uh kap KKq csI indT)

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-! ## 1. Gaussian integers in `Cx` -/

theorem ofG_I : Eqv (ofG gI) I :=
  CE.eqv [] (e1 := .add (.const (ofInt 0)) (.mul (.const (ofInt 1)) .ci)) (e2 := .ci)
    (fun v => by cering2) (fun v => by cering2)

theorem ofG_int (z : ℤ) : Eqv (ofG (z : GaussianInt)) (ofZ z) := by
  unfold ofG
  rw [Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  exact CE.eqv [ofZ z] (e1 := .add (.var 0) (.mul (.const (ofInt 0)) .ci)) (e2 := .var 0)
    (fun v => by cering2) (fun v => by cering2)

theorem ofG_nat (n : ℕ) : Eqv (ofG (n : GaussianInt)) (ofZ (n : ℤ)) := by
  unfold ofG
  rw [Zsqrtd.re_natCast, Zsqrtd.im_natCast]
  exact CE.eqv [ofZ (n : ℤ)] (e1 := .add (.var 0) (.mul (.const (ofInt 0)) .ci)) (e2 := .var 0)
    (fun v => by cering2) (fun v => by cering2)

theorem ofG_neg (z : GaussianInt) : Eqv (ofG (-z)) (-ofG z) := by
  unfold ofG
  rw [Zsqrtd.re_neg, Zsqrtd.im_neg]
  refine eqv_trans (add_respects (ofZ_negE _) (mul_respects (ofZ_negE _) (eqv_refl _))) ?_
  exact CE.eqv [ofZ z.re, ofZ z.im] (e1 := .add (.neg (.var 0)) (.mul (.neg (.var 1)) .ci))
    (e2 := .neg (.add (.var 0) (.mul (.var 1) .ci))) (fun v => by cering2) (fun v => by cering2)

theorem esum_ofG (f : ℕ → GaussianInt) : ∀ n, Eqv (esum (fun x => ofG (f x)) n) (ofG (gIsum f n))
  | 0 => eqv_symm ofG_zero
  | n + 1 => eqv_trans (add_respects (esum_ofG f n) (eqv_refl _)) (eqv_symm (ofG_add _ _))

theorem bsum_ofG (M : ℕ) (G : ℕ → ℕ → GaussianInt) :
    Eqv (bsum M (fun x y => ofG (G x y))) (ofG (gIsum (fun x => gIsum (fun y => G x y) M) M)) :=
  eqv_trans (esum_respects' fun x _ => esum_ofG (G x) M) (esum_ofG _ M)

theorem gIsum_re (f : ℕ → GaussianInt) : ∀ n, (gIsum f n).re = chIsum (fun x => (f x).re) n
  | 0 => rfl
  | n + 1 => by
    show (gIsum f n + f n).re = chIsum (fun x => (f x).re) n + (f n).re
    rw [Zsqrtd.re_add, gIsum_re f n]

theorem gIsum_im (f : ℕ → GaussianInt) : ∀ n, (gIsum f n).im = chIsum (fun x => (f x).im) n
  | 0 => rfl
  | n + 1 => by
    show (gIsum f n + f n).im = chIsum (fun x => (f x).im) n + (f n).im
    rw [Zsqrtd.im_add, gIsum_im f n]

/-! ## 2. Roots of unity of order `4` and `8` -/

theorem iU_mul : ∀ a, a < 4 → ∀ b, b < 4 → iU17 a * iU17 b = iU17 ((a + b) % 4) := by
  decide +kernel

theorem eQ3_val : ∀ n, Eqv (eQ 3 n) (ofG (iU17 (n % 4)))
  | 0 => eqv_trans (eQ_zero41 3) (eqv_symm ofG_one)
  | n + 1 => by
    refine eqv_trans (eqv_symm (eQ_mul41 3 n 1)) (eqv_trans (mul_respects (eQ3_val n)
      (eqv_trans eQ3_one41 (eqv_symm ofG_I))) (eqv_trans (eqv_symm (ofG_mul _ _)) (ofG_eq ?_)))
    show iU17 (n % 4) * iU17 1 = iU17 ((n + 1) % 4)
    rw [iU_mul (n % 4) (Nat.mod_lt n (by decide : 4 > 0)) 1 (by decide)]
    congr 1
    omega

theorem mul_one_C (X : Cx) : Eqv (X * eQ 1 0) X :=
  eqv_trans (mul_respects (eqv_refl _) (eQ_zero41 1))
    (CE.eqv [X] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (fun v => by cering2) (fun v => by cering2))

theorem eQ7_even (m : ℕ) : Eqv (eQ 7 (2 * m)) (eQ 3 m) := by
  have h := eQ_crtP 1 m 0
  rw [show (1 + 1) * m + 4 * 0 = 2 * m by omega] at h
  exact eqv_symm (eqv_trans (eqv_symm (mul_one_C _)) h)

theorem addz_C (X Z : Cx) : Eqv (X + Z * ofG 0) X :=
  eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) ofG_zero))
    (CE.eqv [X, Z] (e1 := .add (.var 0) (.mul (.var 1) (.const 0))) (e2 := .var 0)
      (fun v => by cering2) (fun v => by cering2))

theorem zadd_C (Y Z : Cx) : Eqv (ofG 0 + Z * Y) (Y * Z) :=
  eqv_trans (add_respects ofG_zero (eqv_refl _))
    (CE.eqv [Y, Z] (e1 := .add (.const 0) (.mul (.var 1) (.var 0))) (e2 := .mul (.var 0) (.var 1))
      (fun v => by cering2) (fun v => by cering2))

/-- **`e(n/M₀) = X + ζ₈ Y`** with `X = EXz`, `Y = EYz` in `ℤ[i]`. -/
theorem eQM_val (e n : ℕ) :
    Eqv (eQ (M0e e - 1) n) (ofG (EXz (M0e e) n) + eQ 7 1 * ofG (EYz (M0e e) n)) := by
  have ht : ((n : ℤ) % 8).toNat = n % 8 := by omega
  have hlt : n % 8 < 8 := Nat.mod_lt _ (by decide)
  unfold M0e EXz EYz
  by_cases he : e % 2 = 1
  · rw [if_pos he, if_neg (show (8 : ℕ) ≠ 4 by decide), if_neg (show (8 : ℕ) ≠ 4 by decide), ht]
    refine eqv_trans (eQ_mod 7 n) ?_
    show Eqv (eQ 7 (n % 8)) _
    generalize n % 8 = t at hlt ⊢
    rcases Nat.mod_two_eq_zero_or_one t with h2 | h2
    · obtain ⟨s, rfl⟩ : ∃ s, t = 2 * s := ⟨t / 2, by omega⟩
      rw [if_pos h2, if_neg (show ¬ (2 * s % 2 = 1) by omega), show 2 * s / 2 = s by omega]
      refine eqv_trans (eQ7_even s) (eqv_trans (eQ3_val s) ?_)
      rw [Nat.mod_eq_of_lt (show s < 4 by omega)]
      exact eqv_symm (addz_C _ _)
    · obtain ⟨s, rfl⟩ : ∃ s, t = 2 * s + 1 := ⟨t / 2, by omega⟩
      rw [if_neg (show ¬ ((2 * s + 1) % 2 = 0) by omega), if_pos h2, show (2 * s + 1) / 2 = s by omega]
      refine eqv_trans (eqv_symm (eQ_mul41 7 (2 * s) 1)) (eqv_trans (mul_respects (eqv_trans (eQ7_even s)
        (eQ3_val s)) (eqv_refl _)) ?_)
      rw [Nat.mod_eq_of_lt (show s < 4 by omega)]
      exact eqv_symm (zadd_C _ _)
  · rw [if_neg he, if_pos rfl, if_pos rfl, ht, show n % 8 % 4 = n % 4 by omega]
    exact eqv_trans (eQ3_val n) (eqv_symm (addz_C _ _))

theorem term_P2 (e a k l x y : ℕ) :
    Eqv (ofG (P2 e a x y) * (eQ (M0e e - 1) (k * x) * eQ (M0e e - 1) (l * y)))
      (ofG (P2 e a x y * EXz (M0e e) ((k : ℤ) * x + (l : ℤ) * y)) +
        eQ 7 1 * ofG (P2 e a x y * EYz (M0e e) ((k : ℤ) * x + (l : ℤ) * y))) := by
  have h := eQM_val e (k * x + l * y)
  have hc : (((k * x + l * y : ℕ)) : ℤ) = (k : ℤ) * x + (l : ℤ) * y := by push_cast; ring
  rw [hc] at h
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (eQ_mul41 _ _ _) h)) ?_
  refine eqv_trans ?_ (eqv_symm (add_respects (ofG_mul _ _) (mul_respects (eqv_refl _) (ofG_mul _ _))))
  exact CE.eqv [ofG (P2 e a x y), ofG (EXz (M0e e) ((k : ℤ) * x + (l : ℤ) * y)), eQ 7 1,
      ofG (EYz (M0e e) ((k : ℤ) * x + (l : ℤ) * y))]
    (e1 := .mul (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 0) (.var 3))))
    (fun v => by cering2) (fun v => by cering2)

theorem bsum_add_smul (M : ℕ) (A B : ℕ → ℕ → Cx) (z : Cx) :
    Eqv (bsum M (fun x y => A x y + z * B x y)) (bsum M A + z * bsum M B) := by
  unfold bsum
  refine eqv_trans (esum_respects' fun x _ => eqv_trans (esum_add2 _ _ M)
    (add_respects (eqv_refl _) (eqv_symm (mul_esum' _ _ M)))) ?_
  exact eqv_trans (esum_add2 _ _ M) (add_respects (eqv_refl _) (eqv_symm (mul_esum' _ _ M)))

/-- The 2-adic Gauss sum through `QXz`, `QYz`. -/
theorem dftM_P2 (e a k l : ℕ) :
    Eqv (dftM (M0e e) (P2 e a) k l) (ofG (QXz e a k l) + eQ 7 1 * ofG (QYz e a k l)) := by
  unfold dftM
  refine eqv_trans (bsum_respects fun x _ y _ => term_P2 e a k l x y) ?_
  refine eqv_trans (bsum_add_smul _ _ _ _) (add_respects (bsum_ofG _ _) (mul_respects (eqv_refl _)
    (bsum_ofG _ _)))

theorem QY0 {e a : ℕ} (he : e < 4) (ha : a < 2) (K L : ℤ) : QYz e a K L = 0 := by
  rw [QYz_cong e a (k' := (((K % 8).toNat : ℕ) : ℤ)) (l' := (((L % 8).toNat : ℕ) : ℤ))
    (M0e_dvd8 e ⟨K / 8, by omega⟩) (M0e_dvd8 e ⟨L / 8, by omega⟩)]
  exact QY_zero e he a ha _ (by omega) _ (by omega)

/-- **The 2-adic Gauss sum is the Gaussian integer `QXz`.** -/
theorem dftM_P2D {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) (k l : ℕ) :
    Eqv (dftM (M0D D) (P2 (eD D) (aD D)) k l) (ofG (QXz (eD D) (aD D) k l)) := by
  rw [M0D_eq hD0 hfree]
  refine eqv_trans (dftM_P2 _ _ k l) ?_
  rw [QY0 (eD_le hD0 hfree) (aD_lt D)]
  exact addz_C _ _

/-- **`P̂_D(k, l) = gN(k, l)`.** -/
theorem gN_dft {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) {c : ℕ}
    (hc : ∀ k l : ℕ, Eqv (dftM (NQ D) (PD D) k l) (dftM (M0D D) (P2 (eD D) (aD D)) (c * k) (c * l) *
      (ofZ (rD D : ℤ) * (ofG (LD D 0 1) * ofG (LD D k l))))) (k l : ℕ) :
    Eqv (dftM (NQ D) (PD D) k l) (ofG (gN D c k l)) := by
  refine eqv_trans (hc k l) (eqv_trans (mul_respects (dftM_P2D hD0 hfree _ _) (eqv_refl _)) ?_)
  unfold gN gZ
  have h1 : ((c * k : ℕ) : ℤ) = (c : ℤ) * (k : ℤ) := by push_cast; ring
  have h2 : ((c * l : ℕ) : ℤ) = (c : ℤ) * (l : ℤ) := by push_cast; ring
  rw [h1, h2]
  refine eqv_symm (eqv_trans (ofG_mul _ _) (eqv_trans (mul_respects (eqv_trans (ofG_mul _ _)
    (mul_respects (eqv_trans (ofG_mul _ _) (mul_respects (eqv_refl _) (ofG_nat _))) (eqv_refl _)))
    (eqv_refl _)) ?_))
  exact CE.eqv [ofG (QXz (eD D) (aD D) ((c : ℤ) * (k : ℤ)) ((c : ℤ) * (l : ℤ))), ofZ (rD D : ℤ),
      ofG (LD D 0 1), ofG (LD D k l)]
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3))
    (e2 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
    (fun v => by cering2) (fun v => by cering2)

/-! ## 3. The transform of the theta table -/

theorem twoTQ (z w : GaussianInt) :
    Eqv (ofZ (2 * (z.re - w.im))) (ofG z + ofG (cj17 z) + I * (ofG w + -ofG (cj17 w))) := by
  refine eqv_trans (ofZ_mul 2 _) ?_
  rw [Int.sub_eq_add_neg]
  refine eqv_trans (mul_respects (eqv_refl _) (ofZ_sub' _ _)) ?_
  unfold ofG cj17
  dsimp only
  refine eqv_trans ?_ (eqv_symm (add_respects (add_respects (eqv_refl _) (add_respects (eqv_refl _)
    (mul_respects (ofZ_negE _) (eqv_refl _)))) (mul_respects (eqv_refl _) (add_respects (eqv_refl _)
      (neg_respects (add_respects (eqv_refl _) (mul_respects (ofZ_negE _) (eqv_refl _))))))))
  exact CE.eqv [ofZ z.re, ofZ z.im, ofZ w.re, ofZ w.im]
    (e1 := .mul (.const (ofInt 2)) (.add (.var 0) (.neg (.var 3))))
    (e2 := .add (.add (.add (.var 0) (.mul (.var 1) .ci)) (.add (.var 0) (.mul (.neg (.var 1)) .ci)))
      (.mul .ci (.add (.add (.var 2) (.mul (.var 3) .ci)) (.neg (.add (.var 2) (.mul (.neg (.var 3)) .ci))))))
    (fun v => by cering2) (fun v => by cering2)

/-- **A reflection of a row**: `Σ_y F(x, −y) e(a) e(by) = Σ_y F(x, y) e(a) e(b' y)`, `b' ≡ −b`. -/
theorem refl_sum {P : ℕ} (F : ℤ → ℤ → GaussianInt) (hF : Per (P + 1) F) (x : ℤ) (a b : ℕ) :
    Eqv (esum (fun y => ofG (F x (-(y : ℤ))) * (eQ P a * eQ P (b * y))) (P + 1))
      (esum (fun y => ofG (F x y) * (eQ P a * eQ P (mdP (P + 1) (-(b : ℤ)) * y))) (P + 1)) := by
  have hM : 0 < P + 1 := Nat.succ_pos P
  refine eqv_trans ?_ (esum_mulM hM (fun y => ofG (F x y) * (eQ P a * eQ P (mdP (P + 1) (-(b : ℤ)) * y)))
    (g := -1) (h := -1) ⟨0, by ring⟩)
  refine esum_respects' fun y _ => ?_
  beta_reduce
  have hy : F x (-(y : ℤ)) = F x (mdP (P + 1) (-1 * (y : ℤ))) :=
    hF _ _ _ _ ⟨0, by ring⟩ (by obtain ⟨t, ht⟩ := md_dvd hM (-1 * (y : ℤ)); exact ⟨-t, by linear_combination -ht⟩)
  rw [hy]
  refine mul_respects (eqv_refl _) (mul_respects (eqv_refl _) ?_)
  refine eqv_trans (eQ_mod P _) (eqv_trans ?_ (eqv_symm (eQ_mod P _)))
  obtain ⟨u, hu⟩ := md_dvd hM (-(b : ℤ))
  obtain ⟨v, hv⟩ := md_dvd hM (-1 * (y : ℤ))
  rw [Nat.cast_succ] at hu hv
  rw [natmod_of_dvd (P := P) (a := b * y) (b := mdP (P + 1) (-(b : ℤ)) * mdP (P + 1) (-1 * (y : ℤ)))
    ⟨(b : ℤ) * v - u * (mdP (P + 1) (-1 * (y : ℤ)) : ℤ), by
      rw [Nat.cast_mul, Nat.cast_mul]
      linear_combination (b : ℤ) * hv - ((mdP (P + 1) (-1 * (y : ℤ)) : ℕ) : ℤ) * hu⟩]
  exact eqv_refl _

theorem swapE (A X Y : Cx) : Eqv (A * (X * Y)) (A * (Y * X)) :=
  mul_respects (eqv_refl _) (mul_comm' _ _)

theorem bsum_lin4 (M : ℕ) (A B C E : ℕ → ℕ → Cx) :
    Eqv (bsum M (fun x y => A x y + B x y + I * C x y + -(I * E x y)))
      (bsum M A + bsum M B + I * bsum M C + -(I * bsum M E)) := by
  have row : ∀ (a b c e : ℕ → Cx), Eqv (esum (fun y => a y + b y + I * c y + -(I * e y)) M)
      (esum a M + esum b M + I * esum c M + -(I * esum e M)) := fun a b c e =>
    eqv_trans (esum_add2 (fun y => a y + b y + I * c y) (fun y => -(I * e y)) M)
      (add_respects (eqv_trans (esum_add2 (fun y => a y + b y) (fun y => I * c y) M)
        (add_respects (esum_add2 a b M) (eqv_symm (mul_esum' _ _ M))))
        (eqv_trans (esum_negC _ M) (neg_respects (eqv_symm (mul_esum' _ _ M)))))
  unfold bsum
  exact eqv_trans (esum_respects' fun x _ => row (A x) (B x) (C x) (E x)) (row _ _ _ _)

/-- **`2 Û(k, l) = u2N(k, l)`**: the doubled finite Fourier transform of the theta table. -/
theorem Uh_TQ {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) {c : ℕ}
    (hc : ∀ k l : ℕ, Eqv (dftM (NQ D) (PD D) k l) (dftM (M0D D) (P2 (eD D) (aD D)) (c * k) (c * l) *
      (ofZ (rD D : ℤ) * (ofG (LD D 0 1) * ofG (LD D k l))))) {P : ℕ} (hN : P + 1 = NQ D)
    {k l : ℕ} (hk : k < NQ D) (hl : l < NQ D) :
    Eqv (ofZ 2 * Uh P (TQ D) k l) (ofG (u2N D c k l)) := by
  have hN0 := NQ_pos hD0 hfree
  have hPer := PD_per hD0 hfree
  have hdft := gN_dft hD0 hfree hc
  have e1 : ∀ x, x < NQ D → mdP (NQ D) (-(x : ℤ)) = (NQ D - x) % NQ D := fun x hx => by
    rw [mdP_neg hN0, mdP_natc, Nat.mod_eq_of_lt hx]
  unfold u2N
  rw [← e1 l hl, ← e1 k hk]
  clear e1 hc
  generalize NQ D = N at *
  subst hN
  -- the theta table through `P_D`
  unfold Uh
  refine eqv_trans (eqv_trans (mul_esum' _ _ _) (esum_respects' fun r _ => mul_esum' _ _ _)) ?_
  have hT : ∀ r s : ℕ, Eqv (ofZ 2 * (ofZ (TQ D r s) * (eQ P (k * r) * eQ P (l * s))))
      (ofG (PD D r s) * (eQ P (k * r) * eQ P (l * s)) + ofG (PD D r (-(s : ℤ))) * (eQ P (k * r) * eQ P (l * s)) +
        I * (ofG (PD D s r) * (eQ P (k * r) * eQ P (l * s))) +
        -(I * (ofG (PD D s (-(r : ℤ))) * (eQ P (k * r) * eQ P (l * s))))) := fun r s => by
    rw [TQ_PD, PD_conj hD0 hfree, PD_conj hD0 hfree]
    refine eqv_trans (CE.eqv [ofZ 2, ofZ ((PD D r s).re - (PD D s r).im), eQ P (k * r) * eQ P (l * s)]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (fun v => by cering2) (fun v => by cering2)) ?_
    refine eqv_trans (mul_respects (eqv_symm (ofZ_mul _ _)) (eqv_refl _)) ?_
    refine eqv_trans (mul_respects (twoTQ _ _) (eqv_refl _)) ?_
    exact CE.eqv [ofG (PD D r s), ofG (cj17 (PD D r s)), ofG (PD D s r), ofG (cj17 (PD D s r)),
        eQ P (k * r) * eQ P (l * s)]
      (e1 := .mul (.add (.add (.var 0) (.var 1)) (.mul .ci (.add (.var 2) (.neg (.var 3))))) (.var 4))
      (e2 := .add (.add (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 4))) (.mul .ci (.mul (.var 2) (.var 4))))
        (.neg (.mul .ci (.mul (.var 3) (.var 4)))))
      (fun v => by cering2) (fun v => by cering2)
  refine eqv_trans (esum_respects' fun r _ => esum_respects' fun s _ => hT r s) ?_
  refine eqv_trans (bsum_lin4 (P + 1) _ _ _ _) ?_
  -- the four transforms
  have T1 := hdft k l
  have T2 : Eqv (bsum (P + 1) (fun r s => ofG (PD D r (-(s : ℤ))) * (eQ P (k * r) * eQ P (l * s))))
      (dftM (P + 1) (PD D) k (mdP (P + 1) (-(l : ℤ)))) :=
    esum_respects' fun r _ => refl_sum (PD D) hPer r (k * r) l
  have T3 : Eqv (bsum (P + 1) (fun r s => ofG (PD D s r) * (eQ P (k * r) * eQ P (l * s))))
      (dftM (P + 1) (PD D) l k) :=
    eqv_trans (esum_swap _ _ _) (esum_respects' fun s _ => esum_respects' fun r _ => swapE _ _ _)
  have T4 : Eqv (bsum (P + 1) (fun r s => ofG (PD D s (-(r : ℤ))) * (eQ P (k * r) * eQ P (l * s))))
      (dftM (P + 1) (PD D) l (mdP (P + 1) (-(k : ℤ)))) :=
    eqv_trans (esum_swap _ _ _) (esum_respects' fun s _ => eqv_trans
      (esum_respects' fun r _ => swapE _ _ _) (refl_sum (PD D) hPer s (l * s) k))
  refine eqv_trans (add_respects (add_respects (add_respects T1 (eqv_trans T2 (hdft _ _)))
    (mul_respects (eqv_refl _) (eqv_trans T3 (hdft _ _))))
    (neg_respects (mul_respects (eqv_refl _) (eqv_trans T4 (hdft _ _))))) ?_
  refine eqv_trans ?_ (eqv_symm (eqv_trans (ofG_add _ _) (add_respects (ofG_add _ _) (eqv_trans (ofG_mul _ _)
    (mul_respects ofG_I (eqv_trans (ofG_eq (sub_eq_add_neg _ _)) (eqv_trans (ofG_add _ _)
      (add_respects (eqv_refl _) (ofG_neg _)))))))))
  exact CE.eqv [ofG (gN D c k l), ofG (gN D c k (mdP (P + 1) (-(l : ℤ)))), ofG (gN D c l k),
      ofG (gN D c l (mdP (P + 1) (-(k : ℤ))))]
    (e1 := .add (.add (.add (.var 0) (.var 1)) (.mul .ci (.var 2))) (.neg (.mul .ci (.var 3))))
    (e2 := .add (.add (.var 0) (.var 1)) (.mul .ci (.add (.var 2) (.neg (.var 3)))))
    (fun v => by cering2) (fun v => by cering2)

/-! ## 4. The finite identity -/

/-- `e^{−log 2 − 2 log N} · 2 N² = 1`. -/
theorem KK_const (P : ℕ) :
    R.Eqv (R.exp (KKq P) * (R.ofQ (mq 2) * (R.ofQ (mq (P + 1)) * R.ofQ (mq (P + 1))))) (R.ofQ 1) := by
  have h1 := R.exp_lnat 1
  have hP := R.exp_lnat P
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_symm h1)
    (R.mul_respects (R.eqv_symm hP) (R.eqv_symm hP)))) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
    (R.eqv_symm (R.exp_add _ _)))) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_add _ _))) ?_
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) ?_
  refine R.eqv_trans (R.exp_respects ?_) R.exp_zero
  exact RE.eqv [R.lnat 1, R.lnat P]
    (e1 := .add (.add (.neg (.var 0)) (.neg (.mul (.const (mq 2)) (.var 1)))) (.add (.var 0) (.add (.var 1) (.var 1))))
    (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
      push_cast; ring

/-- `K_c · i · 2N X = X`. -/
theorem Kc_const (P : ℕ) (X : ℤ) : Eqv (QTh.Kc P * (I * ofZ (2 * ((P + 1 : ℕ) : ℤ) * X))) (ofZ X) := by
  unfold QTh.Kc
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (eqv_trans (ofZ_mul _ _) (mul_respects (ofZ_mul _ _) (eqv_refl _))))) ?_
  refine eqv_trans (CE.eqv [ofR (R.exp (KKq P)), ofR (R.ofQ (mq (P + 1))), ofZ X]
    (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.neg .ci))) (.mul .ci (.mul (.mul (.const (ofInt 2)) (.var 1)) (.var 2))))
    (e2 := .mul (.mul (.var 0) (.mul (.const (mq 2)) (.mul (.var 1) (.var 1)))) (.var 2))
    (fun v => by cering2) (fun v => by cering2)) ?_
  refine eqv_trans (mul_respects (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _)
    (eqv_symm (ofR_mul' _ _))) (eqv_symm (ofR_mul' _ _)))) (eqv_trans (eqv_symm (ofR_mul' _ _))
      (ofR_respects' (KK_const P)))) (eqv_refl _)) ?_
  exact CE.eqv [ofZ X] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
    (fun v => by cering2) (fun v => by cering2)

/-- **The finite identity**: `2 Σ_{k,l<N} κ_{kl} c_{kl}(n) = ε_D K c_K(n)` for every `n`, where
`N = 4p = P + 1 = NQ D`, `κ = kap P (TQ D)` and `c_{kl} = csI p k l`. -/
theorem kap_csI {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) {p P : ℕ}
    (hP : 4 * p = P + 1) (hN : P + 1 = NQ D) (n : ℕ) :
    Eqv (ofZ 2 * esum (fun k => esum (fun l => kap P (TQ D) k l * ofZ (csI p k l n)) (P + 1)) (P + 1))
      (ofZ (epsD D * KD D * cKD D n)) := by
  obtain ⟨c, hc, hdft⟩ := gaussD hD0 hfree
  have hU : ∀ k, k < P + 1 → ∀ l, l < P + 1 → Eqv (ofZ 2 * Uh P (TQ D) k l) (ofG (u2N D c k l)) :=
    fun k hk l hl => Uh_TQ hD0 hfree hdft hN (by omega) (by omega)
  -- the weights through `u2N`
  have sA : Eqv (ofZ 2 * bsum (P + 1) (fun k l => kap P (TQ D) k l * ofZ (csI p k l n)))
      (QTh.Kc P * bsum (P + 1) (fun k l => ofG (u2N D c k l) * ofZ (csI p k l n))) := by
    refine eqv_trans (eqv_symm (bsum_smul _ _ _)) (eqv_trans (bsum_respects fun k hk l hl => ?_) (bsum_smul _ _ _))
    unfold kap
    refine eqv_trans (CE.eqv [ofZ 2, QTh.Kc P, Uh P (TQ D) k l, ofZ (csI p k l n)]
      (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
      (e2 := .mul (.var 1) (.mul (.mul (.var 0) (.var 2)) (.var 3)))
      (fun v => by cering2) (fun v => by cering2)) ?_
    exact mul_respects (eqv_refl _) (mul_respects (hU k hk l hl) (eqv_refl _))
  have sB : Eqv (bsum (P + 1) (fun k l => ofG (u2N D c k l) * ofZ (csI p k l n)))
      (ofG (gIsum (fun k => gIsum (fun l => u2N D c k l * ((csI p k l n : ℤ) : GaussianInt)) (P + 1)) (P + 1))) :=
    eqv_trans (bsum_respects fun k _ l _ => eqv_trans (mul_respects (eqv_refl _) (eqv_symm (ofG_int _)))
      (eqv_symm (ofG_mul _ _))) (bsum_ofG _ _)
  have sC : gIsum (fun k => gIsum (fun l => u2N D c k l * ((csI p k l n : ℤ) : GaussianInt)) (P + 1)) (P + 1) =
      ⟨cUP (NQ D) (fun k l => (u2N D c k l).re) n, cUP (NQ D) (fun k l => (u2N D c k l).im) n⟩ := by
    have hN0 := NQ_pos hD0 hfree
    refine Zsqrtd.ext ?_ ?_
    · simp only [gIsum_re, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero, add_zero]
      simp only [csI, hP, hN]
      exact cUP_ind_lin hN0 _ n
    · simp only [gIsum_im, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero, zero_add]
      simp only [csI, hP, hN]
      exact cUP_ind_lin hN0 _ n
  have sD : (2 * (rD D : GaussianInt) * gI * (epsD D : GaussianInt) * (KD D : GaussianInt) *
      (M0D D : GaussianInt) * (cKD D n : GaussianInt)) =
      gI * (((2 * ((P + 1 : ℕ) : ℤ) * (epsD D * KD D * cKD D n)) : ℤ) : GaussianInt) := by
    rw [hN]; unfold NQ; push_cast; ring
  unfold bsum at sA sB
  refine eqv_trans sA (eqv_trans (mul_respects (eqv_refl _) (eqv_trans sB (ofG_eq (sC.trans
    ((dual_main hD0 hfree hc n).trans sD))))) ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (ofG_mul _ _) (mul_respects ofG_I (ofG_int _)))) ?_
  exact Kc_const P _

end TDLean.Millennium.BSD.QG

/-- info: 'TDLean.Millennium.BSD.QG.dftM_P2D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.dftM_P2D

/-- info: 'TDLean.Millennium.BSD.QG.gN_dft' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.gN_dft

/-- info: 'TDLean.Millennium.BSD.QG.Uh_TQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.Uh_TQ

/-- info: 'TDLean.Millennium.BSD.QG.kap_csI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.kap_csI
