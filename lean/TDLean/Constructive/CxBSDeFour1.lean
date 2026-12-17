/-
  TDLean.Constructive.CxBSDeFour1 -- **the Poisson transformation of the theta lattice sum of the even
  congruent family `E_{2m} : y² = x³ − (2m)²x`** (conductor `64m²`, the `χ₈χ_m`-twist of `32a2`), for a
  general character table `χ` mod an odd `M`, choice-free.

  The Hecke character of `E_{2m}` is `ψ(α) = χ₈(Nα) χ_m(Nα) α` on primary `α = a + bi`; on primary `α`,
  `χ₈(a² + b²) = 1` for `b ≡ 0` and `−1` for `b ≡ 2 (mod 4)`, so the weight is again a mod-4 table:
  * **`P2E`** (primary, sign `(−1)^{b/2}`) and the weight table **`T2GN M χ r s = P2E(r, s) · χ(r² + s²)`** on
    `(ℤ/4M)²`; the dual mod-4 table **`gq2E`** (`±1` for `k ≡ ±1 mod 4`, `l` **even**; for `P41` it is `l` odd)
    and **`Tq2GN M χ`**;
  * `PreC2`, `PimC2`, `ptab2`: the mod-4 transform of `P2E` (`phat41`), and `tabR2`, `tabI2` (all by `decide`);
  * **`That_val2N`**, `symR2N`, `symI2N`, **`fourier2N`**, **`LatG2N_transform`**: the argument of
    `CxBSDnFour1` with `P41`, `gq41` replaced by `P2E`, `gq2E`:
    `LatP M (T2GN M χ) (−u − ℓ) = e^{(3/2)(u−ℓ)} e^{(1/2)(u−ℓ)} · s(M)·8M² · LatP M (Tq2GN M χ) (u − ℓ)`,
    `ℓ = log 4M`, under the same mod-`M` inputs `hR`, `hS`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDnFour1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

open TDLean.Millennium.BSD.CF

/-! ## The mod-4 data of `E_{2m}` -/

/-- `u + vi` primary, with the sign `χ₈(u² + v²) = (−1)^{v/2}`. -/
def P2E (u v : Nat) : Int := if u % 2 = 1 ∧ v % 2 = 0 ∧ (u + v) % 4 = 1 then (if v % 4 = 0 then 1 else -1) else 0

/-- The dual mod-4 table: `±1` for `a ≡ ±1 (mod 4)` and `b` even. -/
def gq2E (a b : Nat) : Int := if b % 2 = 0 then (if a = 1 then 1 else if a = 3 then -1 else 0) else 0

def PreC2 : List (List Int) := [[0, 2, 0, 2], [0, 0, 0, 0], [0, -2, 0, -2], [0, 0, 0, 0]]
def PimC2 : List (List Int) := [[0, 0, 0, 0], [2, 0, 2, 0], [0, 0, 0, 0], [-2, 0, -2, 0]]

theorem ptab2_ok : ∀ a, a < 4 → ∀ b, b < 4 →
    Pre41 P2E a b = gt41 PreC2 a b ∧ Pim41 P2E a b = gt41 PimC2 a b := by decide +kernel

theorem ptab2 (k l : Nat) :
    (Pre41 P2E k l = gt41 PreC2 k l ∧ Pim41 P2E k l = gt41 PimC2 k l) ∧ True := by
  have h := ptab2_ok (k % 4) (Nat.mod_lt _ (by decide)) (l % 4) (Nat.mod_lt _ (by decide))
  have e : ∀ L : List (List Int), gt41 L (k % 4) (l % 4) = gt41 L k l := fun L => by
    unfold gt41; rw [Nat.mod_mod, Nat.mod_mod]
  unfold Pre41 Pim41 at h ⊢
  rw [← sg4_mod41] at h
  rw [e, e] at h
  exact ⟨h, trivial⟩

/-- The mod-4 tables of `E_{2m}`, real part: the `(odd, even)` part vanishes. -/
theorem tabR2 : ∀ x, x < 4 → ∀ y, y < 4 →
    ((gt41 PreC2 x y + -gt41 PreC2 (3 * x) y) + gt41 PreC2 x (3 * y)) + -gt41 PreC2 (3 * x) (3 * y) = 0 := by
  decide

/-- The mod-4 tables of `E_{2m}`, imaginary part: the `(odd, even)` part is `8 s gq2E`. -/
theorem tabI2 : ∀ π, π < 4 → π % 2 = 1 → ∀ a, a < 4 → ∀ b, b < 4 →
    ((gt41 PimC2 ((π * a) % 4) ((π * b) % 4) + -gt41 PimC2 (3 * ((π * a) % 4)) ((π * b) % 4)) +
      gt41 PimC2 ((π * a) % 4) (3 * ((π * b) % 4))) + -gt41 PimC2 (3 * ((π * a) % 4)) (3 * ((π * b) % 4)) =
      8 * (if π = 1 then 1 else -1) * gq2E a b := by
  decide



/-- **The weight table** on `(ℤ/4M)²`. -/
def T2GN (M : Nat) (χ : Nat → Int) (r s : Nat) : Int := P2E (r % 4) (s % 4) * CGN M χ (r % M) (s % M)

/-- **The dual table** on `(ℤ/4M)²`. -/
def Tq2GN (M : Nat) (χ : Nat → Int) (k l : Nat) : Int := gq2E (k % 4) (l % 4) * χ ((k * k + l * l) % M)

/-- `Re T̂(k,l)`. -/
def Thr2N (q : Nat) (χ : Nat → Int) (k l : Nat) : Int :=
  gt41 PreC2 ((q + 1) * k) ((q + 1) * l) * ((q + 1 : Nat) * χ ((k * k + l * l) % (q + 1)))

/-- `Im T̂(k,l)`. -/
def Thi2N (q : Nat) (χ : Nat → Int) (k l : Nat) : Int :=
  gt41 PimC2 ((q + 1) * k) ((q + 1) * l) * ((q + 1 : Nat) * χ ((k * k + l * l) % (q + 1)))

/-- The summand of `T̂(k,l)` in CRT form. -/
theorem summ2N (q : Nat) (χ : Nat → Int) (hq : q % 2 = 0) (k l r s : Nat) :
    Eqv (ofZ (T2GN (q + 1) χ r s) * (eQ (4 * q + 3) (k * r) * eQ (4 * q + 3) (l * s)))
      (fA41 P2E ((q + 1) * k) ((q + 1) * l) (r % 4) (s % 4) * fBN q χ (c4P q * k) (c4P q * l) (r % (q + 1)) (s % (q + 1))) := by
  have e1 := eQ_splitP q hq (k * r)
  have e2 := eQ_splitP q hq (l * s)
  rw [mredP, mredqP] at e1
  rw [mredP, mredqP] at e2
  refine eqv_trans (mul_respects ?_ (mul_respects e1 e2)) (summ_alg41 _ _ _ _ _ _)
  unfold T2GN
  exact ofZ_mul _ _

/-- **`T̂(k,l) = ThrP(k,l) + ThiP(k,l)·i`.** -/
theorem That_val2N (q : Nat) (χ : Nat → Int) (hq : q % 2 = 0)
    (hR : ∀ K L, Eqv (esum (fun v => esum (fun w => fBN q χ K L v w) (q + 1)) (q + 1))
      (ofZ (((q + 1 : Nat) : Int) * χ ((K * K + L * L) % (q + 1)))))
    (hS : ∀ k l, χ (((c4P q * k) * (c4P q * k) + (c4P q * l) * (c4P q * l)) % (q + 1)) =
      χ ((k * k + l * l) % (q + 1))) (k l : Nat) :
    Eqv (esum (fun r => esum (fun s => ofZ (T2GN (q + 1) χ r s) * (eQ (4 * q + 3) (k * r) * eQ (4 * q + 3) (l * s)))
        (4 * q + 4)) (4 * q + 4))
      (ofZ (Thr2N q χ k l) + ofZ (Thi2N q χ k l) * I) := by
  refine eqv_trans (esum_respects' fun r _ => esum_respects' fun s _ => summ2N q χ hq k l r s) ?_
  refine eqv_trans (crt_prodP q hq (fA41 P2E ((q + 1) * k) ((q + 1) * l)) (fBN q χ (c4P q * k) (c4P q * l))) ?_
  refine eqv_trans (mul_respects (phat41 P2E _ _) (hR _ _)) ?_
  rw [hS k l]
  have v := val_alg41 (Pre41 P2E ((q + 1) * k) ((q + 1) * l)) (Pim41 P2E ((q + 1) * k) ((q + 1) * l))
    (((q + 1 : Nat) : Int) * χ ((k * k + l * l) % (q + 1)))
  have t := ptab2 ((q + 1) * k) ((q + 1) * l)
  rw [t.1.1, t.1.2] at v
  rw [t.1.1, t.1.2]
  exact v

/-- The `(odd, even)` part of `ThrP` vanishes. -/
theorem symR2N (q : Nat) (χ : Nat → Int) (k l : Nat) (hk : k < 4 * q + 3 + 1) (hl : l < 4 * q + 3 + 1) :
    ((Thr2N q χ k l + -Thr2N q χ (ngP (4 * q + 3) k) l) + Thr2N q χ k (ngP (4 * q + 3) l)) +
      -Thr2N q χ (ngP (4 * q + 3) k) (ngP (4 * q + 3) l) = ((0 + 0) + 0) + 0 := by
  rw [refl4N PreC2 q χ k l hk hl (Thr2N q χ) (fun _ _ => rfl),
    tabR2 _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)), Int.zero_mul]
  rfl

/-- The `(odd, even)` part of `ThiP` is `2p s(p) TqP`. -/
theorem symI2N (q : Nat) (χ : Nat → Int) (k l : Nat) (hq : q % 2 = 0) (hk : k < 4 * q + 3 + 1) (hl : l < 4 * q + 3 + 1) :
    ((Thi2N q χ k l + -Thi2N q χ (ngP (4 * q + 3) k) l) + Thi2N q χ k (ngP (4 * q + 3) l)) +
      -Thi2N q χ (ngP (4 * q + 3) k) (ngP (4 * q + 3) l) =
    (((2 * (q + 1 : Nat) * sgnP (q + 1)) * Tq2GN (q + 1) χ k l + (2 * (q + 1 : Nat) * sgnP (q + 1)) * Tq2GN (q + 1) χ k l) +
      (2 * (q + 1 : Nat) * sgnP (q + 1)) * Tq2GN (q + 1) χ k l) + (2 * (q + 1 : Nat) * sgnP (q + 1)) * Tq2GN (q + 1) χ k l := by
  rw [refl4N PimC2 q χ k l hk hl (Thi2N q χ) (fun _ _ => rfl), mul_mod4P (q + 1) k, mul_mod4P (q + 1) l,
    tabI2 ((q + 1) % 4) (Nat.mod_lt _ (by decide)) (by omega) (k % 4) (Nat.mod_lt _ (by decide))
      (l % 4) (Nat.mod_lt _ (by decide))]
  unfold Tq2GN sgnP
  by_cases h : (q + 1) % 4 = 1
  · rw [if_pos h]; iring
  · rw [if_neg h]; iring

/-! ## The Fourier transform -/

/-- **The Fourier transform of `TP p`, paired with an odd and an even function on `ℤ/4p`**:
`Σ_{k,l<4p} T̂P(k,l) O_k E_l = 2p s(p) i Σ_{k,l<4p} TqP(k,l) O_k E_l`. -/
theorem fourier2N (q : Nat) (χ : Nat → Int) (hq : q % 2 = 0)
    (hR : ∀ K L, Eqv (esum (fun v => esum (fun w => fBN q χ K L v w) (q + 1)) (q + 1))
      (ofZ (((q + 1 : Nat) : Int) * χ ((K * K + L * L) % (q + 1)))))
    (hS : ∀ k l, χ (((c4P q * k) * (c4P q * k) + (c4P q * l) * (c4P q * l)) % (q + 1)) =
      χ ((k * k + l * l) % (q + 1))) (O E : Nat → Cx)
    (hO0 : Eqv (O 0) (ofR (R.ofQ 0)))
    (hO : ∀ k, 0 < k → k < 4 * q + 3 + 1 → Eqv (O (4 * q + 3 + 1 - k)) (-O k))
    (hE : ∀ l, 0 < l → l < 4 * q + 3 + 1 → Eqv (E (4 * q + 3 + 1 - l)) (E l)) :
    Eqv (esum (fun k => esum (fun l =>
          esum (fun r => esum (fun s => ofZ (T2GN (q + 1) χ r s) * (eQ (4 * q + 3) (k * r) * eQ (4 * q + 3) (l * s)))
            (4 * q + 3 + 1)) (4 * q + 3 + 1) * (O k * E l)) (4 * q + 3 + 1)) (4 * q + 3 + 1))
      ((ofZ (2 * (q + 1 : Nat) * sgnP (q + 1)) * I) *
        esum (fun k => esum (fun l => ofZ (Tq2GN (q + 1) χ k l) * (O k * E l)) (4 * q + 3 + 1)) (4 * q + 3 + 1)) := by
  have hOng : ∀ k, k < 4 * q + 3 + 1 → Eqv (O (ngP (4 * q + 3) k)) (-O k) := fun k hk => by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      rw [ngP_zero]
      exact eqv_trans hO0 (eqv_symm (eqv_trans (neg_respects hO0) negzP))
    · rw [ngP_pos h hk]; exact hO k h hk
  have hEng : ∀ l, l < 4 * q + 3 + 1 → Eqv (E (ngP (4 * q + 3) l)) (E l) := fun l hl => by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; rw [ngP_zero]; exact eqv_refl _
    · rw [ngP_pos h hl]; exact hE l h hl
  refine eqv_trans (esum_respects' fun k _ => esum_respects' fun l _ =>
    eqv_trans (mul_respects (That_val2N q χ hq hR hS k l) (eqv_refl _)) (split_algP _ _ _)) ?_
  refine eqv_trans (esum_respects' fun k _ => eqv_trans (esum_add2 _ _ _)
    (add_respects (eqv_refl _) (eqv_symm (mul_esum' I _ _)))) ?_
  refine eqv_trans (esum_add2 _ _ _) (eqv_trans (add_respects (eqv_refl _) (eqv_symm (mul_esum' I _ _))) ?_)
  have hR := symFourP (4 * q + 3) O E hOng hEng (Thr2N q χ) (fun _ _ => 0) fun k hk l hl => symR2N q χ k l hk hl
  have hI := symFourP (4 * q + 3) O E hOng hEng (Thi2N q χ) (fun k l => (2 * (q + 1 : Nat) * sgnP (q + 1)) * Tq2GN (q + 1) χ k l)
    fun k hk l hl => symI2N q χ k l hq hk hl
  have hZ : Eqv (SsumP (4 * q + 3) O E (fun _ _ => 0)) (ofR (R.ofQ 0)) :=
    esum_zeroN _ fun k _ => esum_zeroN _ fun l _ => ofZ_zero_mul _
  have h34 : Eqv (SsumP (4 * q + 3) O E (fun k l => (2 * (q + 1 : Nat) * sgnP (q + 1)) * Tq2GN (q + 1) χ k l))
      (ofZ (2 * (q + 1 : Nat) * sgnP (q + 1)) *
        esum (fun k => esum (fun l => ofZ (Tq2GN (q + 1) χ k l) * (O k * E l)) (4 * q + 3 + 1)) (4 * q + 3 + 1)) :=
    eqv_symm (eqv_trans (mul_esum' _ _ _) (esum_respects' fun k _ => eqv_trans (mul_esum' _ _ _)
      (esum_respects' fun l _ => eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects (eqv_symm (ofZ_mul _ _))
        (eqv_refl _)))))
  exact eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans hI h34)))
    (fin_algP _ _ _ (eqv_trans hR hZ))

/-- **The Poisson transformation of the lattice sum of `E_p`**, for every odd prime `p`:
  `LatP p (TP p) (−u − ℓ) = e^{(3/2)(u−ℓ)} e^{(1/2)(u−ℓ)} · s(p)·8p² · LatP p (TqP p) (u − ℓ)`, `ℓ = log 4p`. -/
theorem LatG2N_transform (q : Nat) (χ : Nat → Int) (hq : q % 2 = 0)
    (hR : ∀ K L, Eqv (esum (fun v => esum (fun w => fBN q χ K L v w) (q + 1)) (q + 1))
      (ofZ (((q + 1 : Nat) : Int) * χ ((K * K + L * L) % (q + 1)))))
    (hS : ∀ k l, χ (((c4P q * k) * (c4P q * k) + (c4P q * l) * (c4P q * l)) % (q + 1)) =
      χ ((k * k + l * l) % (q + 1))) (u : R) :
    Eqv (LatP (q + 1) (T2GN (q + 1) χ) (-u + -R.lnat (4 * (q + 1) - 1)))
      ((ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat (4 * (q + 1) - 1)))) *
        ofR (R.exp (R.ofQ (invSucc 1) * (u + -R.lnat (4 * (q + 1) - 1))))) *
          ofZ (sgnP (q + 1) * (8 * ((q + 1 : Nat) : Int) * ((q + 1 : Nat) : Int))) *
          LatP (q + 1) (Tq2GN (q + 1) χ) (u + -R.lnat (4 * (q + 1) - 1))) := by
  unfold LatP
  rw [show 4 * (q + 1) - 1 = 4 * q + 3 by omega, show 4 * (q + 1) = 4 * q + 3 + 1 by omega]
  have tO : ∀ r, r < 4 * q + 3 + 1 → Eqv (Ocl41 (4 * q + 3) r (-u + -R.lnat (4 * q + 3)))
      (ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat (4 * q + 3)))) * (ofR (R.ofQ (mq (4 * q + 3 + 1))) *
        -(I * esum (fun k => eQ (4 * q + 3) (k * r) * Ocl41 (4 * q + 3) k (u + -R.lnat (4 * q + 3))) (4 * q + 3 + 1)))) :=
    fun r hr => Ocl41_transform (4 * q + 3) r hr u
  have tE : ∀ s, s < 4 * q + 3 + 1 → Eqv (Ecl41 (4 * q + 3) s (-u + -R.lnat (4 * q + 3)))
      (ofR (R.exp (R.ofQ (invSucc 1) * (u + -R.lnat (4 * q + 3)))) *
        esum (fun l => eQ (4 * q + 3) (l * s) * Ecl41 (4 * q + 3) l (u + -R.lnat (4 * q + 3))) (4 * q + 3 + 1)) :=
    fun s hs => Ecl41_transform (4 * q + 3) s hs u
  have hA := ftAP (4 * q + 3) (fun r s => ofZ (T2GN (q + 1) χ r s)) (fun r => Ocl41 (4 * q + 3) r (-u + -R.lnat (4 * q + 3)))
    (fun s => Ecl41 (4 * q + 3) s (-u + -R.lnat (4 * q + 3))) (fun k => Ocl41 (4 * q + 3) k (u + -R.lnat (4 * q + 3)))
    (fun l => Ecl41 (4 * q + 3) l (u + -R.lnat (4 * q + 3))) _ _ tO tE
  have F := fourier2N q χ hq hR hS (fun k => Ocl41 (4 * q + 3) k (u + -R.lnat (4 * q + 3)))
    (fun l => Ecl41 (4 * q + 3) l (u + -R.lnat (4 * q + 3)))
    (Ocl_zeroP _ _) (fun k h0 hk => Ocl_reflP _ k h0 hk _) (fun l h0 hl => Ecl_reflP _ l h0 hl _)
  have C := ft_constP q (sgnP (q + 1))
    (ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat (4 * q + 3)))))
    (ofR (R.exp (R.ofQ (invSucc 1) * (u + -R.lnat (4 * q + 3)))))
    (esum (fun k => esum (fun l => ofZ (Tq2GN (q + 1) χ k l) * (Ocl41 (4 * q + 3) k (u + -R.lnat (4 * q + 3)) *
      Ecl41 (4 * q + 3) l (u + -R.lnat (4 * q + 3)))) (4 * q + 3 + 1)) (4 * q + 3 + 1))
  exact eqv_trans hA (eqv_trans (mul_respects (eqv_refl _) F) C)

end Cx

end TDLean.Constructive
