/-
  TDLean.Constructive.CxBSDnFour1 -- **the Poisson transformation of the theta lattice sum for a general
  character table mod `M`**, generalising `CxBSDpFour4`/`CxBSDpFour5`/`CxBSDpFt` from the Legendre symbol mod a
  prime to any `χ : ℕ → ℤ` on residues mod an odd `M = q + 1`, choice-free.

  * `CGN M χ v w = χ((v² + w²) mod M)`, the weight table **`TGN M χ`** on `(ℤ/4M)²` and the dual table
    **`TqGN M χ`** (for a prime, `TP p = TGN p (chiP p)` and `TqP p = TqGN p (chiP p)` by `rfl`);
  * the mod-`M` input is an explicit hypothesis `hR`: the transform of `χ(v² + w²)` mod `M` is `M·χ(K² + L²)`;
    and `hS`: `χ` is invariant under scaling `(k, l)` by `c4P q = 4⁻¹ mod M`;
  * **`That_valN`**, `symRN`, `symIN`, **`fourierN`**: the Fourier identity of the weight table, with the sign
    `sgnP M` (from `M mod 4`);
  * **`LatGN_transform`**: `LatP M (TGN M χ) (−u − ℓ) = e^{(3/2)(u−ℓ)} e^{(1/2)(u−ℓ)} · s(M)·8M² ·
    LatP M (TqGN M χ) (u − ℓ)`, `ℓ = log 4M`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDpFt
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

open TDLean.Millennium.BSD.CF

/-- `χ((v² + w²) mod M)`. -/
def CGN (M : Nat) (χ : Nat → Int) (v w : Nat) : Int := χ ((v * v + w * w) % M)

/-- **The weight table** on `(ℤ/4M)²`. -/
def TGN (M : Nat) (χ : Nat → Int) (r s : Nat) : Int := P41 (r % 4) (s % 4) * CGN M χ (r % M) (s % M)

/-- **The dual table** on `(ℤ/4M)²`. -/
def TqGN (M : Nat) (χ : Nat → Int) (k l : Nat) : Int := gq41 (k % 4) (l % 4) * χ ((k * k + l * l) % M)

theorem TP_eq_TGN (p : Nat) : TP p = TGN p (chiP p) := rfl

theorem TqP_eq_TqGN (p : Nat) : TqP p = TqGN p (chiP p) := rfl

/-- `Re T̂(k,l)`. -/
def ThrN (q : Nat) (χ : Nat → Int) (k l : Nat) : Int :=
  gt41 PreA41 ((q + 1) * k) ((q + 1) * l) * ((q + 1 : Nat) * χ ((k * k + l * l) % (q + 1)))

/-- `Im T̂(k,l)`. -/
def ThiN (q : Nat) (χ : Nat → Int) (k l : Nat) : Int :=
  gt41 PimA41 ((q + 1) * k) ((q + 1) * l) * ((q + 1 : Nat) * χ ((k * k + l * l) % (q + 1)))

/-- The mod-`p` factor of the summand. -/
abbrev fBN (q : Nat) (χ : Nat → Int) (K L v v' : Nat) : Cx :=
  ofZ (CGN (q + 1) χ v v') * (eQ q ((K * v) % (q + 1)) * eQ q ((L * v') % (q + 1)))

/-- The summand of `T̂(k,l)` in CRT form. -/
theorem summN (q : Nat) (χ : Nat → Int) (hq : q % 2 = 0) (k l r s : Nat) :
    Eqv (ofZ (TGN (q + 1) χ r s) * (eQ (4 * q + 3) (k * r) * eQ (4 * q + 3) (l * s)))
      (fA41 P41 ((q + 1) * k) ((q + 1) * l) (r % 4) (s % 4) * fBN q χ (c4P q * k) (c4P q * l) (r % (q + 1)) (s % (q + 1))) := by
  have e1 := eQ_splitP q hq (k * r)
  have e2 := eQ_splitP q hq (l * s)
  rw [mredP, mredqP] at e1
  rw [mredP, mredqP] at e2
  refine eqv_trans (mul_respects ?_ (mul_respects e1 e2)) (summ_alg41 _ _ _ _ _ _)
  unfold TGN
  exact ofZ_mul _ _

/-- **`T̂(k,l) = ThrP(k,l) + ThiP(k,l)·i`.** -/
theorem That_valN (q : Nat) (χ : Nat → Int) (hq : q % 2 = 0)
    (hR : ∀ K L, Eqv (esum (fun v => esum (fun w => fBN q χ K L v w) (q + 1)) (q + 1))
      (ofZ (((q + 1 : Nat) : Int) * χ ((K * K + L * L) % (q + 1)))))
    (hS : ∀ k l, χ (((c4P q * k) * (c4P q * k) + (c4P q * l) * (c4P q * l)) % (q + 1)) =
      χ ((k * k + l * l) % (q + 1))) (k l : Nat) :
    Eqv (esum (fun r => esum (fun s => ofZ (TGN (q + 1) χ r s) * (eQ (4 * q + 3) (k * r) * eQ (4 * q + 3) (l * s)))
        (4 * q + 4)) (4 * q + 4))
      (ofZ (ThrN q χ k l) + ofZ (ThiN q χ k l) * I) := by
  refine eqv_trans (esum_respects' fun r _ => esum_respects' fun s _ => summN q χ hq k l r s) ?_
  refine eqv_trans (crt_prodP q hq (fA41 P41 ((q + 1) * k) ((q + 1) * l)) (fBN q χ (c4P q * k) (c4P q * l))) ?_
  refine eqv_trans (mul_respects (phat41 P41 _ _) (hR _ _)) ?_
  rw [hS k l]
  have v := val_alg41 (Pre41 P41 ((q + 1) * k) ((q + 1) * l)) (Pim41 P41 ((q + 1) * k) ((q + 1) * l))
    (((q + 1 : Nat) : Int) * χ ((k * k + l * l) % (q + 1)))
  have t := ptab41 ((q + 1) * k) ((q + 1) * l)
  rw [t.1.1, t.1.2] at v
  rw [t.1.1, t.1.2]
  exact v

/-- The four reflected values of a `ThrP`/`ThiP`-type table. -/
theorem refl4N (L : List (List Int)) (q : Nat) (χ : Nat → Int) (k l : Nat) (hk : k < 4 * q + 3 + 1) (hl : l < 4 * q + 3 + 1)
    (F : Nat → Nat → Int)
    (hF : ∀ k l, F k l = gt41 L ((q + 1) * k) ((q + 1) * l) * ((q + 1 : Nat) * χ ((k * k + l * l) % (q + 1)))) :
    ((F k l + -F (ngP (4 * q + 3) k) l) + F k (ngP (4 * q + 3) l)) + -F (ngP (4 * q + 3) k) (ngP (4 * q + 3) l) =
      (((gt41 L (((q + 1) * k) % 4) (((q + 1) * l) % 4) + -gt41 L (3 * (((q + 1) * k) % 4)) (((q + 1) * l) % 4)) +
        gt41 L (((q + 1) * k) % 4) (3 * (((q + 1) * l) % 4))) +
          -gt41 L (3 * (((q + 1) * k) % 4)) (3 * (((q + 1) * l) % 4))) *
        ((q + 1 : Nat) * χ ((k * k + l * l) % (q + 1))) := by
  have c1 : χ ((ngP (4 * q + 3) k * ngP (4 * q + 3) k + l * l) % (q + 1)) =
      χ ((k * k + l * l) % (q + 1)) := by rw [ng_sqP q k l hk]
  have c2 : χ ((k * k + ngP (4 * q + 3) l * ngP (4 * q + 3) l) % (q + 1)) =
      χ ((k * k + l * l) % (q + 1)) := by
    rw [Nat.add_comm (k * k), ng_sqP q l k hl, Nat.add_comm (l * l)]
  have c3 : χ ((ngP (4 * q + 3) k * ngP (4 * q + 3) k + ngP (4 * q + 3) l * ngP (4 * q + 3) l) % (q + 1)) =
      χ ((k * k + l * l) % (q + 1)) := by
    rw [ng_sqP q k _ hk]; exact c2
  have m0 : ∀ a, a % 4 = (a % 4) % 4 := fun a => (Nat.mod_mod a 4).symm
  rw [hF, hF, hF, hF, c1, c2, c3,
    gt41_congrP L (m0 ((q + 1) * k)) (m0 ((q + 1) * l)),
    gt41_congrP L (a' := 3 * (((q + 1) * k) % 4)) (ng_fourP q k hk) (m0 ((q + 1) * l)),
    gt41_congrP L (b' := 3 * (((q + 1) * l) % 4)) (m0 ((q + 1) * k)) (ng_fourP q l hl),
    gt41_congrP L (a' := 3 * (((q + 1) * k) % 4)) (b' := 3 * (((q + 1) * l) % 4)) (ng_fourP q k hk) (ng_fourP q l hl)]
  iring

/-- The `(odd, even)` part of `ThrP` vanishes. -/
theorem symRN (q : Nat) (χ : Nat → Int) (k l : Nat) (hk : k < 4 * q + 3 + 1) (hl : l < 4 * q + 3 + 1) :
    ((ThrN q χ k l + -ThrN q χ (ngP (4 * q + 3) k) l) + ThrN q χ k (ngP (4 * q + 3) l)) +
      -ThrN q χ (ngP (4 * q + 3) k) (ngP (4 * q + 3) l) = ((0 + 0) + 0) + 0 := by
  rw [refl4N PreA41 q χ k l hk hl (ThrN q χ) (fun _ _ => rfl),
    tabRP _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)), Int.zero_mul]
  rfl

/-- The `(odd, even)` part of `ThiP` is `2p s(p) TqP`. -/
theorem symIN (q : Nat) (χ : Nat → Int) (k l : Nat) (hq : q % 2 = 0) (hk : k < 4 * q + 3 + 1) (hl : l < 4 * q + 3 + 1) :
    ((ThiN q χ k l + -ThiN q χ (ngP (4 * q + 3) k) l) + ThiN q χ k (ngP (4 * q + 3) l)) +
      -ThiN q χ (ngP (4 * q + 3) k) (ngP (4 * q + 3) l) =
    (((2 * (q + 1 : Nat) * sgnP (q + 1)) * TqGN (q + 1) χ k l + (2 * (q + 1 : Nat) * sgnP (q + 1)) * TqGN (q + 1) χ k l) +
      (2 * (q + 1 : Nat) * sgnP (q + 1)) * TqGN (q + 1) χ k l) + (2 * (q + 1 : Nat) * sgnP (q + 1)) * TqGN (q + 1) χ k l := by
  rw [refl4N PimA41 q χ k l hk hl (ThiN q χ) (fun _ _ => rfl), mul_mod4P (q + 1) k, mul_mod4P (q + 1) l,
    tabIP ((q + 1) % 4) (Nat.mod_lt _ (by decide)) (by omega) (k % 4) (Nat.mod_lt _ (by decide))
      (l % 4) (Nat.mod_lt _ (by decide))]
  unfold TqGN sgnP
  by_cases h : (q + 1) % 4 = 1
  · rw [if_pos h]; iring
  · rw [if_neg h]; iring

/-! ## The Fourier transform -/

/-- **The Fourier transform of `TP p`, paired with an odd and an even function on `ℤ/4p`**:
`Σ_{k,l<4p} T̂P(k,l) O_k E_l = 2p s(p) i Σ_{k,l<4p} TqP(k,l) O_k E_l`. -/
theorem fourierN (q : Nat) (χ : Nat → Int) (hq : q % 2 = 0)
    (hR : ∀ K L, Eqv (esum (fun v => esum (fun w => fBN q χ K L v w) (q + 1)) (q + 1))
      (ofZ (((q + 1 : Nat) : Int) * χ ((K * K + L * L) % (q + 1)))))
    (hS : ∀ k l, χ (((c4P q * k) * (c4P q * k) + (c4P q * l) * (c4P q * l)) % (q + 1)) =
      χ ((k * k + l * l) % (q + 1))) (O E : Nat → Cx)
    (hO0 : Eqv (O 0) (ofR (R.ofQ 0)))
    (hO : ∀ k, 0 < k → k < 4 * q + 3 + 1 → Eqv (O (4 * q + 3 + 1 - k)) (-O k))
    (hE : ∀ l, 0 < l → l < 4 * q + 3 + 1 → Eqv (E (4 * q + 3 + 1 - l)) (E l)) :
    Eqv (esum (fun k => esum (fun l =>
          esum (fun r => esum (fun s => ofZ (TGN (q + 1) χ r s) * (eQ (4 * q + 3) (k * r) * eQ (4 * q + 3) (l * s)))
            (4 * q + 3 + 1)) (4 * q + 3 + 1) * (O k * E l)) (4 * q + 3 + 1)) (4 * q + 3 + 1))
      ((ofZ (2 * (q + 1 : Nat) * sgnP (q + 1)) * I) *
        esum (fun k => esum (fun l => ofZ (TqGN (q + 1) χ k l) * (O k * E l)) (4 * q + 3 + 1)) (4 * q + 3 + 1)) := by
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
    eqv_trans (mul_respects (That_valN q χ hq hR hS k l) (eqv_refl _)) (split_algP _ _ _)) ?_
  refine eqv_trans (esum_respects' fun k _ => eqv_trans (esum_add2 _ _ _)
    (add_respects (eqv_refl _) (eqv_symm (mul_esum' I _ _)))) ?_
  refine eqv_trans (esum_add2 _ _ _) (eqv_trans (add_respects (eqv_refl _) (eqv_symm (mul_esum' I _ _))) ?_)
  have hR := symFourP (4 * q + 3) O E hOng hEng (ThrN q χ) (fun _ _ => 0) fun k hk l hl => symRN q χ k l hk hl
  have hI := symFourP (4 * q + 3) O E hOng hEng (ThiN q χ) (fun k l => (2 * (q + 1 : Nat) * sgnP (q + 1)) * TqGN (q + 1) χ k l)
    fun k hk l hl => symIN q χ k l hq hk hl
  have hZ : Eqv (SsumP (4 * q + 3) O E (fun _ _ => 0)) (ofR (R.ofQ 0)) :=
    esum_zeroN _ fun k _ => esum_zeroN _ fun l _ => ofZ_zero_mul _
  have h34 : Eqv (SsumP (4 * q + 3) O E (fun k l => (2 * (q + 1 : Nat) * sgnP (q + 1)) * TqGN (q + 1) χ k l))
      (ofZ (2 * (q + 1 : Nat) * sgnP (q + 1)) *
        esum (fun k => esum (fun l => ofZ (TqGN (q + 1) χ k l) * (O k * E l)) (4 * q + 3 + 1)) (4 * q + 3 + 1)) :=
    eqv_symm (eqv_trans (mul_esum' _ _ _) (esum_respects' fun k _ => eqv_trans (mul_esum' _ _ _)
      (esum_respects' fun l _ => eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects (eqv_symm (ofZ_mul _ _))
        (eqv_refl _)))))
  exact eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans hI h34)))
    (fin_algP _ _ _ (eqv_trans hR hZ))

/-- **The Poisson transformation of the lattice sum of `E_p`**, for every odd prime `p`:
  `LatP p (TP p) (−u − ℓ) = e^{(3/2)(u−ℓ)} e^{(1/2)(u−ℓ)} · s(p)·8p² · LatP p (TqP p) (u − ℓ)`, `ℓ = log 4p`. -/
theorem LatGN_transform (q : Nat) (χ : Nat → Int) (hq : q % 2 = 0)
    (hR : ∀ K L, Eqv (esum (fun v => esum (fun w => fBN q χ K L v w) (q + 1)) (q + 1))
      (ofZ (((q + 1 : Nat) : Int) * χ ((K * K + L * L) % (q + 1)))))
    (hS : ∀ k l, χ (((c4P q * k) * (c4P q * k) + (c4P q * l) * (c4P q * l)) % (q + 1)) =
      χ ((k * k + l * l) % (q + 1))) (u : R) :
    Eqv (LatP (q + 1) (TGN (q + 1) χ) (-u + -R.lnat (4 * (q + 1) - 1)))
      ((ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat (4 * (q + 1) - 1)))) *
        ofR (R.exp (R.ofQ (invSucc 1) * (u + -R.lnat (4 * (q + 1) - 1))))) *
          ofZ (sgnP (q + 1) * (8 * ((q + 1 : Nat) : Int) * ((q + 1 : Nat) : Int))) *
          LatP (q + 1) (TqGN (q + 1) χ) (u + -R.lnat (4 * (q + 1) - 1))) := by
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
  have hA := ftAP (4 * q + 3) (fun r s => ofZ (TGN (q + 1) χ r s)) (fun r => Ocl41 (4 * q + 3) r (-u + -R.lnat (4 * q + 3)))
    (fun s => Ecl41 (4 * q + 3) s (-u + -R.lnat (4 * q + 3))) (fun k => Ocl41 (4 * q + 3) k (u + -R.lnat (4 * q + 3)))
    (fun l => Ecl41 (4 * q + 3) l (u + -R.lnat (4 * q + 3))) _ _ tO tE
  have F := fourierN q χ hq hR hS (fun k => Ocl41 (4 * q + 3) k (u + -R.lnat (4 * q + 3)))
    (fun l => Ecl41 (4 * q + 3) l (u + -R.lnat (4 * q + 3)))
    (Ocl_zeroP _ _) (fun k h0 hk => Ocl_reflP _ k h0 hk _) (fun l h0 hl => Ecl_reflP _ l h0 hl _)
  have C := ft_constP q (sgnP (q + 1))
    (ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat (4 * q + 3)))))
    (ofR (R.exp (R.ofQ (invSucc 1) * (u + -R.lnat (4 * q + 3)))))
    (esum (fun k => esum (fun l => ofZ (TqGN (q + 1) χ k l) * (Ocl41 (4 * q + 3) k (u + -R.lnat (4 * q + 3)) *
      Ecl41 (4 * q + 3) l (u + -R.lnat (4 * q + 3)))) (4 * q + 3 + 1)) (4 * q + 3 + 1))
  exact eqv_trans hA (eqv_trans (mul_respects (eqv_refl _) F) C)

end Cx

end TDLean.Constructive
