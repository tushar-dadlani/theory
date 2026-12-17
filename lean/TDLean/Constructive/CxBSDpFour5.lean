/-
  TDLean.Constructive.CxBSDpFour5 -- **BSD for `E_p : y² = x³ − p²x`: the Fourier transform of the weight table,
  paired with an odd and an even function on `ℤ/4p`, uniform in the odd prime `p`** (`Cx.fourierP`), choice-free.

  With the sign **`Cx.sgnP p = 1` for `p ≡ 1`, `−1` for `p ≡ 3 (mod 4)`** (`sgnP p * sgnP p = 1`, `Cx.sgnP_sq`):
  for `O` odd and `E` even on `ℤ/4p`,
    **`Σ_{k,l<4p} T̂P(k,l) O_k E_l = 2p·s(p)·i · Σ_{k,l<4p} TqP(k,l) O_k E_l`**.
  * `T̂P = ThrP + ThiP·i` (`Cx.That_valP`);
  * the `(odd, even)` parts: `ThrP^sym = 0`, `ThiP^sym = 2p s(p) TqP` (`Cx.symRP`, `Cx.symIP`): `k ↦ −k mod 4p` fixes
    `χ_p(k² + l²)` and negates `pk mod 4`, and the mod-4 tables are checked by `decide` over `p mod 4 ∈ {1, 3}`
    (the frequency of the mod-4 factor is `pk`, so for `p ≡ 3` the transform is conjugated: the sign `s(p)`);
  * symmetrisation on `ℤ/N` for any `N` (`Cx.symFourP`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDpFour4
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

open TDLean.Millennium.BSD.CF
open TDLean.Factor.EuclidLoop (IsPrime)

/-- **The sign** `s(p) = 1` for `p ≡ 1 (mod 4)`, `−1` otherwise. -/
def sgnP (p : Nat) : Int := if p % 4 = 1 then 1 else -1

/-- `s(p)² = 1`. -/
theorem sgnP_sq (p : Nat) : sgnP p * sgnP p = 1 := by
  unfold sgnP
  by_cases h : p % 4 = 1
  · rw [if_pos h]; rfl
  · rw [if_neg h]; rfl

/-! ## Symmetrisation on `ℤ/N`, `N = M + 1` -/

/-- `−k mod N`. -/
def ngP (M k : Nat) : Nat := (M + 1 - k) % (M + 1)

theorem ngP_zero (M : Nat) : ngP M 0 = 0 := by unfold ngP; rw [Nat.sub_zero, Nat.mod_self]

theorem ngP_pos {M k : Nat} (h0 : 0 < k) (hk : k < M + 1) : ngP M k = M + 1 - k := by
  unfold ngP; exact Nat.mod_eq_of_lt (by omega)

theorem esum_ngP (M : Nat) (f : Nat → Cx) : Eqv (esum f (M + 1)) (esum (fun k => f (ngP M k)) (M + 1)) := by
  refine eqv_trans (esum_shift1 f M) (eqv_trans (add_respects (eqv_refl _) (esum_rev M (fun i => f (i + 1)))) ?_)
  refine eqv_symm (eqv_trans (esum_shift1 _ M) (add_respects ?_ (esum_respects' fun i hi => ?_)))
  · show Eqv (f (ngP M 0)) _; rw [ngP_zero]; exact eqv_refl _
  · show Eqv (f (ngP M (i + 1))) (f (M - 1 - i + 1))
    rw [ngP_pos (by omega) (by omega), show M + 1 - (i + 1) = M - 1 - i + 1 by omega]
    exact eqv_refl _

section
variable (M : Nat) (O E : Nat → Cx)

/-- `Σ_{k,l<N} A(k,l) O_k E_l`. -/
def SsumP (A : Nat → Nat → Int) : Cx := esum (fun k => esum (fun l => ofZ (A k l) * (O k * E l)) (M + 1)) (M + 1)

theorem Ssum_respP {A B : Nat → Nat → Int} (h : ∀ k, k < M + 1 → ∀ l, l < M + 1 → A k l = B k l) :
    Eqv (SsumP M O E A) (SsumP M O E B) :=
  esum_respects' fun k hk => esum_respects' fun l hl => by rw [h k hk l hl]; exact eqv_refl _

theorem Ssum_addP (A B : Nat → Nat → Int) :
    Eqv (SsumP M O E A + SsumP M O E B) (SsumP M O E (fun k l => A k l + B k l)) :=
  eqv_symm (eqv_trans (esum_respects' fun k _ => esum_ofZ_add (A k) (B k) (fun l => O k * E l) (M + 1))
    (esum_add2 _ _ (M + 1)))

theorem Ssum_oddP (hO : ∀ k, k < M + 1 → Eqv (O (ngP M k)) (-O k)) (A : Nat → Nat → Int) :
    Eqv (SsumP M O E A) (SsumP M O E (fun k l => -A (ngP M k) l)) :=
  eqv_trans (esum_ngP M _) (esum_respects' fun k hk => esum_respects' fun l _ =>
    eqv_trans (neg_alg41 _ _ _ _ (hO k hk)) (mul_respects (eqv_symm (ofZ_negE _)) (eqv_refl _)))

theorem Ssum_evenP (hE : ∀ l, l < M + 1 → Eqv (E (ngP M l)) (E l)) (A : Nat → Nat → Int) :
    Eqv (SsumP M O E A) (SsumP M O E (fun k l => A k (ngP M l))) :=
  esum_respects' fun k _ => eqv_trans (esum_ngP M _) (esum_respects' fun l hl =>
    mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (hE l hl)))

/-- **Symmetrisation**: for `O` odd and `E` even mod `N`, `Σ A O E = Σ B O E` when the `(odd, even)` part of `A`
is `B`. -/
theorem symFourP (hO : ∀ k, k < M + 1 → Eqv (O (ngP M k)) (-O k)) (hE : ∀ l, l < M + 1 → Eqv (E (ngP M l)) (E l))
    (A B : Nat → Nat → Int)
    (h : ∀ k, k < M + 1 → ∀ l, l < M + 1 →
      ((A k l + -A (ngP M k) l) + A k (ngP M l)) + -A (ngP M k) (ngP M l) = ((B k l + B k l) + B k l) + B k l) :
    Eqv (SsumP M O E A) (SsumP M O E B) := by
  refine quarter_alg41 _ _ ?_
  have h1 := Ssum_oddP M O E hO A
  have h2 := Ssum_evenP M O E hE A
  have h3 := eqv_trans h1 (Ssum_evenP M O E hE (fun k l => -A (ngP M k) l))
  refine eqv_trans (add_respects (add_respects (add_respects (eqv_refl _) h1) h2) h3) ?_
  refine eqv_trans (add_respects (add_respects (Ssum_addP M O E _ _) (eqv_refl _)) (eqv_refl _)) ?_
  refine eqv_trans (add_respects (Ssum_addP M O E _ _) (eqv_refl _)) ?_
  refine eqv_trans (Ssum_addP M O E _ _) ?_
  refine eqv_trans (Ssum_respP M O E h) ?_
  refine eqv_symm (eqv_trans (add_respects (add_respects (Ssum_addP M O E _ _) (eqv_refl _)) (eqv_refl _)) ?_)
  exact eqv_trans (add_respects (Ssum_addP M O E _ _) (eqv_refl _)) (Ssum_addP M O E _ _)

end

/-! ## The reflection `k ↦ −k mod 4p` -/

theorem nat_mod_eq_of_dvdP {x y m : Nat} (h : (m : Int) ∣ (x : Int) - y) : x % m = y % m :=
  Int.ofNat.inj ((natmod_castP x m).trans ((Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd h)).trans (natmod_castP y m).symm))

/-- `χ_p((−k)² + l²) = χ_p(k² + l²)`. -/
theorem ng_sqP (q k l : Nat) (hk : k < 4 * q + 3 + 1) :
    (ngP (4 * q + 3) k * ngP (4 * q + 3) k + l * l) % (q + 1) = (k * k + l * l) % (q + 1) := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; rw [ngP_zero]
  · rw [ngP_pos h hk]
    apply nat_mod_eq_of_dvdP
    have e : ((4 * q + 3 + 1 - k : Nat) : Int) = 4 * ((q : Int) + 1) - k := by omega
    push_cast
    rw [e]
    exact ⟨16 * ((q : Int) + 1) - 8 * k, by iring⟩

/-- `p·(−k) ≡ 3·(pk) (mod 4)`. -/
theorem ng_fourP (q k : Nat) (hk : k < 4 * q + 3 + 1) :
    ((q + 1) * ngP (4 * q + 3) k) % 4 = (3 * (((q + 1) * k) % 4)) % 4 := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; rw [ngP_zero]; simp only [Nat.mul_zero, Nat.zero_mod]
  · rw [ngP_pos h hk]
    apply nat_mod_eq_of_dvdP
    have e : ((4 * q + 3 + 1 - k : Nat) : Int) = 4 * ((q : Int) + 1) - k := by omega
    have hm := Nat.div_add_mod ((q + 1) * k) 4
    generalize ((q + 1) * k) / 4 = t at hm
    generalize ((q + 1) * k) % 4 = r at hm ⊢
    have hm' := congrArg (fun x : Nat => (x : Int)) hm
    push_cast at hm' ⊢
    rw [e]
    exact ⟨((q : Int) + 1) * ((q : Int) + 1) - ((q : Int) + 1) * k + 3 * t, by ilinear_combination (-3 : Int) * hm'⟩

theorem gt41_congrP (L : List (List Int)) {a a' b b' : Nat} (ha : a % 4 = a' % 4) (hb : b % 4 = b' % 4) :
    gt41 L a b = gt41 L a' b' := by
  unfold gt41; rw [ha, hb]

theorem mul_mod4P (p k : Nat) : (p * k) % 4 = ((p % 4) * (k % 4)) % 4 := Nat.mul_mod _ _ _

/-- The mod-4 tables, real part: the `(odd, even)` part vanishes. -/
theorem tabRP : ∀ x, x < 4 → ∀ y, y < 4 →
    ((gt41 PreA41 x y + -gt41 PreA41 (3 * x) y) + gt41 PreA41 x (3 * y)) + -gt41 PreA41 (3 * x) (3 * y) = 0 := by
  decide

/-- The mod-4 tables, imaginary part: the `(odd, even)` part is `8 s(p) gq41`. -/
theorem tabIP : ∀ π, π < 4 → π % 2 = 1 → ∀ a, a < 4 → ∀ b, b < 4 →
    ((gt41 PimA41 ((π * a) % 4) ((π * b) % 4) + -gt41 PimA41 (3 * ((π * a) % 4)) ((π * b) % 4)) +
      gt41 PimA41 ((π * a) % 4) (3 * ((π * b) % 4))) + -gt41 PimA41 (3 * ((π * a) % 4)) (3 * ((π * b) % 4)) =
      8 * (if π = 1 then 1 else -1) * gq41 a b := by
  decide

/-- The four reflected values of a `ThrP`/`ThiP`-type table. -/
theorem refl4P (L : List (List Int)) (q k l : Nat) (hk : k < 4 * q + 3 + 1) (hl : l < 4 * q + 3 + 1)
    (F : Nat → Nat → Int)
    (hF : ∀ k l, F k l = gt41 L ((q + 1) * k) ((q + 1) * l) * ((q + 1 : Nat) * chiP (q + 1) ((k * k + l * l) % (q + 1)))) :
    ((F k l + -F (ngP (4 * q + 3) k) l) + F k (ngP (4 * q + 3) l)) + -F (ngP (4 * q + 3) k) (ngP (4 * q + 3) l) =
      (((gt41 L (((q + 1) * k) % 4) (((q + 1) * l) % 4) + -gt41 L (3 * (((q + 1) * k) % 4)) (((q + 1) * l) % 4)) +
        gt41 L (((q + 1) * k) % 4) (3 * (((q + 1) * l) % 4))) +
          -gt41 L (3 * (((q + 1) * k) % 4)) (3 * (((q + 1) * l) % 4))) *
        ((q + 1 : Nat) * chiP (q + 1) ((k * k + l * l) % (q + 1))) := by
  have c1 : chiP (q + 1) ((ngP (4 * q + 3) k * ngP (4 * q + 3) k + l * l) % (q + 1)) =
      chiP (q + 1) ((k * k + l * l) % (q + 1)) := by rw [ng_sqP q k l hk]
  have c2 : chiP (q + 1) ((k * k + ngP (4 * q + 3) l * ngP (4 * q + 3) l) % (q + 1)) =
      chiP (q + 1) ((k * k + l * l) % (q + 1)) := by
    rw [Nat.add_comm (k * k), ng_sqP q l k hl, Nat.add_comm (l * l)]
  have c3 : chiP (q + 1) ((ngP (4 * q + 3) k * ngP (4 * q + 3) k + ngP (4 * q + 3) l * ngP (4 * q + 3) l) % (q + 1)) =
      chiP (q + 1) ((k * k + l * l) % (q + 1)) := by
    rw [ng_sqP q k _ hk]; exact c2
  have m0 : ∀ a, a % 4 = (a % 4) % 4 := fun a => (Nat.mod_mod a 4).symm
  rw [hF, hF, hF, hF, c1, c2, c3,
    gt41_congrP L (m0 ((q + 1) * k)) (m0 ((q + 1) * l)),
    gt41_congrP L (a' := 3 * (((q + 1) * k) % 4)) (ng_fourP q k hk) (m0 ((q + 1) * l)),
    gt41_congrP L (b' := 3 * (((q + 1) * l) % 4)) (m0 ((q + 1) * k)) (ng_fourP q l hl),
    gt41_congrP L (a' := 3 * (((q + 1) * k) % 4)) (b' := 3 * (((q + 1) * l) % 4)) (ng_fourP q k hk) (ng_fourP q l hl)]
  iring

/-- The `(odd, even)` part of `ThrP` vanishes. -/
theorem symRP (q k l : Nat) (hk : k < 4 * q + 3 + 1) (hl : l < 4 * q + 3 + 1) :
    ((ThrP q k l + -ThrP q (ngP (4 * q + 3) k) l) + ThrP q k (ngP (4 * q + 3) l)) +
      -ThrP q (ngP (4 * q + 3) k) (ngP (4 * q + 3) l) = ((0 + 0) + 0) + 0 := by
  rw [refl4P PreA41 q k l hk hl (ThrP q) (fun _ _ => rfl),
    tabRP _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)), Int.zero_mul]
  rfl

/-- The `(odd, even)` part of `ThiP` is `2p s(p) TqP`. -/
theorem symIP (q k l : Nat) (hq : q % 2 = 0) (hk : k < 4 * q + 3 + 1) (hl : l < 4 * q + 3 + 1) :
    ((ThiP q k l + -ThiP q (ngP (4 * q + 3) k) l) + ThiP q k (ngP (4 * q + 3) l)) +
      -ThiP q (ngP (4 * q + 3) k) (ngP (4 * q + 3) l) =
    (((2 * (q + 1 : Nat) * sgnP (q + 1)) * TqP (q + 1) k l + (2 * (q + 1 : Nat) * sgnP (q + 1)) * TqP (q + 1) k l) +
      (2 * (q + 1 : Nat) * sgnP (q + 1)) * TqP (q + 1) k l) + (2 * (q + 1 : Nat) * sgnP (q + 1)) * TqP (q + 1) k l := by
  rw [refl4P PimA41 q k l hk hl (ThiP q) (fun _ _ => rfl), mul_mod4P (q + 1) k, mul_mod4P (q + 1) l,
    tabIP ((q + 1) % 4) (Nat.mod_lt _ (by decide)) (by omega) (k % 4) (Nat.mod_lt _ (by decide))
      (l % 4) (Nat.mod_lt _ (by decide))]
  unfold TqP sgnP
  by_cases h : (q + 1) % 4 = 1
  · rw [if_pos h]; iring
  · rw [if_neg h]; iring

/-! ## The Fourier transform -/

theorem negzP : Eqv (-ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  CE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
    (fun v => by first | cering | (simp only [CE.ri, RE.ev]; unfold Q.Eqv; decide))
    (fun v => by first | cering | (simp only [CE.ri, RE.ev]; unfold Q.Eqv; decide))

theorem split_algP (a b X : Cx) : Eqv ((a + b * I) * X) (a * X + I * (b * X)) :=
  CE.eqv [a, b, X, I] (e1 := .mul (.add (.var 0) (.mul (.var 1) (.var 3))) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 3) (.mul (.var 1) (.var 2))))
    (fun v => by cering) (fun v => by cering)

theorem fin_algP (Z X c : Cx) (hZ : Eqv Z (ofR (R.ofQ 0))) : Eqv (Z + I * (c * X)) ((c * I) * X) :=
  eqv_trans (add_respects hZ (eqv_refl _))
    (CE.eqv [X, I, c] (e1 := .add (.const 0) (.mul (.var 1) (.mul (.var 2) (.var 0))))
      (e2 := .mul (.mul (.var 2) (.var 1)) (.var 0)) (fun v => by cering) (fun v => by cering))

/-- **The Fourier transform of `TP p`, paired with an odd and an even function on `ℤ/4p`**:
`Σ_{k,l<4p} T̂P(k,l) O_k E_l = 2p s(p) i Σ_{k,l<4p} TqP(k,l) O_k E_l`. -/
theorem fourierP (q : Nat) (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) (O E : Nat → Cx)
    (hO0 : Eqv (O 0) (ofR (R.ofQ 0)))
    (hO : ∀ k, 0 < k → k < 4 * q + 3 + 1 → Eqv (O (4 * q + 3 + 1 - k)) (-O k))
    (hE : ∀ l, 0 < l → l < 4 * q + 3 + 1 → Eqv (E (4 * q + 3 + 1 - l)) (E l)) :
    Eqv (esum (fun k => esum (fun l =>
          esum (fun r => esum (fun s => ofZ (TP (q + 1) r s) * (eQ (4 * q + 3) (k * r) * eQ (4 * q + 3) (l * s)))
            (4 * q + 3 + 1)) (4 * q + 3 + 1) * (O k * E l)) (4 * q + 3 + 1)) (4 * q + 3 + 1))
      ((ofZ (2 * (q + 1 : Nat) * sgnP (q + 1)) * I) *
        esum (fun k => esum (fun l => ofZ (TqP (q + 1) k l) * (O k * E l)) (4 * q + 3 + 1)) (4 * q + 3 + 1)) := by
  have hq : q % 2 = 0 := by have := prime_odd hp h3; omega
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
    eqv_trans (mul_respects (That_valP q hp h3 k l) (eqv_refl _)) (split_algP _ _ _)) ?_
  refine eqv_trans (esum_respects' fun k _ => eqv_trans (esum_add2 _ _ _)
    (add_respects (eqv_refl _) (eqv_symm (mul_esum' I _ _)))) ?_
  refine eqv_trans (esum_add2 _ _ _) (eqv_trans (add_respects (eqv_refl _) (eqv_symm (mul_esum' I _ _))) ?_)
  have hR := symFourP (4 * q + 3) O E hOng hEng (ThrP q) (fun _ _ => 0) fun k hk l hl => symRP q k l hk hl
  have hI := symFourP (4 * q + 3) O E hOng hEng (ThiP q) (fun k l => (2 * (q + 1 : Nat) * sgnP (q + 1)) * TqP (q + 1) k l)
    fun k hk l hl => symIP q k l hq hk hl
  have hZ : Eqv (SsumP (4 * q + 3) O E (fun _ _ => 0)) (ofR (R.ofQ 0)) :=
    esum_zeroN _ fun k _ => esum_zeroN _ fun l _ => ofZ_zero_mul _
  have h34 : Eqv (SsumP (4 * q + 3) O E (fun k l => (2 * (q + 1 : Nat) * sgnP (q + 1)) * TqP (q + 1) k l))
      (ofZ (2 * (q + 1 : Nat) * sgnP (q + 1)) *
        esum (fun k => esum (fun l => ofZ (TqP (q + 1) k l) * (O k * E l)) (4 * q + 3 + 1)) (4 * q + 3 + 1)) :=
    eqv_symm (eqv_trans (mul_esum' _ _ _) (esum_respects' fun k _ => eqv_trans (mul_esum' _ _ _)
      (esum_respects' fun l _ => eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects (eqv_symm (ofZ_mul _ _))
        (eqv_refl _)))))
  exact eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans hI h34)))
    (fin_algP _ _ _ (eqv_trans hR hZ))

end Cx

end TDLean.Constructive
