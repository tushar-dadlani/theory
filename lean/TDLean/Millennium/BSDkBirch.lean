/-
  TDLean.Millennium.BSDkBirch -- **Birch's formula for `L(E_n, 1)`, `E_n : y² = x³ − n²x`**, `n = ∏ ps` a product
  of distinct primes `≡ 3 (mod 8)`; choice-free.

  * **`gaussK`**: the twist identity `Σ_{r<n} χ_n(r) e(mr/n) = χ_n(m) τ_n` for every `m`, `τ_n = Σ_r χ_n(r) e(r/n)`,
    by induction on the primes (CRT for a coprime pair `(p, n')`, `MCx.crtN`, and the prime case `gaussPP`);
  * `SK ps = Σ_{a=1}^{n−1} (a/n) κ(4a/n)` (Birch's Gaussian-integer sum, computable; `jacK` is the Jacobi symbol
    from the Euler-criterion symbols `K41.leg`), and `SK_esum`: its value in the tower;
  * **`birchK`**: `τ_n · (β/n) · Λ_n(1) = S_n · Φ̂` (from `birchG`, the unconditional theta transformation
    `ThetaFEK_holds` giving the fold `P(−u) + P(u) = 2P(0)`);
  * **`LamK_one_apart`**: `S_n ≠ 0 → Λ_n(1)` apart from `0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDkTheta
import TDLean.Millennium.BSDnBirch2

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSimpArgs false

/-! ## The twist identity mod `n` -/

theorem chiK_cons {p : Nat} {ps : List Nat} (hp : IsPrime p) (hp3 : 3 ≤ p) (r : Nat) :
    chiK (p :: ps) r = chiP p (r % p) * chiK ps r := by
  show CF.leg p (r : Int) * legK ps (r : Int) = _
  rw [chiP_modP, chiP_legP hp hp3]
  rfl

theorem legK_oneK : ∀ {ps : List Nat}, OddPrimes ps → legK ps ((1 : Nat) : Int) = 1
  | [], _ => rfl
  | p :: ps, h => by
    show CF.leg p ((1 : Nat) : Int) * legK ps ((1 : Nat) : Int) = 1
    rw [legK_oneK (fun x hx => h x (List.mem_cons_of_mem _ hx)), Nat.cast_one,
      CF.leg_one (h p List.mem_cons_self).1 (h p List.mem_cons_self).2]
    rfl

/-- **The twist identity mod `n = ∏ ps`**: `Σ_{r<n} χ_n(r) e(mr/n) = χ_n(m) τ_n` for every `m`. -/
theorem gaussK : ∀ ps : List Nat, OddPrimes ps → ps.Pairwise (fun a b => a ≠ b) → ∀ n : Nat,
    n + 1 = ps.prod → ∀ m : Nat, Eqv (gaussG n (chiK ps) m) (ofZ (chiK ps m) * tauGc n (chiK ps))
  | [], _, _, n, h0, m => by
    rw [List.prod_nil] at h0
    obtain rfl : n = 0 := by omega
    show Eqv (ofR (R.ofQ 0) + ofZ 1 * eQ 0 (m * 0)) (ofZ 1 * (ofR (R.ofQ 0) + ofZ 1 * eQ 0 0))
    exact eqv_trans (zero_add' _) (eqv_symm (eqv_trans (one_mul41 _) (zero_add' _)))
  | p :: ps, hps, hnd, n, h0, m => by
    have hp := (hps p List.mem_cons_self).1
    have hp3 := (hps p List.mem_cons_self).2
    have hps' : OddPrimes ps := fun x hx => hps x (List.mem_cons_of_mem _ hx)
    have hnd' := (List.pairwise_cons.mp hnd).2
    have hpn : p ∉ ps := fun hm => (List.pairwise_cons.mp hnd).1 p hm rfl
    have hM0 : 0 < ps.prod := CF.prod_posK ps fun x hx => by have := (hps' x hx).2; omega
    have hpM := not_dvd_prodK hp (fun x hx => (hps' x hx).1) hpn
    obtain ⟨S, hS⟩ : ∃ S, S + 1 = ps.prod := ⟨ps.prod - 1, by omega⟩
    have ih := gaussK ps hps' hnd' S hS
    rw [List.prod_cons, ← hS] at h0
    rw [← hS] at hpM hM0
    obtain ⟨P, rfl⟩ : ∃ P, p = P + 1 := ⟨p - 1, by omega⟩
    obtain ⟨x, y, hx, hy⟩ := bezK hp hpM hM0
    have hdS : ((ps.prod : Nat) : Int) ∣ ((S + 1 : Nat) : Int) := by rw [hS]
    have hb' : (((P + 1) * (S + 1) : Nat) : Int) ∣ (((S + 1) * x + (P + 1) * y : Nat) : Int) - 1 := by
      have h1 : ((P + 1 : Nat) : Int) ∣ (((S + 1) * x + (P + 1) * y : Nat) : Int) - 1 := by
        obtain ⟨c, hc⟩ := hx
        exact ⟨c + (y : Int), by push_cast at hc ⊢; linear_combination hc⟩
      have h2 : ((S + 1 : Nat) : Int) ∣ (((S + 1) * x + (P + 1) * y : Nat) : Int) - 1 := by
        obtain ⟨c, hc⟩ := hy
        exact ⟨c + (x : Int), by push_cast at hc ⊢; linear_combination hc⟩
      have := dvd_mulN hp hpM h2 h1
      rw [Nat.mul_comm] at this
      exact this
    -- the twisted sum for every `m`, with the constant `C`
    have K : ∀ m, Eqv (gaussG n (chiK ((P + 1) :: ps)) m) (ofZ (chiK ((P + 1) :: ps) m) *
        (ofZ (chiP (P + 1) x * chiK ps y) * (tauGc P (chiP (P + 1)) * tauGc S (chiK ps)))) := by
      intro m
      unfold gaussG
      rw [h0]
      have e1 : Eqv (esum (fun r => ofZ (chiK ((P + 1) :: ps) r) * eQ n (m * r)) ((P + 1) * (S + 1)))
          (esum (fun r => (fun u v => (ofZ (chiP (P + 1) u) * eQ P ((x * m) * u)) *
            (ofZ (chiK ps v) * eQ S ((y * m) * v))) (r % (P + 1)) (r % (S + 1))) ((P + 1) * (S + 1))) := by
        refine esum_respects' fun r _ => ?_
        have eS := TDLean.Constructive.Cx.eQ_splitN P S n x y h0 hb' (m * r)
        rw [mredqP, mredqP] at eS
        have eS' := eqv_trans eS (mul_respects (eqv_symm (eQ_mod P _)) (eqv_symm (eQ_mod S _)))
        have hc : chiK ((P + 1) :: ps) r = chiP (P + 1) (r % (P + 1)) * chiK ps (r % (S + 1)) := by
          rw [chiK_cons hp hp3]
          unfold chiK
          rw [legK_mod ps _ _ hdS]
        rw [hc]
        exact eqv_trans (mul_respects (eqv_refl _) eS') (eqv_symm (tau_pairP _ _ _ _))
      have e2 := crtN hp hpM (fun u v => (ofZ (chiP (P + 1) u) * eQ P ((x * m) * u)) *
        (ofZ (chiK ps v) * eQ S ((y * m) * v)))
      have e3 := eqv_symm (esum_mul_esum (fun u => ofZ (chiP (P + 1) u) * eQ P ((x * m) * u))
        (fun v => ofZ (chiK ps v) * eQ S ((y * m) * v)) (S + 1) (P + 1))
      have g1 := gaussPP hp hp3 (x * m)
      rw [Nat.add_sub_cancel] at g1
      have e4 := mul_respects g1 (ih (y * m))
      refine eqv_trans e1 (eqv_trans e2 (eqv_trans e3 (eqv_trans e4 (eqv_trans (tau_pairP _ _ _ _) ?_))))
      have hc : chiP (P + 1) (x * m) * chiK ps (y * m) =
          chiK ((P + 1) :: ps) m * (chiP (P + 1) x * chiK ps y) := by
        rw [chiK_cons hp hp3, chiP_mulLP hp hp3, chiP_modP]
        unfold chiK
        rw [Nat.cast_mul, legK_mul hps']
        ring
      rw [hc]
      exact eqv_trans (mul_respects (ofZ_mul _ _) (eqv_refl _)) (mul_assoc _ _ _)
    have hone : chiK ((P + 1) :: ps) 1 = 1 := by
      show CF.leg (P + 1) ((1 : Nat) : Int) * legK ps ((1 : Nat) : Int) = 1
      have : legK ps ((1 : Nat) : Int) = 1 := legK_oneK hps' 
      rw [this, Nat.cast_one, CF.leg_one hp hp3]; rfl
    have ht : Eqv (tauGc n (chiK ((P + 1) :: ps)))
        (ofZ (chiP (P + 1) x * chiK ps y) * (tauGc P (chiP (P + 1)) * tauGc S (chiK ps))) := by
      have e : Eqv (tauGc n (chiK ((P + 1) :: ps))) (gaussG n (chiK ((P + 1) :: ps)) 1) :=
        esum_respects' fun r _ => by
          show Eqv (ofZ (chiK _ r) * eQ n r) (ofZ (chiK _ r) * eQ n (1 * r))
          rw [Nat.one_mul]; exact eqv_refl _
      refine eqv_trans e (eqv_trans (K 1) ?_)
      rw [hone]
      exact one_mul41 _
    exact eqv_trans (K m) (mul_respects (eqv_refl _) (eqv_symm ht))

/-! ## Birch's sum `S_n` -/

/-- **The Jacobi symbol `(a/n)`, `n = ∏ ps`** (Euler-criterion symbols, computable). -/
def jacK : List Nat → Nat → Int
  | [], _ => 1
  | p :: ps, a => K41.leg a p * jacK ps a

/-- `Σ_{a=1}^{m} (a/n) κ(4a/n)`. -/
def SKsum (ps : List Nat) : Nat → K41.GI
  | 0 => (0, 0)
  | m + 1 => let s := SKsum ps m; let c := K41.kappa (m + 1) ps.prod; let j := jacK ps (m + 1)
    (s.1 + j * c.1, s.2 + j * c.2)

/-- **Birch's sum `S_n = Σ_{a=1}^{n−1} (a/n) κ(4a/n)`**, `n = ∏ ps`. -/
def SK (ps : List Nat) : K41.GI := SKsum ps (ps.prod - 1)

theorem jacK_chiK : ∀ {ps : List Nat}, OddPrimes ps → ∀ a, jacK ps a = chiK ps a
  | [], _, _ => rfl
  | p :: ps, h, a => by
    show K41.leg a p * jacK ps a = _
    rw [chiK_cons (h p List.mem_cons_self).1 (h p List.mem_cons_self).2, legK_chiN,
      jacK_chiK (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem chiK_zero {ps : List Nat} (h : OddPrimes ps) (hne : ps ≠ []) : chiK ps 0 = 0 := by
  obtain ⟨p, ps', rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [chiK_cons (h p List.mem_cons_self).1 (h p List.mem_cons_self).2, Nat.zero_mod, chiP_zeroP, Int.zero_mul]

theorem chiK_bd {ps : List Nat} (h : OddPrimes ps) (a : Nat) : -1 ≤ chiK ps a ∧ chiK ps a ≤ 1 :=
  legK_bd h _

theorem SKsum_esum {ps : List Nat} (h : OddPrimes ps) (hne : ps ≠ []) : ∀ m,
    Eqv (gZ41 (SKsum ps m)) (esum (fun a => ofZ (chiK ps a) * gZ41 (K41.kappa a ps.prod)) (m + 1))
  | 0 => by
    show Eqv (gZ41 (0, 0)) (ofR (R.ofQ 0) + ofZ (chiK ps 0) * gZ41 (K41.kappa 0 ps.prod))
    rw [chiK_zero h hne]
    exact ⟨RE.eqv [(gZ41 (K41.kappa 0 ps.prod)).re, (gZ41 (K41.kappa 0 ps.prod)).im] (e1 := .const (ofInt 0))
        (e2 := .add (.const 0) (.add (.mul (.const (ofInt 0)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
        fun v => by qrc,
      RE.eqv [(gZ41 (K41.kappa 0 ps.prod)).re, (gZ41 (K41.kappa 0 ps.prod)).im] (e1 := .const (ofInt 0))
        (e2 := .add (.const 0) (.add (.mul (.const (ofInt 0)) (.var 1)) (.mul (.const 0) (.var 0))))
        fun v => by qrc⟩
  | m + 1 => by
    have ih := SKsum_esum h hne m
    show Eqv (gZ41 ((SKsum ps m).1 + jacK ps (m + 1) * (K41.kappa (m + 1) ps.prod).1,
      (SKsum ps m).2 + jacK ps (m + 1) * (K41.kappa (m + 1) ps.prod).2))
      (esum (fun a => ofZ (chiK ps a) * gZ41 (K41.kappa a ps.prod)) (m + 1) +
        ofZ (chiK ps (m + 1)) * gZ41 (K41.kappa (m + 1) ps.prod))
    rw [jacK_chiK h]
    exact eqv_trans (gZ41_step _ _ _) (add_respects ih (eqv_refl _))

theorem prod_predK {ps : List Nat} (h : OddPrimes ps) : ps.prod - 1 + 1 = ps.prod := by
  have : 0 < ps.prod := CF.prod_posK ps fun x hx => (h x hx).1.1
  omega

/-- **`S_n = Σ_{a<n} χ_n(a) κ(4a/n)`** in the tower. -/
theorem SK_esum {ps : List Nat} (h : OddPrimes ps) (hne : ps ≠ []) :
    Eqv (gZ41 (SK ps))
      (esum (fun a => ofZ (chiK ps a) * gZ41 (K41.kappa a (ps.prod - 1 + 1))) (ps.prod - 1 + 1)) := by
  have e := SKsum_esum h hne (ps.prod - 1)
  show Eqv (gZ41 (SKsum ps (ps.prod - 1))) _
  rw [prod_predK h] at e ⊢
  exact e

/-! ## Birch's formula -/

/-- `Λ_n(1) = 2P(0)`. -/
theorem LamK_one_PZ (ps : List Nat) (hps : OddPrimes ps) :
    Eqv (LamK ps hps oneB)
      (PZ41 (CF.cK ps) (cK_bd hps) (R.lnat (ps.prod - 1)) (R.ofQ 0) +
        PZ41 (CF.cK ps) (cK_bd hps) (R.lnat (ps.prod - 1)) (R.ofQ 0)) :=
  have h := IvCP_one_PZ ps.prod (CF.cK ps) (cK_bd hps)
  eqv_trans (LamP_one_twoP _ _ _) (add_respects h h)

/-- **Birch's formula for `L(E_n, 1)`**: `τ_n · (β/n) · Λ_n(1) = S_n · Φ̂`, `n = ∏ ps`, distinct primes
`≡ 3 (mod 8)`. -/
theorem birchK {ps : List Nat} (h8 : Mod8Primes ps) (hnd : ps.Pairwise (fun a b => a ≠ b)) (hne : ps ≠ []) :
    Eqv (tauGc (ps.prod - 1) (chiK ps) *
        (ofR (R.exp (lB + -R.lnat (ps.prod - 1))) * LamK ps (oddPrimes_of8 h8) oneB))
      (gZ41 (SK ps) * PhZ41) := by
  have hps := oddPrimes_of8 h8
  have hΘ := ThetaFEK_holds h8 hnd hne
  have hfold : ∀ u, Eqv (PZ41 (CF.cK ps) (cK_bd hps) (R.lnat (ps.prod - 1)) (-u) +
      PZ41 (CF.cK ps) (cK_bd hps) (R.lnat (ps.prod - 1)) u)
      (PZ41 (CF.cK ps) (cK_bd hps) (R.lnat (ps.prod - 1)) (R.ofQ 0) +
        PZ41 (CF.cK ps) (cK_bd hps) (R.lnat (ps.prod - 1)) (R.ofQ 0)) :=
    PZ41_fold (cK_bd hps) (R.lnat (ps.prod - 1)) (fun u => eqv_trans (hΘ u) (oneMulP _))
  have hB := birchG (n := ps.prod - 1) (chiK ps) (chiK_bd hps) (chiK_zero hps hne) _
    (gaussK ps hps hnd _ (prod_predK hps)) (CF.cK ps) (cK_bd hps) (fun m => rfl) (SK ps) (SK_esum hps hne) hfold
  exact eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (LamK_one_PZ ps hps))) hB

/-- **`S_n ≠ 0` ⇒ `Λ_n(1)` is apart from `0`.** -/
def LamK_one_apart {ps : List Nat} (h8 : Mod8Primes ps) (hnd : ps.Pairwise (fun a b => a ≠ b))
    (hne : ps ≠ []) (hS : SK ps ≠ (0, 0)) : Apart0 (LamK ps (oddPrimes_of8 h8) oneB) := by
  have h := lower_of_birchP (norm_le_cxM (tauGc (ps.prod - 1) (chiK ps) *
      ofR (R.exp (lB + -R.lnat (ps.prod - 1))))) (birchK h8 hnd hne) (normSPh_geP _ hS)
  generalize 4 * cxM (tauGc (ps.prod - 1) (chiK ps) * ofR (R.exp (lB + -R.lnat (ps.prod - 1)))) = k at h
  exact ⟨k, h⟩

end TDLean.Millennium.BSD.MCx
