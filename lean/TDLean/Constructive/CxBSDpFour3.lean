/-
  TDLean.Constructive.CxBSDpFour3 -- **BSD for `E_p : y² = x³ − p²x`: the Fourier transform of `χ_p(v² + w²)` mod `p`,
  uniform in the odd prime `p`**, choice-free.

  **`Cx.rhatP`**: for an odd prime `p = q + 1` and all `K, L`,
    `Σ_{v,w<p} χ_p(v² + w²) e(Kv/p) e(Lw/p) = p·χ_p(K² + L²)`.
  Regroup the double sum by the fibres `Kv + Lw ≡ t (mod p)` (`Cx.esum_fiber2P`); the fibre sums are `Cx.fibP`
  (`CxBSDpFour1`), constant off `t = 0` with jump `p·χ_p(K² + L²)` (`Cx.fibP_val`), and
  `Σ_t f(t) e(t/p) = f(0) − f(1)` (`Cx.sum_fconstP`, `CxBSDpFour2`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDpFour1
import TDLean.Constructive.CxBSDpFour2
import TDLean.Core.Ring

namespace TDLean.Constructive

namespace Cx

open TDLean.Millennium.BSD.CF
open TDLean.Factor.EuclidLoop (IsPrime)

theorem eqv_of_eqP {a b : Cx} (h : a = b) : Eqv a b := h ▸ eqv_refl _

theorem chIsum_sumZP (f : Nat → Int) : ∀ n, chIsum f n = sumZ f n
  | 0 => rfl
  | n + 1 => by
    show chIsum f n + f n = sumZ f n + f n
    rw [chIsum_sumZP f n]

/-- **Regrouping a double sum by fibres.** -/
theorem esum_fiber2P (g : Nat → Nat → Int) (σ : Nat → Nat → Nat) (X : Nat → Cx) (q n m : Nat)
    (hσ : ∀ v w, v < n → w < m → σ v w < q) :
    Eqv (esum (fun v => esum (fun w => ofZ (g v w) * X (σ v w)) m) n)
      (esum (fun t => ofZ (sumZ (fun v => sumZ (fun w => if σ v w = t then g v w else 0) m) n) * X t) q) := by
  refine eqv_trans (esum_respects' fun v hv => esum_fiber (g v) (σ v) X q m fun w hw => hσ v w hv hw) ?_
  refine eqv_trans (esum_swap _ q n) (esum_respects' fun t _ => ?_)
  refine eqv_trans (esum_mul_right _ _ n) (mul_respects ?_ (eqv_refl _))
  refine eqv_trans (esum_ofZ _ n) ?_
  rw [chIsum_sumZP]
  unfold fibZ
  refine eqv_of_eqP ?_
  congr 1
  exact sumZ_congr n fun v _ => chIsum_sumZP _ m

/-- The fibre condition, in `ℕ` and in `ℤ`. -/
theorem fib_condP {p : Nat} (_hp0 : 0 < p) (K L v w t : Nat) (ht : t < p) :
    ((K * v + L * w) % p = t) ↔ zmodz p ((K : Int) * v + (L : Int) * w - (t : Int)) = true := by
  rw [zmodz_iff, ← emod_eq_iff p _ _ (by omega) (by omega)]
  have e : (((K * v + L * w) % p : Nat) : Int) = ((K : Int) * v + (L : Int) * w) % p := by
    rw [natmod_castP]; push_cast; rfl
  constructor
  · intro h; rw [← e, h]
  · intro h; rw [h] at e; exact Int.ofNat.inj e

theorem CP_legP {p : Nat} (v w : Nat) : CP p v w = chiP p ((v * v + w * w) % p) := rfl

/-- **The transform of `χ_p(v² + w²)` mod `p`**: `Σ_{v,w<p} χ(v² + w²) e(Kv/p) e(Lw/p) = p·χ(K² + L²)`. -/
theorem rhatP (q : Nat) (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) (K L : Nat) :
    Eqv (esum (fun v => esum (fun w => ofZ (CP (q + 1) v w) *
        (eQ q ((K * v) % (q + 1)) * eQ q ((L * w) % (q + 1)))) (q + 1)) (q + 1))
      (ofZ (((q + 1 : Nat) : Int) * leg (q + 1) ((K : Int) ^ 2 + (L : Int) ^ 2))) := by
  have hp0 : 0 < q + 1 := by omega
  have hq : q = 2 ∨ q = 4 ∨ 6 ≤ q := by have := prime_odd hp h3; omega
  -- combine the phases
  have e1 : Eqv (esum (fun v => esum (fun w => ofZ (CP (q + 1) v w) *
        (eQ q ((K * v) % (q + 1)) * eQ q ((L * w) % (q + 1)))) (q + 1)) (q + 1))
      (esum (fun v => esum (fun w => ofZ (leg (q + 1) ((v : Int) ^ 2 + (w : Int) ^ 2)) *
        eQ q ((K * v + L * w) % (q + 1))) (q + 1)) (q + 1)) := by
    refine esum_respects' fun v _ => esum_respects' fun w _ => ?_
    refine mul_respects ?_ (eqv_trans (eQ_mulm41 q _ _) ?_)
    · rw [CP_legP, chiP_legP hp h3, natmod_castP]
      refine eqv_of_eqP (congrArg ofZ (leg_congr (q + 1) ?_))
      obtain ⟨m, hm⟩ := dvd_sub_emod (q + 1) (((v * v + w * w : Nat)) : Int)
      exact ⟨-m, by push_cast at hm ⊢; ilinear_combination -hm⟩
    · rw [← Nat.add_mod]; exact eqv_refl _
  refine eqv_trans e1 (eqv_trans (esum_fiber2P _ (fun v w => (K * v + L * w) % (q + 1)) (eQ q) (q + 1)
    (q + 1) (q + 1) fun v w _ _ => Nat.mod_lt _ hp0) ?_)
  -- the fibre sums are `fibP`
  have e2 : ∀ t, t < q + 1 →
      sumZ (fun v => sumZ (fun w => if (K * v + L * w) % (q + 1) = t
        then leg (q + 1) ((v : Int) ^ 2 + (w : Int) ^ 2) else 0) (q + 1)) (q + 1) = fibP (q + 1) K L t := by
    intro t ht
    unfold fibP
    refine sumZ_congr _ fun v _ => sumZ_congr _ fun w _ => ?_
    have hc := fib_condP hp0 K L v w t ht
    by_cases h : (K * v + L * w) % (q + 1) = t
    · rw [if_pos h, if_pos (hc.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]
  refine eqv_trans (esum_respects' fun t ht => mul_respects (eqv_of_eqP (congrArg ofZ (e2 t ht))) (eqv_refl _)) ?_
  refine eqv_trans (sum_fconstP q hq (fun t => fibP (q + 1) K L t) fun t ht h0 => ?_) (eqv_of_eqP ?_)
  · have hz : ∀ s : Nat, 0 < s → s < q + 1 → zmodz (q + 1) (s : Int) = false := fun s h0 hs => by
      cases h : zmodz (q + 1) (s : Int)
      · rfl
      · exact absurd ((zmodz_iff _ _).mp h) (TDLean.Millennium.BSD.CF.not_dvd_of_lt h0 hs)
    show fibP (q + 1) K L t = fibP (q + 1) K L 1
    have h1 : zmodz (q + 1) 1 = false := hz 1 (by decide) (by omega)
    rw [fibP_val hp h3, fibP_val hp h3, hz t h0 ht, h1]
  · show ofZ (fibP (q + 1) K L ((0 : Nat) : Int) - fibP (q + 1) K L ((1 : Nat) : Int)) = _
    rw [fibP_val hp h3, fibP_val hp h3]
    have h1 : zmodz (q + 1) ((1 : Nat) : Int) = false := by
      cases h : zmodz (q + 1) ((1 : Nat) : Int)
      · rfl
      · exact absurd ((zmodz_iff _ _).mp h) (TDLean.Millennium.BSD.CF.not_dvd_of_lt (by decide) (by omega))
    have h0 : zmodz (q + 1) ((0 : Nat) : Int) = true := (zmodz_iff _ _).mpr ⟨0, by push_cast; iring⟩
    rw [h0, h1, if_pos rfl, if_neg (by decide)]
    congr 1
    push_cast
    iring

end Cx

end TDLean.Constructive
