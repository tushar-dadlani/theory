/-
  TDLean.Constructive.CxBSDpFour4 -- **BSD for `E_p : y² = x³ − p²x`: the Fourier transform of the weight table
  `TP p` on `(ℤ/4p)²`, uniform in the odd prime `p`**, choice-free.

  Write `p = q + 1` (`q` even) and `c = c4P q`, the inverse of `4` mod `p` (`3q/4 + 1` for `p ≡ 1`, `(q + 2)/4` for
  `p ≡ 3 mod 4`).
  * **CRT** `e(n/4p) = e(pn/4) e(cn/p)` (`Cx.eQ_splitP`; `p` is its own inverse mod 4);
  * the CRT reindexing **`Σ_{r<4p} F(r mod 4, r mod p) = Σ_{u<4} Σ_{v<p} F(u, v)`** (`Cx.crtP`: blocks `r = pa + b`,
    then `a ↦ pa + b mod 4` permutes `ℤ/4`), and its product form on `(ℤ/4p)²` (`Cx.crt_prodP`);
  * **`Cx.That_valP`**: `T̂(k,l) = Σ_{r,s<4p} TP(r,s) e(kr/4p) e(ls/4p) = ThrP(k,l) + ThiP(k,l)·i`, where
    `ThrP = P̂re(pk, pl)·p χ_p(k² + l²)`, `ThiP = P̂im(pk, pl)·p χ_p(k² + l²)`: the mod-4 transform of `P41` at the
    frequency `(pk, pl)` (`Cx.phat41`, `Cx.ptab41`) times the mod-`p` transform `Cx.rhatP` at `(ck, cl)`, and
    `χ_p(c²m) = χ_p(m)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDpFour3
import TDLean.Constructive.CxBSD41Four4
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

open TDLean.Millennium.BSD.CF
open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## The inverse of `4` mod `p = q + 1` -/

/-- `4⁻¹ mod (q + 1)` for `q` even. -/
def c4P (q : Nat) : Nat := if q % 4 = 0 then 3 * (q / 4) + 1 else (q + 2) / 4

/-- `4c = 1 + p·m`, with `m = 3` (`q ≡ 0 mod 4`) or `m = 1` (`q ≡ 2`). -/
theorem c4P_spec (q : Nat) (hq : q % 2 = 0) : ∃ m : Int, 4 * (c4P q : Int) = 1 + ((q + 1 : Nat) : Int) * m := by
  unfold c4P
  by_cases h : q % 4 = 0
  · rw [if_pos h]
    obtain ⟨j, rfl⟩ : ∃ j, q = 4 * j := ⟨q / 4, by omega⟩
    rw [show 4 * j / 4 = j by omega]
    exact ⟨3, by push_cast; iring⟩
  · rw [if_neg h]
    obtain ⟨j, rfl⟩ : ∃ j, q = 4 * j + 2 := ⟨q / 4, by omega⟩
    rw [show (4 * j + 2 + 2) / 4 = j + 1 by omega]
    exact ⟨1, by push_cast; iring⟩

theorem c4P_unit {q : Nat} (hq : q % 2 = 0) (h3 : 3 ≤ q + 1) : ¬ ((q + 1 : Nat) : Int) ∣ (c4P q : Int) := by
  intro ⟨a, ha⟩
  obtain ⟨m, hm⟩ := c4P_spec q hq
  exact not_dvd_small h3 (n := 1) (by decide) (by decide) ⟨4 * a - m, by ilinear_combination 4 * ha - hm⟩

/-! ## CRT -/

/-- `e(a/4) e(b/p) = e((pa + 4b)/4p)`. -/
theorem eQ_crtP (q a b : Nat) : Eqv (eQ 3 a * eQ q b) (eQ (4 * q + 3) ((q + 1) * a + 4 * b)) := by
  unfold eQ
  exact eqv_trans (ee_add _ _) (ee_respects (RE.eqv [] (e1 := .add (.const (mq a * invSucc 3)) (.const (mq b * invSucc q)))
    (e2 := .const (mq ((q + 1) * a + 4 * b) * invSucc (4 * q + 3))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]; push_cast; iring))

theorem crt_idxP (q : Nat) (hq : q % 2 = 0) (n : Nat) :
    ((q + 1) * (((q + 1) * n) % 4) + 4 * ((c4P q * n) % (q + 1))) % (4 * q + 3 + 1) = n % (4 * q + 3 + 1) := by
  have ha := Nat.div_add_mod ((q + 1) * n) 4
  have hb := Nat.div_add_mod (c4P q * n) (q + 1)
  generalize ((q + 1) * n) / 4 = s at ha
  generalize ((q + 1) * n) % 4 = a at ha ⊢
  generalize (c4P q * n) / (q + 1) = s' at hb
  generalize (c4P q * n) % (q + 1) = b at hb ⊢
  have ha' := congrArg (fun x : Nat => (x : Int)) ha
  have hb' := congrArg (fun x : Nat => (x : Int)) hb
  simp only [Nat.cast_add, Nat.cast_mul] at ha' hb'
  have h1 := natmod_castP ((q + 1) * a + 4 * b) (4 * q + 3 + 1)
  have h2 := natmod_castP n (4 * q + 3 + 1)
  refine Int.ofNat.inj (h1.trans (Eq.trans ?_ h2.symm))
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  unfold c4P at hb'
  by_cases h : q % 4 = 0
  · rw [if_pos h] at hb'
    obtain ⟨j, rfl⟩ : ∃ j, q = 4 * j := ⟨q / 4, by omega⟩
    rw [show 4 * j / 4 = j by omega] at hb'
    push_cast at ha' hb' ⊢
    exact ⟨(j + 1) * n - s - s', by ilinear_combination (4 * (j : Int) + 1) * ha' + 4 * hb'⟩
  · rw [if_neg h] at hb'
    obtain ⟨j, rfl⟩ : ∃ j, q = 4 * j + 2 := ⟨q / 4, by omega⟩
    rw [show (4 * j + 2 + 2) / 4 = j + 1 by omega] at hb'
    push_cast at ha' hb' ⊢
    exact ⟨(j + 1) * n - s - s', by ilinear_combination (4 * (j : Int) + 3) * ha' + 4 * hb'⟩

/-- **CRT**: `e(n/4p) = e(pn/4) e(cn/p)`. -/
theorem eQ_splitP (q : Nat) (hq : q % 2 = 0) (n : Nat) :
    Eqv (eQ (4 * q + 3) n) (eQ 3 (((q + 1) * n) % 4) * eQ q ((c4P q * n) % (q + 1))) := by
  refine eqv_trans (eQ_mod (4 * q + 3) n) (eqv_symm (eqv_trans (eQ_crtP q _ _)
    (eqv_trans (eQ_mod (4 * q + 3) _) ?_)))
  rw [crt_idxP q hq n]
  exact eqv_refl _

/-! ## CRT reindexing -/

theorem mod4_redP (m a b : Nat) : (m * a + b) % 4 = ((m % 4) * a + b % 4) % 4 := by
  conv_lhs => rw [← Nat.div_add_mod m 4, ← Nat.div_add_mod b 4]
  rw [show (4 * (m / 4) + m % 4) * a + (4 * (b / 4) + b % 4) = ((m % 4) * a + b % 4) + 4 * ((m / 4) * a + b / 4) by
    iring, Nat.add_mul_mod_self_left]

theorem fib4_tabP : ∀ M, M < 4 → M % 2 = 1 → ∀ B, B < 4 → ∀ t, t < 4 →
    fibZ (fun _ => 1) (fun a => (M * a + B) % 4) 4 t = 1 := by decide

/-- `a ↦ ma + b mod 4` permutes `ℤ/4` for `m` odd. -/
theorem perm4P (H : Nat → Cx) (m b : Nat) (hm : m % 2 = 1) :
    Eqv (esum (fun a => H ((m * a + b) % 4)) 4) (esum H 4) := by
  have hf : ∀ t, t < 4 → fibZ (fun _ => 1) (fun a => (m * a + b) % 4) 4 t = 1 := by
    intro t ht
    have e : (fun a => (m * a + b) % 4) = (fun a => ((m % 4) * a + b % 4) % 4) := funext fun a => mod4_redP m a b
    rw [e]
    exact fib4_tabP (m % 4) (Nat.mod_lt _ (by decide)) (by omega) (b % 4) (Nat.mod_lt _ (by decide)) t ht
  have h1 := esum_fiber (fun _ => 1) (fun a => (m * a + b) % 4) H 4 4 (fun r _ => Nat.mod_lt _ (by decide))
  refine eqv_trans ?_ (eqv_trans h1 ?_)
  · exact esum_respects' fun a _ => eqv_symm (one_mul41 _)
  · refine esum_respects' fun t ht => ?_
    show Eqv (ofZ (fibZ _ _ 4 t) * H t) _
    rw [hf t ht]; exact one_mul41 _

/-- **CRT**: `Σ_{r<4p} F(r mod 4, r mod p) = Σ_{u<4} Σ_{v<p} F(u, v)`. -/
theorem crtP (q : Nat) (hq : q % 2 = 0) (F : Nat → Nat → Cx) :
    Eqv (esum (fun r => F (r % 4) (r % (q + 1))) (4 * q + 4)) (esum (fun u => esum (fun v => F u v) (q + 1)) 4) := by
  have h2 := esum_blk41 (fun r => F (r % 4) (r % (q + 1))) (q + 1) 4
  rw [show (q + 1) * 4 = 4 * q + 4 by omega] at h2
  refine eqv_trans (eqv_symm h2) ?_
  refine eqv_trans (esum_respects' (g := fun a => esum (fun b => F (((q + 1) * a + b) % 4) b) (q + 1))
    fun a _ => esum_respects' fun b hb => ?_) ?_
  · show Eqv (F (((q + 1) * a + b) % 4) (((q + 1) * a + b) % (q + 1))) _
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    exact eqv_refl _
  · refine eqv_trans (esum_swap _ (q + 1) 4) ?_
    refine eqv_trans (esum_respects' fun b _ => perm4P (fun u => F u b) (q + 1) b (by omega)) ?_
    exact esum_swap (fun b u => F u b) 4 (q + 1)

/-- **CRT on `(ℤ/4p)²`, product form.** -/
theorem crt_prodP (q : Nat) (hq : q % 2 = 0) (A B : Nat → Nat → Cx) :
    Eqv (esum (fun r => esum (fun s => A (r % 4) (s % 4) * B (r % (q + 1)) (s % (q + 1))) (4 * q + 4)) (4 * q + 4))
      (esum (fun u => esum (fun u' => A u u') 4) 4 * esum (fun v => esum (fun v' => B v v') (q + 1)) (q + 1)) := by
  refine eqv_trans (esum_respects' fun r _ => crtP q hq (fun u' v' => A (r % 4) u' * B (r % (q + 1)) v'))
    (eqv_trans (crtP q hq (fun u v => esum (fun u' => esum (fun v' => A u u' * B v v') (q + 1)) 4)) ?_)
  refine eqv_symm (eqv_trans (esum_mul_esum _ _ (q + 1) 4) (esum_respects' fun u _ => esum_respects' fun v _ => ?_))
  exact esum_mul_esum _ _ (q + 1) 4

/-! ## `T̂` -/

/-- `Re T̂(k,l)`. -/
def ThrP (q k l : Nat) : Int :=
  gt41 PreA41 ((q + 1) * k) ((q + 1) * l) * ((q + 1 : Nat) * chiP (q + 1) ((k * k + l * l) % (q + 1)))

/-- `Im T̂(k,l)`. -/
def ThiP (q k l : Nat) : Int :=
  gt41 PimA41 ((q + 1) * k) ((q + 1) * l) * ((q + 1 : Nat) * chiP (q + 1) ((k * k + l * l) % (q + 1)))

/-- The mod-`p` factor of the summand. -/
abbrev fBP (q K L v v' : Nat) : Cx :=
  ofZ (CP (q + 1) v v') * (eQ q ((K * v) % (q + 1)) * eQ q ((L * v') % (q + 1)))

theorem mredP (m k r : Nat) : (m * (k * r)) % 4 = ((m * k) * (r % 4)) % 4 := by
  rw [Nat.mul_mod_mod, Nat.mul_assoc]

theorem mredqP (c k r p : Nat) : (c * (k * r)) % p = ((c * k) * (r % p)) % p := by
  rw [Nat.mul_mod_mod, Nat.mul_assoc]

/-- The summand of `T̂(k,l)` in CRT form. -/
theorem summP (q : Nat) (hq : q % 2 = 0) (k l r s : Nat) :
    Eqv (ofZ (TP (q + 1) r s) * (eQ (4 * q + 3) (k * r) * eQ (4 * q + 3) (l * s)))
      (fA41 P41 ((q + 1) * k) ((q + 1) * l) (r % 4) (s % 4) * fBP q (c4P q * k) (c4P q * l) (r % (q + 1)) (s % (q + 1))) := by
  have e1 := eQ_splitP q hq (k * r)
  have e2 := eQ_splitP q hq (l * s)
  rw [mredP, mredqP] at e1
  rw [mredP, mredqP] at e2
  refine eqv_trans (mul_respects ?_ (mul_respects e1 e2)) (summ_alg41 _ _ _ _ _ _)
  unfold TP
  exact ofZ_mul _ _

/-- `χ_p((ck)² + (cl)²) = χ_p(k² + l²)`. -/
theorem leg_scaleP {q : Nat} (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) (k l : Nat) :
    leg (q + 1) (((c4P q * k : Nat) : Int) ^ 2 + ((c4P q * l : Nat) : Int) ^ 2) =
      chiP (q + 1) ((k * k + l * l) % (q + 1)) := by
  have hq : q % 2 = 0 := by have := prime_odd hp h3; omega
  rw [chiP_legP hp h3]
  calc leg (q + 1) (((c4P q * k : Nat) : Int) ^ 2 + ((c4P q * l : Nat) : Int) ^ 2)
      = leg (q + 1) ((c4P q : Int) ^ 2 * (((k * k + l * l : Nat) : Int))) := by congr 1; push_cast; iring
    _ = leg (q + 1) (((k * k + l * l : Nat) : Int)) := leg_sq_mul hp h3 _ _ (c4P_unit hq h3)
    _ = leg (q + 1) ((((k * k + l * l : Nat) : Int)) % ((q + 1 : Nat) : Int)) := leg_periodic _ _
    _ = leg (q + 1) (((k * k + l * l) % (q + 1) : Nat) : Int) := by rw [natmod_castP]

/-- **`T̂(k,l) = ThrP(k,l) + ThiP(k,l)·i`.** -/
theorem That_valP (q : Nat) (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) (k l : Nat) :
    Eqv (esum (fun r => esum (fun s => ofZ (TP (q + 1) r s) * (eQ (4 * q + 3) (k * r) * eQ (4 * q + 3) (l * s)))
        (4 * q + 4)) (4 * q + 4))
      (ofZ (ThrP q k l) + ofZ (ThiP q k l) * I) := by
  have hq : q % 2 = 0 := by have := prime_odd hp h3; omega
  refine eqv_trans (esum_respects' fun r _ => esum_respects' fun s _ => summP q hq k l r s) ?_
  refine eqv_trans (crt_prodP q hq (fA41 P41 ((q + 1) * k) ((q + 1) * l)) (fBP q (c4P q * k) (c4P q * l))) ?_
  refine eqv_trans (mul_respects (phat41 P41 _ _) (rhatP q hp h3 _ _)) ?_
  rw [leg_scaleP hp h3 k l]
  have v := val_alg41 (Pre41 P41 ((q + 1) * k) ((q + 1) * l)) (Pim41 P41 ((q + 1) * k) ((q + 1) * l))
    (((q + 1 : Nat) : Int) * chiP (q + 1) ((k * k + l * l) % (q + 1)))
  have t := ptab41 ((q + 1) * k) ((q + 1) * l)
  rw [t.1.1, t.1.2] at v
  rw [t.1.1, t.1.2]
  exact v

end Cx

end TDLean.Constructive
