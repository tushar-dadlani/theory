import TDLean.Millennium.BSDAdelChi1

/-!
# Adelic-lite layer over `ℤ[ω]`, F2 part I: the global box datum of every sextic twist, choice-free

The glue (`BSDAdelGlue.BoxD.glue2`) applied to the places of `λ_D` (`BSDAdelChi1.lamD`,
`lamD_regroup : λ_D = λ_2 · λ_3 · lamTm D`):

* the **tame block** (`tame_block`): for `n > 0` with no `ℓ⁶ ∣ n` at `ℓ ≥ 5` (`SF6 n`), a box datum with
  `λ = Π_{ℓ^e ∥ n, ℓ ≥ 5} tameF ℓ ^ e` (`= lamTm D` for `n = |D|`), `κ = 1`, `q = f = W = tcond n`, the tame
  conductor `Π_{ℓ ∣ n, ℓ ≥ 5} ℓ` (`tcond`, an explicit recursion over the least-factor factorisation).
  It is glued place by place from the tame local data `locT ℓ e` (`BSDAdelTame3`) by strong induction on
  `n` (peeling the full power of the least prime factor, `pf_peelK`, `tcond_peel`); the cross terms
  `λ_ℓ(f/f_ℓ)` are all `1` at tame places (`tameF_int`: `λ_ℓ` is trivial on `ℤ` prime to `ℓ`);
* **`Loc23 D`**: the abstract interface for the local data at `2` and `3` (a box `B2` with `λ = lam2 D`,
  `κ = 1`, `q = 2^{e₂}`, `W = s₂ f̄₂`, and a box `B3` with `λ = lam3 D`, `κ ∈ {1, 1 + 2ω}`, `q = 3^{e₃}`,
  `W = s₃ f̄₃`, `λ_3` periodic mod `f₃`, `s₂, s₃` units); `Loc3X E` the same at `3` alone for `λ̃_E`;
* **`glue_sextic`**: from `Loc23 D` (and `SF6 |D|`) a box datum with `λ = λ_D`,
  `Q = 2^{e₂} 3^{e₃} tcond|D|`, `κ = κ₃`, `f = f₂ f₃ tcond|D|` and

      W = ε_u · f̄,     ε_u = s₂ s₃ · λ_2(f₃ t) · λ_3(f₂ t) · λ_T(f₃)   (t = tcond |D|)      (`epsU`)

  (the cross terms of the CRT glue; `ε = Π ε_v` is false without them); `glue_sexticX` for `λ̃_E`
  (`ε_u = s₃ · λ̃_3(t) · λ_T(f₃)`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime lf lf_spec lf_prime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. Coprimality from prime divisors -/

theorem prime_dvd_mulN {p a b : ℕ} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have h' : (p : ℤ) ∣ (a : ℤ) * (b : ℤ) := by rw [← Nat.cast_mul]; exact Int.ofNat_dvd.mpr h
  rcases zdvd_mul hp _ _ h' with h1 | h1
  · exact Or.inl (Int.ofNat_dvd.mp h1)
  · exact Or.inr (Int.ofNat_dvd.mp h1)

theorem gcd_one_of {a b : ℕ} (ha : 0 < a) (h : ∀ p, IsPrime p → p ∣ a → p ∣ b → False) :
    Nat.gcd a b = 1 := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  rcases Nat.lt_or_ge (Nat.gcd a b) 2 with h2 | h2
  · omega
  · exfalso
    obtain ⟨-, hd, -⟩ := lf_spec h2
    exact h _ (lf_prime h2) (Nat.dvd_trans hd (Nat.gcd_dvd_left a b)) (Nat.dvd_trans hd (Nat.gcd_dvd_right a b))

theorem cop_of_gcd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Nat.gcd a b = 1) : Cop a b := by
  have e := Nat.gcd_eq_gcd_ab a b
  rw [h] at e
  have ha' : (a : ℤ) ≠ 0 := by omega
  have hb' : (b : ℤ) ≠ 0 := by omega
  have h1 := Int.emod_add_ediv (Nat.gcdB a b) a
  have h2 := Int.emod_add_ediv (Nat.gcdA a b) b
  refine ⟨(Nat.gcdB a b % (a : ℤ)).toNat, (Nat.gcdA a b % (b : ℤ)).toNat, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ ha')]
    refine ⟨-(Nat.gcdA a b) - b * (Nat.gcdB a b / a), ?_⟩
    push_cast at e
    linear_combination (b : ℤ) * h1 - e
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hb')]
    refine ⟨-(Nat.gcdB a b) - a * (Nat.gcdA a b / b), ?_⟩
    push_cast at e
    linear_combination (a : ℤ) * h2 - e

/-- **Coprime boxes**: no prime divides both moduli. -/
theorem cop_of_primes {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : ∀ p, IsPrime p → p ∣ a → p ∣ b → False) :
    Cop a b := cop_of_gcd ha hb (gcd_one_of ha h)

/-! ## 2. Peeling the least prime factor -/

theorem vsplit (l : ℕ) (hl : 2 ≤ l) : ∀ f N : ℕ, N ≤ f → 0 < N → ∃ e m : ℕ, N = l ^ e * m ∧ ¬ l ∣ m ∧ 0 < m
  | 0, N, hN, h0 => absurd h0 (by omega)
  | f + 1, N, hN, h0 => by
    by_cases h : N % l = 0
    · have hd : l ∣ N := Nat.dvd_of_mod_eq_zero h
      have hle : l ≤ N := Nat.le_of_dvd h0 hd
      have hlt : N / l < N := Nat.div_lt_self h0 (by omega)
      have hpos : 0 < N / l := Nat.div_pos hle (by omega)
      obtain ⟨e, m, h1, h2, h3⟩ := vsplit l hl f (N / l) (by omega) hpos
      refine ⟨e + 1, m, ?_, h2, h3⟩
      rw [pow_succ, ← Nat.mul_div_cancel' hd, h1]; ring
    · exact ⟨0, N, by rw [pow_zero, Nat.one_mul], fun hd => h (Nat.mod_eq_zero_of_dvd hd), h0⟩

/-- `N = l^{k+1} m` with `l^{k+1} m ∣ n`, `l = lf n`: then `lf N = l`. -/
theorem lf_pk {n l m : ℕ} (hn : 2 ≤ n) (hl : lf n = l) (hm0 : 0 < m) (k : ℕ) (hd : l ^ (k + 1) * m ∣ n) :
    lf (l ^ (k + 1) * m) = l ∧ 2 ≤ l ^ (k + 1) * m ∧ l ^ (k + 1) * m / l = l ^ k * m := by
  obtain ⟨hl2, -, hmin⟩ := lf_spec hn
  rw [hl] at hl2 hmin
  have e : l ^ (k + 1) * m = l * (l ^ k * m) := by rw [pow_succ]; ring
  have hpk : 0 < l ^ k * m := Nat.mul_pos (Nat.pow_pos (by omega)) hm0
  have hN2 : 2 ≤ l ^ (k + 1) * m := by
    rw [e]; exact Nat.le_trans hl2 (Nat.le_mul_of_pos_right l hpk)
  refine ⟨lf_eq hN2 hl2 ⟨l ^ k * m, e⟩ (fun d hd2 hdl hdd => hmin d hd2 hdl (Nat.dvd_trans hdd hd)), hN2, ?_⟩
  rw [e, Nat.mul_div_cancel_left _ (by omega)]

section PFK

variable {M : Type*} [CommRing M]

theorem pf_peelK (g : ℕ → M) {n l m : ℕ} (hn : 2 ≤ n) (hl : lf n = l) (hm0 : 0 < m) :
    ∀ k, l ^ k * m ∣ n → pf g (l ^ k * m) (l ^ k * m) = g l ^ k * pf g m m
  | 0, _ => by rw [pow_zero, Nat.one_mul, pow_zero, one_mul]
  | k + 1, hd => by
    obtain ⟨h1, h2, h3⟩ := lf_pk hn hl hm0 k hd
    rw [pf_peel g h2 h1, h3, pf_peelK g hn hl hm0 k (Nat.dvd_trans ⟨l, by rw [pow_succ]; ring⟩ hd), pow_succ]
    ring

end PFK

/-! ## 3. The tame conductor -/

/-- `Π_{ℓ ∣ n, ℓ ≥ 5, ℓ ≠ p} ℓ` along the least-factor factorisation (fuel `f`; `p` the previous factor). -/
def tqA : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f + 1, n, p => if 2 ≤ n then (if 5 ≤ lf n ∧ lf n ≠ p then lf n else 1) * tqA f (n / lf n) (lf n) else 1

/-- **The tame conductor** `tcond n = Π_{ℓ ∣ n, ℓ ≥ 5} ℓ`. -/
def tcond (n : ℕ) : ℕ := tqA n n 0

theorem tqA_fuel : ∀ f f' n p : ℕ, n ≤ f → n ≤ f' → tqA f n p = tqA f' n p
  | 0, f', n, p, hn, _ => by
    have e : n = 0 := by omega
    subst e
    cases f' with
    | zero => rfl
    | succ f' => unfold tqA; rw [if_neg (by decide)]
  | f + 1, 0, n, p, _, hn => by
    have e : n = 0 := by omega
    subst e; unfold tqA; rw [if_neg (by decide)]
  | f + 1, f' + 1, n, p, hn, hn' => by
    unfold tqA
    by_cases h2 : 2 ≤ n
    · rw [if_pos h2, if_pos h2]
      obtain ⟨-, -, -, hlt, -⟩ := TDLean.Millennium.BSD.QT.lf_facts h2
      rw [tqA_fuel f f' _ _ (by omega) (by omega)]
    · rw [if_neg h2, if_neg h2]

theorem tqA_step {N : ℕ} (hN : 2 ≤ N) (p : ℕ) :
    tqA N N p = (if 5 ≤ lf N ∧ lf N ≠ p then lf N else 1) * tqA (N / lf N) (N / lf N) (lf N) := by
  obtain ⟨-, -, -, hlt, -⟩ := TDLean.Millennium.BSD.QT.lf_facts hN
  obtain ⟨f, rfl⟩ : ∃ f, N = f + 1 := ⟨N - 1, by omega⟩
  have e : tqA (f + 1) (f + 1) p = if 2 ≤ f + 1 then (if 5 ≤ lf (f + 1) ∧ lf (f + 1) ≠ p then lf (f + 1) else 1) *
      tqA f ((f + 1) / lf (f + 1)) (lf (f + 1)) else 1 := rfl
  rw [e, if_pos hN, tqA_fuel f ((f + 1) / lf (f + 1)) _ _ (by omega) (le_refl _)]

theorem tqA_prev : ∀ f n p p' : ℕ, (2 ≤ n → lf n ≠ p ∧ lf n ≠ p') → tqA f n p = tqA f n p'
  | 0, _, _, _, _ => rfl
  | f + 1, n, p, p', h => by
    unfold tqA
    by_cases h2 : 2 ≤ n
    · rw [if_pos h2, if_pos h2]
      obtain ⟨hp, hp'⟩ := h h2
      by_cases h5 : 5 ≤ lf n
      · rw [if_pos ⟨h5, hp⟩, if_pos ⟨h5, hp'⟩]
      · rw [if_neg (fun h => h5 h.1), if_neg (fun h => h5 h.1)]
    · rw [if_neg h2, if_neg h2]

theorem tqA_pos : ∀ f n p : ℕ, 0 < tqA f n p
  | 0, _, _ => Nat.one_pos
  | f + 1, n, p => by
    unfold tqA
    by_cases h2 : 2 ≤ n
    · rw [if_pos h2]
      obtain ⟨-, hl2, -, -, -⟩ := TDLean.Millennium.BSD.QT.lf_facts h2
      refine Nat.mul_pos ?_ (tqA_pos f _ _)
      by_cases h5 : 5 ≤ lf n ∧ lf n ≠ p
      · rw [if_pos h5]; omega
      · rw [if_neg h5]; exact Nat.one_pos
    · rw [if_neg h2]; exact Nat.one_pos

theorem tqA_dvd : ∀ f n p q : ℕ, IsPrime q → q ∣ tqA f n p → 5 ≤ q ∧ q ∣ n
  | 0, _, _, q, hpq, hd => by
    exfalso; have := Nat.le_of_dvd Nat.one_pos hd; have := hpq.1; omega
  | f + 1, n, p, q, hpq, hd => by
    unfold tqA at hd
    by_cases h2 : 2 ≤ n
    · rw [if_pos h2] at hd
      obtain ⟨hlp, -, he, -, -⟩ := TDLean.Millennium.BSD.QT.lf_facts h2
      have hdl : lf n ∣ n := ⟨_, he⟩
      have hdm : n / lf n ∣ n := ⟨lf n, by rw [Nat.mul_comm]; exact he⟩
      rcases prime_dvd_mulN hpq hd with h1 | h1
      · by_cases h5 : 5 ≤ lf n ∧ lf n ≠ p
        · rw [if_pos h5] at h1
          rcases hlp.2 q h1 with e | e
          · exfalso; have := hpq.1; omega
          · rw [e]; exact ⟨h5.1, hdl⟩
        · rw [if_neg h5] at h1
          exfalso; have := Nat.le_of_dvd Nat.one_pos h1; have := hpq.1; omega
      · obtain ⟨a, b⟩ := tqA_dvd f _ _ q hpq h1
        exact ⟨a, Nat.dvd_trans b hdm⟩
    · rw [if_neg h2] at hd
      exfalso; have := Nat.le_of_dvd Nat.one_pos hd; have := hpq.1; omega

theorem tcond_pos (n : ℕ) : 0 < tcond n := tqA_pos n n 0

theorem tcond_dvd {n q : ℕ} (hq : IsPrime q) (hd : q ∣ tcond n) : 5 ≤ q ∧ q ∣ n := tqA_dvd n n 0 q hq hd

theorem tcond_one : tcond 1 = 1 := by unfold tcond tqA; rw [if_neg (by decide)]

theorem tqA_peelK {n l m : ℕ} (hn : 2 ≤ n) (hl : lf n = l) (hm0 : 0 < m) :
    ∀ k, l ^ k * m ∣ n → tqA (l ^ k * m) (l ^ k * m) l = tqA m m l
  | 0, _ => by rw [pow_zero, Nat.one_mul]
  | k + 1, hd => by
    obtain ⟨h1, h2, h3⟩ := lf_pk hn hl hm0 k hd
    rw [tqA_step h2, h1, if_neg (fun h => h.2 rfl), Nat.one_mul, h3,
      tqA_peelK hn hl hm0 k (Nat.dvd_trans ⟨l, by rw [pow_succ]; ring⟩ hd)]

/-- **Peeling the conductor**: `tcond (l^e m) = [l ≥ 5] l · tcond m` for `l = lf n`, `l ∤ m`. -/
theorem tcond_peel {n l e m : ℕ} (hn : 2 ≤ n) (hl : lf n = l) (he : 1 ≤ e) (hnm : n = l ^ e * m)
    (hlm : ¬ l ∣ m) (hm0 : 0 < m) : tcond n = (if 5 ≤ l then l else 1) * tcond m := by
  obtain ⟨hl2, -, -⟩ := lf_spec hn
  rw [hl] at hl2
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have hdiv : n / l = l ^ e' * m := by
    rw [hnm, show l ^ (e' + 1) * m = l * (l ^ e' * m) by rw [pow_succ]; ring, Nat.mul_div_cancel_left _ (by omega)]
  unfold tcond
  rw [tqA_step hn, hl, hdiv, tqA_peelK hn hl hm0 e' ⟨l, by rw [hnm, pow_succ]; ring⟩,
    tqA_prev m m l 0 (fun h2 => by
      obtain ⟨-, hd, -⟩ := lf_spec h2
      have := (lf_spec h2).1
      exact ⟨fun e => hlm (e ▸ hd), by omega⟩)]
  by_cases h5 : 5 ≤ l
  · rw [if_pos ⟨h5, by omega⟩, if_pos h5]
  · rw [if_neg (fun h => h5 h.1), if_neg h5]

/-! ## 4. The tame block -/

/-- The tame factor at `ℓ`: `tameF ℓ` for `ℓ ≥ 5`, else `1`. -/
def tg (z : ZW) (l : ℕ) : ZW := if 5 ≤ l then tameF l z else 1

theorem lamTm_eqtg (D : ℤ) (z : ZW) : lamTm D z = pf (tg z) D.natAbs D.natAbs := rfl

/-- No sixth power of a tame prime divides `n`. -/
def SF6 (n : ℕ) : Prop := ∀ l, IsPrime l → 5 ≤ l → ¬ l ^ 6 ∣ n

/-- `λ_T` at a rational integer prime to every tame prime of `n` is `1`. -/
theorem pf_tg_int {n : ℕ} {t : ℤ} (ht : ∀ l, IsPrime l → 5 ≤ l → l ∣ n → ¬ (l : ℤ) ∣ t) :
    pf (tg (t : ZW)) n n = 1 :=
  pf_prop (M := ZW) (fun x => x = 1) rfl (fun a b (ha : a = 1) (hb : b = 1) => by rw [ha, hb, one_mul]) _ n n (le_refl _) fun l hl hd => by
    show tg (t : ZW) l = 1
    unfold tg
    by_cases h5 : 5 ≤ l
    · rw [if_pos h5]; exact tameF_int hl h5 (ht l hl h5 hd)
    · rw [if_neg h5]

/-- **The tame block**: a box datum `(t, 1, t, Π_{ℓ^e ∥ n, ℓ ≥ 5} tameF ℓ ^ e, t)`, `t = tcond n`. -/
theorem tame_block : ∀ n, 0 < n → SF6 n → ∃ T : BoxD, T.q = tcond n ∧ T.κ = 1 ∧
    T.f = ((tcond n : ℕ) : ZW) ∧ T.W = ((tcond n : ℕ) : ZW) ∧ ∀ z, T.lam z = pf (tg z) n n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih hn hsf
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    exact ⟨unitBox, tcond_one.symm, rfl, by rw [tcond_one]; push_cast; rfl, by rw [tcond_one]; push_cast; rfl,
      fun z => (pf_one' _).symm⟩
  · obtain ⟨l, hl⟩ : ∃ l, lf n = l := ⟨_, rfl⟩
    obtain ⟨hl2, hln, -⟩ := lf_spec h2
    have hlp : IsPrime l := hl ▸ lf_prime h2
    rw [hl] at hl2 hln
    obtain ⟨e, m, hnm, hlm, hm0⟩ := vsplit l hl2 n n (le_refl _) hn
    have he : 1 ≤ e := by
      rcases Nat.lt_or_ge e 1 with h | h
      · exfalso; obtain rfl : e = 0 := by omega
        rw [pow_zero, Nat.one_mul] at hnm; rw [hnm] at hln; exact hlm hln
      · exact h
    have hmn : m < n := by
      rw [hnm]
      have : l ≤ l ^ e := by
        obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
        rw [pow_succ]; exact Nat.le_mul_of_pos_left l (Nat.pow_pos (by omega))
      have := Nat.mul_le_mul_right m this
      have := Nat.mul_le_mul_right m hl2
      omega
    have hmd : m ∣ n := ⟨l ^ e, by rw [hnm]; ring⟩
    have hsfm : SF6 m := fun l' hl' h5 hd => hsf l' hl' h5 (Nat.dvd_trans hd hmd)
    obtain ⟨T, hTq, hTκ, hTf, hTW, hTl⟩ := ih m hmn hm0 hsfm
    have hpf : ∀ z, pf (tg z) n n = tg z l ^ e * pf (tg z) m m := fun z => by
      have := pf_peelK (tg z) h2 hl hm0 e (by rw [← hnm])
      rwa [← hnm] at this
    have htc := tcond_peel h2 hl he hnm hlm hm0
    by_cases h5 : 5 ≤ l
    · have he6 : e < 6 := by
        rcases Nat.lt_or_ge e 6 with h | h
        · exact h
        · exfalso; exact hsf l hlp h5 (Nat.dvd_trans (Nat.pow_dvd_pow l h) ⟨m, hnm⟩)
      have he6' : e % 6 ≠ 0 := fun h => (show False by omega)
      have hcop : Cop (locT hlp h5 he6').q T.q := by
        refine cop_of_primes (by show 0 < l; omega) T.hq fun p hp hpl hpT => ?_
        have hpl' : p ∣ l := hpl
        rw [hTq] at hpT
        have hpm := (tcond_dvd hp hpT).2
        rcases hlp.2 p hpl' with e1 | e1
        · have := hp.1; omega
        · rw [e1] at hpm; exact hlm hpm
      have hndl : ∀ l', IsPrime l' → 5 ≤ l' → l' ∣ m → ¬ (l' : ℤ) ∣ ((l : ℕ) : ℤ) := fun l' hl' _ hd hdl => by
        rcases hlp.2 l' (Int.ofNat_dvd.mp hdl) with e1 | e1
        · have := hl'.1; omega
        · rw [e1] at hd; exact hlm hd
      have hndt : ¬ (l : ℤ) ∣ ((tcond m : ℕ) : ℤ) := fun hd => hlm (tcond_dvd hlp (Int.ofNat_dvd.mp hd)).2
      refine ⟨BoxD.glue2 (locT hlp h5 he6').toBoxD T hcop (Or.inl rfl), ?_, ?_, ?_, ?_, ?_⟩
      · show l * T.q = tcond n
        rw [htc, if_pos h5, hTq]
      · show (1 : ZW) * T.κ = 1
        rw [hTκ, _root_.one_mul]
      · show ((l : ℕ) : ZW) * T.f = ((tcond n : ℕ) : ZW)
        rw [hTf, htc, if_pos h5]; push_cast; ring
      · show (((l : ℕ) : ZW) * lamT l e T.f) * (T.W * T.lam ((l : ℕ) : ZW)) = ((tcond n : ℕ) : ZW)
        have e1 : lamT l e T.f = 1 := by
          unfold lamT
          rw [hTf, ← Int.cast_natCast (R := ZW) (tcond m), tameF_int hlp h5 hndt, one_pow]
        have e2 : T.lam ((l : ℕ) : ZW) = 1 := by
          rw [hTl, ← Int.cast_natCast (R := ZW) l]; exact pf_tg_int hndl
        rw [e1, e2, hTW, htc, if_pos h5]; push_cast; ring
      · intro z
        show lamT l e z * T.lam z = pf (tg z) n n
        rw [hTl, hpf]
        unfold lamT tg; rw [if_pos h5]
    · refine ⟨T, by rw [hTq, htc, if_neg h5, Nat.one_mul], hTκ, by rw [hTf, htc, if_neg h5, Nat.one_mul],
        by rw [hTW, htc, if_neg h5, Nat.one_mul], fun z => ?_⟩
      rw [hTl, hpf]
      unfold tg; rw [if_neg h5, one_pow, one_mul]

/-! ## 5. The interface for the places `2` and `3` -/

/-- **The local data at `2` and `3`** of `λ_D` (delivered by the local agents). -/
structure Loc23 (D : ℤ) where
  B2 : BoxD
  B3 : BoxD
  e2 : ℕ
  e3 : ℕ
  s2 : ZW
  s3 : ZW
  lam2e : B2.lam = lam2 D
  lam3e : B3.lam = lam3 D
  q2 : B2.q = 2 ^ e2
  q3 : B3.q = 3 ^ e3
  κ2 : B2.κ = 1
  κ3 : B3.κ = 1 ∨ B3.κ = kapW
  W2 : B2.W = s2 * cjW B2.f
  W3 : B3.W = s3 * cjW B3.f
  s2u : UZ s2
  s2n : s2 ≠ 0
  s3u : UZ s3
  s3n : s3 ≠ 0
  per3 : ∀ z t : ZW, B3.lam (z + B3.f * t) = B3.lam z

/-- **The local data at `3`** of `λ̃_E` (class `D = 16E`, `E` odd: no place `2`). -/
structure Loc3X (E : ℤ) where
  B3 : BoxD
  e3 : ℕ
  s3 : ZW
  lam3e : B3.lam = lam3X E
  q3 : B3.q = 3 ^ e3
  κ3 : B3.κ = 1 ∨ B3.κ = kapW
  W3 : B3.W = s3 * cjW B3.f
  s3u : UZ s3
  s3n : s3 ≠ 0
  per3 : ∀ z t : ZW, B3.lam (z + B3.f * t) = B3.lam z

/-- `t = tcond |D|` as an element of `ℤ[ω]`. -/
abbrev tW (D : ℤ) : ZW := ((tcond D.natAbs : ℕ) : ZW)

/-- **The unit in `W = ε_u f̄`**: `s₂ s₃ · λ_2(f₃ t) · λ_3(f₂ t) · λ_T(f₃)`. -/
def epsU {D : ℤ} (H : Loc23 D) : ZW :=
  H.s2 * H.s3 * lam2 D (H.B3.f * tW D) * lam3 D (H.B2.f * tW D) * lamTm D H.B3.f

/-- The unit for `λ̃_E`: `s₃ · λ̃_3(t) · λ_T(f₃)`. -/
def epsUX {E : ℤ} (H : Loc3X E) : ZW := H.s3 * lam3X E (tW E) * lamTm E H.B3.f

theorem prime_dvd_pow2 {p e : ℕ} (hp : IsPrime p) (h : p ∣ 2 ^ e) : p = 2 :=
  prime_dvd_ppow isPrime2 hp e h

theorem prime_dvd_pow3 {p e : ℕ} (hp : IsPrime p) (h : p ∣ 3 ^ e) : p = 3 :=
  prime_dvd_ppow isPrime3 hp e h

theorem pow_pos' (a e : ℕ) (ha : 0 < a) : 0 < a ^ e := Nat.pow_pos ha

/-- `λ_T(2^e) = 1`. -/
theorem lamTm_two_pow (D : ℤ) (e : ℕ) : lamTm D (((2 ^ e : ℕ) : ℤ) : ZW) = 1 := by
  rw [lamTm_eqtg]
  refine pf_tg_int fun l hl h5 _ hd => ?_
  have := prime_dvd_pow2 hl (Int.ofNat_dvd.mp hd); omega

/-- **The global box datum of `λ_D`** from the local data at `2`, `3` and the tame block. -/
theorem glue_sextic {D : ℤ} (hD : D ≠ 0) (hsf : SF6 D.natAbs) (H : Loc23 D) :
    ∃ B : BoxD, B.q = 2 ^ H.e2 * (3 ^ H.e3 * tcond D.natAbs) ∧ B.κ = H.B3.κ ∧
      B.f = H.B2.f * (H.B3.f * tW D) ∧ (∀ z, B.lam z = lamD D z) ∧ B.W = epsU H * cjW B.f ∧
      ∀ z t : ZW, B.lam (z + B.f * t) = B.lam z := by
  obtain ⟨T, hTq, hTκ, hTf, hTW, hTl⟩ := tame_block D.natAbs (Int.natAbs_pos.mpr hD) hsf
  have h3T : Cop H.B3.q T.q := by
    refine cop_of_primes H.B3.hq T.hq fun p hp h3 hT => ?_
    rw [H.q3] at h3; rw [hTq] at hT
    have := prime_dvd_pow3 hp h3; have := (tcond_dvd hp hT).1; omega
  let G3 := BoxD.glue2 H.B3 T h3T (Or.inr hTκ)
  have h2G : Cop H.B2.q G3.q := by
    refine cop_of_primes H.B2.hq G3.hq fun p hp h2 hG => ?_
    rw [H.q2] at h2
    have hp2 := prime_dvd_pow2 hp h2
    have hG' : p ∣ H.B3.q * T.q := hG
    rw [H.q3, hTq] at hG'
    rcases prime_dvd_mulN hp hG' with h | h
    · have := prime_dvd_pow3 hp h; omega
    · have := (tcond_dvd hp h).1; omega
  have hf2 : H.B2.f = (((2 ^ H.e2 : ℕ) : ℤ) : ZW) := by
    have := H.B2.hκf; rw [H.κ2, _root_.one_mul, H.q2] at this; rw [this, Int.cast_natCast]
  refine ⟨BoxD.glue2 H.B2 G3 h2G (Or.inl H.κ2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show H.B2.q * (H.B3.q * T.q) = _
    rw [H.q2, H.q3, hTq]
  · show H.B2.κ * (H.B3.κ * T.κ) = _
    rw [H.κ2, hTκ, _root_.one_mul, _root_.mul_one]
  · show H.B2.f * (H.B3.f * T.f) = _
    rw [hTf]
  · intro z
    show H.B2.lam z * (H.B3.lam z * T.lam z) = lamD D z
    rw [H.lam2e, H.lam3e, hTl, lamD_regroup hD z, ← lamTm_eqtg]; ring
  · show (H.B2.W * H.B2.lam (H.B3.f * T.f)) *
        (((H.B3.W * H.B3.lam T.f) * (T.W * T.lam H.B3.f)) * (H.B3.lam H.B2.f * T.lam H.B2.f)) =
      epsU H * cjW (H.B2.f * (H.B3.f * T.f))
    have e1 : T.lam H.B2.f = 1 := by rw [hTl, hf2, ← lamTm_eqtg]; exact lamTm_two_pow D H.e2
    have e2 : H.B3.lam T.f * H.B3.lam H.B2.f = lam3 D (H.B2.f * tW D) := by
      rw [H.lam3e, hTf, ← lam3_mul, _root_.mul_comm]
    have e3 : cjW T.f = tW D := by
      rw [hTf]; refine ZW.ext ?_ ?_ <;> simp only [cjW, re_natCast, im_natCast, sub_zero, neg_zero]
    have e4 : T.lam H.B3.f = lamTm D H.B3.f := by rw [hTl]; rfl
    rw [H.W2, H.W3, hTW, e1, e4, cjW_mul, cjW_mul, e3, H.lam2e, H.lam3e, hTf]
    unfold epsU
    rw [_root_.mul_comm H.B2.f (tW D), lam3_mul]
    ring
  · intro z t
    show H.B2.lam (z + H.B2.f * (H.B3.f * T.f) * t) * (H.B3.lam (z + H.B2.f * (H.B3.f * T.f) * t) *
      T.lam (z + H.B2.f * (H.B3.f * T.f) * t)) = H.B2.lam z * (H.B3.lam z * T.lam z)
    have hfq2 : H.B2.f = ((H.B2.q : ℕ) : ZW) := by
      have := H.B2.hκf; rwa [H.κ2, _root_.one_mul] at this
    have hfqT : T.f = ((T.q : ℕ) : ZW) := by rw [hTf, hTq]
    rw [H.B2.cong _ z ⟨H.B3.f * T.f * t, by rw [hfq2]; push_cast; ring⟩,
      show z + H.B2.f * (H.B3.f * T.f) * t = z + H.B3.f * (H.B2.f * T.f * t) by ring, H.per3,
      T.cong _ z ⟨H.B2.f * H.B3.f * t, by rw [hfqT]; push_cast; ring⟩]

/-- **The global box datum of `λ̃_E`** (`E` odd) from the local datum at `3` and the tame block. -/
theorem glue_sexticX {E : ℤ} (hE : E % 2 = 1) (hsf : SF6 E.natAbs) (H : Loc3X E) :
    ∃ B : BoxD, B.q = 3 ^ H.e3 * tcond E.natAbs ∧ B.κ = H.B3.κ ∧
      B.f = H.B3.f * tW E ∧ (∀ z, B.lam z = lamX E z) ∧ B.W = epsUX H * cjW B.f ∧
      ∀ z t : ZW, B.lam (z + B.f * t) = B.lam z := by
  have hE0 : E ≠ 0 := fun h => by rw [h] at hE; exact absurd hE (by decide)
  obtain ⟨T, hTq, hTκ, hTf, hTW, hTl⟩ := tame_block E.natAbs (Int.natAbs_pos.mpr hE0) hsf
  have h3T : Cop H.B3.q T.q := by
    refine cop_of_primes H.B3.hq T.hq fun p hp h3 hT => ?_
    rw [H.q3] at h3; rw [hTq] at hT
    have := prime_dvd_pow3 hp h3; have := (tcond_dvd hp hT).1; omega
  refine ⟨BoxD.glue2 H.B3 T h3T (Or.inr hTκ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show H.B3.q * T.q = _
    rw [H.q3, hTq]
  · show H.B3.κ * T.κ = _
    rw [hTκ, _root_.mul_one]
  · show H.B3.f * T.f = _
    rw [hTf]
  · intro z
    show H.B3.lam z * T.lam z = lamX E z
    rw [H.lam3e, hTl, lamX_regroup hE z, ← lamTm_eqtg]
  · show (H.B3.W * H.B3.lam T.f) * (T.W * T.lam H.B3.f) = epsUX H * cjW (H.B3.f * T.f)
    have e3 : cjW T.f = tW E := by
      rw [hTf]; refine ZW.ext ?_ ?_ <;> simp only [cjW, re_natCast, im_natCast, sub_zero, neg_zero]
    have e4 : T.lam H.B3.f = lamTm E H.B3.f := by rw [hTl]; rfl
    rw [H.W3, hTW, e4, cjW_mul, e3, H.lam3e, hTf]
    unfold epsUX
    ring
  · intro z t
    show H.B3.lam (z + H.B3.f * T.f * t) * T.lam (z + H.B3.f * T.f * t) = H.B3.lam z * T.lam z
    have hfqT : T.f = ((T.q : ℕ) : ZW) := by rw [hTf, hTq]
    rw [show z + H.B3.f * T.f * t = z + H.B3.f * (T.f * t) by ring, H.per3,
      T.cong _ z ⟨H.B3.f * t, by rw [hfqT]; push_cast; ring⟩]

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cop_of_primes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cop_of_primes

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.tame_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.tame_block

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.glue_sextic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.glue_sextic

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.glue_sexticX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.glue_sexticX
