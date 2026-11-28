/-
  TDLean.TypeSys.PrimeCert -- **certified primes** in `λP2` with `nat`, its recursor and large elimination.

  * A trial-division test `isPrimeP : nat → nat`, written with the small recursor only (`mcT`, `notD`, `okT`,
    `primeT`). Each step function uses the recursive result at most once, so leftmost-outermost reduction does
    not duplicate work. The divisibility test counts down modulo `e + 1` (`mcL`: zero exactly at multiples).
  * **`prime_conv`**: `isPrimeP n̄` converts to the numeral `primeL n`, and **`primeL_spec`**: `primeL n = 1` iff
    `n` is prime (`IsPrime`: `2 ≤ n` and only `1`, `n` divide it).
  * **`leibniz_sound`**: a closed proof of Leibniz `a = b` gives `a` and `b` convertible. This comes from the
    realizability model (`fundL`), with the family "convertible to `a`" for the predicate.
  * **`certifies`**: every closed term of type `isPrimeP n̄ = 1̄` makes `n` prime.
  * **`prime*_check`**: certificates `refl : isPrimeP n̄ = 1̄`, accepted by the kernel-run checker of
    `LargeTy.lean`. The checker decides the conversion, so it runs the test.
  The certificate means "prime" through the Lean theorem `certifies`. Inside the system it states only that a
  computation returns `1`.
-/
import TDLean.TypeSys.LargeInd

namespace TDLean.TypeSys.PL

open Tm

namespace Pc

theorem lift_num (d c : Nat) : ∀ n : Nat, lift d c (num n) = num n
  | 0 => rfl
  | n + 1 => by simp only [num, lift, lift_num d c n]

theorem inst_num (j : Nat) (t : Tm) : ∀ n : Nat, inst j t (num n) = num n
  | 0 => rfl
  | n + 1 => by simp only [num, inst, inst_num j t n]

/-! ## The program -/

/-- The constant motive `λ_ : nat. nat`. -/
def K : Tm := lam nat nat

/-- `mcT e n`: start at `0`, and `n` times step `0 ↦ e`, `c + 1 ↦ c`; it is `0` exactly when `e + 1 ∣ n`. -/
def mcT (e n : Tm) : Tm :=
  nrec K zero (lam nat (lam nat (nrec K (lift 2 0 e) (lam nat (lam nat (var 1))) (var 0)))) n

/-- `notD p k`: `1` when `k + 2` does not divide `p`, else `0`. -/
def notD (p k : Tm) : Tm := nrec K zero (lam nat (lam nat (num 1))) (mcT (succ k) p)

/-- `okT p r`: `1` when no `d` with `2 ≤ d ≤ r + 1` divides `p`, else `0`. -/
def okT (p r : Tm) : Tm :=
  nrec K (num 1) (lam nat (lam nat (nrec K zero (lam nat (lam nat (notD (lift 4 0 p) (var 3)))) (var 0)))) r

/-- `primeT p`: `0` at `0` and `1`; `okT p (p - 2)` from `2` on. -/
def primeT (p : Tm) : Tm :=
  nrec K zero (lam nat (lam nat (nrec K zero (lam nat (lam nat (okT (lift 4 0 p) (var 1)))) (var 1)))) p

/-- **The primality test**, a closed term of type `nat → nat`. -/
def isPrimeP : Tm := lam nat (primeT (var 0))

/-! ## What it computes -/

def mcL (e : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => match mcL e n with
    | 0 => e
    | k + 1 => k

def okL (p : Nat) : Nat → Nat
  | 0 => 1
  | r + 1 => match okL p r with
    | 0 => 0
    | _ + 1 => match mcL (r + 1) p with
      | 0 => 0
      | _ + 1 => 1

def primeL : Nat → Nat
  | 0 => 0
  | 1 => 0
  | r + 2 => okL (r + 2) r

/-! ## Conversions -/

theorem beta2 (A B b u v : Tm) : Conv (app (app (lam A (lam B b)) u) v) (inst 0 v (inst 1 u b)) :=
  .trans (.step (Step.appL _ (Step.beta _ _ _))) (.step (Step.beta _ _ _))

theorem rec_cong (P a f : Tm) {n n' : Tm} (h : Conv n n') : Conv (nrec P a f n) (nrec P a f n') :=
  conv_map (F := fun x => nrec P a f x) (fun s => Step.recN _ _ _ s) h

/-- One ι-step at a successor, then the two β-steps of the step function. -/
theorem rec_succ (P a A B b n : Tm) :
    Conv (nrec P a (lam A (lam B b)) (succ n)) (inst 0 (nrec P a (lam A (lam B b)) n) (inst 1 n b)) :=
  .trans (.step (Step.is _ _ _ _)) (beta2 _ _ _ _ _)

theorem mc_conv (e : Nat) : ∀ n : Nat, Conv (mcT (num e) (num n)) (num (mcL e n))
  | 0 => .step (Step.iz _ _ _)
  | n + 1 => by
    have h1 := rec_succ K zero nat nat
      (nrec K (lift 2 0 (num e)) (lam nat (lam nat (var 1))) (var 0)) (num n)
    have ih := mc_conv e n
    simp [mcT, inst, lift, K, lift_num, inst_num,] at h1 ih ⊢
    refine h1.trans ((rec_cong _ _ _ ih).trans ?_)
    cases hm : mcL e n with
    | zero =>
      rw [show mcL e (n + 1) = e by simp [mcL, hm]]
      exact .step (Step.iz _ _ _)
    | succ k =>
      rw [show mcL e (n + 1) = k by simp [mcL, hm]]
      have h2 := rec_succ K (num e) nat nat (var 1) (num k)
      simp [inst, K, lift_num, inst_num,] at h2
      exact h2

theorem notD_conv (p k : Nat) :
    Conv (notD (num p) (num k)) (num (match mcL (k + 1) p with | 0 => 0 | _ + 1 => 1)) := by
  have ih := mc_conv (k + 1) p
  simp [notD, mcT, lift, K, lift_num] at ih ⊢
  refine (rec_cong _ _ _ ih).trans ?_
  cases mcL (k + 1) p with
  | zero => exact .step (Step.iz _ _ _)
  | succ j =>
    have h2 := rec_succ K zero nat nat (num 1) (num j)
    simp [K, inst_num] at h2
    exact h2

theorem ok_conv (p : Nat) : ∀ r : Nat, Conv (okT (num p) (num r)) (num (okL p r))
  | 0 => .step (Step.iz _ _ _)
  | r + 1 => by
    have h1 := rec_succ K (num 1) nat nat
      (nrec K zero (lam nat (lam nat (notD (lift 4 0 (num p)) (var 3)))) (var 0)) (num r)
    have ih := ok_conv p r
    simp [okT, notD, mcT, inst, lift, K, lift_num, inst_num,] at h1 ih ⊢
    refine h1.trans ((rec_cong _ _ _ ih).trans ?_)
    cases hm : okL p r with
    | zero =>
      rw [show okL p (r + 1) = 0 by simp [okL, hm]]
      exact .step (Step.iz _ _ _)
    | succ j =>
      rw [show okL p (r + 1) = (match mcL (r + 1) p with | 0 => 0 | _ + 1 => 1) by simp [okL, hm]]
      have h2 := rec_succ K zero nat nat (notD (num p) (num r)) (num j)
      have h3 := notD_conv p r
      simp [notD, mcT, inst, lift, K, lift_num, inst_num,] at h2 h3
      exact h2.trans h3

theorem prime_conv : ∀ p : Nat, Conv (primeT (num p)) (num (primeL p))
  | 0 => .step (Step.iz _ _ _)
  | 1 => by
    have h1 := rec_succ K zero nat nat
      (nrec K zero (lam nat (lam nat (okT (lift 4 0 (num 1)) (var 1)))) (var 1)) zero
    simp [primeT, okT, notD, mcT, inst, lift, K, lift_num, inst_num,] at h1 ⊢
    exact h1.trans (.step (Step.iz _ _ _))
  | r + 2 => by
    have h1 := rec_succ K zero nat nat
      (nrec K zero (lam nat (lam nat (okT (lift 4 0 (num (r + 2))) (var 1)))) (var 1)) (num (r + 1))
    have h2 := rec_succ K zero nat nat (okT (lift 4 0 (num (r + 2))) (var 1)) (num r)
    have h3 := ok_conv (r + 2) r
    simp [primeT, okT, notD, mcT, inst, lift, K, lift_num, inst_num,] at h1 h2 h3 ⊢
    exact h1.trans (h2.trans h3)

theorem isPrime_conv (p : Nat) : Conv (app isPrimeP (num p)) (num (primeL p)) := by
  have h := Conv.step (Step.beta nat (primeT (var 0)) (num p))
  have h2 := prime_conv p
  simp [primeT, okT, notD, mcT, inst, lift, K, lift_num, inst_num,] at h h2
  exact h.trans h2

/-! ## The test is correct -/

theorem mcL_spec (e : Nat) : ∀ n : Nat, (mcL e n + n) % (e + 1) = 0 ∧ mcL e n ≤ e
  | 0 => by simp [mcL]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := mcL_spec e n
    show ((match mcL e n with | 0 => e | k + 1 => k) + (n + 1)) % (e + 1) = 0 ∧
      (match mcL e n with | 0 => e | k + 1 => k) ≤ e
    revert h1 h2
    cases mcL e n with
    | zero =>
      intro h1 _
      refine ⟨?_, Nat.le_refl e⟩
      rw [show e + (n + 1) = n + (e + 1) by omega, Nat.add_mod_right]
      simpa using h1
    | succ k =>
      intro h1 h2
      exact ⟨by rw [show k + (n + 1) = k + 1 + n by omega]; exact h1, show k ≤ e by omega⟩

theorem mcL_zero_iff (e n : Nat) : mcL e n = 0 ↔ (e + 1) ∣ n := by
  obtain ⟨h1, h2⟩ := mcL_spec e n
  constructor
  · intro h; rw [h, Nat.zero_add] at h1; exact Nat.dvd_of_mod_eq_zero h1
  · intro h
    have h3 : mcL e n % (e + 1) = 0 := by
      rw [← Nat.add_mod_mod, Nat.mod_eq_zero_of_dvd h, Nat.add_zero] at h1; exact h1
    rw [Nat.mod_eq_of_lt (by omega)] at h3
    exact h3

theorem okL_spec (p : Nat) : ∀ r : Nat,
    (okL p r = 1 ↔ ∀ d, 2 ≤ d → d ≤ r + 1 → ¬ d ∣ p) ∧ (okL p r = 0 ∨ okL p r = 1)
  | 0 => ⟨⟨fun _ d h1 h2 => absurd h2 (by omega), fun _ => rfl⟩, .inr rfl⟩
  | r + 1 => by
    obtain ⟨ih, h01⟩ := okL_spec p r
    show ((match okL p r with | 0 => 0 | _ + 1 => (match mcL (r + 1) p with | 0 => 0 | _ + 1 => 1)) = 1 ↔ _) ∧
      ((match okL p r with | 0 => 0 | _ + 1 => (match mcL (r + 1) p with | 0 => 0 | _ + 1 => 1)) = 0 ∨
       (match okL p r with | 0 => 0 | _ + 1 => (match mcL (r + 1) p with | 0 => 0 | _ + 1 => 1)) = 1)
    rcases h01 with h0 | h1
    · rw [h0]
      refine ⟨⟨fun h => (nomatch h), fun h => ?_⟩, .inl rfl⟩
      have := ih.2 (fun d a b => h d a (by omega))
      rw [h0] at this; exact nomatch this
    · rw [h1]
      have hd := mcL_zero_iff (r + 1) p
      cases hm : mcL (r + 1) p with
      | zero =>
        refine ⟨⟨fun h => (nomatch h), fun h => ?_⟩, .inl rfl⟩
        exact absurd (hd.1 hm) (h (r + 2) (by omega) (by omega))
      | succ j =>
        refine ⟨⟨fun _ d a b => ?_, fun _ => rfl⟩, .inr rfl⟩
        rcases Nat.lt_or_ge d (r + 2) with hl | hl
        · exact ih.1 h1 d a (by omega)
        · have : d = r + 2 := by omega
          subst this
          intro hdv; rw [hd.2 hdv] at hm; exact nomatch hm

/-- Primality, in core Lean terms. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem primeL_spec : ∀ p : Nat, primeL p = 1 ↔ IsPrime p
  | 0 => ⟨fun h => (nomatch h), fun h => absurd h.1 (by omega)⟩
  | 1 => ⟨fun h => (nomatch h), fun h => absurd h.1 (by omega)⟩
  | r + 2 => by
    show okL (r + 2) r = 1 ↔ _
    rw [(okL_spec (r + 2) r).1]
    constructor
    · intro h
      refine ⟨by omega, fun d hd => ?_⟩
      have hle := Nat.le_of_dvd (by omega) hd
      have hpos : d ≠ 0 := by rintro rfl; rw [Nat.zero_dvd] at hd; omega
      by_cases h1 : d = 1
      · exact .inl h1
      · by_cases h2 : d = r + 2
        · exact .inr h2
        · exact absurd hd (h d (by omega) (by omega))
    · intro h d a b hd
      rcases h.2 d hd with e | e <;> omega

/-! ## Leibniz equality is sound for conversion -/

/-- Leibniz equality `a = b` at `nat`, for closed `a`, `b`. -/
def EqT (a b : Tm) : Tm := pi (pi nat (srt 0)) (pi (app (var 0) (lift 1 0 a)) (app (var 1) (lift 2 0 b)))

/-- Its proof by reflexivity. -/
def reflT (a : Tm) : Tm := lam (pi nat (srt 0)) (lam (app (var 0) (lift 1 0 a)) (var 0))

theorem sub_lift_id {σ : Nat → Tm} {j : Nat} (h : ∀ i, σ (i + j) = var i) (a : Tm) : sub σ 0 (lift j 0 a) = a := by
  rw [sub_lift0, show (fun i => σ (i + j)) = var from funext h, sub_id]

/-- **A closed proof of `a = b` makes `a` and `b` convertible**, by the realizability model. -/
theorem leibniz_sound {p a b : Tm} (d : Der lamPL [] p (EqT a b)) : Conv a b := by
  have h := fundL d (fun _ => top) var (fun _ => vok_top) trivial
  unfold EqT at h
  rw [ip_pi_k rfl] at h
  let g : Val := fun args _ => match args with
    | x :: _ => Conv a x
    | [] => True
  have hg : VOK g := by
    refine ⟨fun _ _ _ _ h => h, fun args args' hl => ?_⟩
    cases hl with
    | nil => rfl
    | cons hc _ =>
      funext _
      exact propext ⟨fun h => h.trans hc, fun h => h.trans hc.symm⟩
  have hS : ip (pi nat (srt 0)) (fun _ => top) var [] (lam nat (srt 0)) := by
    rw [ip_pi_t rfl]; exact fun _ _ => trivial
  have h2 := h _ hS g hg
  rw [ip_pi_t rfl] at h2
  have ea : sub (scons (lam nat (srt 0)) var) 0 (lift 1 0 a) = a := sub_lift_id (fun _ => rfl) a
  have h3 := h2 a (show g [sub (scons (lam nat (srt 0)) var) 0 (lift 1 0 a)] a by
    rw [ea]; exact Conv.refl a)
  have eb : sub (scons a (scons (lam nat (srt 0)) var)) 0 (lift 2 0 b) = b := sub_lift_id (fun _ => rfl) b
  change g [sub (scons a (scons (lam nat (srt 0)) var)) 0 (lift 2 0 b)] (app (app (sub var 0 p) (lam nat (srt 0))) a) at h3
  rw [eb] at h3
  exact h3

/-! ## Certificates -/

/-- **A certificate makes its number prime**: a closed term of type `isPrimeP n̄ = 1̄` (Leibniz). -/
theorem certifies {n : Nat} {c : Tm} (d : Der lamPL [] c (EqT (app isPrimeP (num n)) (num 1))) : IsPrime n := by
  have h := (isPrime_conv n).symm.trans (leibniz_sound d)
  exact (primeL_spec n).1 (num_inj h)

theorem isPrimeP_check : checks lamPL 100 60 isPrimeP (pi nat nat) = true := by decide +kernel

theorem prime7_check : checks lamPL 2000 60 (reflT (num 1)) (EqT (app isPrimeP (num 7)) (num 1)) = true := by
  decide +kernel

theorem prime7 : IsPrime 7 := certifies (checks_sound prime7_check)

theorem prime13_check : checks lamPL 5000 60 (reflT (num 1)) (EqT (app isPrimeP (num 13)) (num 1)) = true := by
  decide +kernel

theorem prime13 : IsPrime 13 := certifies (checks_sound prime13_check)

end Pc

end TDLean.TypeSys.PL
