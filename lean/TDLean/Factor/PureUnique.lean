/-
  TDLean.Factor.PureUnique -- **unique factorisation with no axioms at all**: graphs are the
  positive integers, both ways as data.

  * `divmod_exists`: division with remainder, by induction (no `%` lemmas: they use `propext`);
  * `dvd_of_dvd_add`: `p ∣ x + y`, `p ∣ x` ⇒ `p ∣ y`;
  * **`euclid_lemma`**: `p` prime, `p ∣ a·b` ⇒ `p ∣ a ∨ p ∣ b`, with the disjunct *decided*. The
    proof is gcd-free: for `0 < a < p`, write `p = aq + r`; then `p ∣ r·b` with `0 < r < a`, so
    strong induction on `a` ends at `a = 1`;
  * `not_dvd_evalFrom`: `pᵢ` divides no product of powers of `pⱼ`, `j > i`;
  * `pow_cancel`: `pᵃX = pᵇY` with `p ∤ X, Y` ⇒ `a = b`, `X = Y`;
  * **`eval_injective`**: `eval v = eval w ⇒ v ≈ w`, so **`eval v = eval w ⇒ norm v = norm w`**
    (literal equality of canonical forms);
  * `ofNat`: factorisation by least-factor recursion (fuel, no well-founded recursion);
    **`eval_ofNat`**: `eval (ofNat n) = n` for `n > 0`, and `norm (ofNat (eval v)) = norm v`;
  * **`extends_iff_dvd`**: `Extends a b ↔ eval a ∣ eval b`.

  Guards: `TDLean/Audit/FactorWave13.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.Factor.PureEval

namespace TDLean.Factor.Pure

open TDLean.Factor.EuclidLoop

/-! ### Arithmetic -/

theorem add_left_cancel' : ∀ {a b c : Nat}, a + b = a + c → b = c
  | 0, b, c, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, b, c, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact add_left_cancel' (Nat.succ.inj h)

theorem add_mul' (x y b : Nat) : (x + y) * b = x * b + y * b := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm b x, Nat.mul_comm b y]

theorem mul_lt_mul_left' {x c d : Nat} (hx : 0 < x) (h : c < d) : x * c < x * d := by
  have h1 := Nat.mul_le_mul_left x (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left hx _)) h1

theorem mul_left_cancel' {x c d : Nat} (hx : 0 < x) (h : x * c = x * d) : c = d := by
  cases Nat.lt_trichotomy c d with
  | inl hlt => exact absurd (h ▸ mul_lt_mul_left' hx hlt) (Nat.lt_irrefl _)
  | inr h' =>
    cases h' with
    | inl e => exact e
    | inr hgt => exact absurd (h ▸ mul_lt_mul_left' hx hgt) (Nat.lt_irrefl _)

/-- **Division with remainder**, by induction. -/
theorem divmod_exists {p : Nat} (hp : 0 < p) : ∀ a, ∃ q r, a = p * q + r ∧ r < p
  | 0 => ⟨0, 0, rfl, hp⟩
  | a + 1 =>
    match divmod_exists hp a with
    | ⟨q, r, e, hr⟩ =>
      match Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hr) with
      | .inl e' =>
        have e'' : r + 1 = p := e'
        ⟨q + 1, 0, by rw [e, Nat.add_assoc, e'', Nat.mul_succ]; rfl, hp⟩
      | .inr hlt => ⟨q, r + 1, by rw [e]; rfl, hlt⟩

theorem dvd_of_dvd_add {p x y : Nat} (h1 : p ∣ x + y) (h2 : p ∣ x) : p ∣ y :=
  match h1, h2 with
  | ⟨b, hb⟩, ⟨a, ha⟩ => by
    cases Nat.eq_zero_or_pos p with
    | inl e =>
      subst e
      rw [Nat.zero_mul] at hb ha
      rw [ha, Nat.zero_add] at hb
      exact ⟨0, hb⟩
    | inr hp =>
      have hab : a ≤ b := by
        cases Nat.lt_or_ge b a with
        | inl hlt =>
          have h3 := mul_lt_mul_left' hp hlt
          rw [← hb, ← ha] at h3
          exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_right x y) h3) (Nat.lt_irrefl _)
        | inr hge => exact hge
      refine ⟨b - a, add_left_cancel' (a := x) ?_⟩
      rw [hb, ha, ← Nat.mul_add, add_sub_of_le' hab]

theorem dvd_mul_of_dvd_right {p a : Nat} (h : p ∣ a) (b : Nat) : p ∣ b * a :=
  dvd_trans' h (dvd_mul_left' a b)

theorem not_prime_dvd_one {p : Nat} (hp : IsPrime p) (h : p ∣ 1) : False :=
  absurd (le_of_dvd' Nat.zero_lt_one h) (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hp.1))

/-! ### Euclid's lemma, gcd-free -/

/-- For `0 < a < p`: `p ∣ a·b ⇒ p ∣ b`, by strong induction on `a` (bounded by `n`). -/
theorem euclid_small {p : Nat} (hp : IsPrime p) {b : Nat} :
    ∀ n a, a < n → 0 < a → a < p → p ∣ a * b → p ∣ b
  | 0, a, han, _, _, _ => absurd han (Nat.not_lt_zero a)
  | n + 1, a, han, ha0, hap, hd => by
    cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt ha0) with
    | inl e => rw [← e, Nat.one_mul] at hd; exact hd
    | inr h1a =>
      -- `a ≥ 2`: `p = aq + r`, `0 < r < a`.
      obtain ⟨q, r, hpq, hra⟩ := divmod_exists ha0 p
      have hr0 : 0 < r := by
        cases Nat.eq_zero_or_pos r with
        | inr h => exact h
        | inl e =>
          rw [e, Nat.add_zero] at hpq
          match hp.2 a ⟨q, hpq⟩ with
          | .inl e1 => rw [e1] at h1a; exact absurd h1a (Nat.lt_irrefl 1)
          | .inr e2 => rw [e2] at hap; exact absurd hap (Nat.lt_irrefl p)
      -- `p·b = q·(a·b) + r·b`, so `p ∣ r·b`.
      have hpb : p * b = q * (a * b) + r * b := by
        rw [Nat.mul_comm p b, hpq, Nat.mul_add, Nat.mul_comm b (a * q), mul_assoc',
          mul_left_comm' a q b, Nat.mul_comm b r]
      have hrb : p ∣ r * b := dvd_of_dvd_add (hpb ▸ ⟨b, rfl⟩) (dvd_mul_of_dvd_right hd q)
      exact euclid_small hp n r (Nat.lt_of_lt_of_le hra (Nat.le_of_lt_succ han)) hr0
        (Nat.lt_trans hra hap) hrb

/-- **Euclid's lemma**, with the disjunct decided. -/
theorem euclid_lemma {p : Nat} (hp : IsPrime p) (a b : Nat) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b :=
  match decDvd p a with
  | isTrue ha => .inl ha
  | isFalse ha => .inr (by
      have hp0 : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.1
      obtain ⟨q, r, e, hr⟩ := divmod_exists hp0 a
      have hr0 : 0 < r := by
        cases Nat.eq_zero_or_pos r with
        | inr h => exact h
        | inl e0 => rw [e0, Nat.add_zero] at e; exact absurd ⟨q, e⟩ ha
      have hab : a * b = p * (q * b) + r * b := by rw [e, add_mul', mul_assoc']
      have hrb : p ∣ r * b := dvd_of_dvd_add (hab ▸ h) ⟨q * b, rfl⟩
      exact euclid_small hp (r + 1) r (Nat.lt_succ_self r) hr0 hr hrb)

theorem prime_dvd_pow {p q : Nat} (hp : IsPrime p) : ∀ a, p ∣ q ^ a → p ∣ q
  | 0, h => absurd h (not_prime_dvd_one hp)
  | a + 1, h => by
    rw [Nat.pow_succ] at h
    match euclid_lemma hp _ _ h with
    | .inl h1 => exact prime_dvd_pow hp a h1
    | .inr h2 => exact h2

/-! ### Cancelling one prime at a time -/

theorem prime_dvd_prime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ∣ q) : p = q :=
  match hq.2 p h with
  | .inl e => by rw [e] at hp; exact absurd hp.1 (Nat.not_succ_le_self 1)
  | .inr e => e

/-- **`pᵢ` divides no product of powers of later primes.** -/
theorem not_dvd_evalFrom {i : Nat} : ∀ j (v : Vec), i < j → ¬ nthPrime i ∣ evalFrom j v
  | _, [], _, h => not_prime_dvd_one (nthPrime_prime i) h
  | j, a :: v, hij, h =>
    match euclid_lemma (nthPrime_prime i) _ _ h with
    | .inl h1 =>
      have e := prime_dvd_prime (nthPrime_prime i) (nthPrime_prime j)
        (prime_dvd_pow (nthPrime_prime i) a h1)
      absurd (nthPrime_inj e ▸ hij) (Nat.lt_irrefl j)
    | .inr h2 => not_dvd_evalFrom (j + 1) v (Nat.lt_succ_of_lt hij) h2

theorem pow_succ_dvd (p c X : Nat) : p ∣ p ^ (c + 1) * X :=
  ⟨p ^ c * X, by rw [Nat.pow_succ, Nat.mul_comm (p ^ c) p, mul_assoc']⟩

theorem exists_of_lt {a b : Nat} (h : a < b) : ∃ c, b = a + (c + 1) :=
  ⟨b - (a + 1), by rw [Nat.add_succ, ← Nat.succ_add]; exact (add_sub_of_le' h).symm⟩

/-- `pᵃX = pᵇY`, `p ∤ X`, `p ∤ Y` ⇒ `a = b` and `X = Y`. -/
theorem pow_cancel {p : Nat} (hp : 0 < p) {X Y : Nat} (hX : ¬ p ∣ X) (hY : ¬ p ∣ Y) :
    ∀ {a b : Nat}, p ^ a * X = p ^ b * Y → a = b ∧ X = Y := by
  have key : ∀ {a c : Nat} {X Y : Nat}, ¬ p ∣ X → p ^ a * X = p ^ (a + (c + 1)) * Y → False := by
    intro a c X Y hX h
    rw [pow_add', mul_assoc'] at h
    exact hX (mul_left_cancel' (pow_pos' hp a) h ▸ pow_succ_dvd p c Y)
  intro a b h
  cases Nat.lt_trichotomy a b with
  | inl hlt =>
    obtain ⟨c, hc⟩ := exists_of_lt hlt
    subst hc
    exact absurd (key hX h) id
  | inr h' =>
    cases h' with
    | inl e => subst e; exact ⟨rfl, mul_left_cancel' (pow_pos' hp a) h⟩
    | inr hgt =>
      obtain ⟨c, hc⟩ := exists_of_lt hgt
      subst hc
      exact absurd (key hY h.symm) id

/-! ### Unique factorisation -/

theorem prime_pos {p : Nat} (hp : IsPrime p) : 0 < p :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.1

theorem evalFrom_eq_one : ∀ i {w : Vec}, evalFrom i w = 1 → Eqv [] w
  | _, [], _ => eqv_refl []
  | i, b :: w, h => by
    have hb : b = 0 := by
      cases b with
      | zero => rfl
      | succ c =>
        exact absurd (h ▸ pow_succ_dvd (nthPrime i) c (evalFrom (i + 1) w))
          (not_prime_dvd_one (nthPrime_prime i))
    have h' : evalFrom (i + 1) w = 1 := by
      have : nthPrime i ^ b * evalFrom (i + 1) w = 1 := h
      rw [hb, Nat.pow_zero, Nat.one_mul] at this
      exact this
    exact eqv_nil_cons' hb (evalFrom_eq_one (i + 1) h')

theorem evalFrom_injective : ∀ i (v w : Vec), evalFrom i v = evalFrom i w → Eqv v w
  | i, [], w, h => evalFrom_eq_one i h.symm
  | i, _ :: _, [], h => eqv_symm (evalFrom_eq_one i h)
  | i, a :: v, b :: w, h => by
    have hp := nthPrime_prime i
    have c := pow_cancel (prime_pos hp)
      (not_dvd_evalFrom (i + 1) v (Nat.lt_succ_self i))
      (not_dvd_evalFrom (i + 1) w (Nat.lt_succ_self i)) h
    exact eqv_cons c.1 (evalFrom_injective (i + 1) v w c.2)

/-- **Unique factorisation**: equal values, equal graphs. -/
theorem eval_injective {v w : Vec} (h : eval v = eval w) : Eqv v w := evalFrom_injective 0 v w h

/-- **Equal values, literally equal canonical forms.** -/
theorem eval_norm_eq {v w : Vec} (h : eval v = eval w) : norm v = norm w :=
  norm_eq_of_eqv (eval_injective h)

/-! ### Factorisation: from an integer to its graph -/

/-- The cofactor `n / p`, proposed by the built-in division and checked; a search otherwise. -/
def cof (p n : Nat) : Nat :=
  match Nat.decEq (p * (n / p)) n with
  | isTrue _ => n / p
  | isFalse _ => find (fun c => Nat.decEq (p * c) n) 0 n

theorem cof_spec {p n : Nat} (hn : 0 < n) (h : p ∣ n) : p * cof p n = n := by
  unfold cof
  cases Nat.decEq (p * (n / p)) n with
  | isTrue e => exact e
  | isFalse _ =>
    obtain ⟨c, hc⟩ := h
    have hc' : c ≤ n := by
      cases Nat.eq_zero_or_pos p with
      | inl e => rw [e, Nat.zero_mul] at hc; rw [hc] at hn; exact absurd hn (Nat.lt_irrefl 0)
      | inr hp =>
        have := Nat.mul_le_mul_right c (Nat.succ_le_of_lt hp)
        rw [Nat.one_mul, ← hc] at this
        exact this
    exact (find_spec (fun c => Nat.decEq (p * c) n) n 0 c (Nat.zero_le c)
      (by rw [Nat.zero_add]; exact hc') hc.symm).1

/-- Factorise `n` (with fuel `f ≥ n`) by least-factor recursion. -/
def ofNatF : Nat → Nat → Vec
  | 0, _ => []
  | f + 1, n =>
    match Nat.decLe 2 n with
    | isTrue _ => mul (single (primeIdx (lf n)) 1) (ofNatF f (cof (lf n) n))
    | isFalse _ => []

/-- **The graph of a positive integer.** -/
def ofNat (n : Nat) : Vec := ofNatF n n

theorem eval_ofNatF : ∀ f n, 0 < n → n ≤ f → eval (ofNatF f n) = n
  | 0, n, hn, hf => absurd (Nat.lt_of_lt_of_le hn hf) (Nat.lt_irrefl 0)
  | f + 1, n, hn, hf => by
    show eval (match Nat.decLe 2 n with
      | isTrue _ => mul (single (primeIdx (lf n)) 1) (ofNatF f (cof (lf n) n))
      | isFalse _ => []) = n
    cases Nat.decLe 2 n with
    | isFalse h2 =>
      -- `n = 1`.
      cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hn) with
      | inl e => exact e
      | inr hlt => exact absurd hlt h2
    | isTrue h2 =>
      have hl := lf_spec h2
      have hp := lf_prime h2
      have hc := cof_spec hn hl.2.1
      have hc0 : 0 < cof (lf n) n := by
        cases Nat.eq_zero_or_pos (cof (lf n) n) with
        | inr h => exact h
        | inl e => rw [e, Nat.mul_zero] at hc; rw [← hc] at hn; exact absurd hn (Nat.lt_irrefl 0)
      have hlt : cof (lf n) n < n := by
        have h3 := Nat.mul_le_mul_right (cof (lf n) n) hl.1
        rw [hc] at h3
        have h4 : cof (lf n) n < 2 * cof (lf n) n := by
          rw [Nat.succ_mul, Nat.one_mul]
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left hc0 _)
        exact Nat.lt_of_lt_of_le h4 h3
      rw [eval_mul, eval_single, primeIdx_spec hp,
        eval_ofNatF f _ hc0 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hf)), hc]

/-- **`eval ∘ ofNat = id`** on positive integers. -/
theorem eval_ofNat {n : Nat} (hn : 0 < n) : eval (ofNat n) = n := eval_ofNatF n n hn (Nat.le_refl n)

/-- **`ofNat ∘ eval = id`** on canonical forms: graphs are the positive integers. -/
theorem norm_ofNat_eval (v : Vec) : norm (ofNat (eval v)) = norm v :=
  eval_norm_eq (eval_ofNat (evalFrom_pos 0 v))

/-- `360 = 2³·3²·5`, factorised by the kernel. -/
theorem ofNat_360 : norm (ofNat 360) = [3, 2, 1] := by decide

/-! ### Extension is divisibility -/

/-- **`Extends a b ↔ eval a ∣ eval b`.** -/
theorem extends_iff_dvd (a b : Vec) : Extends a b ↔ eval a ∣ eval b := by
  constructor
  · intro h
    exact ⟨eval (sub b a), by rw [← eval_mul]; exact eval_respects (extends_witness h)⟩
  · intro h
    obtain ⟨c, hc⟩ := h
    have hb : 0 < eval b := evalFrom_pos 0 b
    have hc0 : 0 < c := by
      cases Nat.eq_zero_or_pos c with
      | inr h => exact h
      | inl e => rw [e, Nat.mul_zero] at hc; rw [hc] at hb; exact absurd hb (Nat.lt_irrefl 0)
    have e : eval b = eval (mul a (ofNat c)) := by rw [eval_mul, eval_ofNat hc0]; exact hc
    exact (extends_iff_witness a b).mpr ⟨ofNat c, eval_injective e⟩

end TDLean.Factor.Pure
