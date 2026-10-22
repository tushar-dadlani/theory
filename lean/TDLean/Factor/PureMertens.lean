/-
  TDLean.Factor.PureMertens -- **the Mertens function and `Σ_{d≤x} μ(d)⌊x/d⌋ = 1`, with no axioms
  at all** (no `Classical.choice`, no `propext`, no `Quot.sound`; no `Int`).

  * `rsum g n = Σ_{d=1}^{n} g(d)` for pair-valued `g` (signed sums as `(plus, minus)`);
  * **counting instead of membership**: `cntV u L` counts the vectors in `L` equal (as graphs) to
    `u`; `cntV u (subs v)` is `1` if `u` extends to `v` and `0` otherwise (`cnt_subs_pos`,
    `cnt_subs_neg`) -- no `List.Mem`, no `Nodup`;
  * hence **the divisor sum in range form**: `Σ_{d ∣ m} μ(d) = Σ_{d=1}^{m} [d ∣ m] μ(d)`
    (`musum_divisors_range`);
  * `mertens x = Σ_{d≤x} μ(d)`, with `|M(x)| ≤ x` (`mertens_bound`);
  * `fl d x` (the number of multiples of `d` up to `x`) **is `⌊x/d⌋`**:
    `d·fl ≤ x < d·(fl + 1)` (`fl_spec`);
  * **`Σ_{d≤x} μ(d)⌊x/d⌋ = 1`** (`mertens_identity`), by a rectangular swap of
    `Σ_{m≤x} Σ_{d∣m} μ(d) = 1`.

  Guards: `TDLean/Audit/FactorWave16.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.Factor.PureMobius

namespace TDLean.Factor.Pure

open TDLean.Factor.EuclidLoop

/-! ### Indicators and pair sums -/

/-- `1` if decided true, `0` otherwise. -/
def ind {p : Prop} : Decidable p → Nat
  | isTrue _ => 1
  | isFalse _ => 0

theorem ind_pos {p : Prop} : ∀ (d : Decidable p), p → ind d = 1
  | isTrue _, _ => rfl
  | isFalse h', h => absurd h h'

theorem ind_neg {p : Prop} : ∀ (d : Decidable p), ¬ p → ind d = 0
  | isTrue h', h => absurd h' h
  | isFalse _, _ => rfl

def nsmul (k : Nat) (p : Nat × Nat) : Nat × Nat := (k * p.1, k * p.2)

theorem nsmul_add (a b : Nat) (p : Nat × Nat) : nsmul (a + b) p = padd (nsmul a p) (nsmul b p) := by
  show ((a + b) * p.1, (a + b) * p.2) = (a * p.1 + b * p.1, a * p.2 + b * p.2)
  rw [add_mul', add_mul']

theorem nsmul_zero (p : Nat × Nat) : nsmul 0 p = (0, 0) := by
  show (0 * p.1, 0 * p.2) = (0, 0)
  rw [Nat.zero_mul, Nat.zero_mul]

theorem nsmul_one (p : Nat × Nat) : nsmul 1 p = p := by
  show (1 * p.1, 1 * p.2) = p
  rw [Nat.one_mul, Nat.one_mul]

theorem padd_comm (p q : Nat × Nat) : padd p q = padd q p := by
  show (p.1 + q.1, p.2 + q.2) = (q.1 + p.1, q.2 + p.2)
  rw [Nat.add_comm p.1, Nat.add_comm p.2]

theorem padd_padd_comm (a b c d : Nat × Nat) : padd (padd a b) (padd c d) = padd (padd a c) (padd b d) := by
  rw [padd_assoc, ← padd_assoc b c d, padd_comm b c, padd_assoc, ← padd_assoc]

/-- `Σ_{d=1}^{n} g(d)`. -/
def rsum (g : Nat → Nat × Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => padd (rsum g n) (g (n + 1))

theorem rsum_padd (f g : Nat → Nat × Nat) :
    ∀ n, rsum (fun d => padd (f d) (g d)) n = padd (rsum f n) (rsum g n)
  | 0 => rfl
  | n + 1 => by
    show padd (rsum (fun d => padd (f d) (g d)) n) (padd (f (n + 1)) (g (n + 1))) =
      padd (padd (rsum f n) (f (n + 1))) (padd (rsum g n) (g (n + 1)))
    rw [rsum_padd f g n, padd_padd_comm]

theorem rsum_zero : ∀ n, rsum (fun _ => (0, 0)) n = (0, 0)
  | 0 => rfl
  | n + 1 => by show padd (rsum (fun _ => (0, 0)) n) (0, 0) = (0, 0); rw [rsum_zero n]; rfl

theorem rsum_congr {f g : Nat → Nat × Nat} :
    ∀ n, (∀ d, 1 ≤ d → d ≤ n → f d = g d) → rsum f n = rsum g n
  | 0, _ => rfl
  | n + 1, h => by
    show padd (rsum f n) (f (n + 1)) = padd (rsum g n) (g (n + 1))
    rw [rsum_congr n (fun d h1 h2 => h d h1 (Nat.le_succ_of_le h2)),
      h (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) (Nat.le_refl _)]

/-- Terms past `m` vanish ⇒ the sum to `x ≥ m` is the sum to `m`. -/
theorem rsum_extend {f : Nat → Nat × Nat} {m : Nat} (h : ∀ d, m < d → f d = (0, 0)) :
    ∀ x, m ≤ x → rsum f x = rsum f m
  | x, hx => by
    induction x with
    | zero => rw [Nat.eq_zero_of_le_zero hx]
    | succ x ih =>
      cases Nat.eq_or_lt_of_le hx with
      | inl e => rw [e]
      | inr hlt =>
        show padd (rsum f x) (f (x + 1)) = rsum f m
        rw [ih (Nat.le_of_lt_succ hlt), h (x + 1) hlt]
        rfl

/-- `Σ_{d=1}^{M} [d = c] g(d) = g(c)` for `1 ≤ c ≤ M`. -/
theorem rsum_single (g : Nat → Nat × Nat) {c : Nat} (hc : 1 ≤ c) :
    ∀ M, c ≤ M → rsum (fun d => nsmul (ind (Nat.decEq d c)) (g d)) M = g c
  | 0, h => absurd (Nat.le_trans hc h) (Nat.not_succ_le_zero 0)
  | M + 1, h => by
    show padd (rsum (fun d => nsmul (ind (Nat.decEq d c)) (g d)) M)
      (nsmul (ind (Nat.decEq (M + 1) c)) (g (M + 1))) = g c
    cases Nat.eq_or_lt_of_le h with
    | inl e =>
      subst e
      rw [ind_pos (Nat.decEq (M + 1) (M + 1)) rfl, nsmul_one,
        rsum_congr (g := fun _ => (0, 0)) M (fun d _ hd => by
          show nsmul (ind (Nat.decEq d (M + 1))) (g d) = (0, 0)
          rw [ind_neg (Nat.decEq d (M + 1)) (fun e => by rw [e] at hd; exact Nat.not_succ_le_self M hd),
            nsmul_zero]),
        rsum_zero, zero_padd]
    | inr hlt =>
      rw [rsum_single g hc M (Nat.le_of_lt_succ hlt),
        ind_neg (Nat.decEq (M + 1) c) (fun e => absurd (e ▸ hlt) (Nat.lt_irrefl _)), nsmul_zero]
      rfl

/-- **Rectangular swap**: `Σ_{m≤x} Σ_{d≤y} h(d,m) = Σ_{d≤y} Σ_{m≤x} h(d,m)`. -/
theorem rsum_swap (h : Nat → Nat → Nat × Nat) (y : Nat) :
    ∀ x, rsum (fun m => rsum (fun d => h d m) y) x = rsum (fun d => rsum (fun m => h d m) x) y
  | 0 => (rsum_zero y).symm
  | x + 1 => by
    show padd (rsum (fun m => rsum (fun d => h d m) y) x) (rsum (fun d => h d (x + 1)) y) =
      rsum (fun d => padd (rsum (fun m => h d m) x) (h d (x + 1))) y
    rw [rsum_swap h y x, rsum_padd]

/-! ### Counting sub-vectors instead of membership -/

def head0 : Vec → Nat
  | [] => 0
  | a :: _ => a

def tail0 : Vec → Vec
  | [] => []
  | _ :: v => v

theorem eqv_split : ∀ u : Vec, Eqv u (head0 u :: tail0 u)
  | [] => eqv_nil_cons' rfl (eqv_refl [])
  | _ :: _ => eqv_refl _

/-- How many vectors in `L` equal `u` as graphs. -/
def cntV (u : Vec) : List Vec → Nat
  | [] => 0
  | w :: L => ind (decEqv w u) + cntV u L

theorem cntV_append (u : Vec) : ∀ L M : List Vec, cntV u (L ++ M) = cntV u L + cntV u M
  | [], M => (Nat.zero_add _).symm
  | w :: L, M => by
    show ind (decEqv w u) + cntV u (L ++ M) = ind (decEqv w u) + cntV u L + cntV u M
    rw [cntV_append u L M, Nat.add_assoc]

theorem ind_cons (k : Nat) (w u : Vec) :
    ind (decEqv (k :: w) u) = ind (Nat.decEq k (head0 u)) * ind (decEqv w (tail0 u)) := by
  have s := eqv_split u
  cases Nat.decEq k (head0 u) with
  | isFalse hk =>
    rw [ind_neg (decEqv (k :: w) u) fun e => hk (eqv_head (eqv_trans e s))]
    exact (Nat.zero_mul _).symm
  | isTrue hk =>
    cases decEqv w (tail0 u) with
    | isFalse hw =>
      rw [ind_neg (decEqv (k :: w) u) fun e => hw (eqv_tail (eqv_trans e s))]
      rfl
    | isTrue hw =>
      rw [ind_pos (decEqv (k :: w) u) (eqv_trans (eqv_cons hk hw) (eqv_symm s))]
      rfl

theorem cntV_consAll (k : Nat) (u : Vec) :
    ∀ ws : List Vec, cntV u (consAll k ws) = ind (Nat.decEq k (head0 u)) * cntV (tail0 u) ws
  | [] => (Nat.mul_zero _).symm
  | w :: ws => by
    show ind (decEqv (k :: w) u) + cntV u (consAll k ws) =
      ind (Nat.decEq k (head0 u)) * (ind (decEqv w (tail0 u)) + cntV (tail0 u) ws)
    rw [ind_cons, cntV_consAll k u ws, Nat.mul_add]

/-- How many of `a, a+1, …, a+n−1` equal `h`. -/
def inRange (a : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, h => ind (Nat.decEq a h) + inRange (a + 1) n h

theorem cntV_subsK (u : Vec) (ws : List Vec) :
    ∀ n a, cntV u (subsK ws a n) = inRange a n (head0 u) * cntV (tail0 u) ws
  | 0, _ => (Nat.zero_mul _).symm
  | n + 1, a => by
    show cntV u (consAll a ws ++ subsK ws (a + 1) n) =
      (ind (Nat.decEq a (head0 u)) + inRange (a + 1) n (head0 u)) * cntV (tail0 u) ws
    rw [cntV_append, cntV_consAll, cntV_subsK u ws n (a + 1), add_mul']

theorem inRange_in : ∀ n a h, a ≤ h → h < a + n → inRange a n h = 1
  | 0, a, h, h1, h2 => absurd (Nat.lt_of_lt_of_le h2 h1) (Nat.lt_irrefl _)
  | n + 1, a, h, h1, h2 => by
    show ind (Nat.decEq a h) + inRange (a + 1) n h = 1
    cases Nat.eq_or_lt_of_le h1 with
    | inl e =>
      subst e
      rw [ind_pos (Nat.decEq a a) rfl, inRange_out n (a + 1) a (.inl (Nat.lt_succ_self a))]
    | inr hlt =>
      rw [ind_neg (Nat.decEq a h) (Nat.ne_of_lt hlt), Nat.zero_add]
      exact inRange_in n (a + 1) h hlt (by rw [Nat.succ_add]; exact h2)
where
  inRange_out : ∀ n a h, h < a ∨ a + n ≤ h → inRange a n h = 0
    | 0, _, _, _ => rfl
    | n + 1, a, h, hh => by
      show ind (Nat.decEq a h) + inRange (a + 1) n h = 0
      have ne : a ≠ h := fun e => by
        subst e
        cases hh with
        | inl hl => exact Nat.lt_irrefl a hl
        | inr hr => exact Nat.not_succ_le_self a (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right a n)) hr)
      rw [ind_neg (Nat.decEq a h) ne, Nat.zero_add]
      exact inRange_out n (a + 1) h (match hh with
        | .inl hl => .inl (Nat.lt_succ_of_lt hl)
        | .inr hr => .inr (by rw [Nat.succ_add]; exact hr))

theorem extends_nil_iff {u : Vec} : Extends u [] → Eqv [] u := fun h i =>
  (get_nil i).trans (Nat.eq_zero_of_le_zero (by have := h i; rw [get_nil] at this; exact this)).symm

theorem extends_cons_parts {u : Vec} {e : Nat} {v : Vec} (h : Extends u (e :: v)) :
    head0 u ≤ e ∧ Extends (tail0 u) v := by
  have h' := extends_respects (eqv_split u) (eqv_refl _) h
  exact ⟨h' 0, fun i => h' (i + 1)⟩

theorem extends_of_parts {u : Vec} {e : Nat} {v : Vec} (h1 : head0 u ≤ e) (h2 : Extends (tail0 u) v) :
    Extends u (e :: v) :=
  extends_respects (eqv_symm (eqv_split u)) (eqv_refl _) (extends_cons h1 h2)

/-- **A sub-vector is counted once…** -/
theorem cnt_subs_pos : ∀ {v u : Vec}, Extends u v → cntV u (subs v) = 1
  | [], u, h => by
    show ind (decEqv [] u) + 0 = 1
    rw [ind_pos _ (extends_nil_iff h)]
  | e :: v, u, h => by
    obtain ⟨h1, h2⟩ := extends_cons_parts h
    show cntV u (subsK (subs v) 0 (e + 1)) = 1
    rw [cntV_subsK, inRange_in (e + 1) 0 (head0 u) (Nat.zero_le _)
      (by rw [Nat.zero_add]; exact Nat.lt_succ_of_le h1), cnt_subs_pos h2]

/-- **…and anything else not at all.** -/
theorem cnt_subs_neg : ∀ {v u : Vec}, ¬ Extends u v → cntV u (subs v) = 0
  | [], u, h => by
    show ind (decEqv [] u) + 0 = 0
    rw [ind_neg _ fun e => h (extends_respects e (eqv_refl []) (extends_refl []))]
  | e :: v, u, h => by
    show cntV u (subsK (subs v) 0 (e + 1)) = 0
    rw [cntV_subsK]
    cases Nat.lt_or_ge e (head0 u) with
    | inl hlt =>
      rw [inRange_in.inRange_out (e + 1) 0 (head0 u) (.inr (by rw [Nat.zero_add]; exact hlt)), Nat.zero_mul]
    | inr hle =>
      rw [cnt_subs_neg fun h2 => h (extends_of_parts hle h2), Nat.mul_zero]

/-! ### The divisor sum in range form -/

/-- `Σ_{w ∈ L} g(eval w)`. -/
def gsum (g : Nat → Nat × Nat) : List Vec → Nat × Nat
  | [] => (0, 0)
  | w :: L => padd (g (eval w)) (gsum g L)

/-- All elements of `L` satisfy `P`. -/
def AllV (P : Vec → Prop) : List Vec → Prop
  | [] => True
  | w :: L => P w ∧ AllV P L

theorem allV_append {P : Vec → Prop} : ∀ {L M : List Vec}, AllV P L → AllV P M → AllV P (L ++ M)
  | [], _, _, hM => hM
  | _ :: _, _, ⟨h, hL⟩, hM => ⟨h, allV_append hL hM⟩

theorem allV_consAll {k e : Nat} {v : Vec} (hk : k ≤ e) :
    ∀ {ws : List Vec}, AllV (fun w => Extends w v) ws → AllV (fun w => Extends w (e :: v)) (consAll k ws)
  | [], _ => trivial
  | _ :: _, ⟨h, hws⟩ => ⟨extends_cons hk h, allV_consAll hk hws⟩

theorem allV_subsK {e : Nat} {v : Vec} {ws : List Vec} (hws : AllV (fun w => Extends w v) ws) :
    ∀ n a, a + n ≤ e + 1 → AllV (fun w => Extends w (e :: v)) (subsK ws a n)
  | 0, _, _ => trivial
  | n + 1, a, h =>
    allV_append (allV_consAll (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le
      (Nat.lt_succ_self a) (Nat.succ_le_succ (Nat.le_add_right a n))) h)) hws)
      (allV_subsK hws n (a + 1) (by rw [Nat.succ_add]; exact h))

/-- Every element of `subs v` extends to `v`. -/
theorem allV_subs : ∀ v : Vec, AllV (fun w => Extends w v) (subs v)
  | [] => ⟨extends_refl [], trivial⟩
  | e :: v => allV_subsK (allV_subs v) (e + 1) 0 (by rw [Nat.zero_add]; exact Nat.le_refl _)

theorem allV_mono {P Q : Vec → Prop} (h : ∀ w, P w → Q w) : ∀ {L : List Vec}, AllV P L → AllV Q L
  | [], _ => trivial
  | w :: _, ⟨hw, hL⟩ => ⟨h w hw, allV_mono h hL⟩

theorem eqv_ofNat_iff {w : Vec} {d : Nat} (hd : 1 ≤ d) : Eqv w (ofNat d) → d = eval w := fun e =>
  ((eval_respects e).trans (eval_ofNat hd)).symm

/-- **A list sum by counting**: `Σ_{w ∈ L} g(eval w) = Σ_{d=1}^{M} #{w ≈ d} · g(d)`. -/
theorem gsum_count (g : Nat → Nat × Nat) {M : Nat} :
    ∀ {L : List Vec}, AllV (fun w => eval w ≤ M) L →
      gsum g L = rsum (fun d => nsmul (cntV (ofNat d) L) (g d)) M
  | [], _ => by
    show (0, 0) = rsum (fun d => nsmul 0 (g d)) M
    rw [rsum_congr (g := fun _ => (0, 0)) M (fun d _ _ => nsmul_zero _), rsum_zero]
  | w :: L, ⟨hw, hL⟩ => by
    show padd (g (eval w)) (gsum g L) =
      rsum (fun d => nsmul (ind (decEqv w (ofNat d)) + cntV (ofNat d) L) (g d)) M
    rw [rsum_congr (g := fun d => padd (nsmul (ind (Nat.decEq d (eval w))) (g d))
        (nsmul (cntV (ofNat d) L) (g d))) M (fun d hd _ => by
          show nsmul (ind (decEqv w (ofNat d)) + cntV (ofNat d) L) (g d) =
            padd (nsmul (ind (Nat.decEq d (eval w))) (g d)) (nsmul (cntV (ofNat d) L) (g d))
          rw [nsmul_add]
          cases Nat.decEq d (eval w) with
          | isTrue e =>
            have e' : Eqv w (ofNat d) := by rw [e]; exact eqv_symm (ofNat_eval_eqv w)
            rw [ind_pos (decEqv w (ofNat d)) e']
            rfl
          | isFalse ne =>
            rw [ind_neg (decEqv w (ofNat d)) (fun e => ne (eqv_ofNat_iff hd e))]
            rfl),
      rsum_padd, rsum_single g (c := eval w) (evalFrom_pos 0 w) M hw, gsum_count g hL]

theorem musum_evals_gsum : ∀ L : List Vec, musum (evals L) = gsum (fun d => val (muNat d)) L
  | [] => rfl
  | w :: L => by
    show padd (val (muNat (eval w))) (musum (evals L)) = padd (val (muNat (eval w))) (gsum _ L)
    rw [musum_evals_gsum L]

/-- `1` if `d ∣ m`. -/
def dvdInd (d m : Nat) : Nat := ind (decDvd d m)

theorem cnt_divisor {d m : Nat} (hd : 1 ≤ d) (hm : 1 ≤ m) : cntV (ofNat d) (subs (ofNat m)) = dvdInd d m := by
  unfold dvdInd
  cases decDvd d m with
  | isTrue h =>
    show cntV (ofNat d) (subs (ofNat m)) = 1
    refine cnt_subs_pos ((extends_iff_dvd _ _).mpr ?_)
    rw [eval_ofNat hd, eval_ofNat hm]
    exact h
  | isFalse h =>
    show cntV (ofNat d) (subs (ofNat m)) = 0
    refine cnt_subs_neg fun e => h ?_
    have := (extends_iff_dvd _ _).mp e
    rw [eval_ofNat hd, eval_ofNat hm] at this
    exact this

/-- **The divisor sum in range form**: `Σ_{d ∣ m} μ(d) = Σ_{d=1}^{m} [d ∣ m] μ(d)`. -/
theorem musum_divisors_range {m : Nat} (hm : 1 ≤ m) :
    musum (divisors m) = rsum (fun d => nsmul (dvdInd d m) (val (muNat d))) m := by
  have hall : AllV (fun w => eval w ≤ m) (subs (ofNat m)) :=
    allV_mono (fun w hw => by
      have := (extends_iff_dvd w (ofNat m)).mp hw
      rw [eval_ofNat hm] at this
      exact le_of_dvd' hm this) (allV_subs (ofNat m))
  show musum (evals (subs (ofNat m))) = _
  rw [musum_evals_gsum, gsum_count _ hall]
  exact rsum_congr m fun d hd _ => by rw [cnt_divisor hd hm]

/-! ### Mertens -/

/-- **The Mertens function** `M(x) = Σ_{d≤x} μ(d)`, as `(plus, minus)`. -/
def mertens (x : Nat) : Nat × Nat := rsum (fun d => val (muNat d)) x

theorem val_le_one (s : Sym) : (val s).1 + (val s).2 ≤ 1 := by
  cases s <;> first | exact Nat.le_refl _ | exact Nat.zero_le _

/-- **`|M(x)| ≤ x`**: even `plus + minus ≤ x`. -/
theorem mertens_bound : ∀ x, (mertens x).1 + (mertens x).2 ≤ x
  | 0 => Nat.le_refl 0
  | x + 1 => by
    show (mertens x).1 + (val (muNat (x + 1))).1 + ((mertens x).2 + (val (muNat (x + 1))).2) ≤ x + 1
    rw [add_add_add_comm']
    exact Nat.add_le_add (mertens_bound x) (val_le_one _)

theorem mertens_10 : mertens 10 = (3, 4) := rfl

/-- The number of multiples of `d` in `1..x`. -/
def fl (d x : Nat) : Nat := rsumN x
where
  rsumN : Nat → Nat
    | 0 => 0
    | m + 1 => rsumN m + dvdInd d (m + 1)

/-- **`fl d x = ⌊x/d⌋`**: `d·fl ≤ x < d·(fl + 1)`. -/
theorem fl_spec {d : Nat} (hd : 1 ≤ d) : ∀ x, d * fl d x ≤ x ∧ x < d * (fl d x + 1)
  | 0 => ⟨Nat.le_of_eq (Nat.mul_zero d), by
      show 0 < d * (0 + 1)
      rw [Nat.zero_add, Nat.mul_one]
      exact hd⟩
  | x + 1 => by
    obtain ⟨h1, h2⟩ := fl_spec hd x
    show d * (fl.rsumN d x + dvdInd d (x + 1)) ≤ x + 1 ∧
      x + 1 < d * (fl.rsumN d x + dvdInd d (x + 1) + 1)
    have h1' : d * fl.rsumN d x ≤ x := h1
    have h2' : x < d * (fl.rsumN d x + 1) := h2
    unfold dvdInd
    generalize fl.rsumN d x = c at h1' h2' ⊢
    cases decDvd d (x + 1) with
    | isTrue h =>
      obtain ⟨j, hj⟩ := h
      -- `x + 1 = d·j` lies in `(d·c, d·(c+1)]`, so `j = c + 1`.
      have hge : c + 1 ≤ j := by
        cases Nat.lt_or_ge j (c + 1) with
        | inl hlt =>
          have := Nat.mul_le_mul_left d (Nat.le_of_lt_succ hlt)
          rw [← hj] at this
          exact absurd (Nat.le_trans this h1') (Nat.not_succ_le_self x)
        | inr h => exact h
      have hle : j ≤ c + 1 := by
        cases Nat.lt_or_ge (c + 1) j with
        | inl hlt =>
          have h3 := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hlt)
          rw [← hj, Nat.mul_succ] at h3
          have h4 : x + 1 ≤ d * (c + 1) := Nat.succ_le_of_lt h2'
          exact absurd (Nat.le_trans (Nat.add_le_add_left hd _) (Nat.le_trans h3 h4))
            (Nat.not_succ_le_self _)
        | inr h => exact h
      have hj' : j = c + 1 := Nat.le_antisymm hle hge
      show d * (c + 1) ≤ x + 1 ∧ x + 1 < d * (c + 1 + 1)
      rw [hj, hj', Nat.mul_succ d (c + 1)]
      exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left hd _)⟩
    | isFalse h =>
      show d * (c + 0) ≤ x + 1 ∧ x + 1 < d * (c + 0 + 1)
      rw [Nat.add_zero]
      refine ⟨Nat.le_succ_of_le h1', ?_⟩
      cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h2') with
      | inl e => exact absurd ⟨c + 1, e⟩ h
      | inr hlt => exact hlt

/-- `Σ_{m≤x} [d ∣ m] g = ⌊x/d⌋ · g`. -/
theorem rsum_dvdInd (d : Nat) (p : Nat × Nat) : ∀ x, rsum (fun m => nsmul (dvdInd d m) p) x = nsmul (fl d x) p
  | 0 => (nsmul_zero p).symm
  | x + 1 => by
    show padd (rsum (fun m => nsmul (dvdInd d m) p) x) (nsmul (dvdInd d (x + 1)) p) =
      nsmul (fl.rsumN d x + dvdInd d (x + 1)) p
    rw [rsum_dvdInd d p x, nsmul_add]
    rfl

/-- `Σ_{m≤x} Σ_{d∣m} μ(d)` is `1` (as `plus = minus + 1`). -/
theorem sum_mobius : ∀ x, 1 ≤ x →
    (rsum (fun m => musum (divisors m)) x).1 = (rsum (fun m => musum (divisors m)) x).2 + 1
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | 1, _ => by
    show (padd (0, 0) (musum (divisors 1))).1 = (padd (0, 0) (musum (divisors 1))).2 + 1
    rw [mobius_inversion_one]
    rfl
  | x + 2, _ => by
    have ih := sum_mobius (x + 1) (Nat.succ_le_succ (Nat.zero_le x))
    have hb := mobius_inversion (n := x + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le x)))
    show (rsum (fun m => musum (divisors m)) (x + 1)).1 + (musum (divisors (x + 2))).1 =
      (rsum (fun m => musum (divisors m)) (x + 1)).2 + (musum (divisors (x + 2))).2 + 1
    rw [ih, hb, Nat.add_assoc, Nat.add_comm 1, ← Nat.add_assoc]

/-- **`Σ_{d≤x} μ(d)⌊x/d⌋ = 1`** for `x ≥ 1` (as `plus = minus + 1`). -/
theorem mertens_identity {x : Nat} (hx : 1 ≤ x) :
    (rsum (fun d => nsmul (fl d x) (val (muNat d))) x).1 =
      (rsum (fun d => nsmul (fl d x) (val (muNat d))) x).2 + 1 := by
  have e : rsum (fun m => musum (divisors m)) x = rsum (fun d => nsmul (fl d x) (val (muNat d))) x := by
    rw [rsum_congr (g := fun m => rsum (fun d => nsmul (dvdInd d m) (val (muNat d))) x) x
      (fun m hm hmx => by
        rw [musum_divisors_range hm]
        refine (rsum_extend (fun d hd => ?_) x hmx).symm
        rw [show dvdInd d m = 0 from ind_neg (decDvd d m) fun h =>
          absurd (le_of_dvd' hm h) (Nat.not_le_of_gt hd), nsmul_zero]),
      rsum_swap (fun d m => nsmul (dvdInd d m) (val (muNat d))) x x]
    exact rsum_congr x fun d _ _ => rsum_dvdInd d _ x
  rw [← e]
  exact sum_mobius x hx

theorem fl_10 : [fl 1 10, fl 2 10, fl 3 10, fl 4 10, fl 7 10] = [10, 5, 3, 2, 1] := rfl

end TDLean.Factor.Pure
