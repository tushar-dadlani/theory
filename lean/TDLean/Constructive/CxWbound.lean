/-
  TDLean.Constructive.CxWbound -- **A6c (Selberg): two-variable exponent boxes**.

  `Σ_{v ≤ e} Σ_{w ≤ e} ∏_i c_i(v_i, w_i) = ∏_i Σ_{a ≤ e_i} Σ_{b ≤ e_i} c_i(a, b)` (`box2`), the two-variable analogue of W479's
  convolution identity, and its divisor form `Σ_{D ∣ M} Σ_{D′ ∣ M} F(D, D′) = ∏_i …` (`box2_div`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxYbound
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q TDLean.Factor TDLean.Factor.FactorGraph

set_option linter.unusedSimpArgs false

namespace Cx

/-- `∏_{i<n} c_i(v_i, w_i)`. -/
def mulV2 (c : Nat → Nat → Nat → Int) (n : Nat) (v w : Nat → Nat) : Int := zprod (fun i => c i (v i) (w i)) n

/-- The local double sum `Σ_{a ≤ e} Σ_{b ≤ e} c(a, b)`. -/
def loc2 (c : Nat → Nat → Nat → Int) (i e : Nat) : Int :=
  lsum (fun a => lsum (fun b => c i a b) (List.range (e + 1))) (List.range (e + 1))

theorem mulV2_setAt (c : Nat → Nat → Nat → Int) (n : Nat) (v w : Nat → Nat) (a b : Nat) :
    mulV2 c (n + 1) (setAt v n a) (setAt w n b) = mulV2 c n v w * c n a b := by
  show zprod _ n * c n (if n = n then a else v n) (if n = n then b else w n) = _
  rw [if_pos rfl, if_pos rfl]
  exact congrArg (· * c n a b) (zprod_congr n fun i hi => by
    show c i (if i = n then a else v i) (if i = n then b else w i) = c i (v i) (w i); rw [if_neg (by omega), if_neg (by omega)])

/-- **Two boxes**: `Σ_v Σ_w ∏ c_i(v_i, w_i) = ∏ (local double sums)`. -/
theorem box2 (c : Nat → Nat → Nat → Int) (e : Nat → Nat) : ∀ n,
    lsum (fun v => lsum (fun w => mulV2 c n v w) (subs e n)) (subs e n) = zprod (fun i => loc2 c i (e i)) n
  | 0 => by show (mulV2 c 0 _ _ + 0) + 0 = 1; rfl
  | n + 1 => by
    show lsum _ ((subs e n).flatMap _) = zprod (fun i => loc2 c i (e i)) n * loc2 c n (e n)
    rw [lsum_flatMap]
    rw [lsum_congr (g := fun v => lsum (fun w => mulV2 c n v w) (subs e n) * loc2 c n (e n)) _ (fun v _ => by
      rw [lsum_map]
      rw [lsum_congr (g := fun a => lsum (fun w => mulV2 c n v w) (subs e n) * lsum (fun b => c n a b) (List.range (e n + 1))) _
        (fun a _ => by
          show lsum (fun w => mulV2 c (n + 1) (setAt v n a) w) ((subs e n).flatMap _) = _
          rw [lsum_flatMap]
          rw [lsum_congr (g := fun w => mulV2 c n v w * lsum (fun b => c n a b) (List.range (e n + 1))) _ (fun w _ => by
            rw [lsum_map]
            rw [lsum_congr (g := fun b => mulV2 c n v w * c n a b) _ (fun b _ => mulV2_setAt c n v w a b)]
            exact lsum_mul_left _ _ _)]
          exact lsum_mul_right _ _ _)]
      rw [lsum_mul_left]; unfold loc2; rfl)]
    rw [lsum_mul_right, box2 c e n]

/-! ## Per-term bounds -/

/-- `b(n) = mulN bLoc n`, dominating `4^{Ω(n)}|α(n)|`. -/
abbrev bB (n : Nat) : Int := mulN bLoc n

theorem bB_nonneg (n : Nat) : 0 ≤ bB n := by
  unfold bB mulN mulV
  generalize FactorGraph.exp (ofNat n) = v
  induction n with
  | zero => show (0 : Int) ≤ 1; decide
  | succ k ih =>
    refine Int.mul_nonneg ih ?_
    show 0 ≤ (if v k = 0 then (1 : Int) else if v k = 1 then 2 else 4 ^ v k)
    split
    · decide
    · split
      · decide
      · exact Int.pow_nonneg (by decide)

theorem alR_abs_le (n : Nat) : R.Le (R.abs (alR n)) (R.ofQ (ofInt (bB n) * invF4 n)) := by
  have h := mulN_abs_le (c := aLoc) (c' := bLoc) aLoc_le n
  have hF := F4_pos n
  refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .abs (.const (ofInt (mulN aLoc n) * invF4 n)))
    (e2 := .const (Q.abs (ofInt (mulN aLoc n) * invF4 n))) fun _ => Q.eqv_refl _) (R.ofQ_le ?_)
  unfold Q.Le Q.abs ofInt invF4; simp only [mul_num, mul_den]
  show ((mulN aLoc n * 1).natAbs : Int) * ((1 * (F4 n).toNat : Nat) : Int) ≤ bB n * 1 * ((1 * (F4 n).toNat : Nat) : Int)
  rw [Int.mul_one, Int.mul_one]
  exact Int.mul_le_mul_of_nonneg_right h (Int.ofNat_nonneg _)

/-! ## Scaling by `Z₀ = ∏ (4pᵢ)^{Eᵢ}` -/

section
variable (E : Nat → Nat) (L : Nat)

/-- `Z₀ = ∏_{i<L} (4pᵢ)^{Eᵢ}`. -/
abbrev Zsc : Int := zprod (fun i => (4 * (nthPrime i : Int)) ^ E i) L

/-- `Mq(n) = ∏_{i<L} (4pᵢ)^{Eᵢ − vᵢ(n)}`. -/
abbrev Mq (n : Nat) : Int := zprod (fun i => (4 * (nthPrime i : Int)) ^ (E i - FactorGraph.exp (ofNat n) i)) L

theorem Zsc_pos : 0 < Zsc E L := by
  unfold Zsc
  induction L with
  | zero => show (0 : Int) < 1; decide
  | succ k ih => exact Int.mul_pos ih (Int.pow_pos (by have := nthPrime_two k; omega))

theorem zprod_stableL {f : Nat → Int} {a b : Nat} (hf : ∀ i, a ≤ i → f i = 1) (hab : a ≤ b) : zprod f b = zprod f a := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  exact zprod_stable hf k

/-- **`4^{Ω(n)}·n·Mq(n) = Z₀`** for `vᵢ(n) ≤ Eᵢ`, `E` supported below `L`. -/
theorem F4_n_Mq (hE : ∀ i, L ≤ i → E i = 0) {n : Nat} (hn : 0 < n) (hle : ∀ i, FactorGraph.exp (ofNat n) i ≤ E i) :
    F4 n * (n : Int) * Mq E L n = Zsc E L := by
  have hstL : ∀ i, L ≤ i → FactorGraph.exp (ofNat n) i = 0 := fun i hi => by have := hle i; rw [hE i hi] at this; omega
  have hF4 : F4 n = zprod (fun i => (4 : Int) ^ FactorGraph.exp (ofNat n) i) L := by
    show mulV c4 n _ = _
    unfold mulV c4
    rcases Nat.le_total n L with h | h
    · rw [zprod_stableL (fun i hi => by rw [ofNat_stage hn i hi]; rfl) h]
    · rw [zprod_stableL (fun i hi => by rw [hstL i hi]; rfl) h]
  have hnv : (n : Int) = zprod (fun i => ((nthPrime i : Nat) : Int) ^ FactorGraph.exp (ofNat n) i) L := by
    have h1 := zprod_cast (fun i => nthPrime i ^ FactorGraph.exp (ofNat n) i) L
    push_cast at h1
    rw [h1, ← eval_eq (fun i hi => hstL i hi), eval_ofNat n hn]
  rw [hF4, hnv, ← zprod_mul, ← zprod_mul]
  refine zprod_congr L fun i _ => ?_
  have := hle i
  show (4 : Int) ^ FactorGraph.exp (ofNat n) i * ((nthPrime i : Nat) : Int) ^ FactorGraph.exp (ofNat n) i *
    (4 * (nthPrime i : Int)) ^ (E i - FactorGraph.exp (ofNat n) i) = (4 * (nthPrime i : Int)) ^ E i
  rw [← Int.mul_pow, ← Int.pow_add, show FactorGraph.exp (ofNat n) i + (E i - FactorGraph.exp (ofNat n) i) = E i by omega]

end

/-! ## Range sums to divisor sums -/

theorem smB_cSm (S : Nat → Bool) {n : Nat} (h : smB S n) : mulN (cSm S) n ≠ 0 := by
  have : mulN (cSm S) n = 1 := by
    unfold mulN mulV
    refine (zprod_congr n fun i hi => ?_).trans (zprod_one n)
    show cSm S i (FactorGraph.exp (ofNat n) i) = 1
    unfold cSm
    cases hS : S i
    · rw [if_neg (by decide), if_pos (h i hi hS)]
    · rw [if_pos rfl]
  rw [this]; decide

theorem zsum_le_termwise {f g : Nat → Int} : ∀ x, (∀ n, 1 ≤ n → n ≤ x → f n ≤ g n) →
    TDLean.Factor.zsum f x ≤ TDLean.Factor.zsum g x
  | 0, _ => Int.le_refl _
  | x + 1, h => Int.add_le_add (zsum_le_termwise x fun n h1 h2 => h n h1 (by omega)) (h (x + 1) (by omega) (Nat.le_refl _))

/-- **A range sum over smooth `n ≤ N+1` is at most the divisor sum** (nonnegative terms). -/
theorem range_le_div (S : Nat → Bool) {L : Nat} (hL : ∀ i, L ≤ i → S i = false) (N : Nat) (g : Nat → Int)
    (hg : ∀ n, 0 ≤ g n) (P : Nat → Prop) [DecidablePred P] :
    TDLean.Factor.zsum (fun n => if smB S n ∧ P n then g n else 0) (N + 1) ≤ lsum g (divList (Mof S L N)) := by
  have hM : 0 < Mof S L N := eval_pos _
  rw [dsum_eq_range g hM]
  have hnn : ∀ n, 0 ≤ (if Mof S L N % n = 0 then g n else 0) := fun n => by
    split
    · exact hg n
    · exact Int.le_refl _
  refine Int.le_trans (zsum_le_termwise (g := fun n => if Mof S L N % n = 0 then g n else 0) (N + 1) fun n h1 h2 => ?_) ?_
  · show (if smB S n ∧ P n then g n else 0) ≤ (if Mof S L N % n = 0 then g n else 0)
    by_cases hc : smB S n ∧ P n
    · exact Int.le_of_eq (by rw [if_pos hc, if_pos (Nat.mod_eq_zero_of_dvd (smooth_dvd S hL (by omega) (by omega) (smB_cSm S hc.1)))])
    · rw [if_neg hc]; exact hnn n
  refine Int.le_trans (zsum_mono_len hnn (N + 1) (Mof S L N)) (Int.le_of_eq ?_)
  rw [Nat.add_comm, zsum_tail_zero (x := Mof S L N) (fun n hn => by rw [if_neg (by rw [Nat.mod_eq_of_lt hn]; omega)]) (N + 1)]

/-! ## The double divisor sum as a product -/

theorem zprod_ind (P : Nat → Prop) [DecidablePred P] : ∀ n,
    zprod (fun i => if P i then (1 : Int) else 0) n = if (∀ i, i < n → P i) then 1 else 0
  | 0 => by rw [if_pos (fun i h => absurd h (Nat.not_lt_zero i))]; rfl
  | n + 1 => by
    show zprod _ n * (if P n then 1 else 0) = _
    rw [zprod_ind P n]
    by_cases h1 : ∀ i, i < n → P i
    · by_cases h2 : P n
      · rw [if_pos h1, if_pos h2, if_pos (fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
          · exact h1 i h
          · rw [h]; exact h2)]; rfl
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (h n (Nat.lt_succ_self n)))]; rfl
    · rw [if_neg h1, if_neg (show ¬ ∀ i, i < n + 1 → P i from fun h => h1 (fun i hi => h i (Nat.lt_succ_of_lt hi))), Int.zero_mul]

section
variable (ρ M : Nat)

/-- The local data of the double sum. -/
abbrev cW (i a b : Nat) : Int :=
  (if FactorGraph.exp (ofNat ρ) i ≤ a + b then 1 else 0) *
    (bLoc i a * (4 * (nthPrime i : Int)) ^ (FactorGraph.exp (ofNat M) i - a)) *
    (bLoc i b * (4 * (nthPrime i : Int)) ^ (FactorGraph.exp (ofNat M) i - b))

/-- `gI(n) = b(n)·Mq(n)` with the stage `M`. -/
abbrev gI (n : Nat) : Int := bB n * Mq (FactorGraph.exp (ofNat M)) M n

end

/-- **The double divisor sum is a product of local double sums**, for `supp ρ` inside the primes of `M`. -/
theorem div2_eq (ρ M : Nat) (hρ : 0 < ρ) (hM : 0 < M) (hsupp : ∀ i, 0 < FactorGraph.exp (ofNat ρ) i → i < M) :
    lsum (fun D => lsum (fun D' => if ρ ∣ D * D' then gI M D * gI M D' else 0) (divList M)) (divList M) =
      zprod (fun i => loc2 (cW ρ M) i (FactorGraph.exp (ofNat M) i)) M := by
  rw [← box2 (cW ρ M) (FactorGraph.exp (ofNat M)) M]
  unfold divList
  rw [lsum_map]
  refine lsum_congr _ fun v hv => ?_
  rw [lsum_map]
  refine lsum_congr _ fun w hw => ?_
  have hvz := subs_vanish _ M v hv
  have hwz := subs_vanish _ M w hw
  have hvle := subs_le _ M v hv
  have hwle := subs_le _ M w hw
  iset D := eval (gOf M v)
  iset D' := eval (gOf M w)
  have hD : 0 < D := eval_pos _
  have hD' : 0 < D' := eval_pos _
  have exD : ∀ i, FactorGraph.exp (ofNat D) i = if i < M then v i else 0 := fun i => by
    show FactorGraph.exp (ofNat (eval (gOf M v))) i = _; rw [exp_ofNat_eval, exp_gOf]
  have exD' : ∀ i, FactorGraph.exp (ofNat D') i = if i < M then w i else 0 := fun i => by
    show FactorGraph.exp (ofNat (eval (gOf M w))) i = _; rw [exp_ofNat_eval, exp_gOf]
  -- the divisibility indicator
  have hdiv : (if ρ ∣ D * D' then (1 : Int) else 0) =
      zprod (fun i => if FactorGraph.exp (ofNat ρ) i ≤ v i + w i then (1 : Int) else 0) M := by
    rw [zprod_ind]
    have hiff : ρ ∣ D * D' ↔ ∀ i, i < M → FactorGraph.exp (ofNat ρ) i ≤ v i + w i := by
      rw [dvd_iff_exp hρ (Nat.mul_pos hD hD')]
      constructor
      · intro h i hi; have := h i; rw [ofNat_mul' hD hD', exD, exD', if_pos hi, if_pos hi] at this; exact this
      · intro h i
        rw [ofNat_mul' hD hD', exD, exD']
        by_cases hi : i < M
        · rw [if_pos hi, if_pos hi]; exact h i hi
        · rw [if_neg hi, if_neg hi]
          by_cases he : 0 < FactorGraph.exp (ofNat ρ) i
          · exact absurd (hsupp i he) hi
          · omega
    by_cases h : ρ ∣ D * D'
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  -- the weights
  have hb : bB D = mulV bLoc M v := mulN_gOf bLoc (fun _ => rfl) hvz
  have hb' : bB D' = mulV bLoc M w := mulN_gOf bLoc (fun _ => rfl) hwz
  have hq : Mq (FactorGraph.exp (ofNat M)) M D = zprod (fun i => (4 * (nthPrime i : Int)) ^ (FactorGraph.exp (ofNat M) i - v i)) M :=
    zprod_congr M fun i hi => by rw [exD, if_pos hi]
  have hq' : Mq (FactorGraph.exp (ofNat M)) M D' = zprod (fun i => (4 * (nthPrime i : Int)) ^ (FactorGraph.exp (ofNat M) i - w i)) M :=
    zprod_congr M fun i hi => by rw [exD', if_pos hi]
  have e1 : (if ρ ∣ D * D' then gI M D * gI M D' else 0) = (if ρ ∣ D * D' then (1 : Int) else 0) * (gI M D * gI M D') := by
    split <;> iring
  rw [e1, hdiv]
  show _ = mulV2 (cW ρ M) M v w
  unfold mulV2 gI
  rw [hb, hb', hq, hq']
  unfold mulV
  rw [← zprod_mul, ← zprod_mul, ← zprod_mul, ← zprod_mul]
  exact zprod_congr M fun i _ => (Int.mul_assoc _ _ _).symm

/-! ## The bound on `W_ρ` -/

theorem zprod_4p_nonneg (f : Nat → Nat) : ∀ k, 0 ≤ zprod (fun i => (4 * (nthPrime i : Int)) ^ (f i)) k
  | 0 => by show (0 : Int) ≤ 1; decide
  | k + 1 => Int.mul_nonneg (zprod_4p_nonneg f k) (Int.pow_nonneg (by have := nthPrime_two k; omega))

theorem gI_nonneg (M n : Nat) : 0 ≤ gI M n :=
  Int.mul_nonneg (bB_nonneg n) (zprod_4p_nonneg _ M)

/-- The `Z₀` of the stage `M`. -/
abbrev ZM (M : Nat) : Int := Zsc (FactorGraph.exp (ofNat M)) M

theorem ZM_pos (M : Nat) : 0 < ZM M := Zsc_pos _ _

/-- `|α(n)| n^{−1} ≤ b(n)Mq(n)/Z₀` for `n ∣ M`. -/
theorem term_gI {M n : Nat} (hM : 0 < M) (hn : 0 < n) (hdv : n ∣ M) :
    Q.Le (ofInt (bB n) * invF4 n * invSucc (n - 1)) ⟨gI M n, (ZM M).toNat, by have := ZM_pos M; omega⟩ := by
  have hle : ∀ i, FactorGraph.exp (ofNat n) i ≤ FactorGraph.exp (ofNat M) i := (dvd_iff_exp hn hM).mp hdv
  have hid := F4_n_Mq (FactorGraph.exp (ofNat M)) M (fun i hi => ofNat_stage hM i hi) hn hle
  have hZ := ZM_pos M
  have hF := F4_pos n
  refine Q.le_of_eqv ?_
  unfold Q.Eqv ofInt invF4 invSucc gI; simp only [mul_num, mul_den]
  rw [Int.toNat_of_nonneg (by omega)]
  push_cast
  rw [Int.toNat_of_nonneg (by omega)]
  have hc : ((n - 1 : Nat) : Int) + 1 = (n : Int) := by omega
  rw [hc]
  show bB n * 1 * 1 * Zsc (FactorGraph.exp (ofNat M)) M = bB n * Mq (FactorGraph.exp (ofNat M)) M n * (1 * F4 n * (n : Int))
  rw [← hid]; iring

/-- The stage `M = ∏_{p∣ρ} p^{N+1}`. -/
abbrev Mρ (ρ N : Nat) : Nat := Mof (Sρ ρ) ρ N

theorem Mρ_pos (ρ N : Nat) : 0 < Mρ ρ N := eval_pos _

theorem supp_lt_Mρ {ρ N : Nat} (hρ : 0 < ρ) : ∀ i, 0 < FactorGraph.exp (ofNat ρ) i → i < Mρ ρ N := fun i he => by
  have hS : Sρ ρ i = true := by show decide _ = true; exact decide_eq_true he
  have hiρ : i < ρ := by
    by_cases h : i < ρ
    · exact h
    · exact absurd (Sρ_bound hρ i (by omega)) (by rw [hS]; decide)
  have h2 : nthPrime i ≤ Mρ ρ N := prime_le_Mof (Sρ ρ) (N := N) hiρ hS
  have := nthPrime_ge i
  omega

theorem lsum_nonneg' {α : Type} (f : α → Int) (hf : ∀ a, 0 ≤ f a) : ∀ l : List α, 0 ≤ lsum f l
  | [] => Int.le_refl _
  | a :: l => Int.add_nonneg (hf a) (lsum_nonneg' f hf l)

theorem zsum_zero' : ∀ x, TDLean.Factor.zsum (fun _ => (0 : Int)) x = 0
  | 0 => rfl
  | x + 1 => by show TDLean.Factor.zsum _ x + 0 = 0; rw [zsum_zero' x]; rfl

/-- **The Int double sum** over smooth `n, n′ ≤ N+1` with `ρ ∣ nn′` is at most the product of local double sums. -/
theorem int2_le (ρ N : Nat) (hρ : 0 < ρ) :
    isumZ (fun d => isumZ (fun c => if smB (Sρ ρ) (d + 1) ∧ smB (Sρ ρ) (c + 1) ∧ ρ ∣ (d + 1) * (c + 1)
      then gI (Mρ ρ N) (d + 1) * gI (Mρ ρ N) (c + 1) else 0) N) N ≤
      zprod (fun i => loc2 (cW ρ (Mρ ρ N)) i (FactorGraph.exp (ofNat (Mρ ρ N)) i)) (Mρ ρ N) := by
  iset M := Mρ ρ N
  iset S := Sρ ρ
  have hL := Sρ_bound hρ
  rw [← div2_eq ρ M hρ (Mρ_pos ρ N) (supp_lt_Mρ hρ)]
  rw [isumZ_zsum (fun n => isumZ (fun c => if smB S n ∧ smB S (c + 1) ∧ ρ ∣ n * (c + 1) then gI M n * gI M (c + 1) else 0) N) N]
  -- inner sums
  iset G : Nat → Int := fun n => lsum (fun D' => if ρ ∣ n * D' then gI M n * gI M D' else 0) (divList M)
  have hG0 : ∀ n, 0 ≤ G n := fun n => lsum_nonneg' _ (fun D' => by
    show 0 ≤ (if ρ ∣ n * D' then gI M n * gI M D' else 0)
    split
    · exact Int.mul_nonneg (gI_nonneg M n) (gI_nonneg M D')
    · exact Int.le_refl _) _
  have hinner : ∀ n, isumZ (fun c => if smB S n ∧ smB S (c + 1) ∧ ρ ∣ n * (c + 1) then gI M n * gI M (c + 1) else 0) N ≤
      (if smB S n ∧ True then G n else 0) := fun n => by
    rw [isumZ_zsum (fun n' => if smB S n ∧ smB S n' ∧ ρ ∣ n * n' then gI M n * gI M n' else 0) N]
    by_cases hn : smB S n
    · rw [if_pos ⟨hn, trivial⟩]
      refine Int.le_trans (Int.le_of_eq (TDLean.Factor.zsum_congr (N + 1) fun n' _ _ => ?_))
        (range_le_div S hL N (fun D' => if ρ ∣ n * D' then gI M n * gI M D' else 0) (fun D' => by
          show 0 ≤ (if ρ ∣ n * D' then gI M n * gI M D' else 0)
          split
          · exact Int.mul_nonneg (gI_nonneg M n) (gI_nonneg M D')
          · exact Int.le_refl _) (fun _ => True))
      by_cases h1 : smB S n'
      · by_cases h2 : ρ ∣ n * n'
        · rw [if_pos ⟨hn, h1, h2⟩, if_pos ⟨h1, trivial⟩, if_pos h2]
        · rw [if_neg (fun h => h2 h.2.2), if_pos ⟨h1, trivial⟩, if_neg h2]
      · rw [if_neg (fun h => h1 h.2.1), if_neg (fun h => h1 h.1)]
    · rw [if_neg (fun h => hn h.1)]
      exact Int.le_of_eq (TDLean.Factor.zsum_congr (N + 1) (fun n' _ _ => by rw [if_neg (fun h => hn h.1)]) |>.trans
        (zsum_zero' (N + 1)))
  refine Int.le_trans (zsum_le_termwise (N + 1) fun n _ _ => hinner n) (range_le_div S hL N G hG0 (fun _ => True))

theorem alq_nonneg (n : Nat) : Q.Le 0 (ofInt (bB n) * invF4 n) := by
  have hb := bB_nonneg n
  unfold Q.Le ofInt invF4; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  push_cast; have := Int.mul_nonneg hb (show (0 : Int) ≤ 1 by decide); omega

theorem rpow_w0e_le {ε : Q} (hε0 : Q.Le 0 ε) {N d : Nat} (hd : d ≤ N) :
    R.Le (R.rpowNeg (R.ofQ (w0e ε)) d) (R.exp (R.ofQ ε * R.lnat N) * R.ofQ (invSucc d)) := by
  unfold R.rpowNeg
  have e1 : R.Eqv (-(R.ofQ (w0e ε) * R.lnat d)) (R.ofQ ε * R.lnat d + -R.lnat d) :=
    RE.eqv [R.lnat d] (e1 := .neg (.mul (.const (w0e ε)) (.var 0))) (e2 := .add (.mul (.const ε) (.var 0)) (.neg (.var 0)))
      fun _ => by simp only [RE.ev]; unfold w0e; qeqA
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.exp_respects e1) (R.exp_add _ _))) ?_
  exact rmul_le2 (R.exp_mono (R.mul_le_mul_left' (R.ofQ_le hε0) (R.lnat_le hd))) (R.le_of_eqv (R.exp_neg_lnat d))
    (R.exp_nonneg _) (R.exp_nonneg _)

theorem rpow_one_eq (c : Nat) : R.Eqv (R.rpowNeg (R.ofQ 1) c) (R.ofQ (invSucc c)) := by
  unfold R.rpowNeg
  exact R.eqv_trans (R.exp_respects (R.neg_respects (RE.eqv [R.lnat c] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
    fun _ => by simp only [RE.ev]; qeqA))) (R.exp_neg_lnat c)

/-- **`W_ρ ≤ e^{ε log(N+1)}·∏ loc2/Z₀²`.** -/
theorem W_le (ρ : Nat) (hρ : 0 < ρ) {ε : Q} (hε0 : Q.Le 0 ε) (N : Nat) :
    R.Le (Wρ ρ (w0e ε) N) (R.exp (R.ofQ ε * R.lnat N) *
      R.ofQ ⟨zprod (fun i => loc2 (cW ρ (Mρ ρ N)) i (FactorGraph.exp (ofNat (Mρ ρ N)) i)) (Mρ ρ N),
        (ZM (Mρ ρ N) * ZM (Mρ ρ N)).toNat, by have := ZM_pos (Mρ ρ N); have := Int.mul_pos this this; omega⟩) := by
  iset M := Mρ ρ N
  iset S := Sρ ρ
  iset Z := ZM M
  have hZ : 0 < Z := ZM_pos M
  have hZ2 : 0 < (Z * Z).toNat := by have := Int.mul_pos hZ hZ; omega
  iset Eε := R.exp (R.ofQ ε * R.lnat N)
  have hE0 : R.Le (R.ofQ 0) Eε := R.exp_nonneg _
  iset qn : Nat → Nat → Int := fun d c => if smB S (d + 1) ∧ smB S (c + 1) ∧ ρ ∣ (d + 1) * (c + 1)
    then gI M (d + 1) * gI M (c + 1) else 0
  have hterm : ∀ d c, d ≤ N → c ≤ N → R.Le (if smB S (d + 1) ∧ smB S (c + 1) ∧ ρ ∣ (d + 1) * (c + 1)
      then (R.abs (alR (d + 1)) * R.rpowNeg (R.ofQ (w0e ε)) d) * (R.abs (alR (c + 1)) * R.rpowNeg (R.ofQ 1) c) else R.ofQ 0)
      (Eε * R.ofQ ⟨qn d c, (Z * Z).toNat, hZ2⟩) := by
    intro d c hd hc
    by_cases hC : smB S (d + 1) ∧ smB S (c + 1) ∧ ρ ∣ (d + 1) * (c + 1)
    · rw [if_pos hC]
      have hqn : qn d c = gI M (d + 1) * gI M (c + 1) := by show (if _ then _ else _) = _; rw [if_pos hC]
      rw [hqn]
      have hdv1 := smooth_dvd S (Sρ_bound hρ) (N := N) (Nat.succ_pos d) (by omega) (smB_cSm S hC.1)
      have hdv2 := smooth_dvd S (Sρ_bound hρ) (N := N) (Nat.succ_pos c) (by omega) (smB_cSm S hC.2.1)
      have t1 := term_gI (Mρ_pos ρ N) (Nat.succ_pos d) hdv1
      have t2 := term_gI (Mρ_pos ρ N) (Nat.succ_pos c) hdv2
      have b1 : R.Le (R.abs (alR (d + 1)) * R.rpowNeg (R.ofQ (w0e ε)) d)
          (Eε * R.ofQ ⟨gI M (d + 1), Z.toNat, by omega⟩) := by
        refine R.le_trans (rmul_le2 (alR_abs_le (d + 1)) (rpow_w0e_le hε0 hd) (R.ofQ_le (alq_nonneg _)) (rpow_nonneg' _ _)) ?_
        refine R.le_trans (R.le_of_eqv (RE.eqv [Eε] (e1 := .mul (.const (ofInt (bB (d + 1)) * invF4 (d + 1))) (.mul (.var 0) (.const (invSucc d))))
          (e2 := .mul (.var 0) (.const (ofInt (bB (d + 1)) * invF4 (d + 1) * invSucc (d + 1 - 1)))) fun _ => by simp only [RE.ev]; qeqA))
          (R.mul_le_mul_left' hE0 (R.ofQ_le t1))
      have b2 : R.Le (R.abs (alR (c + 1)) * R.rpowNeg (R.ofQ 1) c) (R.ofQ ⟨gI M (c + 1), Z.toNat, by omega⟩) := by
        refine R.le_trans (rmul_le2 (alR_abs_le (c + 1)) (R.le_of_eqv (rpow_one_eq c)) (R.ofQ_le (alq_nonneg _)) (rpow_nonneg' _ _)) ?_
        exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (ofInt (bB (c + 1)) * invF4 (c + 1))) (.const (invSucc c)))
          (e2 := .const (ofInt (bB (c + 1)) * invF4 (c + 1) * invSucc (c + 1 - 1))) fun _ => by simp only [RE.ev]; qeqA)) (R.ofQ_le t2)
      refine R.le_trans (rmul_le2 b1 b2 (R.mul_nonneg hE0 (R.ofQ_le (by
        unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; have := gI_nonneg M (d + 1); try omega)))
        (R.mul_nonneg (R.abs_nonneg _) (rpow_nonneg' _ _))) (R.le_of_eqv ?_)
      refine R.eqv_trans (R.mul_assoc _ _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.eqv_symm (ofQ_mulA _ _)) (R.ofQ_eqv ?_)))
      unfold Q.Eqv; simp only [mul_num, mul_den]
      rw [Int.toNat_of_nonneg (by omega)]; push_cast; (try rw [Int.toNat_of_nonneg (by omega)]); try iring
    · rw [if_neg hC]
      have hqn : qn d c = 0 := by show (if _ then _ else _) = _; rw [if_neg hC]
      rw [hqn]
      exact R.le_of_eqv (RE.eqv [Eε] (e1 := .const 0) (e2 := .mul (.var 0) (.const ⟨0, (Z * Z).toNat, hZ2⟩)) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)
  refine R.le_trans (R.sumR_le fun d hd => R.sumR_le fun c hc => hterm d c hd hc) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.sumR_congr fun d _ => R.sumR_smul Eε _ N) (R.sumR_smul Eε _ N))) ?_
  refine R.mul_le_mul_left' hE0 ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.sumR_congr fun d _ => R.sumR_ofQ _ N) (R.sumR_ofQ _ N))) (R.ofQ_le ?_)
  refine Q.le_trans (Q.le_of_eqv (Q.eqv_trans (sumTo_congr fun d _ => sumTo_common (qn d) hZ2 N)
    (sumTo_common (fun d => isumZ (qn d) N) hZ2 N))) ?_
  unfold Q.Le; simp only
  exact Int.mul_le_mul_of_nonneg_right (int2_le ρ N hρ) (Int.ofNat_nonneg _)

end Cx

end TDLean.Constructive
