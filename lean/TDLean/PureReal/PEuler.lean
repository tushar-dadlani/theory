/-
  TDLean.PureReal.PEuler -- **H490: `Nat.mod` without core lemmas, Euler's criterion in `F_p`, and the number of
  square roots of an element of `F_p`, with no axioms at all** (move 12).

  * `Euler.mod_cong`: `x = x % y + k·y` (by induction on the fuel of `Nat.modCore.go`; the core lemmas
    `Nat.mod_add_div`, `Nat.sub_add_cancel`, … carry `propext`), `Euler.onCurve_fe`, `Euler.fe_onCurve`: the
    literal test `Hasse.onCurve` of `PHasseInst` is congruence mod `p`;
  * `Euler.pm1` (`c ≢ 0` ⇒ `c^{p−1} ≡ 1`), **`Euler.euler`**: for `p = 2k + 3`, `w ≢ 0` and `w^{k+1} ≡ 1` ⇒ `w` is a
    square (else `X^{k+1} − 1` would have the `k + 2` distinct roots `w, 1², …, (k+1)²`: `DF.root_bound`);
  * the count of `y < p` with `(x, y)` on the curve: **`Euler.count0`** (`w ≡ 0`: one), **`Euler.count1`**
    (`w ≢ 0`, `w^{k+1} ≡ 1`: two), **`Euler.count2`** (`w ≢ 0`, `w^{k+1} ≢ 1`: none), `w = x³ + ax + b`.

  Guards: `TDLean/Audit/PureRealWave590.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PRoots
import TDLean.PureReal.PHasseInst

set_option autoImplicit false

namespace TDLean.PureReal

namespace CR

theorem eqv_of_sub0 {α : Type} (S : CR α) {a b : α} (h : S.eqv (S.sub a b) S.zero) : S.eqv a b := by
  have e : S.eqv a (S.add (S.sub a b) b) := by cring
  exact S.trans e (S.trans (S.resp_l b h) (S.zero_add b))

end CR

namespace Euler

open Fp

/-! ## `Nat.mod` -/

theorem my_sac : ∀ (x y : Nat), y ≤ x → x - y + y = x
  | x, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | x + 1, y + 1, h => by
    rw [CR.succ_sub_succ' x y]
    exact congrArg Nat.succ (my_sac x y (Nat.le_of_succ_le_succ h))

theorem go_cong (y : Nat) (hy : 0 < y) : ∀ (fuel x : Nat) (h : x < fuel),
    ∃ k, x = Nat.modCore.go y hy fuel x h + k * y
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, x, h => by
    show ∃ k, x = (dite (y ≤ x) (fun h' => Nat.modCore.go y hy fuel (x - y)
      (Nat.div_rec_fuel_lemma hy h' h)) (fun _ => x)) + k * y
    match Nat.lt_or_ge x y with
    | Or.inl hl =>
      rw [dif_neg (Nat.not_le_of_gt hl)]
      exact ⟨0, by nring⟩
    | Or.inr hg =>
      rw [dif_pos hg]
      obtain ⟨k, hk⟩ := go_cong y hy fuel (x - y) (Nat.div_rec_fuel_lemma hy hg h)
      refine ⟨k + 1, ?_⟩
      have e := my_sac x y hg
      calc x = (x - y) + y := e.symm
        _ = (Nat.modCore.go y hy fuel (x - y) (Nat.div_rec_fuel_lemma hy hg h) + k * y) + y := by rw [← hk]
        _ = _ := by nring

theorem modCore_cong (x y : Nat) (hy : 0 < y) : ∃ k, x = Nat.modCore x y + k * y := by
  unfold Nat.modCore
  rw [dif_pos hy]
  exact go_cong y hy _ x _

/-- **`x = x % y + k·y`.** -/
theorem mod_cong (x y : Nat) (hy : 0 < y) : ∃ k, x = x % y + k * y :=
  match x with
  | 0 => ⟨0, by show 0 = 0 + 0 * y; nring⟩
  | n + 1 => by
    show ∃ k, n + 1 = ite (y ≤ n + 1) (Nat.modCore (n + 1) y) (n + 1) + k * y
    match Nat.lt_or_ge (n + 1) y with
    | Or.inl hl => rw [if_neg (Nat.not_le_of_gt hl)]; exact ⟨0, by nring⟩
    | Or.inr hg => rw [if_pos hg]; exact modCore_cong _ _ hy

variable (j : Nat)

theorem fe_mod (m : Nat) : FE (j + 1) m (m % (j + 2)) :=
  match mod_cong m (j + 2) (Nat.succ_pos _) with
  | ⟨k, hk⟩ => ⟨0, k, by
      show m + 0 * (j + 2) = m % (j + 2) + k * (j + 2)
      calc m + 0 * (j + 2) = m := by nring
        _ = _ := hk⟩

/-- Congruent residues below `p` are equal. -/
theorem eqlt {a b : Nat} (ha : a < j + 2) (hb : b < j + 2) (h : FE (j + 1) a b) : a = b := by
  have z : ∀ c : Nat, FE (j + 1) (c + (j + 1) * c) 0 := fun c => zero_of_dvd (j + 1) ⟨c, by nring⟩
  match Nat.lt_or_ge a b with
  | Or.inl hl =>
    have h1 := fe_trans (j + 1) (fe_add (j + 1) h (fe_refl (j + 1) ((j + 1) * b))) (z b)
    exact absurd h1 (ne_of_lt (j + 1) hl hb)
  | Or.inr hg =>
    match Nat.lt_or_ge b a with
    | Or.inl hl =>
      have h1 := fe_trans (j + 1) (fe_add (j + 1) (fe_symm (j + 1) h) (fe_refl (j + 1) ((j + 1) * a))) (z a)
      exact absurd h1 (ne_of_lt (j + 1) hl ha)
    | Or.inr hg2 => exact Nat.le_antisymm hg2 hg

theorem onCurve_fe {a b x y : Nat} (h : Hasse.onCurve (j + 2) a b x y = true) :
    FE (j + 1) (y * y) (x * x * x + a * x + b) := by
  have e : y * y % (j + 2) = (x * x * x + a * x + b) % (j + 2) := Nat.eq_of_beq_eq_true h
  have h1 := fe_mod j (y * y)
  rw [e] at h1
  exact fe_trans (j + 1) h1 (fe_symm (j + 1) (fe_mod j _))

theorem fe_onCurve {a b x y : Nat} (h : FE (j + 1) (y * y) (x * x * x + a * x + b)) :
    Hasse.onCurve (j + 2) a b x y = true := by
  have e : y * y % (j + 2) = (x * x * x + a * x + b) % (j + 2) :=
    eqlt j (Nat.mod_lt _ (Nat.succ_pos _)) (Nat.mod_lt _ (Nat.succ_pos _))
      (fe_trans (j + 1) (fe_symm (j + 1) (fe_mod j _)) (fe_trans (j + 1) h (fe_mod j _)))
  show Nat.beq (y * y % (j + 2)) ((x * x * x + a * x + b) % (j + 2)) = true
  rw [e]; exact CR.beq_self' _

theorem onCurve_false {a b x y : Nat} (h : ¬ FE (j + 1) (y * y) (x * x * x + a * x + b)) :
    Hasse.onCurve (j + 2) a b x y = false := by
  cases hc : Hasse.onCurve (j + 2) a b x y with
  | false => rfl
  | true => exact absurd (onCurve_fe j hc) h

/-! ## Counting -/

theorem ne_of_lt' {a b : Nat} (h : a < b) : a ≠ b := fun e => Nat.lt_irrefl b (e ▸ h)

theorem false_of_ne {p a b x m y1 : Nat}
    (hg : Hasse.onCurve p a b x m = true → m = y1) (hne : m ≠ y1) : Hasse.onCurve p a b x m = false := by
  cases hc : Hasse.onCurve p a b x m with
  | false => rfl
  | true => exact absurd (hg hc) hne

theorem count_zero {p a b x M : Nat} (hg : ∀ y, y < M → Hasse.onCurve p a b x y = false) :
    ∀ m, m ≤ M → Hasse.countY p a b x m = 0
  | 0, _ => rfl
  | m + 1, hm => by
    show Hasse.countY p a b x m + cond (Hasse.onCurve p a b x m) 1 0 = 0
    rw [hg m hm, count_zero hg m (Nat.le_of_succ_le hm)]
    rfl

theorem count_one {p a b x M y1 : Nat}
    (hg : ∀ y, y < M → (Hasse.onCurve p a b x y = true ↔ y = y1)) :
    ∀ m, m ≤ M → (m ≤ y1 → Hasse.countY p a b x m = 0) ∧ (y1 < m → Hasse.countY p a b x m = 1)
  | 0, _ => ⟨fun _ => rfl, fun h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1, hm => by
    have ih := count_one hg m (Nat.le_of_succ_le hm)
    have hgm := hg m hm
    show ((m + 1 ≤ y1 → Hasse.countY p a b x m + cond (Hasse.onCurve p a b x m) 1 0 = 0) ∧
      (y1 < m + 1 → Hasse.countY p a b x m + cond (Hasse.onCurve p a b x m) 1 0 = 1))
    match Nat.lt_or_ge m y1 with
    | Or.inl hl =>
      rw [false_of_ne hgm.mp (ne_of_lt' hl), ih.1 (Nat.le_of_lt hl)]
      exact ⟨fun _ => rfl, fun h => absurd (Nat.lt_of_lt_of_le hl (Nat.le_of_lt_succ h)) (Nat.lt_irrefl _)⟩
    | Or.inr hge =>
      match Nat.lt_or_ge y1 m with
      | Or.inl hl =>
        rw [false_of_ne hgm.mp (fun e => ne_of_lt' hl e.symm), ih.2 hl]
        exact ⟨fun h => absurd (Nat.lt_of_lt_of_le hl (Nat.le_of_succ_le h)) (Nat.lt_irrefl _), fun _ => rfl⟩
      | Or.inr hle =>
        have e : m = y1 := Nat.le_antisymm hle hge
        rw [hgm.mpr e, ih.1 hle]
        exact ⟨fun h => absurd (e ▸ h) (Nat.not_succ_le_self m), fun _ => rfl⟩

theorem count_two {p a b x M y1 y2 : Nat} (h12 : y1 < y2)
    (hg : ∀ y, y < M → (Hasse.onCurve p a b x y = true ↔ (y = y1 ∨ y = y2))) :
    ∀ m, m ≤ M → (m ≤ y1 → Hasse.countY p a b x m = 0) ∧ (y1 < m → m ≤ y2 → Hasse.countY p a b x m = 1) ∧
      (y2 < m → Hasse.countY p a b x m = 2)
  | 0, _ => ⟨fun _ => rfl, fun h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1, hm => by
    have ih := count_two h12 hg m (Nat.le_of_succ_le hm)
    have hgm := hg m hm
    have hf : m ≠ y1 → m ≠ y2 → Hasse.onCurve p a b x m = false := fun n1 n2 => by
      cases hc : Hasse.onCurve p a b x m with
      | false => rfl
      | true => exact match hgm.mp hc with
        | Or.inl e => absurd e n1
        | Or.inr e => absurd e n2
    show ((m + 1 ≤ y1 → Hasse.countY p a b x m + cond (Hasse.onCurve p a b x m) 1 0 = 0) ∧
      (y1 < m + 1 → m + 1 ≤ y2 → Hasse.countY p a b x m + cond (Hasse.onCurve p a b x m) 1 0 = 1) ∧
      (y2 < m + 1 → Hasse.countY p a b x m + cond (Hasse.onCurve p a b x m) 1 0 = 2))
    match Nat.lt_or_ge m y1 with
    | Or.inl hl =>
      rw [hf (ne_of_lt' hl) (ne_of_lt' (Nat.lt_trans hl h12)), ih.1 (Nat.le_of_lt hl)]
      exact ⟨fun _ => rfl, fun h => absurd (Nat.lt_of_lt_of_le hl (Nat.le_of_lt_succ h)) (Nat.lt_irrefl _),
        fun h => absurd (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ h) hl) h12) (Nat.lt_irrefl _)⟩
    | Or.inr hge1 =>
      match Nat.lt_or_ge y1 m with
      | Or.inr hle1 =>
        have e : m = y1 := Nat.le_antisymm hle1 hge1
        rw [hgm.mpr (Or.inl e), ih.1 hle1]
        refine ⟨fun h => absurd (e ▸ h) (Nat.not_succ_le_self m), fun _ _ => rfl, fun h => ?_⟩
        exact absurd (Nat.lt_of_lt_of_le h12 (Nat.le_of_lt_succ (e ▸ h))) (Nat.lt_irrefl _)
      | Or.inl hl1 =>
        have n1 : m ≠ y1 := fun e => ne_of_lt' hl1 e.symm
        match Nat.lt_or_ge m y2 with
        | Or.inl hl2 =>
          rw [hf n1 (ne_of_lt' hl2), ih.2.1 hl1 (Nat.le_of_lt hl2)]
          exact ⟨fun h => absurd (Nat.lt_of_lt_of_le hl1 (Nat.le_of_succ_le h)) (Nat.lt_irrefl _),
            fun _ _ => rfl, fun h => absurd (Nat.lt_of_lt_of_le hl2 (Nat.le_of_lt_succ h)) (Nat.lt_irrefl _)⟩
        | Or.inr hge2 =>
          match Nat.lt_or_ge y2 m with
          | Or.inl hl2 =>
            rw [hf n1 (fun e => ne_of_lt' hl2 e.symm), ih.2.2 hl2]
            exact ⟨fun h => absurd (Nat.lt_of_lt_of_le hl1 (Nat.le_of_succ_le h)) (Nat.lt_irrefl _),
              fun _ h => absurd (Nat.lt_of_lt_of_le hl2 (Nat.le_of_succ_le h)) (Nat.lt_irrefl _), fun _ => rfl⟩
          | Or.inr hle2 =>
            have e : m = y2 := Nat.le_antisymm hle2 hge2
            rw [hgm.mpr (Or.inr e), ih.2.1 hl1 hle2]
            exact ⟨fun h => absurd (Nat.lt_of_lt_of_le hl1 (Nat.le_of_succ_le h)) (Nat.lt_irrefl _),
              fun _ h => absurd (e ▸ h) (Nat.not_succ_le_self m), fun _ => rfl⟩

/-! ## Euler's criterion -/

variable (hp : Factor.EuclidLoop.IsPrime (j + 2))
include hp

set_option quotPrecheck false in
local notation "SS" => (Fp.fpDF j hp).R

/-- `c ≢ 0` ⇒ `c^{p−1} ≡ 1`. -/
theorem pm1 {c : Nat} (hc : ¬ FE (j + 1) c 0) : FE (j + 1) ((SS).pw c (j + 1)) 1 :=
  cancel (j + 1) hp hc (fe_trans (j + 1) (fermat (j + 1) hp c) (fe_of_eq (j + 1) (Nat.one_mul c).symm))

omit hp in
theorem dvd_zero_of {x : Nat} (h : FE (j + 1) x 0) : (j + 2) ∣ x := dvd_of_zero (j + 1) h

theorem sub0_of {a b : Nat} (h : FE (j + 1) a b) : FE (j + 1) (a + (j + 1) * b) 0 :=
  (SS).sub_zero_of h

theorem of_sub0 {a b : Nat} (h : FE (j + 1) (a + (j + 1) * b) 0) : FE (j + 1) a b := (SS).eqv_of_sub0 h

/-- Squares or not, decidably. -/
theorem sq_dec (w : Nat) : ∀ m, (∃ y, y < m ∧ FE (j + 1) (y * y) w) ∨ (∀ y, y < m → ¬ FE (j + 1) (y * y) w)
  | 0 => Or.inr (fun _ h => absurd h (Nat.not_lt_zero _))
  | m + 1 => match sq_dec w m with
    | Or.inl ⟨y, hy, e⟩ => Or.inl ⟨y, Nat.lt_succ_of_lt hy, e⟩
    | Or.inr hn => by
      cases hz : isZ (j + 1) (m * m + (j + 1) * w) with
      | true => exact Or.inl ⟨m, Nat.lt_succ_self m, of_sub0 j hp (isZ_t (j + 1) _ hz)⟩
      | false =>
        refine Or.inr (fun y hy e => ?_)
        match Nat.lt_or_ge y m with
        | Or.inl hl => exact hn y hl e
        | Or.inr hg =>
          have : y = m := Nat.le_antisymm (Nat.le_of_lt_succ hy) hg
          rw [this] at e
          exact isZ_f (j + 1) _ hz (sub0_of j hp e)

omit hp in
/-- `[k², …, 1²]`. -/
def sqL : Nat → List Nat
  | 0 => []
  | i + 1 => (i + 1) * (i + 1) :: sqL i

omit hp in
theorem sqL_len : ∀ i, (sqL i).length = i
  | 0 => rfl
  | i + 1 => congrArg Nat.succ (sqL_len i)

omit hp in
theorem k1_lt {k : Nat} (hj : j = k + k + 1) : k + 1 < j + 2 := by
  rw [hj]; exact Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_add_left k k)))

omit hp in
theorem kk_lt {k : Nat} (hj : j = k + k + 1) : (k + 1) + (k + 1) < j + 2 := by
  have e : j + 2 = ((k + 1) + (k + 1)) + 1 := by rw [hj]; nring
  rw [e]; exact Nat.lt_succ_self _

/-- `0 < c < m ≤ k + 1` ⇒ `c² ≢ m²` (`p = 2k + 3`). -/
theorem sq_ne {k : Nat} (hj : j = k + k + 1) {c m : Nat} (hc : 0 < c) (hcm : c < m) (hm : m ≤ k + 1) :
    ¬ FE (j + 1) (c * c + (j + 1) * (m * m)) 0 := fun h => by
  obtain ⟨e, he, hpos⟩ := ex_add_of_lt hcm
  have h2 : FE (j + 1) (c * c + (j + 1) * (m * m) + e * (c + c + e)) 0 :=
    zero_of_dvd (j + 1) ⟨m * m, by rw [he]; nring⟩
  have h3 : FE (j + 1) (e * (c + c + e)) 0 :=
    fe_trans (j + 1) (fe_trans (j + 1) (fe_of_eq (j + 1) (Nat.zero_add _).symm)
      (fe_add (j + 1) (fe_symm (j + 1) h) (fe_refl (j + 1) _))) h2
  have hle : m < j + 2 := Nat.lt_of_le_of_lt hm (k1_lt j hj)
  match Factor.Pure.euclid_lemma hp _ _ (dvd_of_zero (j + 1) h3) with
  | Or.inl hd =>
    have := eq_zero_of_dvd_lt (j + 1) hd (Nat.lt_of_le_of_lt (he ▸ Nat.le_add_left e c) hle)
    rw [this] at hpos; exact Nat.lt_irrefl 0 hpos
  | Or.inr hd =>
    have hlt : c + c + e < j + 2 := by
      have e2 : c + c + e = c + m := by rw [he]; nring
      rw [e2]
      have : c + m ≤ (k + 1) + (k + 1) := Nat.add_le_add (Nat.le_of_lt (Nat.lt_of_lt_of_le hcm hm)) hm
      exact Nat.lt_of_le_of_lt this (kk_lt j hj)
    have := eq_zero_of_dvd_lt (j + 1) hd hlt
    have hp0 : 0 < c + c + e := Nat.lt_of_lt_of_le hpos (Nat.le_add_left e _)
    rw [this] at hp0; exact Nat.lt_irrefl 0 hp0

theorem allNe_sq {k : Nat} (hj : j = k + k + 1) {m : Nat} (hm : m ≤ k + 1) :
    ∀ i, i < m → (SS).AllNe (m * m) (sqL i)
  | 0, _ => trivial
  | i + 1, hi => ⟨sq_ne j hp hj (Nat.succ_pos i) hi hm, allNe_sq hj hm i (Nat.lt_of_succ_lt hi)⟩

theorem dist_sq {k : Nat} (hj : j = k + k + 1) : ∀ m, m ≤ k + 1 → (SS).Dist (sqL m)
  | 0, _ => trivial
  | m + 1, hm => ⟨allNe_sq j hp hj hm m (Nat.lt_succ_self m), dist_sq hj m (Nat.le_of_succ_le hm)⟩

theorem allNe_w {w : Nat} {M : Nat} (hn : ∀ y, y < M → ¬ FE (j + 1) (y * y) w) :
    ∀ i, i < M → (SS).AllNe w (sqL i)
  | 0, _ => trivial
  | i + 1, hi => ⟨fun h => hn (i + 1) hi (of_sub0 j hp h), allNe_w hn i (Nat.lt_of_succ_lt hi)⟩

/-- The polynomial `X^{k+1} − 1`. -/
def xk (k : Nat) : List Nat := (CR.polyCR (SS)).sub ((CR.polyCR (SS)).pw (SS).pX (k + 1)) (CR.polyCR (SS)).one

theorem peval_xk (k c : Nat) : (SS).eqv ((SS).peval c (xk j hp k)) ((SS).sub ((SS).pw c (k + 1)) (SS).one) :=
  (SS).trans ((SS).peval_padd _ _ _) ((SS).add_resp ((SS).trans ((SS).peval_pw c _ _)
    ((SS).pw_resp ((SS).peval_pX c) _)) ((SS).trans ((SS).peval_pneg _ _) ((SS).neg_resp ((SS).peval_pC c _))))

theorem sq_root {k : Nat} (hj : j = k + k + 1) {c : Nat} (hc : ¬ FE (j + 1) c 0) :
    FE (j + 1) ((SS).pw (c * c) (k + 1)) 1 := by
  have e : j + 1 = (k + 1) + (k + 1) := by rw [hj]; nring
  have h1 := pm1 j hp hc
  have e2 : (SS).pw c (j + 1) = (SS).pw c ((k + 1) + (k + 1)) := congrArg _ e
  rw [e2] at h1
  exact (SS).trans ((SS).pw_mul c c (k + 1)) ((SS).trans ((SS).symm ((SS).pw_add c _ _)) h1)

theorem allV_sq {k : Nat} (hj : j = k + k + 1) : ∀ i, i < j + 2 → (SS).AllV (xk j hp k) (sqL i)
  | 0, _ => trivial
  | i + 1, hi => ⟨(SS).trans (peval_xk j hp k _) ((SS).sub_zero_of (sq_root j hp hj (fun h =>
      Nat.noConfusion (eq_zero_of_dvd_lt (j + 1) (dvd_of_zero (j + 1) h) hi)))), allV_sq hj i (Nat.lt_of_succ_lt hi)⟩

/-- **Euler's criterion** (the direction needed): `w ≢ 0`, `w^{k+1} ≡ 1` ⇒ `w` is a square. -/
theorem euler {k : Nat} (hj : j = k + k + 1) {w : Nat} (h1 : FE (j + 1) ((SS).pw w (k + 1)) 1) :
    ∃ y, y < j + 2 ∧ FE (j + 1) (y * y) w := by
  match sq_dec j hp w (j + 2) with
  | Or.inl h => exact h
  | Or.inr hn =>
    have hk : k + 1 < j + 2 := k1_lt j hj
    have hT : (SS).TE (xk j hp k) (k + 1) ((SS).sub (SS).one (SS).zero) :=
      (SS).TE_sub ((SS).TE_resp ((SS).pe_refl _) (Fp.pw_one (j + 1) (k + 1))
        ((SS).TE_idx (Nat.one_mul _) ((SS).TE_pw (SS).TE_X (k + 1))))
        ((SS).TE_low (Nat.succ_pos k) ((SS).DL_C (SS).one))
    have hne : ¬ (SS).eqv ((SS).sub (SS).one (SS).zero) (SS).zero := fun e =>
      (Fp.fpDF j hp).one_ne_zero ((SS).trans ((SS).symm ((SS).trans ((SS).resp_r _ (SS).neg_zero)
        ((SS).add_zero _))) e)
    exact absurd (Nat.lt_succ_self (k + 1)) (fun hl => (Fp.fpDF j hp).root_bound hT hne
      (L := w :: sqL (k + 1)) ⟨allNe_w j hp hn (k + 1) hk, dist_sq j hp hj (k + 1) (Nat.le_refl _)⟩
      ⟨(SS).trans (peval_xk j hp k w) ((SS).sub_zero_of h1), allV_sq j hp hj (k + 1) hk⟩
      (by show k + 1 < (sqL (k + 1)).length + 1; rw [sqL_len]; exact hl))

/-! ## The number of square roots -/

theorem count0 {a b x : Nat} (hw : FE (j + 1) (x * x * x + a * x + b) 0) :
    Hasse.countY (j + 2) a b x (j + 2) = 1 :=
  (count_one (y1 := 0) (fun y hy => ⟨fun h => by
      have e := fe_trans (j + 1) (onCurve_fe j h) hw
      match Factor.Pure.euclid_lemma hp _ _ (dvd_of_zero (j + 1) e) with
      | Or.inl hd => exact eq_zero_of_dvd_lt (j + 1) hd hy
      | Or.inr hd => exact eq_zero_of_dvd_lt (j + 1) hd hy,
    fun e => by rw [e]; exact fe_onCurve j (fe_symm (j + 1) hw)⟩) (j + 2) (Nat.le_refl _)).2 (Nat.succ_pos _)

theorem count2 {k : Nat} (hj : j = k + k + 1) {a b x : Nat} (hw : ¬ FE (j + 1) (x * x * x + a * x + b) 0)
    (h1 : ¬ FE (j + 1) ((SS).pw (x * x * x + a * x + b) (k + 1)) 1) :
    Hasse.countY (j + 2) a b x (j + 2) = 0 :=
  count_zero (fun y _ => onCurve_false j (fun e => by
    have hy : ¬ FE (j + 1) y 0 := fun hy0 =>
      hw (fe_trans (j + 1) (fe_symm (j + 1) e) ((SS).trans ((SS).mresp_l y hy0) ((SS).zero_mul y)))
    exact h1 ((SS).trans ((SS).pw_resp ((SS).symm e) (k + 1)) (sq_root j hp hj hy)))) _ (Nat.le_refl _)

theorem roots_iff {y y0 z : Nat} (hy : y < j + 2) (hy0 : y0 < j + 2) (hz : z < j + 2)
    (hzy : z + y0 = j + 2) : FE (j + 1) (y * y) (y0 * y0) ↔ (y = y0 ∨ y = z) := by
  constructor
  · intro e
    have h0 : (SS).eqv ((SS).mul ((SS).sub y y0) ((SS).add y y0)) (SS).zero := by
      have e2 : (SS).eqv ((SS).mul ((SS).sub y y0) ((SS).add y y0)) ((SS).sub ((SS).mul y y) ((SS).mul y0 y0)) := by
        cring
      exact (SS).trans e2 ((SS).sub_zero_of e)
    cases hz1 : isZ (j + 1) ((SS).sub y y0) with
    | true => exact Or.inl (eqlt j hy hy0 ((SS).eqv_of_sub0 (isZ_t (j + 1) _ hz1)))
    | false =>
      cases hz2 : isZ (j + 1) ((SS).add y y0) with
      | false => exact absurd h0 ((Fp.fpDF j hp).mul_ne (isZ_f (j + 1) _ hz1) (isZ_f (j + 1) _ hz2))
      | true =>
        refine Or.inr (eqlt j hy hz ?_)
        have e3 : FE (j + 1) (z + y0) 0 := zero_of_dvd (j + 1) ⟨1, by rw [hzy]; nring⟩
        have e4 : FE (j + 1) (y + y0) (z + y0) := fe_trans (j + 1) (isZ_t (j + 1) _ hz2) (fe_symm (j + 1) e3)
        have a1 : ∀ x : Nat, FE (j + 1) (x + y0 + (j + 1) * y0) x := fun x => ⟨0, y0, by nring⟩
        exact fe_trans (j + 1) (fe_symm (j + 1) (a1 y)) (fe_trans (j + 1)
          (fe_add (j + 1) e4 (fe_refl (j + 1) _)) (a1 z))
  · intro h
    match h with
    | Or.inl e => rw [e]; exact fe_refl (j + 1) _
    | Or.inr e => rw [e]; exact ⟨y0, z, by
        show z * z + y0 * (j + 2) = y0 * y0 + z * (j + 2)
        rw [← hzy]; nring⟩

omit hp in
theorem odd_ne : ∀ a b : Nat, a + a = b + b + 1 → False
  | 0, _, h => Nat.noConfusion h
  | a + 1, 0, h => by
    have e : (a + 1) + (a + 1) = (a + a + 1) + 1 := by nring
    rw [e] at h
    exact Nat.noConfusion (Nat.succ.inj h)
  | a + 1, b + 1, h => by
    have e : (a + 1) + (a + 1) = (a + a) + 1 + 1 := by nring
    have e2 : (b + 1) + (b + 1) + 1 = (b + b + 1) + 1 + 1 := by nring
    rw [e, e2] at h
    exact odd_ne a b (Nat.succ.inj (Nat.succ.inj h))

theorem count1 {k : Nat} (hj : j = k + k + 1) {a b x : Nat} (hw : ¬ FE (j + 1) (x * x * x + a * x + b) 0)
    (h1 : FE (j + 1) ((SS).pw (x * x * x + a * x + b) (k + 1)) 1) :
    Hasse.countY (j + 2) a b x (j + 2) = 2 := by
  obtain ⟨y0, hy0, e0⟩ := euler j hp hj h1
  have hpos : 0 < y0 := match y0, e0 with
    | 0, e0 => absurd (fe_symm (j + 1) e0) hw
    | _ + 1, _ => Nat.succ_pos _
  have hzy : (j + 2 - y0) + y0 = j + 2 := my_sac _ _ (Nat.le_of_lt hy0)
  have hz : j + 2 - y0 < j + 2 := by
    have h0 : j + 2 - y0 < (j + 2 - y0) + y0 :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left hpos (j + 2 - y0))
    rw [hzy] at h0; exact h0
  have hne : y0 ≠ j + 2 - y0 := fun e => by
    have h : y0 + y0 = j + 2 := by
      calc y0 + y0 = (j + 2 - y0) + y0 := by rw [← e]
        _ = j + 2 := hzy
    exact odd_ne y0 (k + 1) (h.trans (by rw [hj]; nring))
  have key : ∀ y, y < j + 2 → (Hasse.onCurve (j + 2) a b x y = true ↔ (y = y0 ∨ y = j + 2 - y0)) := fun y hy =>
    ⟨fun h => (roots_iff j hp hy hy0 hz hzy).mp (fe_trans (j + 1) (onCurve_fe j h) (fe_symm (j + 1) e0)),
     fun h => fe_onCurve j (fe_trans (j + 1) ((roots_iff j hp hy hy0 hz hzy).mpr h) e0)⟩
  match Nat.lt_or_ge y0 (j + 2 - y0) with
  | Or.inl hl => exact (count_two hl key (j + 2) (Nat.le_refl _)).2.2 hz
  | Or.inr hg =>
    have hl : j + 2 - y0 < y0 := Nat.lt_of_le_of_ne hg (fun e => hne e.symm)
    exact (count_two hl (fun y hy => ⟨fun h => match (key y hy).mp h with
      | Or.inl e => Or.inr e
      | Or.inr e => Or.inl e, fun h => (key y hy).mpr (match h with
      | Or.inl e => Or.inr e
      | Or.inr e => Or.inl e)⟩) (j + 2) (Nat.le_refl _)).2.2 hy0

end Euler

end TDLean.PureReal
