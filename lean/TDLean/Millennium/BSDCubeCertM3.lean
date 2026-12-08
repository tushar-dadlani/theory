/-
  TDLean.Millennium.BSDCubeCertM3 -- **theta coefficients row by row** (choice-free).

  A theta box of `BSDCubeCertM1` (`ThOKV`) evaluates `~ 0.6 n` lattice points for the coefficient at `n`.
  Here each row `x` of the small box contributes through the at most two solutions `y = (x ± s)/2` of
  `(2y − x)² = 4n − 3x²`, with `s = ⌊√(4n − 3x²)⌋` computed by Newton's method (`isqM`; its correctness
  is a kernel check `s² ≤ D < (s+1)²`, `rowOKM`), so a coefficient costs `O(√n)`:

  * **`tcS_two`**: a row sum with support in `{a, b}`;
  * **`row_eqM`**: the row sum of the theta term equals `rowVM`;
  * **`ThRowM.theta`**: the decidable row statement gives `θ(n) = 2v`;
  * **`tb_aNR`**, **`cube_certR_apart`**: the table check `TbOKR` (as `TbOKT`, rows in place of boxes) and the
    certificate of `BSDCubeCertM2` with it -- the conclusion of `cube_cert_apart`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeCertM2

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. Sums with two support points -/

theorem tcS_ptM {M : ℕ} {c v : ℤ} (hv : ¬ tcIn M c → v = 0) :
    tcS (fun j => if (j : ℤ) - M = c then v else 0) (2 * M + 1) = v := by
  by_cases hc : -(M : ℤ) ≤ c ∧ c ≤ M
  · obtain ⟨i0, hi0⟩ : ∃ i0 : ℕ, (i0 : ℤ) = c + M := ⟨(c + M).toNat, Int.toNat_of_nonneg (by omega)⟩
    rw [tcS_one (i0 := i0) _ (by omega) (fun i _ hne => by
      rw [if_neg (fun e => hne (by omega))])]
    rw [if_pos (by omega)]
  · rw [hv hc]
    exact tcS_zero _ fun j _ => by split <;> rfl

/-- **A row sum with support in `{a, b}`.** -/
theorem tcS_two {f : ℤ → ℤ} {M : ℕ} {a b : ℤ} (h : ∀ y, f y ≠ 0 → (y = a ∨ y = b) ∧ tcIn M y) :
    tcS (fun j => f ((j : ℤ) - M)) (2 * M + 1) = f a + (if a = b then 0 else f b) := by
  have hf : ∀ y, f y = (if y = a then f a else 0) + (if y = b then (if a = b then 0 else f b) else 0) := fun y => by
    by_cases ha : y = a
    · subst ha
      rw [if_pos rfl]
      by_cases hb : y = b
      · rw [if_pos hb, if_pos hb, Int.add_zero]
      · rw [if_neg hb, Int.add_zero]
    · rw [if_neg ha, Int.zero_add]
      by_cases hb : y = b
      · subst hb
        rw [if_pos rfl, if_neg (fun e => ha e.symm)]
      · rw [if_neg hb]
        cases Int.decEq (f y) 0 with
        | isTrue e => exact e
        | isFalse ne => exact absurd (h y ne).1 (fun hh => hh.elim ha hb)
  rw [tcS_congr (g := fun j => (if (j : ℤ) - M = a then f a else 0) +
      (if (j : ℤ) - M = b then (if a = b then 0 else f b) else 0)) _ fun j _ => hf _, tcS_add]
  have hza : ¬ tcIn M a → f a = 0 := fun hn => by
    cases Int.decEq (f a) 0 with
    | isTrue e => exact e
    | isFalse ne => exact absurd (h a ne).2 hn
  have hzb : ¬ tcIn M b → (if a = b then 0 else f b) = 0 := fun hn => by
    by_cases e : a = b
    · rw [if_pos e]
    · rw [if_neg e]
      cases Int.decEq (f b) 0 with
      | isTrue e => exact e
      | isFalse ne => exact absurd (h b ne).2 hn
  rw [tcS_ptM hza, tcS_ptM hzb]

/-! ## 2. One row of the theta box -/

/-- `max(4n − 3x², 0)`. -/
def DnM (n : ℕ) (x : ℤ) : ℕ := (4 * (n : ℤ) - 3 * (x * x)).toNat

/-- Newton steps for `⌊√D⌋` (with fuel; correctness is checked, not proved). -/
def nsqM (D : ℕ) : ℕ → ℕ → ℕ
  | 0, s => s
  | f + 1, s => if (s + D / s) / 2 < s then nsqM D f ((s + D / s) / 2) else s

/-- `⌊√D⌋` by Newton's method from `2^(⌊log₂ D⌋/2 + 1)`. -/
def isqM (D : ℕ) : ℕ := if D = 0 then 0 else nsqM D 40 (2 ^ (D.log2 / 2 + 1))

/-- The check that `s = ⌊√D⌋`. -/
abbrev SqOKM (D s : ℕ) : Prop := s * s ≤ D ∧ D < (s + 1) * (s + 1)

/-- The row check (only rows `x ≡ 1 (mod 3)` carry terms). -/
abbrev rowOKM (n : ℕ) (x : ℤ) : Prop := x % 3 ≠ 1 ∨ SqOKM (DnM n x) (isqM (DnM n x))

/-- The value of a row: the terms at `y = (x ± s)/2`. -/
def rowVM (n : ℕ) (W : ℤ → ℤ → ℤ) (x : ℤ) : ℤ :=
  if x % 3 = 1 then
    tsW n W x ((x + (isqM (DnM n x) : ℤ)) / 2) +
      (if (x + (isqM (DnM n x) : ℤ)) / 2 = (x - (isqM (DnM n x) : ℤ)) / 2 then 0
        else tsW n W x ((x - (isqM (DnM n x) : ℤ)) / 2))
  else 0

theorem sq_eqM {s t : ℕ} (h1 : s * s ≤ t * t) (h2 : t * t < (s + 1) * (s + 1)) : s = t := by
  rcases Nat.lt_or_ge t s with h | h
  · exfalso
    have : t * t < s * s := Nat.mul_self_lt_mul_self h
    omega
  · rcases Nat.lt_or_ge t (s + 1) with h' | h'
    · omega
    · exfalso
      have : (s + 1) * (s + 1) ≤ t * t := Nat.mul_self_le_mul_self h'
      omega

/-- **The solutions of a row**: `x² − xy + y² = n` forces `y = (x ± s)/2`, `s = ⌊√(4n − 3x²)⌋`. -/
theorem row_solM {n : ℕ} {x y : ℤ} {s : ℕ} (hs : SqOKM (DnM n x) s) (hN : x ^ 2 - x * y + y ^ 2 = (n : ℤ)) :
    y = (x + (s : ℤ)) / 2 ∨ y = (x - (s : ℤ)) / 2 := by
  have e : 4 * (n : ℤ) - 3 * (x * x) = (2 * y - x) * (2 * y - x) := by rw [← hN]; ring
  have hD : ((DnM n x : ℕ) : ℤ) = (2 * y - x) * (2 * y - x) := by
    unfold DnM
    rw [e]
    have h0 : 0 ≤ (2 * y - x) * (2 * y - x) := by
      rcases Int.le_total 0 (2 * y - x) with h | h
      · exact Int.mul_nonneg h h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    exact Int.toNat_of_nonneg h0
  have ht : DnM n x = (2 * y - x).natAbs * (2 * y - x).natAbs := by
    apply Int.ofNat_inj.1
    rw [hD, Nat.cast_mul, Int.natAbs_mul_self']
  rw [ht] at hs
  have := sq_eqM hs.1 hs.2
  rcases Int.natAbs_eq (2 * y - x) with h | h
  · left; rw [← this] at h; omega
  · right; rw [← this] at h; omega

/-- **The row identity.** -/
theorem row_eqM {n M : ℕ} (W : ℤ → ℤ → ℤ) (h1 : 4 * n < 3 * ((M + 1) * (M + 1))) {x : ℤ} (hr : rowOKM n x) :
    tcS (fun j => tsW n W x ((j : ℤ) - M)) (2 * M + 1) = rowVM n W x := by
  unfold rowVM
  by_cases hx : x % 3 = 1
  · rw [if_pos hx]
    have hs : SqOKM (DnM n x) (isqM (DnM n x)) := hr.resolve_left (fun h => h hx)
    exact tcS_two (f := tsW n W x) fun y hne => by
      obtain ⟨-, -, hN⟩ := tsW_ne hne
      exact ⟨row_solM hs hN, norm_bdCc (x := y) (y := x) (by rw [← hN]; ring) h1⟩
  · rw [if_neg hx]
    exact tcS_zero _ fun j _ => by
      cases Int.decEq (tsW n W x ((j : ℤ) - M)) 0 with
      | isTrue e => exact e
      | isFalse ne => exact absurd (tsW_ne ne).1 hx

/-! ## 3. Theta coefficients by rows -/

/-- The theta weight with the fast symbol. -/
abbrev WfM (l : ℕ) : ℤ → ℤ → ℤ := fun x y => trW (psiG (chiIM l) ⟨x, y⟩)

/-- **The row statement for one table entry** with value `v`. -/
abbrev ThRowM (l : ℕ) (v : ℤ) (m : ℕ) : Prop :=
  4 * (m + 1) < 3 * ((mbSc (m + 1) + 1) * (mbSc (m + 1) + 1)) ∧ mbSc (m + 1) ≤ m + 1 ∧
    (∀ i, i < 2 * mbSc (m + 1) + 1 → rowOKM (m + 1) ((i : ℤ) - mbSc (m + 1))) ∧
    tcS (fun i => rowVM (m + 1) (WfM l) ((i : ℤ) - mbSc (m + 1))) (2 * mbSc (m + 1) + 1) = 2 * v

instance (l : ℕ) (v : ℤ) (m : ℕ) : Decidable (ThRowM l v m) := by unfold ThRowM; infer_instance

theorem ThRowM.theta {l : ℕ} {v : ℤ} {m : ℕ} (h : ThRowM l v m) : thetaG (chiI l) (m + 1) = 2 * v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [chiIM_eq, thetaG_smallG (chiIM l) h1 h2, ← h4]
  unfold tcBox
  exact tcS_congr _ fun i hi => row_eqM (WfM l) h1 (h3 i hi)

/-! ## 4. The table check and the certificate -/

/-- One table entry, rows in place of boxes. -/
abbrev TbOKR (l : ℕ) (tr : BTM ℤ) (st : BTM ℕ) (m : ℕ) : Prop :=
  ((m + 1) % 3 = 1 ∨ tr.get 0 m = 0) ∧
  ((m + 1) % 3 = 1 →
    (st.get 0 m = 0 ∧ ThRowM l (tr.get 0 m) m) ∨
    (1 < st.get 0 m ∧ 1 < (m + 1) / st.get 0 m ∧ st.get 0 m * ((m + 1) / st.get 0 m) = m + 1 ∧
      Nat.gcd (st.get 0 m) ((m + 1) / st.get 0 m) = 1 ∧
      tr.get 0 m = tr.get 0 (st.get 0 m - 1) * tr.get 0 ((m + 1) / st.get 0 m - 1)))

instance (l : ℕ) (tr : BTM ℤ) (st : BTM ℕ) (m : ℕ) : Decidable (TbOKR l tr st m) := by
  unfold TbOKR; infer_instance

section Cube

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 5) {k : ℤ} (hk : 4 * k + 1 = Ec p)
include hp hp9 hk

theorem tb_aNR {tr : BTM ℤ} {st : BTM ℕ} {N : ℕ} (h : ∀ m, m < N + 1 → TbOKR p tr st m) :
    ∀ m, m < N + 1 → CF.aN (SX.WXc k) (m + 1) = tr.get 0 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hth := th_kC hp hp9 hk m
    obtain ⟨h1, h2⟩ := h m hm
    by_cases h3 : (m + 1) % 3 = 1
    · rcases h2 h3 with ⟨-, hb⟩ | ⟨hu, hv, huv, hg, ht⟩
      · have := hb.theta
        omega
      · generalize st.get 0 m = u at hu hv huv hg ht
        generalize (m + 1) / u = v at hv huv hg ht
        obtain ⟨lu, lv⟩ := lt_of_mul_gt1M hu hv huv
        have iu := ih (u - 1) (by omega) (by omega)
        have iv := ih (v - 1) (by omega) (by omega)
        rw [show u - 1 + 1 = u by omega] at iu
        rw [show v - 1 + 1 = v by omega] at iv
        rw [ht, ← huv, aN_copM _ (by omega) (by omega) hg, iu, iv]
    · have h0 := thetaG_mod3M (chiI p) h3
      rcases h1 with h1 | h1
      · exact absurd h1 h3
      · omega

/-- **The cheap certificate with row tables**: `Λ_p(1)` is apart from `0`. -/
def cube_certR_apart (C : CCertM p) (V : C.Valid (p_ge5C hp hp9))
    (htb : ∀ m, m < C.N0 + 1 → TbOKR p C.tr C.st m) :
    Apart0 (LamPE (scC p (p_ge5C hp hp9)) 1 (CF.aN (SX.WXc k)) (a_kC_bd hp hp9 hk) oneB) :=
  apart_of_re (d := C.dd) (R.le_trans (R.ofQ_le V.hT)
    (Lam_one_reC V.toV (a_kC_bd hp hp9 hk) fun m hm => by
      rw [tb_aNR hp hp9 hk htb m hm]
      exact (BTM.toL_get C.tr hm).symm))

end Cube

end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.tcS_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.tcS_two

/-- info: 'TDLean.Millennium.BSD.SX.CS.row_eqM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.row_eqM

/-- info: 'TDLean.Millennium.BSD.SX.CS.ThRowM.theta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.ThRowM.theta

/-- info: 'TDLean.Millennium.BSD.SX.CS.cube_certR_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.cube_certR_apart
