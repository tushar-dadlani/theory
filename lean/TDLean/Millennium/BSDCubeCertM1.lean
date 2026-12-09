/-
  TDLean.Millennium.BSDCubeCertM1 -- **cheap kernel tables for the coefficients of `x³ + y³ = p`**
  (choice-free).

  The certificate of `BSDCubeCert` checks every head coefficient `aₙ` (`n ≤ N0 + 1`) against the theta
  table on a box of `~ n` points, and evaluates the cubic symbol `chiI p` through the unreduced power
  `z^((p+1)/3) N(z)^((p−2)/3)` (seconds per lattice point at `p ≈ 400`). Here:

  * **`chiKIM_eq`**: the same symbol, with the power computed **mod p** by square-and-multiply
    (`pwM`, `bIM`), so `chiI p = chiIM p` and `thetaG (chiI p) = thetaG (chiIM p)`;
  * **`thetaG_mod3M`**: `θ(n) = 0` for `n ≢ 1 (mod 3)` (the lattice `x ≡ 1, y ≡ 0 (mod 3)` has norms `≡ 1`);
  * **`aN_copM`**: `a_{uv} = a_u a_v` for coprime `u, v` (`CF.aN = mulN`, `mulN_split`);
  * **`tb_aNM`**: from the decidable `TbOKM` (zero for `n ≢ 1 (mod 3)`, a coprime split `n = u·v` with
    `aₙ = a_u a_v` from the table, or a theta box with the fast symbol, only needed at prime powers),
    `aₙ = tbl[n − 1]` for the whole head.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeCert

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx TDLean.Factor TDLean.Factor.FactorGraph
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. Congruences in `ℤ[ω]` and fast powers mod `l` -/

/-- `a ≡ b (mod l)` componentwise. -/
def ZCongM (l : ℤ) (a b : ZW) : Prop := l ∣ (a.re - b.re) ∧ l ∣ (a.im - b.im)

theorem zc_refl (l : ℤ) (a : ZW) : ZCongM l a a :=
  ⟨⟨0, by rw [Int.sub_self, Int.mul_zero]⟩, ⟨0, by rw [Int.sub_self, Int.mul_zero]⟩⟩

theorem zc_trans {l : ℤ} {a b c : ZW} (h1 : ZCongM l a b) (h2 : ZCongM l b c) : ZCongM l a c := by
  refine ⟨?_, ?_⟩
  · have := Int.dvd_add h1.1 h2.1
    rwa [show a.re - b.re + (b.re - c.re) = a.re - c.re by ring] at this
  · have := Int.dvd_add h1.2 h2.2
    rwa [show a.im - b.im + (b.im - c.im) = a.im - c.im by ring] at this

theorem zc_mul {l : ℤ} {a a' b b' : ZW} (ha : ZCongM l a a') (hb : ZCongM l b b') :
    ZCongM l (a * b) (a' * b') := by
  obtain ⟨⟨r1, h1⟩, ⟨i1, h2⟩⟩ := ha
  obtain ⟨⟨r2, h3⟩, ⟨i2, h4⟩⟩ := hb
  refine ⟨⟨r1 * b.re + a'.re * r2 - (i1 * b.im + a'.im * i2), ?_⟩,
    ⟨r1 * b.im + a'.re * i2 + (i1 * b.re + a'.im * r2) - (i1 * b.im + a'.im * i2), ?_⟩⟩
  · rw [re_mul, re_mul]
    linear_combination b.re * h1 + a'.re * h3 - b.im * h2 - a'.im * h4
  · rw [im_mul, im_mul]
    linear_combination b.im * h1 + a'.re * h4 + b.re * h2 + a'.im * h3 - b.im * h2 - a'.im * h4

/-- Componentwise reduction mod `l`. -/
def zmdM (l : ℤ) (z : ZW) : ZW := ⟨z.re % l, z.im % l⟩

theorem zmd_cong (l : ℤ) (z : ZW) : ZCongM l (zmdM l z) z := by
  refine ⟨⟨-(z.re / l), ?_⟩, ⟨-(z.im / l), ?_⟩⟩
  · show z.re % l - z.re = l * -(z.re / l)
    have := Int.emod_add_mul_ediv z.re l
    linear_combination this
  · show z.im % l - z.im = l * -(z.im / l)
    have := Int.emod_add_mul_ediv z.im l
    linear_combination this

/-- `z^e mod l` by square-and-multiply, with fuel `f` (`e < 2^f`). -/
def pwfM (l : ℤ) (z : ZW) : ℕ → ℕ → ZW
  | 0, _ => 1
  | f + 1, e =>
    let s := zmdM l (pwfM l z f (e / 2) * pwfM l z f (e / 2))
    if e % 2 = 1 then zmdM l (s * z) else s

theorem pwf_cong (l : ℤ) (z : ZW) : ∀ f e, e < 2 ^ f → ZCongM l (pwfM l z f e) (z ^ e)
  | 0, e, h => by
    have : e = 0 := by rw [Nat.pow_zero] at h; omega
    subst this
    rw [pow_zero]; exact zc_refl l 1
  | f + 1, e, h => by
    have h2 : e / 2 < 2 ^ f := by rw [Nat.pow_succ] at h; omega
    have ih := pwf_cong l z f (e / 2) h2
    have hs : ZCongM l (zmdM l (pwfM l z f (e / 2) * pwfM l z f (e / 2))) (z ^ (2 * (e / 2))) := by
      refine zc_trans (zmd_cong _ _) ?_
      rw [two_mul, pow_add]
      exact zc_mul ih ih
    show ZCongM l (if e % 2 = 1 then zmdM l (zmdM l (pwfM l z f (e / 2) * pwfM l z f (e / 2)) * z)
      else zmdM l (pwfM l z f (e / 2) * pwfM l z f (e / 2))) (z ^ e)
    by_cases he : e % 2 = 1
    · rw [if_pos he]
      have e1 : e = 2 * (e / 2) + 1 := by omega
      refine zc_trans (zmd_cong _ _) ?_
      rw [e1, pow_succ, show (2 * (e / 2) + 1) / 2 = e / 2 by omega]
      exact zc_mul hs (zc_refl l z)
    · rw [if_neg he]
      have e1 : e = 2 * (e / 2) := by omega
      rw [e1, show 2 * (e / 2) / 2 = e / 2 by omega]
      exact hs

/-- `z^e mod l`. -/
def pwM (l : ℤ) (z : ZW) (e : ℕ) : ZW := pwfM l z (e.log2 + 1) e

theorem pw_cong (l : ℤ) (z : ZW) (e : ℕ) : ZCongM l (pwM l z e) (z ^ e) :=
  pwf_cong l z _ e Nat.lt_log2_self

/-- `bI l z mod l`. -/
def bIM (l : ℕ) (z : ZW) : ZW := zmdM l (pwM l z ((l + 1) / 3) * pwM l (nW z : ZW) ((l - 2) / 3))

theorem bIM_cong (l : ℕ) (z : ZW) : ZCongM l (bIM l z) (bI l z) :=
  zc_trans (zmd_cong _ _) (zc_mul (pw_cong _ _ _) (pw_cong _ _ _))

theorem emod_congM {l a b : ℤ} (h : l ∣ (a - b)) (u : ℤ) : (a - u) % l = (b - u) % l := by
  obtain ⟨c, hc⟩ := h
  have : a - u = (b - u) + l * c := by linear_combination hc
  rw [this, Int.add_mul_emod_self_left]

theorem bI_re_mod (l : ℕ) (z : ZW) (k : ℕ) :
    (bI l z - uW k).re % (l : ℤ) = (bIM l z - uW k).re % (l : ℤ) := by
  rw [ZW.re_sub, ZW.re_sub]
  exact (emod_congM (bIM_cong l z).1 _).symm

theorem bI_im_mod (l : ℕ) (z : ZW) (k : ℕ) :
    (bI l z - uW k).im % (l : ℤ) = (bIM l z - uW k).im % (l : ℤ) := by
  rw [ZW.im_sub, ZW.im_sub]
  exact (emod_congM (bIM_cong l z).2 _).symm

/-- The cubic symbol index with the fast power. -/
def chiKIM (l : ℕ) (z : ZW) : ℕ :=
  if (bIM l z - uW 0).re % (l : ℤ) = 0 ∧ (bIM l z - uW 0).im % (l : ℤ) = 0 then 0
  else if (bIM l z - uW 2).re % (l : ℤ) = 0 ∧ (bIM l z - uW 2).im % (l : ℤ) = 0 then 2
  else if (bIM l z - uW 4).re % (l : ℤ) = 0 ∧ (bIM l z - uW 4).im % (l : ℤ) = 0 then 4 else 6

theorem chiKIM_eq (l : ℕ) (z : ZW) : chiKI l z = chiKIM l z := by
  unfold chiKI chiKIM
  rw [bI_re_mod l z 0, bI_im_mod l z 0, bI_re_mod l z 2, bI_im_mod l z 2, bI_re_mod l z 4, bI_im_mod l z 4]

/-- The cubic symbol with the fast power. -/
def chiIM (l : ℕ) (z : ZW) : ZW := uW (chiKIM l z)

theorem chiIM_eq (l : ℕ) : chiI l = chiIM l := funext fun z => by
  show uW (chiKI l z) = uW (chiKIM l z)
  rw [chiKIM_eq]

/-! ## 2. The theta table: the fast box, and vanishing off `n ≡ 1 (mod 3)` -/

/-- The theta coefficient on the small `(mod 3)` box, with the fast symbol. -/
def thScM (l n : ℕ) : ℤ :=
  tcBox (mb3c n) (fun i j => tsW n (fun x y => trW (psiG (chiIM l) ⟨x, y⟩)) (3 * i + 1) (3 * j))

/-- The kernel-checkable statement for one table entry (fast symbol). -/
abbrev ThOKM (l : ℕ) (tbl : List ℤ) (m : ℕ) : Prop :=
  4 * (m + 1) < 3 * ((mbSc (m + 1) + 1) * (mbSc (m + 1) + 1)) ∧ mbSc (m + 1) ≤ m + 1 ∧
    thScM l (m + 1) = 2 * tbl.getD m 0

theorem ThOKM.theta {l : ℕ} {tbl : List ℤ} {m : ℕ} (h : ThOKM l tbl m) :
    thetaG (chiI l) (m + 1) = 2 * tbl.getD m 0 := by
  have h' : ThOK l tbl m := by
    refine ⟨h.1, h.2.1, ?_⟩
    unfold thSc
    rw [chiIM_eq]
    exact h.2.2
  exact h'.theta

theorem norm_mod3M {x y : ℤ} (hx : x % 3 = 1) (hy : y % 3 = 0) : (x ^ 2 - x * y + y ^ 2) % 3 = 1 := by
  have ex := Int.emod_add_mul_ediv x 3
  have ey := Int.emod_add_mul_ediv y 3
  rw [hx] at ex
  rw [hy] at ey
  generalize x / 3 = a at ex
  generalize y / 3 = b at ey
  have e : x ^ 2 - x * y + y ^ 2 = 1 + 3 * (3 * a ^ 2 + 2 * a - 3 * a * b - b + 3 * b ^ 2) := by
    rw [← ex, ← ey]; ring
  rw [e, Int.add_mul_emod_self_left]; rfl

/-- **`θ(n) = 0` for `n ≢ 1 (mod 3)`.** -/
theorem thetaG_mod3M (χ : ZW → ZW) {n : ℕ} (h : n % 3 ≠ 1) : thetaG χ n = 0 :=
  tcBox_zero fun x y _ _ => by
    cases Int.decEq (tsW n (fun x y => trW (psiG χ ⟨x, y⟩)) x y) 0 with
    | isTrue e => exact e
    | isFalse ne =>
      exfalso
      obtain ⟨hx, hy, hN⟩ := tsW_ne ne
      have h3 := norm_mod3M hx hy
      rw [hN] at h3
      apply h
      have : ((n % 3 : ℕ) : ℤ) = 1 := by rw [Int.natCast_emod]; exact h3
      exact Int.ofNat_inj.1 this

/-! ## 3. Multiplicativity of `aₙ` -/

/-- **`a_{uv} = a_u a_v`** for coprime `u, v`. -/
theorem aN_copM (W : WeierstrassCurve ℤ) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hg : Nat.gcd u v = 1) :
    CF.aN W (u * v) = CF.aN W u * CF.aN W v := by
  have hc0 : ∀ j, CF.cW W j 0 = 1 := fun j => rfl
  unfold CF.aN
  refine Cx.mulN_split (CF.cW W) hc0 (fun i => decide (0 < FactorGraph.exp (ofNat u) i)) hu hv ?_ ?_
  · intro i hi
    have := of_decide_eq_false hi
    omega
  · intro i hi
    have h1 := of_decide_eq_true hi
    rcases Nat.eq_zero_or_pos (FactorGraph.exp (ofNat v) i) with h | h
    · exact h
    · exfalso
      have du := ZGraph.prime_dvd_eval h1
      rw [eval_ofNat u hu] at du
      have dv := ZGraph.prime_dvd_eval h
      rw [eval_ofNat v hv] at dv
      have dg := Nat.dvd_gcd du dv
      rw [hg] at dg
      have h2 := Nat.le_of_dvd (by decide) dg
      have h3 := (CF.isPrime_nth i).1
      omega

/-! ## 4. The table check -/

/-- One table entry: `0` off `n ≡ 1 (mod 3)`; else a coprime split `n = u·v` (`u = sp[m]`), or (`sp[m] = 0`)
the theta box with the fast symbol. -/
abbrev TbOKM (l : ℕ) (tbl : List ℤ) (sp : List ℕ) (m : ℕ) : Prop :=
  ((m + 1) % 3 = 1 ∨ tbl.getD m 0 = 0) ∧
  ((m + 1) % 3 = 1 →
    (sp.getD m 0 = 0 ∧ ThOKM l tbl m) ∨
    (1 < sp.getD m 0 ∧ 1 < (m + 1) / sp.getD m 0 ∧ sp.getD m 0 * ((m + 1) / sp.getD m 0) = m + 1 ∧
      Nat.gcd (sp.getD m 0) ((m + 1) / sp.getD m 0) = 1 ∧
      tbl.getD m 0 = tbl.getD (sp.getD m 0 - 1) 0 * tbl.getD ((m + 1) / sp.getD m 0 - 1) 0))

theorem lt_of_mul_gt1M {u v n : ℕ} (hu : 1 < u) (hv : 1 < v) (h : u * v = n) : u < n ∧ v < n := by
  constructor
  · have : u * 2 ≤ u * v := Nat.mul_le_mul_left u hv
    omega
  · have : 2 * v ≤ u * v := Nat.mul_le_mul_right v hu
    omega

section Tb

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 5) {k : ℤ} (hk : 4 * k + 1 = Ec p)
include hp hp9 hk

/-- **The head coefficients from the table**: `aₙ = tbl[n − 1]` for `n ≤ N + 1`. -/
theorem tb_aNM {tbl : List ℤ} {sp : List ℕ} {N : ℕ} (h : ∀ m, m < N + 1 → TbOKM p tbl sp m) :
    ∀ m, m < N + 1 → CF.aN (SX.WXc k) (m + 1) = tbl.getD m 0 := by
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
      · generalize sp.getD m 0 = u at hu hv huv hg ht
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

end Tb

/-! ## 5. Tables as trees (logarithmic lookups) -/

/-- A binary tree with Braun indexing: `0` at the root, `2i + 1` left, `2i + 2` right. -/
inductive BTM (α : Type) where
  | lf : BTM α
  | nd : BTM α → α → BTM α → BTM α

/-- Lookup (`d` off the tree). -/
def BTM.get {α : Type} (d : α) : BTM α → ℕ → α
  | .lf, _ => d
  | .nd _ v _, 0 => v
  | .nd l _ r, i + 1 => if i % 2 = 0 then BTM.get d l (i / 2) else BTM.get d r (i / 2)

/-- `[f 0, …, f (k − 1)] ++ acc`, built back to front (linear). -/
def mkGoM {α : Type} (f : ℕ → α) : ℕ → List α → List α
  | 0, acc => acc
  | k + 1, acc => mkGoM f k (f k :: acc)

theorem mkGo_len {α : Type} (f : ℕ → α) : ∀ k (acc : List α), (mkGoM f k acc).length = k + acc.length
  | 0, acc => by rw [Nat.zero_add]; rfl
  | k + 1, acc => by
    show (mkGoM f k (f k :: acc)).length = _
    rw [mkGo_len f k, List.length_cons]; omega

theorem mkGo_get {α : Type} (f : ℕ → α) (d : α) : ∀ k (acc : List α) (i : ℕ),
    (mkGoM f k acc).getD i d = if i < k then f i else acc.getD (i - k) d
  | 0, acc, i => by
    rw [if_neg (Nat.not_lt_zero i), Nat.sub_zero]; rfl
  | k + 1, acc, i => by
    show (mkGoM f k (f k :: acc)).getD i d = _
    rw [mkGo_get f d k]
    by_cases h : i < k
    · rw [if_pos h, if_pos (Nat.lt_succ_of_lt h)]
    · rw [if_neg h]
      by_cases h2 : i = k
      · subst h2; rw [if_pos (Nat.lt_succ_self i), Nat.sub_self, List.getD_cons_zero]
      · rw [if_neg (by omega), show i - k = (i - (k + 1)) + 1 by omega, List.getD_cons_succ]

/-- The list `[tr 0, …, tr (n − 1)]` of a tree table. -/
def BTM.toL (tr : BTM ℤ) (n : ℕ) : List ℤ := mkGoM (BTM.get 0 tr) n []

theorem BTM.toL_len (tr : BTM ℤ) (n : ℕ) : (tr.toL n).length = n := by
  unfold BTM.toL; rw [mkGo_len]; rfl

theorem BTM.toL_get (tr : BTM ℤ) {n i : ℕ} (h : i < n) : (tr.toL n).getD i 0 = tr.get 0 i := by
  unfold BTM.toL; rw [mkGo_get, if_pos h]

/-- The theta box for one entry with value `v` (fast symbol). -/
abbrev ThOKV (l : ℕ) (v : ℤ) (m : ℕ) : Prop :=
  4 * (m + 1) < 3 * ((mbSc (m + 1) + 1) * (mbSc (m + 1) + 1)) ∧ mbSc (m + 1) ≤ m + 1 ∧
    thScM l (m + 1) = 2 * v

theorem ThOKV.theta {l : ℕ} {v : ℤ} {m : ℕ} (h : ThOKV l v m) : thetaG (chiI l) (m + 1) = 2 * v := by
  have e : (List.replicate (m + 1) v).getD m 0 = v := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos (Nat.lt_succ_self m)]; rfl
  have hb : ThOK l (List.replicate (m + 1) v) m := ⟨h.1, h.2.1, by unfold thSc; rw [chiIM_eq, e]; exact h.2.2⟩
  rw [← e]
  exact hb.theta

/-- One table entry, tree tables `tr` (values) and `st` (splits). -/
abbrev TbOKT (l : ℕ) (tr : BTM ℤ) (st : BTM ℕ) (m : ℕ) : Prop :=
  ((m + 1) % 3 = 1 ∨ tr.get 0 m = 0) ∧
  ((m + 1) % 3 = 1 →
    (st.get 0 m = 0 ∧ ThOKV l (tr.get 0 m) m) ∨
    (1 < st.get 0 m ∧ 1 < (m + 1) / st.get 0 m ∧ st.get 0 m * ((m + 1) / st.get 0 m) = m + 1 ∧
      Nat.gcd (st.get 0 m) ((m + 1) / st.get 0 m) = 1 ∧
      tr.get 0 m = tr.get 0 (st.get 0 m - 1) * tr.get 0 ((m + 1) / st.get 0 m - 1)))

section TbT

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 5) {k : ℤ} (hk : 4 * k + 1 = Ec p)
include hp hp9 hk

/-- **The head coefficients from a tree table**: `aₙ = tr[n − 1]` for `n ≤ N + 1`. -/
theorem tb_aNT {tr : BTM ℤ} {st : BTM ℕ} {N : ℕ} (h : ∀ m, m < N + 1 → TbOKT p tr st m) :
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

end TbT

end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.chiIM_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.chiIM_eq

/-- info: 'TDLean.Millennium.BSD.SX.CS.ThOKM.theta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.ThOKM.theta

/-- info: 'TDLean.Millennium.BSD.SX.CS.thetaG_mod3M' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.thetaG_mod3M

/-- info: 'TDLean.Millennium.BSD.SX.CS.aN_copM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.aN_copM

/-- info: 'TDLean.Millennium.BSD.SX.CS.tb_aNM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.tb_aNM

/-- info: 'TDLean.Millennium.BSD.SX.CS.BTM.toL_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.BTM.toL_get

/-- info: 'TDLean.Millennium.BSD.SX.CS.ThOKV.theta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.ThOKV.theta

/-- info: 'TDLean.Millennium.BSD.SX.CS.tb_aNT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.tb_aNT
