import TDLean.Millennium.BSDAdelTame1
import TDLean.Millennium.BSDSLocal
import TDLean.Millennium.BSD17CoeffPhi

/-!
# Adelic-lite layer over `ℤ[ω]`, P1 part II: nontriviality witnesses at tame places, choice-free

The primitivity witness of `TameW` (`λ(ν) ≠ 1` for a unit `ν`) for the local components of the
sextic characters, **for every prime `ℓ ≥ 5`** — in particular for inert `ℓ ≡ 8 (mod 9)`, where the
old witness `χ_ℓ(ω) ≠ 1` of `BSDCubeGauss3` fails (`docs/adelic_scoping.md` §7.4). No primitive
roots and no polynomial root counting: everything is a **power sum** argument.

* `HF d f`: `f(x, y)` is a `ℤ[ω]`-combination of monomials `x^i y^j`, `i + j = d` (an inductive
  predicate closed under `+`, `·`, powers); **`hf_sum`**: `ℓ ∣ Σ_{x,y<ℓ} f(x, y)` for `d ≤ 2ℓ − 3`
  (`Σ_{x<ℓ} x^i ≡ 0` for `i ≤ ℓ − 2`, `powsum17`; one of `i, j` is `≤ ℓ − 2`);
* `no_triv`: a function `F ≡ z^A z̄^B (mod ℓ)` with `A + B ≤ 2ℓ − 3`, `F(0) = 0`, cannot be `1` on all of
  `(ℤ[ω]/ℓ)^× ∖ 0` (else `Σ F = ℓ² − 1 ≢ 0`);
* **inert `ℓ ≡ 2 (mod 3)`**: `inert_chiI_wit` (`χ_ℓ ≡ z^{(ℓ+1)/3} N(z)^{(ℓ−2)/3}`, degree `ℓ − 1`) and
  `inert_leg_wit` (`(Nz/ℓ) ≡ N(z)^{(ℓ−1)/2}`, Euler): units `ν` with `χ_ℓ(ν) ≠ 1`, resp. `(Nν/ℓ) ≠ 1`;
* **split `ℓ ≡ 1 (mod 3)`**: `split_c3_wit` (`ρ_w c₃(t) ≡ t^{2(ℓ−1)/6}`, a one-variable power sum) and
  `split_leg_wit` (`Σ (t/ℓ) = 0`): `t ∈ 𝔽_ℓ^×` with `c₃(t) ≠ 1`, resp. `(t/ℓ) ≠ 1`; and the CRT element
  `nuS t` with `ρ_w ν ≡ t`, `ρ_w̄ ν ≡ 1` (`nuS_rho`, `nuS_rhob`), so `ν ≡ 1` at `π̄` (for the zeros of
  `λ` along `π`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. Sums in `ℤ[ω]` -/

theorem zs_addT (f g : ℕ → ZW) : ∀ n, zs (fun i => f i + g i) n = zs f n + zs g n
  | 0 => by show (0 : ZW) = 0 + 0; ring
  | n + 1 => by show zs _ n + _ = (zs f n + f n) + (zs g n + g n); rw [zs_addT f g n]; ring

theorem zs_subT (f g : ℕ → ZW) : ∀ n, zs (fun i => f i - g i) n = zs f n - zs g n
  | 0 => by show (0 : ZW) = 0 - 0; ring
  | n + 1 => by show zs _ n + _ = (zs f n + f n) - (zs g n + g n); rw [zs_subT f g n]; ring

theorem zs_mulT (c : ZW) (f : ℕ → ZW) : ∀ n, zs (fun i => c * f i) n = c * zs f n
  | 0 => by show (0 : ZW) = c * 0; ring
  | n + 1 => by show zs _ n + _ = c * (zs f n + f n); rw [zs_mulT c f n]; ring

theorem zs_congrT {f g : ℕ → ZW} : ∀ n, (∀ i, i < n → f i = g i) → zs f n = zs g n
  | 0, _ => rfl
  | n + 1, h => by
    show zs f n + f n = zs g n + g n
    rw [zs_congrT n (fun i hi => h i (by omega)), h n (by omega)]

theorem zs_castT (g : ℕ → ℤ) : ∀ n, zs (fun i => ((g i : ℤ) : ZW)) n = ((sumZ g n : ℤ) : ZW)
  | 0 => by show (0 : ZW) = ((0 : ℤ) : ZW); rw [Int.cast_zero]
  | n + 1 => by
    show zs _ n + _ = ((sumZ g n + g n : ℤ) : ZW)
    rw [zs_castT g n, Int.cast_add]

theorem zs_wdvdT {l : ℤ} (f : ℕ → ZW) : ∀ n, (∀ i, i < n → WDvd l (f i)) → WDvd l (zs f n)
  | 0, _ => wdvd_zero l
  | n + 1, h => wdvd_add (zs_wdvdT f n fun i hi => h i (by omega)) (h n (by omega))

/-! ## 2. Homogeneous forms in `(x, y)` and their box sums -/

/-- `f(x, y)` is a `ℤ[ω]`-linear combination of monomials `x^i y^j` with `i + j = d`. -/
inductive HF : ℕ → (ℕ → ℕ → ZW) → Prop
  | mono (c : ZW) (i j : ℕ) : HF (i + j) (fun x y => c * (x : ZW) ^ i * (y : ZW) ^ j)
  | add {d : ℕ} {f g : ℕ → ℕ → ZW} : HF d f → HF d g → HF d (fun x y => f x y + g x y)
  | congr {d : ℕ} {f g : ℕ → ℕ → ZW} : HF d f → (∀ x y, f x y = g x y) → HF d g

theorem hf_deg {d d' : ℕ} {f : ℕ → ℕ → ZW} (h : HF d f) (e : d = d') : HF d' f := by subst e; exact h

theorem hf_mul_mono (c : ZW) (i j : ℕ) {d : ℕ} {f : ℕ → ℕ → ZW} (h : HF d f) :
    HF (d + (i + j)) (fun x y => f x y * (c * (x : ZW) ^ i * (y : ZW) ^ j)) := by
  induction h with
  | mono c' a b =>
    exact hf_deg (HF.congr (HF.mono (c' * c) (a + i) (b + j)) (fun x y => by ring)) (by omega)
  | add _ _ ih1 ih2 => exact HF.congr (HF.add ih1 ih2) (fun x y => by ring)
  | congr _ e ih => exact HF.congr ih (fun x y => by rw [e])

theorem hf_mul {a b : ℕ} {f g : ℕ → ℕ → ZW} (hf : HF a f) (hg : HF b g) :
    HF (a + b) (fun x y => f x y * g x y) := by
  induction hg with
  | mono c i j => exact hf_mul_mono c i j hf
  | add _ _ ih1 ih2 => exact HF.congr (HF.add ih1 ih2) (fun x y => by ring)
  | congr _ e ih => exact HF.congr ih (fun x y => by rw [e])

theorem hf_one : HF 0 (fun _ _ => 1) := HF.congr (HF.mono 1 0 0) (fun x y => by ring)

theorem hf_pow {d : ℕ} {f : ℕ → ℕ → ZW} (h : HF d f) : ∀ n, HF (d * n) (fun x y => f x y ^ n)
  | 0 => HF.congr hf_one (fun x y => by ring)
  | n + 1 => hf_deg (HF.congr (hf_mul (hf_pow h n) h) (fun x y => by ring)) (by ring)

theorem wdvd_cast {l : ℕ} {n : ℤ} (h : (l : ℤ) ∣ n) : WDvd l (n : ZW) := wdvd_int h

/-- **The box sum of a form of degree `≤ 2ℓ − 3` is `≡ 0 (mod ℓ)`.** -/
theorem hf_sum {l : ℕ} (hl : IsPrime l) {d : ℕ} {f : ℕ → ℕ → ZW} (h : HF d f) (hd : d + 3 ≤ 2 * l) :
    WDvd l (zs (fun x => zs (fun y => f x y) l) l) := by
  induction h with
  | mono c i j =>
    have hY : zs (fun y => (y : ZW) ^ j) l = ((sumZ (fun y => (y : ℤ) ^ j) l : ℤ) : ZW) :=
      (zs_congrT (g := fun y => (((y : ℤ) ^ j : ℤ) : ZW)) l fun y _ => by push_cast; rfl).trans (zs_castT _ l)
    have hX : zs (fun x => (x : ZW) ^ i) l = ((sumZ (fun x => (x : ℤ) ^ i) l : ℤ) : ZW) :=
      (zs_congrT (g := fun x => (((x : ℤ) ^ i : ℤ) : ZW)) l fun x _ => by push_cast; rfl).trans (zs_castT _ l)
    have e1 : zs (fun x => zs (fun y => c * (x : ZW) ^ i * (y : ZW) ^ j) l) l =
        zs (fun x => (c * zs (fun y => (y : ZW) ^ j) l) * (x : ZW) ^ i) l :=
      zs_congrT l fun x _ => by
        rw [show c * zs (fun y => (y : ZW) ^ j) l * (x : ZW) ^ i = (c * (x : ZW) ^ i) * zs (fun y => (y : ZW) ^ j) l
          by ring, ← zs_mulT]
    have e : zs (fun x => zs (fun y => c * (x : ZW) ^ i * (y : ZW) ^ j) l) l =
        c * ((sumZ (fun x => (x : ℤ) ^ i) l : ℤ) : ZW) * ((sumZ (fun y => (y : ℤ) ^ j) l : ℤ) : ZW) := by
      rw [e1, zs_mulT, hX, hY]; ring
    rw [e]
    rcases Nat.lt_or_ge (i + 1) l with hi | hi
    · exact wdvd_mul_right' _ (wdvd_mul_left c (wdvd_cast (powsum17 hl i (by omega))))
    · exact wdvd_mul_left _ (wdvd_cast (powsum17 hl j (by omega)))
  | @add d f g _ _ ih1 ih2 =>
    have e : zs (fun x => zs (fun y => f x y + g x y) l) l =
        zs (fun x => zs (fun y => f x y) l) l + zs (fun x => zs (fun y => g x y) l) l := by
      rw [← zs_addT]; exact zs_congrT l fun x _ => zs_addT _ _ l
    rw [e]
    exact wdvd_add (ih1 hd) (ih2 hd)
  | @congr d f g _ e ih =>
    have e' : zs (fun x => zs (fun y => f x y) l) l = zs (fun x => zs (fun y => g x y) l) l :=
      zs_congrT l fun x _ => zs_congrT l fun y _ => e x y
    rw [← e']
    exact ih hd

/-- `⟨x, y⟩ = x + ωy`. -/
theorem hf_z : HF 1 (fun x y => (⟨(x : ℤ), (y : ℤ)⟩ : ZW)) :=
  HF.congr (HF.add (HF.mono 1 1 0) (HF.mono ⟨0, 1⟩ 0 1)) (fun x y => by
    refine ZW.ext ?_ ?_ <;>
      simp only [re_add, im_add, re_mul, im_mul, pow_one, pow_zero, re_natCast, im_natCast, ZW.re_one, ZW.im_one] <;> ring)

/-- `conj ⟨x, y⟩ = x + ω̄y`. -/
theorem hf_cz : HF 1 (fun x y => cjW (⟨(x : ℤ), (y : ℤ)⟩ : ZW)) :=
  HF.congr (HF.add (HF.mono 1 1 0) (HF.mono ⟨-1, -1⟩ 0 1)) (fun x y => by
    refine ZW.ext ?_ ?_ <;>
      simp only [cjW, re_add, im_add, re_mul, im_mul, pow_one, pow_zero, re_natCast, im_natCast, ZW.re_one, ZW.im_one] <;>
      ring)

theorem hf_zz (A B : ℕ) :
    HF (A + B) (fun x y => (⟨(x : ℤ), (y : ℤ)⟩ : ZW) ^ A * cjW (⟨(x : ℤ), (y : ℤ)⟩ : ZW) ^ B) :=
  hf_deg (hf_mul (hf_pow hf_z A) (hf_pow hf_cz B)) (by ring)

/-! ## 3. A function `≡ z^A z̄^B` is not trivial on the units -/

theorem box_zero {l x y : ℕ} (hx : x < l) (hy : y < l) (h : WDvd l (⟨(x : ℤ), (y : ℤ)⟩ : ZW)) :
    x = 0 ∧ y = 0 := by
  obtain ⟨h1, h2⟩ := wdvd_iff.mp h
  exact ⟨nat_eq_of_dvd hx (by omega) (by rwa [Int.natCast_zero, Int.sub_zero]),
    nat_eq_of_dvd hy (by omega) (by rwa [Int.natCast_zero, Int.sub_zero])⟩

/-- The value table of a function that is `0` at `0` and `1` elsewhere sums to `ℓ² − 1`. -/
theorem sum_ones (l : ℕ) (hl : 1 ≤ l) :
    zs (fun x => zs (fun y => if x = 0 ∧ y = 0 then (0 : ZW) else 1) l) l = (((l : ℤ) * l - 1 : ℤ) : ZW) := by
  have e : ∀ x y : ℕ, (if x = 0 ∧ y = 0 then (0 : ZW) else 1) =
      (((1 : ℤ) - (if x = 0 then (if y = 0 then 1 else 0) else 0) : ℤ) : ZW) := fun x y => by
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · rw [if_pos ⟨hx, hy⟩, if_pos hx, if_pos hy]; push_cast; ring
      · rw [if_neg (fun h => hy h.2), if_pos hx, if_neg hy]; push_cast; ring
    · rw [if_neg (fun h => hx h.1), if_neg hx]; push_cast; ring
  rw [zs_congrT l (fun x _ => zs_congrT l (fun y _ => e x y)), zs_congrT l (fun x _ => zs_castT _ l), zs_castT]
  congr 1
  have hrow : ∀ x, sumZ (fun y => (1 : ℤ) - (if x = 0 then (if y = 0 then 1 else 0) else 0)) l =
      (l : ℤ) - (if x = 0 then (fun _ => (1 : ℤ)) x else 0) := fun x => by
    rw [sumZ_sub, sumZ_const, Int.mul_one]
    by_cases hx : x = 0
    · rw [sumZ_congr l (h := fun y => if y = 0 then (fun _ => (1 : ℤ)) y else 0) (fun y _ => if_pos hx),
        sumZ_single (fun _ => (1 : ℤ)) 0 l (by omega), if_pos hx]
    · rw [sumZ_congr l (h := fun _ => (0 : ℤ)) (fun y _ => if_neg hx), sumZ_zero, if_neg hx]
  rw [sumZ_congr (g := fun x => sumZ (fun y => (1 : ℤ) - (if x = 0 then (if y = 0 then 1 else 0) else 0)) l)
    (h := fun x => (l : ℤ) - (if x = 0 then (fun _ => (1 : ℤ)) x else 0)) l (fun x _ => hrow x),
    sumZ_sub, sumZ_const, sumZ_single (fun _ => (1 : ℤ)) 0 l (by omega)]

/-- **No function `≡ z^A z̄^B` (`A + B ≤ 2ℓ − 3`) with `F(0) = 0` is `1` on all nonzero residues.** -/
theorem no_triv {l : ℕ} (hl : IsPrime l) {F : ZW → ZW} {A B : ℕ} (hAB : A + B + 3 ≤ 2 * l)
    (hF : ∀ z, WDvd l (F z - z ^ A * cjW z ^ B)) (h0 : F 0 = 0)
    (hall : ∀ x, x < l → ∀ y, y < l → (x = 0 ∧ y = 0) ∨ F ⟨(x : ℤ), (y : ℤ)⟩ = 1) : False := by
  have hl2 : 2 ≤ l := hl.1
  have hS := hf_sum hl (hf_zz A B) hAB
  have hD : WDvd l (zs (fun x => zs (fun y => F ⟨(x : ℤ), (y : ℤ)⟩ -
      (⟨(x : ℤ), (y : ℤ)⟩ : ZW) ^ A * cjW (⟨(x : ℤ), (y : ℤ)⟩ : ZW) ^ B) l) l) :=
    zs_wdvdT _ l fun x _ => zs_wdvdT _ l fun y _ => hF _
  rw [zs_congrT l (fun x _ => zs_subT _ _ l), zs_subT] at hD
  have hV : zs (fun x => zs (fun y => F ⟨(x : ℤ), (y : ℤ)⟩) l) l = (((l : ℤ) * l - 1 : ℤ) : ZW) := by
    rw [← sum_ones l (by omega)]
    refine zs_congrT l fun x hx => zs_congrT l fun y hy => ?_
    rcases hall x hx y hy with ⟨rfl, rfl⟩ | h
    · rw [if_pos ⟨rfl, rfl⟩]; exact h0
    · rw [h]
      by_cases hxy : x = 0 ∧ y = 0
      · obtain ⟨rfl, rfl⟩ := hxy; rw [show (⟨((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)⟩ : ZW) = 0 from rfl, h0] at h
        exact absurd h zw_zero_ne_one
      · rw [if_neg hxy]
  rw [hV] at hD
  have h1 := wdvd_add hD hS
  rw [sub_add_cancel] at h1
  obtain ⟨h1r, -⟩ := wdvd_iff.mp h1
  rw [re_intCast] at h1r
  have h2 : (l : ℤ) ∣ 1 := by
    obtain ⟨c, hc⟩ := h1r
    exact ⟨l - c, by linear_combination -hc⟩
  have := Int.le_of_dvd (by decide) h2
  omega

/-- Bounded search: `¬ ∀ x < n, P x` gives a witness. -/
theorem ex_of_not_ball {P : ℕ → Prop} [DecidablePred P] : ∀ n, ¬ (∀ x, x < n → P x) → ∃ x, x < n ∧ ¬ P x
  | 0, h => absurd (fun x hx => absurd hx (Nat.not_lt_zero x)) h
  | n + 1, h => by
    by_cases hP : P n
    · obtain ⟨x, hx, hnx⟩ := ex_of_not_ball n (fun h' => h (fun x hx => by
        rcases Nat.lt_or_ge x n with hxn | hxn
        · exact h' x hxn
        · have e : x = n := Nat.le_antisymm (Nat.le_of_lt_succ hx) hxn
          rw [e]; exact hP))
      exact ⟨x, Nat.lt_succ_of_lt hx, hnx⟩
    · exact ⟨n, Nat.lt_succ_self n, hP⟩

/-- **The witness**: a nonzero residue `ν` with `F(ν) ≠ 1`. -/
theorem wit_of_form {l : ℕ} (hl : IsPrime l) {F : ZW → ZW} {A B : ℕ} (hAB : A + B + 3 ≤ 2 * l)
    (hF : ∀ z, WDvd l (F z - z ^ A * cjW z ^ B)) (h0 : F 0 = 0) :
    ∃ ν : ZW, ¬ WDvd l ν ∧ F ν ≠ 1 := by
  obtain ⟨x, hx, hnx⟩ := ex_of_not_ball (P := fun x => ∀ y, y < l → (x = 0 ∧ y = 0) ∨ F ⟨(x : ℤ), (y : ℤ)⟩ = 1) l
    (fun h => no_triv hl hAB hF h0 h)
  obtain ⟨y, hy, hny⟩ := ex_of_not_ball (P := fun y => (x = 0 ∧ y = 0) ∨ F ⟨(x : ℤ), (y : ℤ)⟩ = 1) l hnx
  refine ⟨⟨(x : ℤ), (y : ℤ)⟩, fun h => hny (Or.inl (box_zero hx hy h)), fun h => hny (Or.inr h)⟩

/-! ## 4. Inert `ℓ`: witnesses for `χ_ℓ` and for `(N·/ℓ)` -/

section Inert

variable {l : ℕ} (hl : IsPrime l) (hl2 : l % 3 = 2)
include hl hl2

theorem chiI_cong_form (z : ZW) :
    WDvd l (chiI l z - z ^ ((l + 1) / 3 + (l - 2) / 3) * cjW z ^ ((l - 2) / 3)) := by
  have e : z ^ ((l + 1) / 3 + (l - 2) / 3) * cjW z ^ ((l - 2) / 3) = bI l z := by
    unfold bI; rw [← mul_cjW, mul_pow, pow_add]; ring
  rw [e]
  rcases wdvd_dec hl hl2 z with hz | hz
  · rw [chiI_dvd hl hl2 hz, zero_sub]; exact wdvd_neg (bI_dvd hl hl2 hz)
  · obtain ⟨-, h⟩ := chiKI_spec hl hl2 hz
    have := wdvd_neg h
    rwa [neg_sub] at this

/-- **A unit `ν` with `χ_ℓ(ν) ≠ 1`** (every inert `ℓ ≥ 5`, including `ℓ ≡ 8 mod 9`). -/
theorem inert_chiI_wit : ∃ ν : ZW, ¬ WDvd l ν ∧ chiI l ν ≠ 1 := by
  have h2 : 2 ≤ l := hl.1
  have hAB : (l + 1) / 3 + (l - 2) / 3 + (l - 2) / 3 + 3 ≤ 2 * l := by omega
  exact wit_of_form hl hAB (chiI_cong_form hl hl2) (chiI_dvd hl hl2 (wdvd_zero _))

theorem leg_cong_form (h3 : 3 ≤ l) (z : ZW) :
    WDvd l ((((leg l (nW z)) : ℤ) : ZW) - z ^ ((l - 1) / 2) * cjW z ^ ((l - 1) / 2)) := by
  rw [← mul_pow, mul_cjW]
  have := wdvd_neg (wdvd_cast (l := l) (euler_leg hl h3 (nW z)))
  have e : (((leg l (nW z)) : ℤ) : ZW) - ((nW z : ℤ) : ZW) ^ ((l - 1) / 2) =
      -(((nW z ^ ((l - 1) / 2) - leg l (nW z) : ℤ)) : ZW) := by push_cast; ring
  rw [e]; exact this

/-- **A unit `ν` with `(Nν/ℓ) ≠ 1`.** -/
theorem inert_leg_wit (h3 : 3 ≤ l) : ∃ ν : ZW, ¬ WDvd l ν ∧ leg l (nW ν) ≠ 1 := by
  have hAB : (l - 1) / 2 + (l - 1) / 2 + 3 ≤ 2 * l := by omega
  obtain ⟨ν, h1, h2⟩ := wit_of_form hl (F := fun z => (((leg l (nW z)) : ℤ) : ZW)) hAB (leg_cong_form hl hl2 h3) (by
      show (((leg l (nW 0)) : ℤ) : ZW) = 0
      rw [leg_dvd hl (by show (l : ℤ) ∣ nW 0; exact dvd_zero _)]; rfl)
  exact ⟨ν, h1, fun h => h2 (by show (((leg l (nW ν)) : ℤ) : ZW) = 1; rw [h]; rfl)⟩

end Inert

theorem rhoW_one' (v : ℤ) : rhoW v 1 = 1 := by unfold rhoW; rw [ZW.re_one, ZW.im_one]; ring

theorem rhoW_zero' (v : ℤ) : rhoW v 0 = 0 := by unfold rhoW; show (0 : ℤ) + 0 * v = 0; ring

theorem sum_ind0 : ∀ n : ℕ, sumZ (fun t => if t = 0 then (0 : ℤ) else 1) (n + 1) = (n : ℤ)
  | 0 => rfl
  | n + 1 => by
    rw [sumZ_succ, sum_ind0 n, if_neg (Nat.succ_ne_zero n)]; push_cast; ring

theorem sum_ind1 (l : ℕ) (hl : 1 ≤ l) : sumZ (fun t => if t = 0 then (0 : ℤ) else 1) l = (l : ℤ) - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  rw [sum_ind0 n]; push_cast; ring

/-! ## 5. Split `ℓ`: one-variable witnesses and the CRT element -/

section Split

variable {l : ℕ} {w : ℤ} (hl : IsPrime l) (hl1 : l % 3 = 1) (hw : (l : ℤ) ∣ w ^ 2 + w + 1)
include hl hl1 hw

/-- `ρ_w c₃(t) ≡ t^{2n}`, `n = (ℓ − 1)/6`. -/
theorem c3_rho (t : ℤ) : (l : ℤ) ∣ rhoW w (c3 l w t) - t ^ (2 * (l / 6)) := by
  unfold c3
  obtain ⟨a, ha⟩ := rhoW_pow hw (chi6 l w t) 2
  obtain ⟨b, hb⟩ := chi6_rho hl hl1 hw t
  have e : rhoW w (chi6 l w t) ^ 2 - (t ^ (l / 6)) ^ 2 =
      (rhoW w (chi6 l w t) - t ^ (l / 6)) * (rhoW w (chi6 l w t) + t ^ (l / 6)) := by ring
  rw [show t ^ (2 * (l / 6)) = (t ^ (l / 6)) ^ 2 by rw [← _root_.pow_mul, Nat.mul_comm]]
  exact ⟨a + b * (rhoW w (chi6 l w t) + t ^ (l / 6)), by linear_combination ha + e + (rhoW w (chi6 l w t) + t ^ (l / 6)) * hb⟩

/-- **`t ∈ 𝔽_ℓ^×` with `c₃(t) ≠ 1`** (every split `ℓ`, including `ℓ ≡ 1 mod 9`). -/
theorem split_c3_wit : ∃ t : ℕ, t < l ∧ ¬ (l : ℤ) ∣ (t : ℤ) ∧ c3 l w t ≠ 1 := by
  have h7 := SX.p7_of hl hl1
  obtain ⟨t, ht, hnt⟩ := ex_of_not_ball (P := fun t => t = 0 ∨ c3 l w t = 1) l (fun hall => by
    have hs := powsum17 hl (2 * (l / 6)) (by omega)
    have hd := sumZ_dvd_sub17 (d := (l : ℤ)) (fun t => rhoW w (c3 l w t)) (fun x => (x : ℤ) ^ (2 * (l / 6))) l
      fun t _ => c3_rho hl hl1 hw t
    have hv : sumZ (fun t => rhoW w (c3 l w t)) l = (l : ℤ) - 1 := by
      rw [← sum_ind1 l (by omega)]
      refine sumZ_congr l fun t htl => ?_
      rcases hall t htl with rfl | h
      · rw [if_pos rfl, show ((0 : ℕ) : ℤ) = 0 from rfl, c3_dvd hl hl1 hw (dvd_zero _), rhoW_zero']
      · by_cases h0 : t = 0
        · subst h0; rw [show ((0 : ℕ) : ℤ) = 0 from rfl, c3_dvd hl hl1 hw (dvd_zero _)] at h
          exact absurd h zw_zero_ne_one
        · rw [h, if_neg h0, rhoW_one']
    rw [hv] at hd
    obtain ⟨a, ha⟩ := hd
    obtain ⟨b, hb⟩ := hs
    have h2 : (l : ℤ) ∣ 1 := ⟨1 - a - b, by linear_combination -ha - hb⟩
    have := Int.le_of_dvd (by decide) h2
    omega)
  refine ⟨t, ht, fun h => ?_, fun h => hnt (Or.inr h)⟩
  have : t = 0 := nat_eq_of_dvd ht (by omega) (by rwa [Int.natCast_zero, Int.sub_zero])
  exact hnt (Or.inl this)

end Split

/-- **`t ∈ 𝔽_ℓ^×` with `(t/ℓ) ≠ 1`** (`Σ (t/ℓ) = 0`). -/
theorem split_leg_wit {l : ℕ} (hl : IsPrime l) (h3 : 3 ≤ l) :
    ∃ t : ℕ, t < l ∧ ¬ (l : ℤ) ∣ (t : ℤ) ∧ leg l t ≠ 1 := by
  obtain ⟨t, ht, hnt⟩ := ex_of_not_ball (P := fun t => t = 0 ∨ leg l t = 1) l (fun hall => by
    have hs := sum_leg hl
    have hv : sumZ (fun u => leg l (u : ℤ)) l = (l : ℤ) - 1 := by
      rw [← sum_ind1 l (by omega)]
      refine sumZ_congr l fun t htl => ?_
      rcases hall t htl with rfl | h
      · rw [if_pos rfl, show ((0 : ℕ) : ℤ) = 0 from rfl, leg_dvd hl (dvd_zero _)]
      · by_cases h0 : t = 0
        · subst h0; rw [show ((0 : ℕ) : ℤ) = 0 from rfl, leg_dvd hl (dvd_zero _)] at h
          exact absurd h (by decide)
        · rw [h, if_neg h0]
    rw [hv] at hs
    omega)
  refine ⟨t, ht, fun h => ?_, fun h => hnt (Or.inr h)⟩
  have : t = 0 := nat_eq_of_dvd ht (by omega) (by rwa [Int.natCast_zero, Int.sub_zero])
  exact hnt (Or.inl this)

/-- The CRT element with `ρ_w ν = t`, `ρ_w̄ ν ≡ 1`: `y = (t − 1)(2w + 1)(ℓ − 1)/3`, `x = t − yw`. -/
def nuS (l : ℕ) (w t : ℤ) : ZW :=
  ⟨t - (t - 1) * (2 * w + 1) * (((l - 1) / 3 : ℕ) : ℤ) * w, (t - 1) * (2 * w + 1) * (((l - 1) / 3 : ℕ) : ℤ)⟩

theorem nuS_rho (l : ℕ) (w t : ℤ) : rhoW w (nuS l w t) = t := by unfold rhoW nuS; ring

theorem nuS_rhob {l : ℕ} {w : ℤ} (hl1 : l % 3 = 1) (hw : (l : ℤ) ∣ w ^ 2 + w + 1) (t : ℤ) :
    (l : ℤ) ∣ rhoW (-1 - w) (nuS l w t) - 1 := by
  obtain ⟨c, hc⟩ := hw
  have hk : (3 : ℤ) * (((l - 1) / 3 : ℕ) : ℤ) = (l : ℤ) - 1 := by
    have : (l - 1) / 3 * 3 + 1 = l := by omega
    have h' := congrArg (fun n : ℕ => (n : ℤ)) this
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at h'
    linear_combination h'
  refine ⟨(t - 1) * (1 - 4 * c * (((l - 1) / 3 : ℕ) : ℤ)), ?_⟩
  unfold rhoW nuS
  simp only
  linear_combination (t - 1) * hk - 4 * (t - 1) * (((l - 1) / 3 : ℕ) : ℤ) * hc

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.hf_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.hf_sum

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.inert_chiI_wit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.inert_chiI_wit

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.inert_leg_wit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.inert_leg_wit

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.split_c3_wit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.split_c3_wit

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.split_leg_wit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.split_leg_wit

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.nuS_rhob' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.nuS_rhob
