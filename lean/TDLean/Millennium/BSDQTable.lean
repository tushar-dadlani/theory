import TDLean.Millennium.BSDQHecke
import TDLean.Constructive.CxBSDpQ1
import TDLean.Millennium.BSD41ThetaQ3

/-!
# Quartic twists: `χ_D` is periodic mod `8|D|`, and the weight table of `ψ_D` on `(ℤ/8|D|)²`,
choice-free

`χ_D(x + iy)` (`BSDQChar.chiD`) is a product of local symbols: `chiM1`, `chi2` depend on `(x, y)`
mod `8` (`chiM1_red`, `chi2_red`), `chiL1 ℓ J` on `x ± yJ` mod `ℓ`, and `chiL3 ℓ` on
`b3 ℓ (x + iy) = α^{(ℓ+1)/2} N(α)^{(ℓ−3)/4}` mod `ℓ`, a polynomial in `(x, y)`. Hence

* **`chiD_congr`**: `χ_D(x + iy) = χ_D(x' + iy')` whenever `8|D|` divides `x − x'` and `y − y'`;
* `chiD_unit`: `χ_D(α) ∈ {0, ±1, ±i}` (`= iU17 c`).

With `primI x y = [y even, x + y ≡ 1 (4)]` and `NQ D = 8|D|` (written `4 · pQ D`, `pQ D = 2|D|`),
the weight table

    TQ D r s = primI(r, s) Re χ_D(r + is) + primI(s, r) Im χ_D(s + ir)      on (ℤ/NQ D)²

has `|TQ D| ≤ 1` (`TQ_bd`) and lattice coefficient the Hecke coefficient of `ψ_D(α) = conj(χ_D(α)) α`:

* **`cUP_TQ`**: `cUP (NQ D) (TQ D) n = Σ_{a²+b²=n} TQ D(a, b)·a = thetaCoeffQ D n` for every `n`
  (`Re ψ_D(x + iy) = Re χ_D · x + Im χ_D · y`; the `y`-part is moved onto `a` by `(x, y) ↦ (y, x)`).
-/

namespace TDLean.Millennium.BSD.QT

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open TDLean.Constructive TDLean.Constructive.Cx

set_option linter.unusedSectionVars false

/-! ## 1. Congruences -/

theorem ipow_sub_dvd {l z z' : ℤ} (h : l ∣ z - z') : ∀ k : ℕ, l ∣ z ^ k - z' ^ k
  | 0 => ⟨0, by ring⟩
  | k + 1 => by
    obtain ⟨a, ha⟩ := ipow_sub_dvd h k
    obtain ⟨b, hb⟩ := h
    exact ⟨z ^ k * b + a * z', by
      rw [show z ^ (k + 1) - z' ^ (k + 1) = z ^ k * (z - z') + (z ^ k - z' ^ k) * z' by ring, ha, hb]
      ring⟩

theorem gpow_sub_dvd {l z z' : GaussianInt} (h : l ∣ z - z') : ∀ k : ℕ, l ∣ z ^ k - z' ^ k
  | 0 => ⟨0, by ring⟩
  | k + 1 => by
    obtain ⟨a, ha⟩ := gpow_sub_dvd h k
    obtain ⟨b, hb⟩ := h
    exact ⟨z ^ k * b + a * z', by
      rw [show z ^ (k + 1) - z' ^ (k + 1) = z ^ k * (z - z') + (z ^ k - z' ^ k) * z' by ring, ha, hb]
      ring⟩

theorem emod0_iff {l a a' : ℤ} (h : l ∣ a - a') : a % l = 0 ↔ a' % l = 0 := by
  constructor
  · intro e
    have h1 := Int.dvd_of_emod_eq_zero e
    exact Int.emod_eq_zero_of_dvd (by
      rw [show a' = a - (a - a') by ring]; exact dvd_sub h1 h)
  · intro e
    have h1 := Int.dvd_of_emod_eq_zero e
    exact Int.emod_eq_zero_of_dvd (by
      rw [show a = a' + (a - a') by ring]; exact dvd_add h1 h)

theorem ite_iffQ {α : Sort _} {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (a b : α) :
    (if P then a else b) = (if Q then a else b) := by
  by_cases hp : P
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.2 hq))]

theorem chiK17_congr {l : ℕ} {I t t' : ℤ} (h : (l : ℤ) ∣ t - t') : chiK17 l I t = chiK17 l I t' := by
  have hk := ipow_sub_dvd h (l / 4)
  unfold chiK17
  rw [ite_iffQ (emod0_iff h), ite_iffQ (emod0_iff (a := t ^ (l / 4) - 1) (a' := t' ^ (l / 4) - 1)
    (by rw [show t ^ (l / 4) - 1 - (t' ^ (l / 4) - 1) = t ^ (l / 4) - t' ^ (l / 4) by ring]; exact hk)),
    ite_iffQ (emod0_iff (a := t ^ (l / 4) - I) (a' := t' ^ (l / 4) - I)
    (by rw [show t ^ (l / 4) - I - (t' ^ (l / 4) - I) = t ^ (l / 4) - t' ^ (l / 4) by ring]; exact hk)),
    ite_iffQ (emod0_iff (a := t ^ (l / 4) + 1) (a' := t' ^ (l / 4) + 1)
    (by rw [show t ^ (l / 4) + 1 - (t' ^ (l / 4) + 1) = t ^ (l / 4) - t' ^ (l / 4) by ring]; exact hk))]

theorem chiL1_congr {l : ℕ} {J x y x' y' : ℤ} (hx : (l : ℤ) ∣ x - x') (hy : (l : ℤ) ∣ y - y') :
    chiL1 l J x y = chiL1 l J x' y' := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  unfold chiL1 chiG17
  rw [chiK17_congr (t := x + y * J) (t' := x' + y' * J) ⟨a + b * J, by linear_combination ha + J * hb⟩,
    chiK17_congr (t := x - y * J) (t' := x' - y' * J) ⟨a - b * J, by linear_combination ha - J * hb⟩]

theorem gdvd_of_comp {l : ℕ} {x y x' y' : ℤ} (hx : (l : ℤ) ∣ x - x') (hy : (l : ℤ) ∣ y - y') :
    (l : GaussianInt) ∣ (⟨x, y⟩ : GaussianInt) - ⟨x', y'⟩ := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨⟨a, b⟩, Zsqrtd.ext ?_ ?_⟩
  · simp only [Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast]; rw [ha]; ring
  · simp only [Zsqrtd.im_sub, Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast]; rw [hb]; ring

theorem gdvd_intCast {l : ℕ} {k : ℤ} (h : (l : ℤ) ∣ k) : (l : GaussianInt) ∣ (k : GaussianInt) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, by rw [ha]; push_cast; ring⟩

theorem b3_congr {l : ℕ} {x y x' y' : ℤ} (hx : (l : ℤ) ∣ x - x') (hy : (l : ℤ) ∣ y - y') :
    (l : GaussianInt) ∣ b3 l ⟨x, y⟩ - b3 l ⟨x', y'⟩ := by
  have hz := gdvd_of_comp hx hy
  have hN : (l : ℤ) ∣ gN ⟨x, y⟩ - gN ⟨x', y'⟩ := by
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    unfold gN
    exact ⟨a * (x + x') + b * (y + y'), by
      simp only; linear_combination (x + x') * ha + (y + y') * hb⟩
  have hN' : (l : GaussianInt) ∣ (gN ⟨x, y⟩ : GaussianInt) - (gN ⟨x', y'⟩ : GaussianInt) := by
    rw [← Int.cast_sub]; exact gdvd_intCast hN
  obtain ⟨u, hu⟩ := gpow_sub_dvd hz ((l + 1) / 2)
  obtain ⟨v, hv⟩ := gpow_sub_dvd hN' ((l - 3) / 4)
  unfold b3
  refine ⟨u * (gN ⟨x, y⟩ : GaussianInt) ^ ((l - 3) / 4) + (⟨x', y'⟩ : GaussianInt) ^ ((l + 1) / 2) * v, ?_⟩
  rw [show (⟨x, y⟩ : GaussianInt) ^ ((l + 1) / 2) * (gN ⟨x, y⟩ : GaussianInt) ^ ((l - 3) / 4) -
      (⟨x', y'⟩ : GaussianInt) ^ ((l + 1) / 2) * (gN ⟨x', y'⟩ : GaussianInt) ^ ((l - 3) / 4) =
      ((⟨x, y⟩ : GaussianInt) ^ ((l + 1) / 2) - (⟨x', y'⟩ : GaussianInt) ^ ((l + 1) / 2)) *
        (gN ⟨x, y⟩ : GaussianInt) ^ ((l - 3) / 4) + (⟨x', y'⟩ : GaussianInt) ^ ((l + 1) / 2) *
        ((gN ⟨x, y⟩ : GaussianInt) ^ ((l - 3) / 4) - (gN ⟨x', y'⟩ : GaussianInt) ^ ((l - 3) / 4)) by ring,
    hu, hv]
  ring

theorem comp_iff {l : ℕ} {z z' w : GaussianInt} (h : (l : GaussianInt) ∣ z - z') :
    ((z - w).re % l = 0 ∧ (z - w).im % l = 0) ↔ ((z' - w).re % l = 0 ∧ (z' - w).im % l = 0) := by
  obtain ⟨u, hu⟩ := h
  have hre : (l : ℤ) ∣ (z - w).re - (z' - w).re := ⟨u.re, by
    have := congrArg Zsqrtd.re hu
    simp only [Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast] at this ⊢
    linear_combination this⟩
  have him : (l : ℤ) ∣ (z - w).im - (z' - w).im := ⟨u.im, by
    have := congrArg Zsqrtd.im hu
    simp only [Zsqrtd.im_sub, Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast] at this ⊢
    linear_combination this⟩
  rw [emod0_iff hre, emod0_iff him]

theorem chiL3_congr {l : ℕ} {x y x' y' : ℤ} (hx : (l : ℤ) ∣ x - x') (hy : (l : ℤ) ∣ y - y') :
    chiL3 l x y = chiL3 l x' y' := by
  have h := b3_congr hx hy
  unfold chiL3 chiK3
  rw [ite_iffQ (comp_iff (w := iU17 0) h), ite_iffQ (comp_iff (w := iU17 1) h),
    ite_iffQ (comp_iff (w := iU17 2) h), ite_iffQ (comp_iff (w := iU17 3) h)]

theorem mod8_eq {x x' : ℤ} (h : (8 : ℤ) ∣ x - x') : x % 8 = x' % 8 := by
  obtain ⟨a, ha⟩ := h; omega

theorem chiM1_congr {x y x' y' : ℤ} (hx : (8 : ℤ) ∣ x - x') (hy : (8 : ℤ) ∣ y - y') :
    chiM1 x y = chiM1 x' y' := by
  rw [chiM1_red, chiM1_red x', mod8_eq hx, mod8_eq hy]

theorem chi2_congr {x y x' y' : ℤ} (hx : (8 : ℤ) ∣ x - x') (hy : (8 : ℤ) ∣ y - y') :
    chi2 x y = chi2 x' y' := by
  rw [chi2_red, chi2_red x', mod8_eq hx, mod8_eq hy]

theorem chiP_congr {l : ℕ} {M x y x' y' : ℤ} (h8 : (8 : ℤ) ∣ M) (hl : (l : ℤ) ∣ M)
    (hx : M ∣ x - x') (hy : M ∣ y - y') : chiP l x y = chiP l x' y' := by
  unfold chiP
  by_cases h2 : l = 2
  · rw [if_pos h2, if_pos h2]; exact chi2_congr (dvd_trans h8 hx) (dvd_trans h8 hy)
  · rw [if_neg h2, if_neg h2]
    by_cases h1 : l % 4 = 1
    · rw [if_pos h1, if_pos h1]; exact chiL1_congr (dvd_trans hl hx) (dvd_trans hl hy)
    · rw [if_neg h1, if_neg h1, chiM1_congr (dvd_trans h8 hx) (dvd_trans h8 hy),
        chiL3_congr (dvd_trans hl hx) (dvd_trans hl hy)]

theorem chiNF_congr {A : ℕ} {x y x' y' : ℤ} (hx : ((8 * A : ℕ) : ℤ) ∣ x - x')
    (hy : ((8 * A : ℕ) : ℤ) ∣ y - y') : ∀ f n : ℕ, n ∣ A → chiNF f n x y = chiNF f n x' y'
  | 0, _, _ => rfl
  | f + 1, n, hn => by
    unfold chiNF
    by_cases h : 2 ≤ n
    · rw [if_pos h, if_pos h]
      obtain ⟨_, _, he, _, _⟩ := lf_facts h
      generalize TDLean.Factor.EuclidLoop.lf n = l at he ⊢
      have hlA : l ∣ A := dvd_trans ⟨n / l, he⟩ hn
      rw [chiP_congr (M := ((8 * A : ℕ) : ℤ)) ⟨A, by push_cast; ring⟩
        (by obtain ⟨c, hc⟩ := hlA; exact ⟨8 * c, by rw [hc]; push_cast; ring⟩) hx hy,
        chiNF_congr hx hy f (n / l) (dvd_trans ⟨l, by rw [Nat.mul_comm]; exact he⟩ hn)]
    · rw [if_neg h, if_neg h]

/-- **`χ_D` is periodic mod `8|D|`** in each coordinate. -/
theorem chiD_congr (D : ℤ) {x y x' y' : ℤ} (hx : ((8 * D.natAbs : ℕ) : ℤ) ∣ x - x')
    (hy : ((8 * D.natAbs : ℕ) : ℤ) ∣ y - y') : chiD D x y = chiD D x' y' := by
  unfold chiD
  rw [chiNF_congr hx hy _ _ (dvd_refl _)]
  by_cases h : D < 0
  · have h8 : (8 : ℤ) ∣ ((8 * D.natAbs : ℕ) : ℤ) := ⟨(D.natAbs : ℤ), by rw [Int.natCast_mul]; rfl⟩
    rw [if_pos h, if_pos h, chiM1_congr (dvd_trans h8 hx) (dvd_trans h8 hy)]
  · rw [if_neg h, if_neg h]

/-! ## 2. Values -/

theorem iU_mul_fin : ∀ a, a < 5 → ∀ b, b < 5 → ∃ c, c < 5 ∧ iU17 a * iU17 b = iU17 c := by
  decide +kernel

theorem iU_big (a : ℕ) (h : 4 ≤ a) : iU17 a = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 4 := ⟨a - 4, by omega⟩
  rfl

theorem iU_red (a : ℕ) : ∃ a', a' < 5 ∧ iU17 a = iU17 a' := by
  by_cases h : a < 5
  · exact ⟨a, h, rfl⟩
  · exact ⟨4, by decide, by rw [iU_big a (by omega)]; rfl⟩

theorem iU_mul (a b : ℕ) : ∃ c, iU17 a * iU17 b = iU17 c := by
  obtain ⟨a', ha, ea⟩ := iU_red a
  obtain ⟨b', hb, eb⟩ := iU_red b
  obtain ⟨c, -, ec⟩ := iU_mul_fin a' ha b' hb
  exact ⟨c, by rw [ea, eb, ec]⟩

theorem iU_cj_fin : ∀ a, a < 5 → ∃ c, c < 5 ∧ cj17 (iU17 a) = iU17 c := by decide +kernel

theorem iU_cj (a : ℕ) : ∃ c, cj17 (iU17 a) = iU17 c := by
  obtain ⟨a', ha, ea⟩ := iU_red a
  obtain ⟨c, -, ec⟩ := iU_cj_fin a' ha
  exact ⟨c, by rw [ea, ec]⟩

/-- `z ∈ {0, ±1, ±i}`. -/
def IsU (z : GaussianInt) : Prop := ∃ c : ℕ, z = iU17 c

theorem isU_mul {z w : GaussianInt} (hz : IsU z) (hw : IsU w) : IsU (z * w) := by
  obtain ⟨a, rfl⟩ := hz; obtain ⟨b, rfl⟩ := hw; exact iU_mul a b

theorem isU_one : IsU 1 := ⟨0, rfl⟩
theorem isU_neg_one : IsU (-1) := ⟨2, rfl⟩
theorem isU_zero : IsU 0 := ⟨4, rfl⟩

theorem isU_c8z (t : ℤ) : IsU (c8z t : GaussianInt) := by
  unfold c8z TDLean.Millennium.BSD.BC.c8 TDLean.Millennium.BSD.BC.c8r
  split
  · exact ⟨0, by push_cast; rfl⟩
  · split
    · exact ⟨2, by push_cast; rfl⟩
    · exact ⟨4, by push_cast; rfl⟩

theorem isU_chiM1 (x y : ℤ) : IsU (chiM1 x y) := by
  unfold chiM1; split
  · exact isU_one
  · exact isU_neg_one

theorem isU_chiP (l : ℕ) (x y : ℤ) : IsU (chiP l x y) := by
  unfold chiP
  split
  · unfold chi2; exact isU_mul (isU_c8z _) ⟨_, rfl⟩
  · split
    · unfold chiL1 chiG17
      obtain ⟨c, hc⟩ := iU_cj (chiK17 l (sqm1 l) (x - y * sqm1 l))
      rw [hc]; exact isU_mul ⟨_, rfl⟩ ⟨_, rfl⟩
    · exact isU_mul (isU_chiM1 x y) ⟨_, rfl⟩

theorem isU_chiNF (x y : ℤ) : ∀ f n : ℕ, IsU (chiNF f n x y)
  | 0, _ => isU_one
  | f + 1, n => by
    unfold chiNF
    split
    · exact isU_mul (isU_chiP _ x y) (isU_chiNF x y f _)
    · exact isU_one

theorem chiD_unit (D x y : ℤ) : IsU (chiD D x y) := by
  unfold chiD
  refine isU_mul ?_ (isU_chiNF x y _ _)
  split
  · exact isU_chiM1 x y
  · exact isU_one

theorem iU_re_fin : ∀ c, c < 5 → (iU17 c).re.natAbs ≤ 1 ∧ (iU17 c).im.natAbs ≤ 1 := by decide +kernel

theorem isU_bd {z : GaussianInt} (h : IsU z) : z.re.natAbs ≤ 1 ∧ z.im.natAbs ≤ 1 := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨c', hc, e⟩ := iU_red c
  rw [e]; exact iU_re_fin c' hc

/-! ## 3. The weight table -/

/-- `pQ D = 2|D|`; the modulus is `NQ D = 4 · pQ D = 8|D|`. -/
abbrev pQ (D : ℤ) : ℕ := 2 * D.natAbs

/-- `[y even, x + y ≡ 1 (mod 4)]`. -/
def primI (x y : ℤ) : ℤ := if y % 2 = 0 ∧ (x + y) % 4 = 1 then 1 else 0

/-- **The weight table of `ψ_D`** on `(ℤ/8|D|)²`. -/
def TQ (D : ℤ) (r s : ℕ) : ℤ :=
  primI r s * (chiD D r s).re + primI s r * (chiD D s r).im

theorem TQ_bd (D : ℤ) (r s : ℕ) : (TQ D r s).natAbs ≤ 1 := by
  have h1 := (isU_bd (chiD_unit D r s)).1
  have h2 := (isU_bd (chiD_unit D s r)).2
  unfold TQ primI
  by_cases a : (s : ℤ) % 2 = 0 ∧ ((r : ℤ) + s) % 4 = 1
  · rw [if_pos a, if_neg (by omega)]
    rw [Int.one_mul, Int.zero_mul, Int.add_zero]; exact h1
  · rw [if_neg a, Int.zero_mul, Int.zero_add]
    split
    · rw [Int.one_mul]; exact h2
    · rw [Int.zero_mul]; decide

/-! ## 4. The lattice coefficient is the Hecke coefficient -/

theorem psiReQ_eq (D x y : ℤ) : psiReQ D x y = (chiD D x y).re * x + (chiD D x y).im * y := by
  unfold psiReQ cj17
  simp only [Zsqrtd.re_mul]
  ring

theorem tcBox_swapQ (M : ℕ) (F : ℤ → ℤ → ℤ) : tcBox M F = tcBox M (fun x y => F y x) := by
  unfold tcBox
  exact tcS_swap (fun i j => F ((i : ℤ) - M) ((j : ℤ) - M)) _ _

theorem cUP_box (N : ℕ) (U : ℕ → ℕ → ℤ) (n : ℕ) :
    cUP N U n = tcBox n (fun a b => if a * a + b * b = (n : ℤ) then U (mdP N a) (mdP N b) * a else 0) := by
  unfold cUP zbx41 tcBox
  rw [MCx.cs_tcS41]
  exact tcS_congr _ fun i _ => MCx.cs_tcS41 _ _

theorem md_mod {N : ℕ} (hN : 0 < N) {d : ℕ} (hd : (d : ℤ) ∣ (N : ℤ)) (x : ℤ) :
    ((mdP N x : ℕ) : ℤ) % d = x % d := by
  rw [mdP_cast hN, Int.emod_emod_of_dvd x hd]

theorem chiD_md (D : ℤ) (hD0 : D ≠ 0) (x y : ℤ) :
    chiD D ((mdP (4 * pQ D) x : ℕ) : ℤ) ((mdP (4 * pQ D) y : ℕ) : ℤ) = chiD D x y := by
  have hN : 0 < 4 * pQ D := by
    have := Int.natAbs_pos.mpr hD0; show 0 < 4 * (2 * D.natAbs); omega
  have e : 4 * pQ D = 8 * D.natAbs := by unfold pQ; ring
  refine chiD_congr D ?_ ?_
  · rw [mdP_cast hN, ← e]; exact ⟨-(x / ((4 * pQ D : ℕ) : ℤ)), by
      have := Int.emod_add_mul_ediv x ((4 * pQ D : ℕ) : ℤ); linear_combination this⟩
  · rw [mdP_cast hN, ← e]; exact ⟨-(y / ((4 * pQ D : ℕ) : ℤ)), by
      have := Int.emod_add_mul_ediv y ((4 * pQ D : ℕ) : ℤ); linear_combination this⟩

theorem termQ (D : ℤ) (hD0 : D ≠ 0) (n : ℕ) (x y : ℤ) :
    tcQw n (fun x y => (chiD D x y).re * x) x y + tcQw n (fun x y => (chiD D x y).im * y) y x =
      if x * x + y * y = (n : ℤ) then TQ D (mdP (4 * pQ D) x) (mdP (4 * pQ D) y) * x else 0 := by
  have hN : 0 < 4 * pQ D := by
    have := Int.natAbs_pos.mpr hD0; show 0 < 4 * (2 * D.natAbs); omega
  have d4 : (4 : ℤ) ∣ ((4 * pQ D : ℕ) : ℤ) := ⟨(pQ D : ℤ), by rw [Int.natCast_mul]; rfl⟩
  have hx4 : ((mdP (4 * pQ D) x : ℕ) : ℤ) % 4 = x % 4 := by
    rw [mdP_cast hN, Int.emod_emod_of_dvd x d4]
  have hy4 : ((mdP (4 * pQ D) y : ℕ) : ℤ) % 4 = y % 4 := by
    rw [mdP_cast hN, Int.emod_emod_of_dvd y d4]
  unfold tcQw TQ primI
  rw [chiD_md D hD0, chiD_md D hD0]
  generalize ((mdP (4 * pQ D) x : ℕ) : ℤ) = a at hx4 hy4 ⊢
  generalize ((mdP (4 * pQ D) y : ℕ) : ℤ) = b at hx4 hy4 ⊢
  by_cases hn : x * x + y * y = (n : ℤ)
  · rw [if_pos hn]
    have h1 : x ^ 2 + y ^ 2 = (n : ℤ) := by rw [← hn]; ring
    have h2 : y ^ 2 + x ^ 2 = (n : ℤ) := by rw [← hn]; ring
    by_cases p1 : y % 2 = 0 ∧ (x + y) % 4 = 1
    · have q1 := p1.1
      have q2 := p1.2
      rw [if_pos (show y % 2 = 0 ∧ (x + y) % 4 = 1 ∧ x ^ 2 + y ^ 2 = (n : ℤ) from ⟨q1, q2, h1⟩),
        if_neg (show ¬ (x % 2 = 0 ∧ (y + x) % 4 = 1 ∧ y ^ 2 + x ^ 2 = (n : ℤ)) from fun h => by
          have := h.1; omega),
        if_pos (show b % 2 = 0 ∧ (a + b) % 4 = 1 from ⟨by omega, by omega⟩),
        if_neg (show ¬ (a % 2 = 0 ∧ (b + a) % 4 = 1) from fun h => by have := h.1; omega)]
      ring
    · rw [if_neg (show ¬ (y % 2 = 0 ∧ (x + y) % 4 = 1 ∧ x ^ 2 + y ^ 2 = (n : ℤ)) from
          fun h => p1 ⟨h.1, h.2.1⟩),
        if_neg (show ¬ (b % 2 = 0 ∧ (a + b) % 4 = 1) from fun h => p1 ⟨by have := h.1; omega,
          by have := h.2; omega⟩)]
      by_cases p2 : x % 2 = 0 ∧ (y + x) % 4 = 1
      · have q1 := p2.1
        have q2 := p2.2
        rw [if_pos (show x % 2 = 0 ∧ (y + x) % 4 = 1 ∧ y ^ 2 + x ^ 2 = (n : ℤ) from ⟨q1, q2, h2⟩),
          if_pos (show a % 2 = 0 ∧ (b + a) % 4 = 1 from ⟨by omega, by omega⟩)]
        ring
      · rw [if_neg (show ¬ (x % 2 = 0 ∧ (y + x) % 4 = 1 ∧ y ^ 2 + x ^ 2 = (n : ℤ)) from
            fun h => p2 ⟨h.1, h.2.1⟩),
          if_neg (show ¬ (a % 2 = 0 ∧ (b + a) % 4 = 1) from fun h => p2 ⟨by have := h.1; omega,
            by have := h.2; omega⟩)]
        ring
  · rw [if_neg hn, if_neg (show ¬ (y % 2 = 0 ∧ (x + y) % 4 = 1 ∧ x ^ 2 + y ^ 2 = (n : ℤ)) from
        fun h => hn (by rw [← h.2.2]; ring)),
      if_neg (show ¬ (x % 2 = 0 ∧ (y + x) % 4 = 1 ∧ y ^ 2 + x ^ 2 = (n : ℤ)) from
        fun h => hn (by rw [← h.2.2]; ring))]
    rfl

/-- **The lattice coefficient of `TQ D` is the Hecke coefficient of `ψ_D`**, for every `n`. -/
theorem cUP_TQ (D : ℤ) (hD0 : D ≠ 0) (n : ℕ) : cUP (4 * pQ D) (TQ D) n = thetaCoeffQ D n := by
  rw [cUP_box]
  unfold thetaCoeffQ
  have e1 : tcBox n (tcQw n (psiReQ D)) = tcBox n (fun x y =>
      tcQw n (fun x y => (chiD D x y).re * x) x y + tcQw n (fun x y => (chiD D x y).im * y) x y) :=
    tcBox_congr fun x y _ _ => by
      unfold tcQw
      split
      · rw [psiReQ_eq]
      · ring
  rw [e1, tcBox_add, tcBox_swapQ n (tcQw n fun x y => (chiD D x y).im * y), ← tcBox_add]
  exact tcBox_congr fun x y _ _ => (termQ D hD0 n x y).symm

end TDLean.Millennium.BSD.QT

--DBG
#print axioms TDLean.Millennium.BSD.QT.psiReQ_eq
#print axioms TDLean.Millennium.BSD.QT.tcBox_swapQ
#print axioms TDLean.Millennium.BSD.QT.cUP_box
#print axioms TDLean.Millennium.BSD.QT.md_mod
#print axioms TDLean.Millennium.BSD.QT.chiD_md
#print axioms TDLean.Millennium.BSD.QT.termQ
#print axioms TDLean.Millennium.BSD.CF.tcBox_add
#print axioms TDLean.Millennium.BSD.CF.tcBox_congr
--ENDDBG
/-- info: 'TDLean.Millennium.BSD.QT.chiD_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QT.chiD_congr

/-- info: 'TDLean.Millennium.BSD.QT.TQ_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QT.TQ_bd

/-- info: 'TDLean.Millennium.BSD.QT.cUP_TQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QT.cUP_TQ
