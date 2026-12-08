import TDLean.Millennium.BSDCube2Gauss2

/-!
# Adelic-lite layer over `ℤ[ω]`, G1: box data and the CRT glue, choice-free

The finite-adelic ("adelic-lite") local/global layer of `docs/adelic_scoping.md` §3, first stage.
Everything is a finite sum in `Cx` over a box `ℤ[ω]/q`; there are no adeles, Haar measures or
Poisson summation (those enter only later, through `PhiS_feq`).

* `crtC`, `perm_modC`: the CRT reindexing `Σ_{r<qM} F(r mod q, r mod M) = Σ_{u<q} Σ_{v<M} F(u, v)` for
  coprime `q, M` given by Bezout witnesses (`Cop q M`; no primality);
* **`crt_dftW`**: the `ℤ[ω]` analogue of `QG.crt_dft`: for `λ₁` periodic mod `q`, `λ₂` periodic mod
  `M`, `q ∣ Mx − 1`, `M ∣ qy − 1`,
  `L_{qM}(λ₁λ₂, γ) = L_q(λ₁, xγ) · L_M(λ₂, yγ)` (`L = dftW`, `e(n/qM) = e(xn/q) e(yn/M)`);
* `BoxD`: a *box datum* `(q, κ, f, λ, W)` with `κf = q`, `λ` a unit-or-zero valued multiplicative
  function periodic mod `q`, and the box identity

      L_q(λ, κγ) = N(κ) · conj λ(γ) · W,          L_q(λ, γ) = 0  for  κ ∤ γ;

  a local datum at a place `ℓ` (`LocD`) is a box datum with `q = ℓ^n` (`W = τ_ℓ`, the local Gauss
  sum on the conductor box); `BoxD.ofLoc` builds one from `LocW` (`κ = 1`) and the value `L(1) = τ`;
* **`BoxD.mul`** (the glue, two places): for coprime boxes with `κ₁ = 1` or `κ₂ = 1`,
  `(q₁q₂, κ₁κ₂, f₁f₂, λ₁λ₂, W₁ λ₁(f₂) · W₂ λ₂(f₁))` is again a box datum — the cross terms
  `λ_ℓ(f/f_ℓ)` come from the CRT multipliers (`conj λ₁(x) = λ₁(q₂)`);
* **`glue`**: list induction: for local data with the coprimality chain `GlC`, the global box
  identity with `κ = ∏ κ_ℓ`, `f = ∏ f_ℓ`, `λ = ∏ λ_ℓ` and `W = WProd = ∏_ℓ τ_ℓ λ_ℓ(f/f_ℓ)`;
* `SelfDual Q κ f ε λ`: the package consumed by the theta adapter (`BSDAdelFE3`): the global box
  identity with `W = ε f̄`, periodicity mod `f`, unit equivariance `λ(uγ) = ū λ(γ)` and
  `λ(γ̄) = conj λ(γ)`; **`selfDual_of_box`** builds it from a glued box datum.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.QG (bsum bsum_respects md_eq md_dvd md_lt bsum_smul)
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. CRT for coprime moduli -/

/-- Coprimality of `q` and `M` through Bezout witnesses. -/
def Cop (q M : ℕ) : Prop := ∃ x y : ℕ, (q : ℤ) ∣ (M : ℤ) * x - 1 ∧ (M : ℤ) ∣ (q : ℤ) * y - 1

theorem nat_eq_of_dvd {q a b : ℕ} (ha : a < q) (hb : b < q) (h : (q : ℤ) ∣ (a : ℤ) - b) : a = b :=
  eq_of_dvd_lt ha hb h

/-- `a ↦ Ma + b mod q` permutes `ℤ/q` when `q ∣ Mx − 1`. -/
theorem perm_modC {q M : ℕ} (hq : 0 < q) {x : ℕ} (hx : (q : ℤ) ∣ (M : ℤ) * x - 1) (H : ℕ → Cx) (b : ℕ) :
    Eqv (esum (fun a => H ((M * a + b) % q)) q) (esum H q) := by
  refine esum_perm H (fun a => (M * a + b) % q) q (fun _ _ => Nat.mod_lt _ hq) ?_ ?_
  · intro t ht
    refine ⟨(x * (t + (q - 1) * b)) % q, Nat.mod_lt _ hq, ?_⟩
    show (M * ((x * (t + (q - 1) * b)) % q) + b) % q = t
    refine (mod_iff_dvdP ht).2 ?_
    obtain ⟨k, hk⟩ := cast_nat_mod (x * (t + (q - 1) * b)) q
    obtain ⟨c, hc⟩ := hx
    have hq1 : (((q - 1 : ℕ)) : ℤ) = (q : ℤ) - 1 := by omega
    refine ⟨b + c * (t + ((q : ℤ) - 1) * b) - M * k, ?_⟩
    push_cast at hk hq1 ⊢
    rw [hk, hq1]
    linear_combination ((t : ℤ) + ((q : ℤ) - 1) * b) * hc
  · intro c c' hc hc' he
    have h1 : (M * c + b) % q = (M * c' + b) % q := he
    have h2 : (q : ℤ) ∣ ((M * c + b : ℕ) : ℤ) - ((M * c' + b : ℕ) : ℤ) := by
      have := (mod_iff_dvdP (Nat.mod_lt (M * c' + b) hq)).1 h1
      obtain ⟨k, hk⟩ := cast_nat_mod (M * c' + b) q
      rw [hk] at this
      obtain ⟨e, he⟩ := this
      exact ⟨e - k, by linear_combination he⟩
    refine nat_eq_of_dvd hc hc' ?_
    obtain ⟨c1, hc1⟩ := hx
    obtain ⟨d, hd⟩ := h2
    refine ⟨x * d - c1 * ((c : ℤ) - c'), ?_⟩
    push_cast at hd
    linear_combination (x : ℤ) * hd - ((c : ℤ) - c') * hc1

/-- **CRT**: `Σ_{r<qM} F(r mod q, r mod M) = Σ_{u<q} Σ_{v<M} F(u, v)` for `q ∣ Mx − 1`. -/
theorem crtC {q M : ℕ} (hq : 0 < q) {x : ℕ} (hx : (q : ℤ) ∣ (M : ℤ) * x - 1) (F : ℕ → ℕ → Cx) :
    Eqv (esum (fun r => F (r % q) (r % M)) (q * M)) (esum (fun u => esum (fun v => F u v) M) q) := by
  have h2 := esum_blk41 (fun r => F (r % q) (r % M)) M q
  rw [Nat.mul_comm M q] at h2
  refine eqv_trans (eqv_symm h2) ?_
  refine eqv_trans (esum_respects' (g := fun a => esum (fun b => F ((M * a + b) % q) b) M)
    fun a _ => esum_respects' fun b hb => ?_) ?_
  · show Eqv (F ((M * a + b) % q) ((M * a + b) % M)) _
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    exact eqv_refl _
  · refine eqv_trans (esum_swap _ M q) ?_
    refine eqv_trans (esum_respects' fun b _ => perm_modC hq hx (fun u => F u b) b) ?_
    exact esum_swap (fun b u => F u b) q M

/-- **CRT on `(ℤ/qM)²`, product form.** -/
theorem crt_prodC {q M : ℕ} (hq : 0 < q) {x : ℕ} (hx : (q : ℤ) ∣ (M : ℤ) * x - 1) (A B : ℕ → ℕ → Cx) :
    Eqv (esum (fun r => esum (fun s => A (r % q) (s % q) * B (r % M) (s % M)) (q * M)) (q * M))
      (esum (fun u => esum (fun u' => A u u') q) q * esum (fun v => esum (fun v' => B v v') M) M) := by
  refine eqv_trans (esum_respects' fun r _ => crtC hq hx (fun u' v' => A (r % q) u' * B (r % M) v'))
    (eqv_trans (crtC hq hx (fun u v => esum (fun u' => esum (fun v' => A u u' * B v v') M) q)) ?_)
  refine eqv_symm (eqv_trans (esum_mul_esum _ _ M q) (esum_respects' fun u _ => esum_respects' fun v _ => ?_))
  exact esum_mul_esum _ _ M q

/-- `q ∣ X`, `M ∣ X`, `q ∣ Mx − 1` ⇒ `qM ∣ X`. -/
theorem dvd_mulC {q M : ℕ} {x : ℕ} (hx : (q : ℤ) ∣ (M : ℤ) * x - 1) {X : ℤ} (h1 : (q : ℤ) ∣ X)
    (h2 : (M : ℤ) ∣ X) : ((q * M : ℕ) : ℤ) ∣ X := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  obtain ⟨c, hc⟩ := hx
  refine ⟨a * x - b * c, ?_⟩
  push_cast
  linear_combination (-(X : ℤ)) * hc + ((M : ℤ) * x) * ha - ((q : ℤ) * c) * hb

/-! ## 2. CRT for the box transform -/

theorem mul4 (a b c d : Cx) : Eqv ((a * b) * (c * d)) ((a * c) * (b * d)) :=
  CE.eqv [a, b, c, d] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (fun v => by cering2) (fun v => by cering2)

theorem md_split {q N : ℕ} (hq : 0 < q) (hN : 0 < N) (hqN : (q : ℤ) ∣ (N : ℤ)) (x : ℕ) {Z Z' : ℤ}
    (h : (q : ℤ) ∣ Z' - x * Z) : mdP q Z' = (x * mdP N Z) % q := by
  refine md_eq (Nat.mod_lt _ hq) ?_
  obtain ⟨k, hk⟩ := cast_nat_mod (x * mdP N Z) q
  have hd := Int.dvd_trans hqN (md_dvd hN Z)
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := hd
  refine ⟨a - x * b + k, ?_⟩
  rw [hk]; push_cast
  linear_combination ha - (x : ℤ) * hb

theorem wdvd_mod (q r s : ℕ) : WDvd q (⟨((r % q : ℕ) : ℤ), ((s % q : ℕ) : ℤ)⟩ - ⟨(r : ℤ), (s : ℤ)⟩) := by
  refine wdvd_iff.mpr ⟨?_, ?_⟩
  · rw [ZW.re_sub]
    obtain ⟨k, hk⟩ := cast_nat_mod r q
    exact ⟨-k, by show ((r % q : ℕ) : ℤ) - r = _; rw [hk]; ring⟩
  · rw [ZW.im_sub]
    obtain ⟨k, hk⟩ := cast_nat_mod s q
    exact ⟨-k, by show ((s % q : ℕ) : ℤ) - s = _; rw [hk]; ring⟩

/-- The phase of one CRT factor. -/
theorem phW_crt {q N : ℕ} (hq : 0 < q) (hN : 0 < N) (hqN : (q : ℤ) ∣ (N : ℤ)) (x r s : ℕ) (g : ZW) :
    mdP q ((⟨((r % q : ℕ) : ℤ), ((s % q : ℕ) : ℤ)⟩ * ((x : ZW) * g)).im) =
      (x * mdP N ((⟨(r : ℤ), (s : ℤ)⟩ * g).im)) % q := by
  refine md_split hq hN hqN x ?_
  have e : ⟨((r % q : ℕ) : ℤ), ((s % q : ℕ) : ℤ)⟩ * ((x : ZW) * g) - (x : ZW) * (⟨(r : ℤ), (s : ℤ)⟩ * g) =
      (x : ZW) * g * (⟨((r % q : ℕ) : ℤ), ((s % q : ℕ) : ℤ)⟩ - ⟨(r : ℤ), (s : ℤ)⟩) := by ring
  have hd := wdvd_mul_left ((x : ZW) * g) (wdvd_mod q r s)
  rw [← e] at hd
  obtain ⟨-, h2⟩ := wdvd_iff.mp hd
  rw [ZW.im_sub, show ((x : ZW) * (⟨(r : ℤ), (s : ℤ)⟩ * g)).im = (x : ℤ) * (⟨(r : ℤ), (s : ℤ)⟩ * g).im by
    rw [ZW.im_mul, re_natCast, im_natCast]; ring] at h2
  exact h2

/-- **CRT for `dftW`**: `L_{qM}(λ₁λ₂, γ) = L_q(λ₁, xγ) · L_M(λ₂, yγ)` for `q ∣ Mx − 1`, `M ∣ qy − 1`. -/
theorem crt_dftW {q M : ℕ} (hq : 0 < q) (hM : 0 < M) {x y : ℕ} (hx : (q : ℤ) ∣ (M : ℤ) * x - 1)
    (hy : (M : ℤ) ∣ (q : ℤ) * y - 1) {l1 l2 : ZW → ZW}
    (h1 : ∀ z z' : ZW, WDvd q (z - z') → l1 z = l1 z') (h2 : ∀ z z' : ZW, WDvd M (z - z') → l2 z = l2 z')
    (g : ZW) :
    Eqv (dftW (q * M - 1) (fun z => l1 z * l2 z) g)
      (dftW (q - 1) l1 ((x : ZW) * g) * dftW (M - 1) l2 ((y : ZW) * g)) := by
  have hqM : 0 < q * M := Nat.mul_pos hq hM
  obtain ⟨P, rfl⟩ : ∃ P, q = P + 1 := ⟨q - 1, by omega⟩
  obtain ⟨S, rfl⟩ : ∃ S, M = S + 1 := ⟨M - 1, by omega⟩
  have h0 : ((P + 1) * (S + 1) - 1) + 1 = (P + 1) * (S + 1) := Nat.sub_add_cancel hqM
  have hb : (((P + 1) * (S + 1) : ℕ) : ℤ) ∣ (((S + 1) * x + (P + 1) * y : ℕ) : ℤ) - 1 := by
    refine dvd_mulC hx ?_ ?_
    · obtain ⟨c, hc⟩ := hx
      exact ⟨c + (y : ℤ), by push_cast at hc ⊢; linear_combination hc⟩
    · obtain ⟨c, hc⟩ := hy
      exact ⟨c + (x : ℤ), by push_cast at hc ⊢; linear_combination hc⟩
  have hsplit := fun n => Cx.eQ_splitN P S ((P + 1) * (S + 1) - 1) x y h0 hb n
  unfold dftW bsumW QG.bsum
  rw [h0, Nat.sub_add_cancel (Nat.succ_pos P), Nat.sub_add_cancel (Nat.succ_pos S)]
  refine eqv_trans ?_ (crt_prodC (Nat.succ_pos P) hx
    (fun u u' => ofW (l1 ⟨u, u'⟩) * phW (P + 1 - 1) (⟨u, u'⟩ * ((x : ZW) * g)))
    (fun v v' => ofW (l2 ⟨v, v'⟩) * phW (S + 1 - 1) (⟨v, v'⟩ * ((y : ZW) * g))))
  refine esum_respects' fun r _ => esum_respects' fun s _ => ?_
  show Eqv (ofW (l1 ⟨r, s⟩ * l2 ⟨r, s⟩) * phW ((P + 1) * (S + 1) - 1) (⟨r, s⟩ * g))
    ((ofW (l1 ⟨((r % (P + 1) : ℕ) : ℤ), ((s % (P + 1) : ℕ) : ℤ)⟩) *
      phW (P + 1 - 1) (⟨((r % (P + 1) : ℕ) : ℤ), ((s % (P + 1) : ℕ) : ℤ)⟩ * ((x : ZW) * g))) *
     (ofW (l2 ⟨((r % (S + 1) : ℕ) : ℤ), ((s % (S + 1) : ℕ) : ℤ)⟩) *
      phW (S + 1 - 1) (⟨((r % (S + 1) : ℕ) : ℤ), ((s % (S + 1) : ℕ) : ℤ)⟩ * ((y : ZW) * g))))
  rw [h1 _ _ (wdvd_mod (P + 1) r s), h2 _ _ (wdvd_mod (S + 1) r s)]
  have hP1 : (((P + 1 : ℕ)) : ℤ) ∣ (((P + 1) * (S + 1) : ℕ) : ℤ) := ⟨S + 1, by push_cast; ring⟩
  have hS1 : (((S + 1 : ℕ)) : ℤ) ∣ (((P + 1) * (S + 1) : ℕ) : ℤ) := ⟨P + 1, by push_cast; ring⟩
  have e1 := phW_crt (Nat.succ_pos P) hqM hP1 x r s g
  have e2 := phW_crt (Nat.succ_pos S) hqM hS1 y r s g
  have hE : Eqv (phW ((P + 1) * (S + 1) - 1) (⟨r, s⟩ * g))
      (phW (P + 1 - 1) (⟨((r % (P + 1) : ℕ) : ℤ), ((s % (P + 1) : ℕ) : ℤ)⟩ * ((x : ZW) * g)) *
        phW (S + 1 - 1) (⟨((r % (S + 1) : ℕ) : ℤ), ((s % (S + 1) : ℕ) : ℤ)⟩ * ((y : ZW) * g))) := by
    unfold phW
    rw [h0, Nat.add_sub_cancel, Nat.add_sub_cancel, e1, e2]
    exact hsplit _
  refine eqv_trans (mul_respects (ofW_mul _ _) hE) ?_
  exact mul4 _ _ _ _

/-! ## 3. Box data -/

/-- `κ ∣ γ` in `ℤ[ω]`. -/
def KDv (κ g : ZW) : Prop := ∃ t : ZW, g = κ * t

theorem kdv_one (g : ZW) : KDv 1 g := ⟨g, (_root_.one_mul g).symm⟩

/-- `λ(z)` is `0` or one of the six units. -/
def UZ (u : ZW) : Prop := u = 0 ∨ ∃ k, k < 6 ∧ u = uW k

theorem zw_zero_ne_one : (0 : ZW) ≠ 1 := fun h => absurd (congrArg ZW.re h) (by decide)

theorem uz_mul_cj {u : ZW} (h : UZ u) (hne : u ≠ 0) : u * cjW u = 1 := by
  rcases h with h | ⟨k, hk, rfl⟩
  · exact absurd h hne
  · exact uW_inv_fin k hk

theorem uz_mul {a b : ZW} (ha : UZ a) (hb : UZ b) : UZ (a * b) := by
  rcases ha with rfl | ⟨k, hk, rfl⟩
  · exact Or.inl (MulZeroClass.zero_mul _)
  rcases hb with rfl | ⟨l, hl, rfl⟩
  · exact Or.inl (MulZeroClass.mul_zero _)
  exact Or.inr ⟨(k + l) % 6, Nat.mod_lt _ (by decide), (uW_mul k hk l hl).symm⟩

/-- **The cross term**: `a k h = 1` for unit-or-zero `a, k` gives `ā k̄ = h`. -/
theorem cross {a k h : ZW} (ha : UZ a) (hk : UZ k) (hakh : a * (k * h) = 1) : cjW a * cjW k = h := by
  have ha0 : a ≠ 0 := fun e => zw_zero_ne_one (by rw [← hakh, e, MulZeroClass.zero_mul])
  have hk0 : k ≠ 0 := fun e => zw_zero_ne_one (by rw [← hakh, e, MulZeroClass.zero_mul, MulZeroClass.mul_zero])
  have ea := uz_mul_cj ha ha0
  have ek := uz_mul_cj hk hk0
  calc cjW a * cjW k = cjW a * cjW k * (a * (k * h)) := by rw [hakh, _root_.mul_one]
    _ = (a * cjW a) * (k * cjW k) * h := by ring
    _ = h := by rw [ea, ek, _root_.one_mul, _root_.one_mul]

theorem wdvd_int {l n : ℤ} (h : l ∣ n) : WDvd l (n : ZW) :=
  wdvd_iff.mpr ⟨by rw [re_intCast]; exact h, by rw [im_intCast]; exact dvd_zero _⟩

/-- **A box datum** `(q, κ, f, λ, W)`: `κf = q`, `λ` unit-or-zero valued, multiplicative, periodic mod `q`,
and `L_q(λ, κγ) = N(κ) conj λ(γ) W`, `L_q(λ, γ) = 0` for `κ ∤ γ`. -/
structure BoxD where
  q : ℕ
  κ : ZW
  f : ZW
  lam : ZW → ZW
  W : ZW
  hq : 0 < q
  hκf : κ * f = (q : ZW)
  cong : ∀ z z' : ZW, WDvd q (z - z') → lam z = lam z'
  mul : ∀ z w : ZW, lam (z * w) = lam z * lam w
  one : lam 1 = 1
  unit : ∀ z : ZW, UZ (lam z)
  onK : ∀ g : ZW, Eqv (dftW (q - 1) lam (κ * g)) (ofZ (nW κ) * ofW (cjW (lam g) * W))
  offK : ∀ g : ZW, ¬ KDv κ g → Eqv (dftW (q - 1) lam g) (ofR (R.ofQ 0))

/-- **A local datum** at the rational prime `ℓ`: a box datum on `O/ℓⁿ` (`W = τ_ℓ`, the local Gauss sum on
the conductor box). -/
structure LocD extends BoxD where
  ℓ : ℕ
  prime : IsPrime ℓ
  ppow : ∃ n : ℕ, q = ℓ ^ n

/-- `λ(x) λ(M) = 1` for `q ∣ Mx − 1`. -/
theorem BoxD.lam_inv (A : BoxD) {M x : ℕ} (hx : (A.q : ℤ) ∣ (M : ℤ) * x - 1) :
    A.lam (x : ZW) * A.lam (M : ZW) = 1 := by
  rw [← A.mul, A.cong _ 1 (by
    rw [show (x : ZW) * (M : ZW) - 1 = (((M : ℤ) * x - 1 : ℤ) : ZW) by push_cast; ring]
    exact wdvd_int hx), A.one]

/-- The cross-term identity at one place: `conj λ₁(x κ₂ γ) W₁ = conj λ₁(γ) · W₁ λ₁(f₂)`. -/
theorem BoxD.cross_term (A : BoxD) {κ2 f2 : ZW} {M x : ℕ} (hM : κ2 * f2 = (M : ZW))
    (hx : (A.q : ℤ) ∣ (M : ℤ) * x - 1) (g : ZW) :
    cjW (A.lam ((x : ZW) * κ2 * g)) * A.W = cjW (A.lam g) * (A.W * A.lam f2) := by
  have h1 := A.lam_inv hx
  rw [← hM, A.mul] at h1
  have hc := cross (A.unit (x : ZW)) (A.unit κ2) h1
  rw [A.mul, A.mul, cjW_mul, cjW_mul, ← hc]
  ring

/-- `κ ∤ γ` survives multiplication by `y` with `q₂ ∣ q₁y − 1`, `κ ∣ q₂`. -/
theorem kdv_unit {κ f g : ZW} {q1 q2 y : ℕ} (hκf : κ * f = (q2 : ZW)) (hy : (q2 : ℤ) ∣ (q1 : ℤ) * y - 1)
    (h : KDv κ ((y : ZW) * g)) : KDv κ g := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨m, hm⟩ := hy
  have hm' : (q1 : ZW) * (y : ZW) - 1 = (q2 : ZW) * (m : ZW) := by
    have := congrArg (fun n : ℤ => (n : ZW)) hm
    push_cast at this
    exact this
  refine ⟨(q1 : ZW) * t - f * (m : ZW) * g, ?_⟩
  calc g = (q1 : ZW) * ((y : ZW) * g) - ((q1 : ZW) * (y : ZW) - 1) * g := by ring
    _ = (q1 : ZW) * (κ * t) - (κ * f) * (m : ZW) * g := by rw [ht, hm', hκf]
    _ = κ * ((q1 : ZW) * t - f * (m : ZW) * g) := by ring

/-- **The glue at two places**: for coprime boxes with `κ₁ = 1` or `κ₂ = 1`,
`(q₁q₂, κ₁κ₂, f₁f₂, λ₁λ₂, W₁ λ₁(f₂) · W₂ λ₂(f₁))` is a box datum. -/
def BoxD.glue2 (A B : BoxD) (hc : Cop A.q B.q) (hκ : A.κ = 1 ∨ B.κ = 1) : BoxD where
  q := A.q * B.q
  κ := A.κ * B.κ
  f := A.f * B.f
  lam z := A.lam z * B.lam z
  W := (A.W * A.lam B.f) * (B.W * B.lam A.f)
  hq := Nat.mul_pos A.hq B.hq
  hκf := by
    rw [show A.κ * B.κ * (A.f * B.f) = (A.κ * A.f) * (B.κ * B.f) by ring, A.hκf, B.hκf]; push_cast; ring
  cong z z' h := by
    obtain ⟨w, hw⟩ := h
    rw [A.cong z z' ⟨(B.q : ZW) * w, by rw [hw]; push_cast; ring⟩,
      B.cong z z' ⟨(A.q : ZW) * w, by rw [hw]; push_cast; ring⟩]
  mul z w := by rw [A.mul, B.mul]; ring
  one := by rw [A.one, B.one, _root_.mul_one]
  unit z := uz_mul (A.unit z) (B.unit z)
  onK g := by
    obtain ⟨x, y, hx, hy⟩ := hc
    have hcrt := crt_dftW A.hq B.hq hx hy A.cong B.cong (A.κ * B.κ * g)
    have eA := A.onK ((x : ZW) * B.κ * g)
    have eB := B.onK ((y : ZW) * A.κ * g)
    rw [show A.κ * ((x : ZW) * B.κ * g) = (x : ZW) * (A.κ * B.κ * g) by ring, A.cross_term B.hκf hx g] at eA
    rw [show B.κ * ((y : ZW) * A.κ * g) = (y : ZW) * (A.κ * B.κ * g) by ring, B.cross_term A.hκf hy g] at eB
    refine eqv_trans hcrt (eqv_trans (mul_respects eA eB) (eqv_trans (mul4 _ _ _ _) ?_))
    refine mul_respects (by rw [nW_mul]; exact eqv_symm (ofZ_mul _ _)) ?_
    refine eqv_trans (eqv_symm (ofW_mul _ _)) (ofW_eq ?_)
    rw [cjW_mul]; ring
  offK g hg := by
    obtain ⟨x, y, hx, hy⟩ := hc
    refine eqv_trans (crt_dftW A.hq B.hq hx hy A.cong B.cong g) ?_
    rcases hκ with h1 | h1
    · have hB : ¬ KDv B.κ ((y : ZW) * g) := fun h => hg (by
        obtain ⟨t, ht⟩ := kdv_unit B.hκf hy h
        exact ⟨t, by rw [ht, h1, _root_.one_mul]⟩)
      exact eqv_trans (mul_respects (eqv_refl _) (B.offK _ hB)) (mul_zero_eqv _)
    · have hA : ¬ KDv A.κ ((x : ZW) * g) := fun h => hg (by
        obtain ⟨t, ht⟩ := kdv_unit A.hκf hx h
        exact ⟨t, by rw [ht, h1, _root_.mul_one]⟩)
      exact eqv_trans (mul_respects (A.offK _ hA) (eqv_refl _)) (zero_mul_eqv _)

/-- The trivial box `(1, 1, 1, 1, 1)`. -/
def unitBox : BoxD where
  q := 1
  κ := 1
  f := 1
  lam _ := 1
  W := 1
  hq := Nat.one_pos
  hκf := by push_cast; ring
  cong _ _ _ := rfl
  mul _ _ := (_root_.mul_one 1).symm
  one := rfl
  unit _ := Or.inr ⟨0, by decide, rfl⟩
  onK g := by
    unfold dftW bsumW QG.bsum
    show Eqv (ofR (R.ofQ 0) + (ofR (R.ofQ 0) + ofW 1 * phW 0 (⟨((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)⟩ * (1 * g))))
      (ofZ (nW 1) * ofW (cjW 1 * 1))
    rw [show nW 1 = 1 by decide, show cjW 1 * 1 = 1 by decide]
    refine eqv_trans (add_respects (eqv_refl _) (add_respects (eqv_refl _)
      (mul_respects ofW_one (eQ_oneK _)))) ?_
    refine eqv_trans ?_ (eqv_symm (mul_respects ofZ_one ofW_one))
    exact CE.eqv [] (e1 := .add (.const 0) (.add (.const 0) (.mul (.const 1) (.const 1))))
      (e2 := .mul (.const 1) (.const 1)) (fun v => by cering2) (fun v => by cering2)
  offK g hg := absurd (kdv_one g) hg

/-- **A box datum from a `LocW` character** (`κ = 1`, `f = q`) and its value `L(1) = τ`. -/
def BoxD.ofLoc {q : ℕ} (hq : 0 < q) {lam : ZW → ZW} (H : LocW q lam) (τ : ZW)
    (hτ : Eqv (dftW (q - 1) lam 1) (ofW τ)) : BoxD where
  q := q
  κ := 1
  f := q
  lam := lam
  W := τ
  hq := hq
  hκf := _root_.one_mul _
  cong := H.cong
  mul := H.mul
  one := H.one
  unit := H.unit
  onK g := by
    obtain ⟨P, rfl⟩ : ∃ P, q = P + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hτ ⊢
    rw [_root_.one_mul, show nW 1 = 1 by decide]
    refine eqv_trans (dftW_eq H g) (eqv_trans (mul_respects (eqv_refl _) hτ) ?_)
    refine eqv_trans (eqv_symm (ofW_mul _ _)) ?_
    refine eqv_trans ?_ (mul_respects (eqv_symm ofZ_one) (eqv_refl _))
    exact CE.eqv [ofW (cjW (lam g) * τ)] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
      (fun v => by cering2) (fun v => by cering2)
  offK g hg := absurd (kdv_one g) hg

/-! ## 4. The glue over a list of places -/

def qProd : List BoxD → ℕ
  | [] => 1
  | A :: Ls => A.q * qProd Ls

def κProd : List BoxD → ZW
  | [] => 1
  | A :: Ls => A.κ * κProd Ls

def fProd : List BoxD → ZW
  | [] => 1
  | A :: Ls => A.f * fProd Ls

def lamProd : List BoxD → ZW → ZW
  | [], _ => 1
  | A :: Ls, z => A.lam z * lamProd Ls z

/-- **`W = ∏_ℓ τ_ℓ λ_ℓ(f/f_ℓ)`**, recursively: `W(A :: L) = (τ_A λ_A(f_L)) (W_L λ_L(f_A))`. -/
def WProd : List BoxD → ZW
  | [] => 1
  | A :: Ls => (A.W * A.lam (fProd Ls)) * (WProd Ls * lamProd Ls A.f)

/-- The coprimality chain: each place is coprime to the rest, and at most one place has `κ ≠ 1`. -/
def GlC : List BoxD → Prop
  | [] => True
  | A :: Ls => GlC Ls ∧ Cop A.q (qProd Ls) ∧ (A.κ = 1 ∨ κProd Ls = 1)

/-- The glued box datum. -/
def glS : (Ls : List BoxD) → GlC Ls → {B : BoxD // B.q = qProd Ls ∧ B.κ = κProd Ls ∧ B.f = fProd Ls ∧
    B.lam = lamProd Ls ∧ B.W = WProd Ls}
  | [], _ => ⟨unitBox, rfl, rfl, rfl, funext fun _ => rfl, rfl⟩
  | A :: Ls, h =>
    ⟨BoxD.glue2 A (glS Ls h.1).1 (by rw [(glS Ls h.1).2.1]; exact h.2.1)
        (by rw [(glS Ls h.1).2.2.1]; exact h.2.2),
      by show A.q * (glS Ls h.1).1.q = A.q * qProd Ls; rw [(glS Ls h.1).2.1],
      by show A.κ * (glS Ls h.1).1.κ = A.κ * κProd Ls; rw [(glS Ls h.1).2.2.1],
      by show A.f * (glS Ls h.1).1.f = A.f * fProd Ls; rw [(glS Ls h.1).2.2.2.1],
      funext fun z => by
        show A.lam z * (glS Ls h.1).1.lam z = A.lam z * lamProd Ls z; rw [(glS Ls h.1).2.2.2.2.1],
      by
        show (A.W * A.lam (glS Ls h.1).1.f) * ((glS Ls h.1).1.W * (glS Ls h.1).1.lam A.f) =
          (A.W * A.lam (fProd Ls)) * (WProd Ls * lamProd Ls A.f)
        rw [(glS Ls h.1).2.2.2.1, (glS Ls h.1).2.2.2.2.1, (glS Ls h.1).2.2.2.2.2]⟩

/-- **Glue**: the global box identity from the local ones,
`L_Q(∏ λ_ℓ, κγ) = N(κ) conj λ(γ) · ∏_ℓ τ_ℓ λ_ℓ(f/f_ℓ)` and `L_Q = 0` off `κO`. -/
theorem glue (Ls : List BoxD) (h : GlC Ls) :
    (∀ g, Eqv (dftW (qProd Ls - 1) (lamProd Ls) (κProd Ls * g))
      (ofZ (nW (κProd Ls)) * ofW (cjW (lamProd Ls g) * WProd Ls))) ∧
    (∀ g, ¬ KDv (κProd Ls) g → Eqv (dftW (qProd Ls - 1) (lamProd Ls) g) (ofR (R.ofQ 0))) := by
  obtain ⟨B, hq, hκ, -, hl, hW⟩ := glS Ls h
  rw [← hq, ← hκ, ← hl, ← hW]
  exact ⟨B.onK, B.offK⟩

/-! ## 5. The self-dual package -/

/-- **The self-dual package** consumed by the theta adapter (`BSDAdelFE3`): the global box identity with
`W = ε f̄`, `λ` periodic mod `f`, `λ(uγ) = ū λ(γ)`, `λ(γ̄) = conj λ(γ)`, and `κ ∈ {1, √−3}`. -/
structure SelfDual (Q : ℕ) (κ f : ZW) (ε : ℤ) (lam : ZW → ZW) : Prop where
  hQ : 0 < Q
  hκf : κ * f = (Q : ZW)
  κc : κ = 1 ∨ κ = kapW
  per : ∀ z t : ZW, lam (z + f * t) = lam z
  unit : ∀ z : ZW, UZ (lam z)
  onK : ∀ g : ZW, Eqv (dftW (Q - 1) lam (κ * g)) (ofZ (nW κ) * ofW (cjW (lam g) * ((ε : ZW) * cjW f)))
  offK : ∀ g : ZW, ¬ KDv κ g → Eqv (dftW (Q - 1) lam g) (ofR (R.ofQ 0))
  uEq : ∀ j z, j < 6 → lam (uW j * z) = cjW (uW j) * lam z
  cEq : ∀ z, lam (cjW z) = cjW (lam z)

/-- **`SelfDual` from a (glued) box datum** with `W = ε f̄`. -/
theorem selfDual_of_box (B : BoxD) {ε : ℤ} (hW : B.W = (ε : ZW) * cjW B.f) (hκ : B.κ = 1 ∨ B.κ = kapW)
    (hper : ∀ z t : ZW, B.lam (z + B.f * t) = B.lam z)
    (huE : ∀ j z, j < 6 → B.lam (uW j * z) = cjW (uW j) * B.lam z)
    (hcE : ∀ z, B.lam (cjW z) = cjW (B.lam z)) : SelfDual B.q B.κ B.f ε B.lam where
  hQ := B.hq
  hκf := B.hκf
  κc := hκ
  per := hper
  unit := B.unit
  onK g := by rw [← hW]; exact B.onK g
  offK := B.offK
  uEq := huE
  cEq := hcE

/-- For `κ = 1` the periodicity mod `f = q` is the box periodicity. -/
theorem selfDual_of_box1 (B : BoxD) {ε : ℤ} (hW : B.W = (ε : ZW) * cjW B.f) (hκ : B.κ = 1)
    (huE : ∀ j z, j < 6 → B.lam (uW j * z) = cjW (uW j) * B.lam z)
    (hcE : ∀ z, B.lam (cjW z) = cjW (B.lam z)) : SelfDual B.q B.κ B.f ε B.lam :=
  selfDual_of_box B hW (Or.inl hκ) (fun z t => by
    have hf : B.f = (B.q : ZW) := by have := B.hκf; rwa [hκ, _root_.one_mul] at this
    exact B.cong _ _ ⟨t, by rw [hf]; push_cast; ring⟩) huE hcE

/-- `SelfDual` only depends on the values of `λ`. -/
theorem SelfDual.congr {Q : ℕ} {κ f : ZW} {ε : ℤ} {lam lam' : ZW → ZW} (h : SelfDual Q κ f ε lam)
    (e : ∀ z, lam z = lam' z) : SelfDual Q κ f ε lam' := by
  have e' : lam = lam' := funext e
  subst e'
  exact h

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.crt_dftW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.crt_dftW

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.glue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.glue

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.selfDual_of_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.selfDual_of_box
