/-
  TDLean.Spectral.PrimitiveRoot

  ORACLE: spectral-theory/PrimitiveRoot.v

  WHAT IS PROVED. For a prime `p`, with `ψ(d) = #{a ∈ [1, p−1] : ord p a = d}` (`psi`, over
  wave 3's search-based `ZmodOrder.ord`): `ψ(d) ≤ φ(d)` for every `d` (`psi_le_phi`: if some
  `a₀` has order `d`, every unit of order `d` is `a₀^i` with `gcd(i, d) = 1`),
  `Σ_{d ∣ p−1} ψ(d) = p − 1` (`sum_psi`), and with `Σ_{d ∣ p−1} φ(d) = p − 1`
  (`Totient.totient_divisor_sum`) the squeeze gives `ψ = φ` on the divisors of `p − 1`
  (`psi_eq_phi`), so a primitive root exists: `∃ g ∈ [1, p−1], ord p g = p − 1`
  (`units_cyclic`). All 13 Rocq results are ported with their names.

  TRANSCRIPTION. Rocq's `prime (Z.of_nat p)` ↦ `p.Prime`; `seq s n` ↦ `List.range' s n`;
  `fold_right Nat.add 0 (map f l)` ↦ `(l.map f).sum`; `=?` ↦ `==`; `divisors`, `phi` are
  wave 3's `Totient.divisors`, `Totient.phi`; `pw`, `ord` are `ZmodOrder.pw`, `ZmodOrder.ord`.

  MATHLIB IDENTIFICATIONS.
  * `root_is_power` is `IsPrimitiveRoot.eq_pow_of_pow_eq_one` for `(a₀ : ZMod p)`, which is a
    primitive `ord p a₀`-th root of unity (`isPrimitiveRoot_ord`, from
    `ZmodOrder.ord_eq_orderOf` and `IsPrimitiveRoot.orderOf`).
  * `gcd_of_order` is `orderOf_pow'` (`orderOf (x^i) = orderOf x / gcd (orderOf x) i`).
  * `ord p g = p − 1 ↔ IsPrimitiveRoot (g : ZMod p) (p − 1)` (`ord_eq_iff_isPrimitiveRoot`);
    so `units_cyclic` says `ZMod p` has a primitive `(p−1)`-th root of unity, i.e. `(ZMod p)ˣ`
    is cyclic. Mathlib's independent route (`IsCyclic` of finite subgroups of a field's
    units, `IsCyclic.exists_ofOrder_eq_natCard`) gives the same theorem
    (`units_cyclic_via_mathlib`).
  * `psi_eq_phi` is the list form of mathlib's `IsCyclic.card_orderOf_eq_totient`; `phi_pos`
    is `Nat.totient_pos`; `coprimes_below_eq_phi` is the definition of `Nat.totient` over
    `[0, d)`.

  FINDINGS. All true as stated; nothing vacuous. `psi_le_phi` holds for every `d`, including
  `d ∤ p − 1` (then `ψ(d) = 0`). `gcd_1_l` is `Nat.gcd_one_left`.
  Rocq "Closed under the global context"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZmodPStar
import TDLean.Spectral.ZmodOrder
import TDLean.Spectral.PolyRootsFp
import TDLean.Spectral.Totient
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace TDLean.Spectral.PrimitiveRoot

open TDLean.Spectral.ZmodPStar (unit_not_div natCast_ne_zero)
open TDLean.Spectral.ZmodOrder
open TDLean.Spectral.PolyRootsFp (dth_roots_bound)
open TDLean.Spectral.Totient (phi divisors divisors_nodup mem_divisors phi_eq_totient
  disjoint_filter_sum filter_all totient_divisor_sum)

/-- Rocq `psi p d = #{a ∈ [1, p−1] : ord p a = d}` (definition). -/
def psi (p d : ℕ) : ℕ := ((List.range' 1 (p - 1)).filter fun a => ord p a == d).length

/-- ORACLE: spectral-theory/PrimitiveRoot.v : coprimes_below_eq_phi.
`#{i ∈ [0, d) : gcd(i, d) = 1} = φ(d)` for `d ≥ 1`. -/
theorem coprimes_below_eq_phi (d : ℕ) (hd : 1 ≤ d) :
    ((List.range' 0 d).filter fun i => Nat.gcd i d == 1).length = phi d := by
  unfold phi
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have H0 : List.range' 0 (e + 1) = 0 :: List.range' 1 e := by
    rw [List.range'_succ]
  have H1 : List.range' 1 (e + 1) = List.range' 1 e ++ [e + 1] := by
    rw [List.range'_concat]; congr 2; omega
  rw [H0, H1, List.filter_cons, List.filter_append, Nat.gcd_zero_left]
  simp only [List.filter_cons, List.filter_nil, Nat.gcd_self]
  by_cases he : e = 0
  · subst he; simp
  · have : (e + 1 == 1) = false := by simp; omega
    simp [this]

/-- ORACLE: spectral-theory/PrimitiveRoot.v : pw_unit. -/
theorem pw_unit (p a i : ℕ) (hp : p.Prime) (ha : 1 ≤ a ∧ a ≤ p - 1) :
    1 ≤ pw p a i ∧ pw p a i ≤ p - 1 := by
  have hp2 := hp.two_le
  have hnd : ¬ p ∣ a ^ i := not_div_pow p a i hp (unit_not_div p a ha.1 ha.2)
  have hlt := Nat.mod_lt (a ^ i) (show 0 < p by omega)
  have hne : a ^ i % p ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  unfold pw; omega

/-- ORACLE: spectral-theory/PrimitiveRoot.v : pw_is_root. -/
theorem pw_is_root (p a i d : ℕ) (hp : p.Prime) (ha : 1 ≤ a ∧ a ≤ p - 1)
    (hord : ord p a = d) :
    pw p (pw p a i) d = 1 := by
  rw [← pw_mul_exp, Nat.mul_comm, pw_mul_exp, ← hord, ord_period p a hp ha]
  exact pw_1 p _ hp.two_le

/-- `(a : ZMod p)` is a primitive `ord p a`-th root of unity. -/
theorem isPrimitiveRoot_ord (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a ∧ a ≤ p - 1) :
    IsPrimitiveRoot (a : ZMod p) (ord p a) := by
  rw [ord_eq_orderOf p a hp ha]; exact IsPrimitiveRoot.orderOf _

/-- `pw p a i` is the residue of `(a : ZMod p) ^ i`. -/
theorem cast_pw (p a i : ℕ) : ((pw p a i : ℕ) : ZMod p) = (a : ZMod p) ^ i := by
  simp [pw, ZMod.natCast_mod]

/-- ORACLE: spectral-theory/PrimitiveRoot.v : root_is_power.
(Through `IsPrimitiveRoot.eq_pow_of_pow_eq_one` in the field `ZMod p`.) -/
theorem root_is_power (p a0 d b : ℕ) (hp : p.Prime) (ha0 : 1 ≤ a0 ∧ a0 ≤ p - 1)
    (hord : ord p a0 = d) (hb : 1 ≤ b ∧ b ≤ p - 1) (hbroot : pw p b d = 1) :
    ∃ i, i < d ∧ pw p a0 i = b := by
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  have hd : d ≠ 0 := by have := ord_pos p a0 hp ha0; omega
  haveI : NeZero d := ⟨hd⟩
  have hprim := isPrimitiveRoot_ord p a0 hp ha0
  rw [hord] at hprim
  obtain ⟨i, hi, hpow⟩ :=
    hprim.eq_pow_of_pow_eq_one ((pw_eq_one_iff p b d hp2).mp hbroot)
  refine ⟨i, hi, ?_⟩
  rw [← cast_pw, ZMod.natCast_eq_natCast_iff'] at hpow
  rw [Nat.mod_eq_of_lt (show b < p by omega)] at hpow
  rw [← hpow]
  unfold pw; exact (Nat.mod_mod _ _).symm

/-- ORACLE: spectral-theory/PrimitiveRoot.v : gcd_of_order.
(Through `orderOf_pow'`.) -/
theorem gcd_of_order (p a0 i : ℕ) (hp : p.Prime) (ha0 : 1 ≤ a0 ∧ a0 ≤ p - 1)
    (hi : i < ord p a0) (hord : ord p (pw p a0 i) = ord p a0) :
    Nat.gcd i (ord p a0) = 1 := by
  have hpos := ord_pos p a0 hp ha0
  have hpu := pw_unit p a0 i hp ha0
  rw [ord_eq_orderOf p _ hp hpu, ord_eq_orderOf p a0 hp ha0, cast_pw] at hord
  rw [ord_eq_orderOf p a0 hp ha0] at hpos ⊢
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [pow_zero, orderOf_one] at hord; rw [← hord]; rfl
  · rw [orderOf_pow' _ hi0.ne', Nat.div_eq_self] at hord
    rcases hord with h | h
    · omega
    · rw [Nat.gcd_comm]; exact h

/-- ORACLE: spectral-theory/PrimitiveRoot.v : psi_le_phi. `ψ(d) ≤ φ(d)`, every `d`. -/
theorem psi_le_phi (p d : ℕ) (hp : p.Prime) : psi p d ≤ phi d := by
  unfold psi
  rcases hf : (List.range' 1 (p - 1)).filter (fun a => ord p a == d) with _ | ⟨a0, rest⟩
  · exact Nat.zero_le _
  have ha0 : a0 ∈ (List.range' 1 (p - 1)).filter (fun a => ord p a == d) := by
    rw [hf]; exact List.mem_cons_self
  rw [List.mem_filter, List.mem_range'_1, beq_iff_eq] at ha0
  obtain ⟨ha0s, ha0ord⟩ := ha0
  have ha0' : 1 ≤ a0 ∧ a0 ≤ p - 1 := by omega
  have hd1 : 1 ≤ d := ha0ord ▸ ord_pos p a0 hp ha0'
  rw [← hf, ← coprimes_below_eq_phi d hd1]
  refine le_trans (List.Subperm.length_le ?_) (List.length_map (f := pw p a0)).le
  apply (List.Nodup.filter _ List.nodup_range').subperm
  intro b hb
  rw [List.mem_filter, List.mem_range'_1, beq_iff_eq] at hb
  obtain ⟨hbs, hbord⟩ := hb
  have hb' : 1 ≤ b ∧ b ≤ p - 1 := by omega
  have hbroot : pw p b d = 1 := hbord ▸ ord_period p b hp hb'
  obtain ⟨i, hi, hib⟩ := root_is_power p a0 d b hp ha0' ha0ord hb' hbroot
  rw [List.mem_map]
  refine ⟨i, ?_, hib⟩
  rw [List.mem_filter, List.mem_range', beq_iff_eq]
  refine ⟨⟨i, hi, by simp⟩, ?_⟩
  rw [← ha0ord]
  exact gcd_of_order p a0 i hp ha0' (by omega) (by rw [hib, hbord, ha0ord])

/-- ORACLE: spectral-theory/PrimitiveRoot.v : ord_in_divisors. -/
theorem ord_in_divisors (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a ∧ a ≤ p - 1) :
    ord p a ∈ divisors (p - 1) := by
  rw [mem_divisors]
  exact ⟨ord_div_pm1 p a hp ha, by have := hp.two_le; omega⟩

/-- ORACLE: spectral-theory/PrimitiveRoot.v : sum_psi. `Σ_{d ∣ p−1} ψ(d) = p − 1`. -/
theorem sum_psi (p : ℕ) (hp : p.Prime) : ((divisors (p - 1)).map (psi p)).sum = p - 1 := by
  unfold psi
  rw [disjoint_filter_sum (fun a => ord p a) (divisors (p - 1)) _ (divisors_nodup _),
    filter_all, List.length_range']
  intro a ha
  rw [List.mem_range'_1] at ha
  rw [List.any_eq_true]
  exact ⟨ord p a, ord_in_divisors p a hp (by omega), beq_self_eq_true _⟩

/-- ORACLE: spectral-theory/PrimitiveRoot.v : sum_ge. -/
theorem sum_ge (f g : ℕ → ℕ) (l : List ℕ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum :=
  List.sum_le_sum (by simpa using h)

/-- ORACLE: spectral-theory/PrimitiveRoot.v : sum_eq_termwise. -/
theorem sum_eq_termwise (f g : ℕ → ℕ) (l : List ℕ) (hle : ∀ x ∈ l, f x ≤ g x)
    (hsum : (l.map f).sum = (l.map g).sum) : ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at hsum
    have hfa := hle a List.mem_cons_self
    have hrest : ∀ y ∈ l, f y ≤ g y := fun y hy => hle y (List.mem_cons_of_mem a hy)
    have hsl := sum_ge f g l hrest
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact ih hrest (by omega) x hx

/-- ORACLE: spectral-theory/PrimitiveRoot.v : gcd_1_l. -/
theorem gcd_1_l (n : ℕ) : Nat.gcd 1 n = 1 := Nat.gcd_one_left n

/-- ORACLE: spectral-theory/PrimitiveRoot.v : phi_pos. (`Nat.totient_pos`.) -/
theorem phi_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ phi n := by
  rw [phi_eq_totient]; exact Nat.totient_pos.mpr hn

/-- The squeeze: `ψ(d) = φ(d)` for every `d ∣ p − 1` (list form of mathlib's
`IsCyclic.card_orderOf_eq_totient`). -/
theorem psi_eq_phi (p : ℕ) (hp : p.Prime) : ∀ d ∈ divisors (p - 1), psi p d = phi d :=
  sum_eq_termwise _ _ _ (fun d _ => psi_le_phi p d hp)
    (by rw [sum_psi p hp, totient_divisor_sum _ (by have := hp.two_le; omega)])

/-- ORACLE: spectral-theory/PrimitiveRoot.v : units_cyclic.
A primitive root mod `p` exists: `∃ g ∈ [1, p−1], ord p g = p − 1`. -/
theorem units_cyclic (p : ℕ) (hp : p.Prime) :
    ∃ g, (1 ≤ g ∧ g ≤ p - 1) ∧ ord p g = p - 1 := by
  have hp2 := hp.two_le
  have hpm1 : p - 1 ∈ divisors (p - 1) := mem_divisors.mpr ⟨dvd_refl _, by omega⟩
  have hpsi : 1 ≤ psi p (p - 1) := by
    rw [psi_eq_phi p hp _ hpm1]; exact phi_pos _ (by omega)
  unfold psi at hpsi
  obtain ⟨g, hg⟩ := List.exists_mem_of_length_pos hpsi
  rw [List.mem_filter, List.mem_range'_1, beq_iff_eq] at hg
  exact ⟨g, by omega, hg.2⟩

/-! ## Mathlib identifications -/

/-- `ord p g = p − 1` iff `(g : ZMod p)` is a primitive `(p−1)`-th root of unity. -/
theorem ord_eq_iff_isPrimitiveRoot (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) :
    ord p g = p - 1 ↔ IsPrimitiveRoot (g : ZMod p) (p - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_eq_orderOf p g hp hg]

/-- `units_cyclic` in mathlib's language: `ZMod p` has a primitive `(p−1)`-th root of unity
which is the class of some `g ∈ [1, p−1]`. -/
theorem exists_isPrimitiveRoot (p : ℕ) (hp : p.Prime) :
    ∃ g, (1 ≤ g ∧ g ≤ p - 1) ∧ IsPrimitiveRoot (g : ZMod p) (p - 1) := by
  obtain ⟨g, hg, hord⟩ := units_cyclic p hp
  exact ⟨g, hg, (ord_eq_iff_isPrimitiveRoot p g hp hg).mp hord⟩

/-- `units_cyclic` by mathlib's independent route: `(ZMod p)ˣ` is cyclic (finite subgroup of
a field's units), so it has an element of order `|(ZMod p)ˣ| = p − 1`. -/
theorem units_cyclic_via_mathlib (p : ℕ) (hp : p.Prime) :
    ∃ g, (1 ≤ g ∧ g ≤ p - 1) ∧ ord p g = p - 1 := by
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  haveI := ZmodPStar.units_isCyclic p hp
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [ZmodPStar.card_units p hp, ← orderOf_units] at hu
  have hu0 : (u : ZMod p) ≠ 0 := u.ne_zero
  have hlt := ZMod.val_lt (u : ZMod p)
  have hv0 : (u : ZMod p).val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  have hg : 1 ≤ (u : ZMod p).val ∧ (u : ZMod p).val ≤ p - 1 := by omega
  refine ⟨(u : ZMod p).val, hg, ?_⟩
  rw [ord_eq_orderOf p _ hp hg, ZMod.natCast_zmod_val, hu]

end TDLean.Spectral.PrimitiveRoot
