import TDLean.Millennium.BSDp1SmallS
import Mathlib.Tactic.LinearCombination

/-!
# A fast kernel evaluator for Birch's sum `S_p` (choice-free)

`K41.S p = Σ_{a=1}^{p−1} (a/p) κ(4a/p)` (`BSD41Kappa`) costs about `8 ms` of kernel time per term
at `p ≈ 5000`. Profiling (scratch `decide +kernel` runs, `set_option profiler true`) showed that the
cost is not the depth of the cusp recursion (at most 15 steps for `p < 20000`) but the overhead of
each step: `Int` arithmetic (every `Int.add`/`Int.mul`/`Int.ediv` on literals is a `match` on
`Int.ofNat`/`Int.negSucc` before reaching the GMP-accelerated `Nat` operations), `ipow` and `gmul`
on `ℤ[i]` pairs, `Option.map` closures, `Decidable` instances behind every `if`, `HAdd`/`HMul`
instance unfolding, and the `brecOn` encoding of structural recursion.

This file replaces all of it by a recursion on `Nat` only, written with `Nat.rec`/`Bool.rec` and the
raw kernel-accelerated operations `Nat.add/sub/mul/div/mod/pow/beq/blt`, and evaluates `κ` not in
`ℤ[i]` but in `ℤ/M` via the ring map `h : ℤ[i] → ℤ/M`, `i ↦ R`, where `R = 2³²`, `M = R² + 1`:

* the nearest-integer step `k = ⌊(2p + q)/(2q)⌋`, `r = p − kq` is done on `Nat`, the argument
  `−q/(2r)` is shifted by a multiple of `4` to be nonnegative (`κ(x + 4) = κ(x)`);
* the affine composition `κ(x) = iᵏ(1 − κ(x'))` is accumulated as a sum of powers `R^m`, `m < 4`
  (`h(iᵏ) = Rᵏ`, `R⁴ ≡ 1`, `R² ≡ −1`), so a step costs one `Nat.pow` and one `Nat.add`;
* the Legendre factor `±1` is the initial exponent `0` or `2`;
* the sum over `a` is cut into blocks of `1000` (kernel recursion depth).

**`Cfull_cg`**: `M ∣ Cfull n − h(S n)` for `n > 0` (as integers). **`fastNe_sound`**:
`fastNe n = true → 0 < n → K41.S n ≠ (0, 0)`, where `fastNe n` tests `Cfull n % M ≠ 0`.

`Cbs_step`, `fastNe_of`: assembling kernel-checked block values (`BSDp1FastS1`–…).

The fuel of `kapR` is the same `n + 2` as in `K41.kappa`, and the evaluation runs in lockstep with
`K41.kapO` (`kapR_cg`): no termination argument is needed.

Kernel time per term: `K41.kappa` `≈ 8.4 ms` at `p = 4937` (`200` terms, one declaration);
`termR` `≈ 0.55–0.7 ms` in `1000`-term declarations at `p ≈ 20000` (the whole range
`5000 < p < 20000`, `2.56 × 10⁶` terms, builds in `BSDp1FastS1`–`BSDp1FastS14` with
`set_option Elab.async false`: about `2` minutes per file of `≈ 180000` terms). A single
declaration for all of `p = 19993` costs `1.8 ms` per term (the kernel caches grow), so
blocks pay off. The `Nat`-only skeleton without the accumulator is `≈ 0.33 ms` per term.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.ZF

open TDLean.Millennium.BSD.K41 (GI gmul ipow rnd kapO kappa leg Ssum S)
open TDLean.Millennium.BSD.ZC (gaddZ Sblk Ssum_blk)

/-! ## 1. The evaluator -/

/-- `R = 2³²`. -/
def RR : Nat := 4294967296

/-- `M = R² + 1`. -/
def MM : Nat := RR * RR + 1

/-- One step of the cusp recursion on `x = p/q`, accumulating `R^m` with `m = (e + k) mod 4`. -/
def kstep (g : Nat → Nat → Nat → Nat → Nat) (p q e acc : Nat) : Nat :=
  let k := Nat.div (Nat.add (Nat.add p p) q) (Nat.add q q)
  let kq := Nat.mul k q
  let m := Nat.mod (Nat.add e k) 4
  let acc' := Nat.add acc (Nat.pow RR m)
  Bool.rec
    (Bool.rec
      (let r := Nat.sub kq p; g q (Nat.add r r) (Nat.add m 2) acc')
      (let r := Nat.sub p kq; let w := Nat.mul 8 r
        g (Nat.sub w (Nat.mod q w)) (Nat.add r r) (Nat.add m 2) acc')
      (Nat.blt kq p))
    acc' (Nat.beq p kq)

/-- `κ(p/q)` in `ℤ/M` (`0` when the fuel runs out). -/
def kapR (f : Nat) : Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat) (fun _ _ _ _ => 0)
    (fun _ ih => kstep ih) f

/-- Exponent of the Legendre symbol: `0` for `+1`, `2` for `−1` (Euler's criterion). -/
def legE (a n : Nat) : Nat :=
  Bool.rec 2 0 (Nat.beq (Nat.mod (Nat.pow a (Nat.div (Nat.sub n 1) 2)) n) 1)

/-- `(a/n) κ(4a/n)` in `ℤ/M`. -/
def termR (a n : Nat) : Nat := kapR (n + 2) (Nat.mul 4 a) n (legE a n) 0

/-- `Σ_{a=lo+1}^{lo+m} (a/n) κ(4a/n)` in `ℤ/M`. -/
def Cblk (n lo : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add (Cblk n lo m) (termR (lo + m + 1) n)

/-- The first `j` blocks of `1000`. -/
def Cbs (n : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => Nat.add (Cbs n j) (Cblk n (1000 * j) 1000)

/-- `S_n` in `ℤ/M`. -/
def Cfull (n : Nat) : Nat :=
  Nat.add (Cbs n ((n - 1) / 1000)) (Cblk n (1000 * ((n - 1) / 1000)) ((n - 1) % 1000))

/-- The test `S_n ≢ 0` in `ℤ/M`. -/
def fastNe (n : Nat) : Bool := !(Nat.beq (Nat.mod (Cfull n) MM) 0)

/-! ## 2. Congruences modulo `M` -/

/-- `a ≡ b (mod M)`, with an explicit witness. -/
def Cg (a b : Int) : Prop := ∃ c : Int, a - b = (MM : Int) * c

theorem MM_int : (MM : Int) = (RR : Int) ^ 2 + 1 := by
  unfold MM; push_cast; ring

theorem cg_refl (a : Int) : Cg a a := ⟨0, by ring⟩

theorem cg_of_eq {a b : Int} (h : a = b) : Cg a b := ⟨0, by rw [h]; ring⟩

theorem cg_symm {a b : Int} (h : Cg a b) : Cg b a := by
  obtain ⟨c, hc⟩ := h; exact ⟨-c, by linear_combination -hc⟩

theorem cg_trans {a b c : Int} (h1 : Cg a b) (h2 : Cg b c) : Cg a c := by
  obtain ⟨u, hu⟩ := h1; obtain ⟨v, hv⟩ := h2; exact ⟨u + v, by linear_combination hu + hv⟩

theorem cg_add {a b c d : Int} (h1 : Cg a b) (h2 : Cg c d) : Cg (a + c) (b + d) := by
  obtain ⟨u, hu⟩ := h1; obtain ⟨v, hv⟩ := h2; exact ⟨u + v, by linear_combination hu + hv⟩

theorem cg_mul {a b c d : Int} (h1 : Cg a b) (h2 : Cg c d) : Cg (a * c) (b * d) := by
  obtain ⟨u, hu⟩ := h1; obtain ⟨v, hv⟩ := h2
  exact ⟨a * v + u * d, by linear_combination a * hv + d * hu⟩

theorem cg_R2 : Cg ((RR : Int) ^ 2) (-1) := ⟨1, by rw [MM_int]; ring⟩

theorem cg_R4 : Cg ((RR : Int) ^ 4) 1 := ⟨(RR : Int) ^ 2 - 1, by rw [MM_int]; ring⟩

theorem cg_R4pow (j : Nat) : Cg (((RR : Int) ^ 4) ^ j) 1 := by
  induction j with
  | zero => exact cg_of_eq (by ring)
  | succ j ih =>
    have h := cg_mul ih cg_R4
    rw [← pow_succ, Int.one_mul] at h
    exact h

/-- `R^a ≡ R^(a mod 4)`. -/
theorem cg_pow_mod (a : Nat) : Cg ((RR : Int) ^ a) ((RR : Int) ^ (a % 4)) := by
  have e : (RR : Int) ^ a = ((RR : Int) ^ 4) ^ (a / 4) * (RR : Int) ^ (a % 4) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [e]
  have h := cg_mul (cg_R4pow (a / 4)) (cg_refl ((RR : Int) ^ (a % 4)))
  rw [Int.one_mul] at h
  exact h

/-- The ring map `ℤ[i] → ℤ/M`, `i ↦ R` (as a map to `ℤ`). -/
def hG (v : GI) : Int := v.1 + v.2 * (RR : Int)

theorem cg_gmul (a b : GI) : Cg (hG (gmul a b)) (hG a * hG b) :=
  ⟨-(a.2 * b.2), by unfold hG gmul; rw [MM_int]; ring⟩

theorem ipow_shift (k t : Int) : ipow (k + 4 * t) = ipow k := by
  unfold ipow; rw [Int.add_mul_emod_self_left]

theorem toNat_mod4 (k : Nat) : ((k : Int) % 4).toNat = k % 4 := by
  rw [show ((k : Int) % 4) = ((k % 4 : Nat) : Int) from (Int.natCast_emod k 4).symm]
  exact Int.toNat_natCast _

/-- `h(iᵏ) ≡ Rᵏ`. -/
theorem cg_ipow (k : Nat) : Cg (hG (ipow (k : Int))) ((RR : Int) ^ k) := by
  refine cg_trans ?_ (cg_symm (cg_pow_mod k))
  unfold ipow
  rw [toNat_mod4]
  have hm : k % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize k % 4 = m at hm ⊢
  match m, hm with
  | 0, _ => exact cg_of_eq (by unfold hG; ring)
  | 1, _ => exact cg_of_eq (by unfold hG; ring)
  | 2, _ =>
    have h := cg_symm cg_R2
    exact cg_trans (cg_of_eq (by unfold hG; ring)) h
  | 3, _ =>
    have h := cg_mul (cg_symm cg_R2) (cg_refl (RR : Int))
    exact cg_trans (cg_of_eq (by unfold hG; ring)) (cg_trans h (cg_of_eq (by ring)))

/-- Terminal step: `R^((e+k) mod 4) ≡ R^e h(iᵏ)`. -/
theorem cg_stop (acc e k : Nat) :
    Cg ((acc : Int) + (RR : Int) ^ ((e + k) % 4)) ((acc : Int) + (RR : Int) ^ e * hG (ipow (k : Int))) := by
  refine cg_add (cg_refl _) ?_
  have h1 := cg_mul (cg_refl ((RR : Int) ^ e)) (cg_ipow k)
  rw [← pow_add] at h1
  exact cg_trans (cg_symm (cg_pow_mod (e + k))) (cg_symm h1)

/-- Recursive step: `R^m + R^(m+2) h(z) ≡ R^e h(iᵏ (1 − z))`, `m = (e + k) mod 4`. -/
theorem cg_go (acc e k : Nat) (z : GI) :
    Cg ((acc : Int) + (RR : Int) ^ ((e + k) % 4) + (RR : Int) ^ ((e + k) % 4 + 2) * hG z)
      ((acc : Int) + (RR : Int) ^ e * hG (gmul (ipow (k : Int)) (1 - z.1, -z.2))) := by
  -- right side ≡ acc + R^m (1 − h z)
  have hw : hG ((1 : Int) - z.1, -z.2) = 1 - hG z := by unfold hG; ring
  have h1 : Cg ((RR : Int) ^ e * hG (gmul (ipow (k : Int)) (1 - z.1, -z.2)))
      ((RR : Int) ^ ((e + k) % 4) * (1 - hG z)) := by
    have a := cg_mul (cg_refl ((RR : Int) ^ e)) (cg_gmul (ipow (k : Int)) ((1 : Int) - z.1, -z.2))
    have b := cg_mul (cg_mul (cg_refl ((RR : Int) ^ e)) (cg_ipow k)) (cg_refl (1 - hG z))
    rw [← pow_add] at b
    have c := cg_mul (cg_pow_mod (e + k)) (cg_refl (1 - hG z))
    refine cg_trans a (cg_trans ?_ (cg_trans b c))
    rw [hw]; exact cg_of_eq (by ring)
  have h2 : Cg ((RR : Int) ^ ((e + k) % 4 + 2) * hG z) (-((RR : Int) ^ ((e + k) % 4) * hG z)) := by
    have a := cg_mul (cg_mul (cg_refl ((RR : Int) ^ ((e + k) % 4))) cg_R2) (cg_refl (hG z))
    rw [← pow_add] at a
    exact cg_trans a (cg_of_eq (by ring))
  have h3 := cg_add (cg_refl ((acc : Int) + (RR : Int) ^ ((e + k) % 4))) h2
  refine cg_trans h3 (cg_trans (cg_of_eq (by ring : (acc : Int) + (RR : Int) ^ ((e + k) % 4) +
      -((RR : Int) ^ ((e + k) % 4) * hG z) = (acc : Int) + (RR : Int) ^ ((e + k) % 4) * (1 - hG z)))
    (cg_add (cg_refl _) (cg_symm h1)))

/-! ## 3. Lockstep with `K41.kapO` -/

/-- The value `κ(P/q)` contributes, given the accumulator: `0` when `kapO` runs out of fuel. -/
def tgt (o : Option GI) (acc e : Nat) : Int :=
  match o with
  | none => 0
  | some v => (acc : Int) + (RR : Int) ^ e * hG v

theorem kapO_succ (f : Nat) (P q : Int) : kapO (f + 1) P q =
    if P - rnd P q * q = 0 then some (ipow (rnd P q)) else
    Option.map (fun z => gmul (ipow (rnd P q)) (1 - z.1, -z.2))
      (if 0 < P - rnd P q * q then kapO f (-q) (2 * (P - rnd P q * q))
        else kapO f q (-2 * (P - rnd P q * q))) := rfl

theorem rnd_shift (p q : Nat) (t : Int) (hq : 0 < q) :
    rnd ((p : Int) + 4 * q * t) q = (((2 * p + q) / (2 * q) : Nat) : Int) + 4 * t := by
  unfold rnd
  have hc : (2 * (q : Int)) ≠ 0 := by omega
  rw [show 2 * ((p : Int) + 4 * q * t) + q = ((2 * p + q : Nat) : Int) + (4 * t) * (2 * q) by
    push_cast; ring, Int.add_mul_ediv_right _ _ hc,
    show (2 * (q : Int)) = ((2 * q : Nat) : Int) by push_cast; ring, ← Int.natCast_ediv]

theorem kstep_eq (g : Nat → Nat → Nat → Nat → Nat) (p q e acc : Nat) (h : p = (2 * p + q) / (2 * q) * q) :
    kstep g p q e acc = acc + RR ^ ((e + (2 * p + q) / (2 * q)) % 4) := by
  have e1 : Nat.div (Nat.add (Nat.add p p) q) (Nat.add q q) = (2 * p + q) / (2 * q) := by
    change (p + p + q) / (q + q) = _
    rw [show p + p + q = 2 * p + q by omega, show q + q = 2 * q by omega]
  unfold kstep
  simp only [e1]
  generalize (2 * p + q) / (2 * q) = k at h ⊢
  have hb : Nat.beq p (Nat.mul k q) = true := by
    cases hb : Nat.beq p (Nat.mul k q) with
    | true => rfl
    | false => exact absurd h (Nat.ne_of_beq_eq_false hb)
  rw [hb]
  rfl

theorem kstep_gt (g : Nat → Nat → Nat → Nat → Nat) (p q e acc : Nat)
    (h : (2 * p + q) / (2 * q) * q < p) :
    kstep g p q e acc =
      g (8 * (p - (2 * p + q) / (2 * q) * q) - q % (8 * (p - (2 * p + q) / (2 * q) * q)))
        (2 * (p - (2 * p + q) / (2 * q) * q)) ((e + (2 * p + q) / (2 * q)) % 4 + 2)
        (acc + RR ^ ((e + (2 * p + q) / (2 * q)) % 4)) := by
  have e1 : Nat.div (Nat.add (Nat.add p p) q) (Nat.add q q) = (2 * p + q) / (2 * q) := by
    change (p + p + q) / (q + q) = _
    rw [show p + p + q = 2 * p + q by omega, show q + q = 2 * q by omega]
  unfold kstep
  simp only [e1]
  generalize (2 * p + q) / (2 * q) = k at h ⊢
  have hb1 : Nat.beq p (Nat.mul k q) = false := by
    cases hb : Nat.beq p (Nat.mul k q) with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true hb) (by change p ≠ k * q; omega)
  have hb2 : Nat.blt (Nat.mul k q) p = true := Nat.blt_eq.mpr h
  rw [hb1, hb2]
  change g (8 * (p - k * q) - q % (8 * (p - k * q))) (p - k * q + (p - k * q)) _ _ = _
  rw [show p - k * q + (p - k * q) = 2 * (p - k * q) by omega]
  rfl

theorem kstep_lt (g : Nat → Nat → Nat → Nat → Nat) (p q e acc : Nat)
    (h : p < (2 * p + q) / (2 * q) * q) :
    kstep g p q e acc =
      g q (2 * ((2 * p + q) / (2 * q) * q - p)) ((e + (2 * p + q) / (2 * q)) % 4 + 2)
        (acc + RR ^ ((e + (2 * p + q) / (2 * q)) % 4)) := by
  have e1 : Nat.div (Nat.add (Nat.add p p) q) (Nat.add q q) = (2 * p + q) / (2 * q) := by
    change (p + p + q) / (q + q) = _
    rw [show p + p + q = 2 * p + q by omega, show q + q = 2 * q by omega]
  unfold kstep
  simp only [e1]
  generalize (2 * p + q) / (2 * q) = k at h ⊢
  have hb1 : Nat.beq p (Nat.mul k q) = false := by
    cases hb : Nat.beq p (Nat.mul k q) with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true hb) (by change p ≠ k * q; omega)
  have hb2 : Nat.blt (Nat.mul k q) p = false := by
    cases hb : Nat.blt (Nat.mul k q) p with
    | false => rfl
    | true => exact absurd (Nat.blt_eq.mp hb) (by change ¬ k * q < p; omega)
  rw [hb1, hb2]
  change g q (k * q - p + (k * q - p)) _ _ = _
  rw [show k * q - p + (k * q - p) = 2 * (k * q - p) by omega]
  rfl

theorem aux_ne {p kq : Nat} (h : p ≠ kq) : ¬ ((p : Int) - (kq : Int) = 0) := by omega
theorem aux_npos {p kq : Nat} (h : p < kq) : ¬ (0 < (p : Int) - (kq : Int)) := by omega
theorem aux_pos {p kq : Nat} (h : kq < p) : 0 < (p : Int) - (kq : Int) := by omega
theorem aux_e2 {p kq : Nat} (h : p < kq) : -2 * ((p : Int) - kq) = ((2 * (kq - p) : Nat) : Int) := by
  omega
theorem aux_d {p kq d : Nat} (h : p - kq = d) (h' : kq < p) : (p : Int) - kq = d := by omega
theorem aux_p2 {p kq : Nat} (h : p < kq) : 0 < 2 * (kq - p) := by omega
theorem aux_d0 {p kq d : Nat} (h : p - kq = d) (h' : kq < p) : 0 < d := by omega

/-- **Lockstep.** `kapR f p q e acc ≡ acc + R^e h(κ(P/q))` for every `P ≡ p (mod 4q)`, or `0` if
`kapO` runs out of fuel. -/
theorem kapR_cg : ∀ (f p q e acc : Nat) (t : Int), 0 < q →
    Cg (kapR f p q e acc) (tgt (kapO f ((p : Int) + 4 * q * t) q) acc e) := by
  intro f
  induction f with
  | zero => intro p q e acc t _; exact cg_refl 0
  | succ f ih =>
    intro p q e acc t hq
    have hR : kapR (f + 1) p q e acc = kstep (kapR f) p q e acc := rfl
    rw [hR, kapO_succ, rnd_shift p q t hq, ipow_shift]
    have hr : (p : Int) + 4 * q * t - ((((2 * p + q) / (2 * q) : Nat) : Int) + 4 * t) * q =
        (p : Int) - (((2 * p + q) / (2 * q) * q : Nat) : Int) := by push_cast; ring
    rw [hr]
    have kstep_eq' := kstep_eq (kapR f) p q e acc
    have kstep_gt' := kstep_gt (kapR f) p q e acc
    have kstep_lt' := kstep_lt (kapR f) p q e acc
    have cg_go' := cg_go acc e ((2 * p + q) / (2 * q))
    have cg_stop' := cg_stop acc e ((2 * p + q) / (2 * q))
    generalize (2 * p + q) / (2 * q) = k at *
    rcases Nat.lt_trichotomy p (k * q) with hlt | heq | hgt
    · -- r < 0: next argument q/(2(kq − p))
      rw [kstep_lt' hlt]
      have h0 : ¬ ((p : Int) - ((k * q : Nat) : Int) = 0) := aux_ne (Nat.ne_of_lt hlt)
      have h1 : ¬ (0 < (p : Int) - ((k * q : Nat) : Int)) := aux_npos hlt
      rw [if_neg h0, if_neg h1]
      have e2 : -2 * ((p : Int) - ((k * q : Nat) : Int)) = ((2 * (k * q - p) : Nat) : Int) := aux_e2 hlt
      have e3 : (q : Int) = (q : Int) + 4 * ((2 * (k * q - p) : Nat) : Int) * 0 := by ring
      rw [e2]
      conv => rhs; rw [e3]
      have ih' := ih q (2 * (k * q - p)) ((e + k) % 4 + 2) (acc + RR ^ ((e + k) % 4)) 0 (aux_p2 hlt)
      revert ih'
      cases kapO f ((q : Int) + 4 * ((2 * (k * q - p) : Nat) : Int) * 0)
          ((2 * (k * q - p) : Nat) : Int) with
      | none => intro ih'; exact ih'
      | some z =>
        intro ih'
        refine cg_trans ih' ?_
        change Cg (((acc + RR ^ ((e + k) % 4) : Nat) : Int) + (RR : Int) ^ ((e + k) % 4 + 2) * hG z) _
        simp only [Nat.cast_add, Nat.cast_pow]
        exact cg_go' z
    · -- r = 0
      rw [kstep_eq' heq]
      have h0 : (p : Int) - ((k * q : Nat) : Int) = 0 := by rw [← heq]; ring
      rw [if_pos h0]
      change Cg (((acc + RR ^ ((e + k) % 4) : Nat) : Int)) _
      simp only [Nat.cast_add, Nat.cast_pow]
      exact cg_stop'
    · -- r > 0: next argument −q/(2r), shifted to (8r − q mod 8r)/(2r)
      rw [kstep_gt' hgt]
      have h0 : ¬ ((p : Int) - ((k * q : Nat) : Int) = 0) := aux_ne (Nat.ne_of_gt hgt)
      have h1 : 0 < (p : Int) - ((k * q : Nat) : Int) := aux_pos hgt
      rw [if_neg h0, if_pos h1]
      generalize hd : p - k * q = d at *
      have hd' : (p : Int) - ((k * q : Nat) : Int) = (d : Int) := aux_d hd hgt
      have hd0 : 0 < d := aux_d0 hd hgt
      rw [hd']
      have hw : 0 < 8 * d := Nat.mul_pos (by decide) hd0
      have hmod : q % (8 * d) < 8 * d := Nat.mod_lt _ hw
      have hdm := Nat.div_add_mod q (8 * d)
      generalize q % (8 * d) = R0 at *
      generalize q / (8 * d) = Q0 at *
      have e2 : 2 * (d : Int) = ((2 * d : Nat) : Int) := by push_cast; ring
      have e3 : -(q : Int) = ((8 * d - R0 : Nat) : Int) + 4 * ((2 * d : Nat) : Int) * (-(1 + (Q0 : Int))) := by
        have : (q : Int) = 8 * d * Q0 + R0 := by
          have := congrArg (fun x : Nat => (x : Int)) hdm
          simp only [Nat.cast_add, Nat.cast_mul] at this
          rw [← this]; push_cast; ring
        rw [Nat.cast_sub (Nat.le_of_lt hmod)]
        push_cast
        linear_combination -this
      rw [e2, e3]
      have ih' := ih (8 * d - R0) (2 * d) ((e + k) % 4 + 2) (acc + RR ^ ((e + k) % 4))
        (-(1 + (Q0 : Int))) (Nat.mul_pos (by decide) hd0)
      revert ih'
      cases kapO f (((8 * d - R0 : Nat) : Int) + 4 * ((2 * d : Nat) : Int) * (-(1 + (Q0 : Int))))
          ((2 * d : Nat) : Int) with
      | none => intro ih'; exact ih'
      | some z =>
        intro ih'
        refine cg_trans ih' ?_
        change Cg (((acc + RR ^ ((e + k) % 4) : Nat) : Int) + (RR : Int) ^ ((e + k) % 4 + 2) * hG z) _
        simp only [Nat.cast_add, Nat.cast_pow]
        exact cg_go' z

/-! ## 4. The sum -/

theorem legE_cg (a n : Nat) (ha : a % n ≠ 0) : Cg ((RR : Int) ^ legE a n) (leg a n) := by
  unfold legE leg
  rw [if_neg ha]
  cases hb : Nat.beq (Nat.mod (Nat.pow a (Nat.div (Nat.sub n 1) 2)) n) 1 with
  | true =>
    have h : a ^ ((n - 1) / 2) % n = 1 := Nat.eq_of_beq_eq_true hb
    rw [if_pos h]
    exact cg_of_eq (by ring)
  | false =>
    have h : ¬ (a ^ ((n - 1) / 2) % n = 1) := Nat.ne_of_beq_eq_false hb
    rw [if_neg h]
    exact cg_R2

/-- One term: `termR a n ≡ h((a/n) κ(4a/n))`. -/
theorem termR_cg (a n : Nat) (hn : 0 < n) (ha : a % n ≠ 0) :
    Cg (termR a n) (hG (leg a n * (kappa a n).1, leg a n * (kappa a n).2)) := by
  have h := kapR_cg (n + 2) (4 * a) n (legE a n) 0 0 hn
  have e : ((4 * a : Nat) : Int) + 4 * (n : Int) * 0 = 4 * (a : Int) := by push_cast; ring
  rw [e] at h
  unfold termR kappa
  revert h
  cases kapO (n + 2) (4 * (a : Int)) n with
  | none =>
    intro h
    refine cg_trans h (cg_of_eq ?_)
    change (0 : Int) = hG (leg a n * (0 : Int), leg a n * (0 : Int))
    unfold hG; ring
  | some v =>
    intro h
    refine cg_trans h ?_
    change Cg (((0 : Nat) : Int) + (RR : Int) ^ legE a n * hG v)
      (hG (leg a n * v.1, leg a n * v.2))
    have h2 := cg_mul (legE_cg a n ha) (cg_refl (hG v))
    refine cg_trans (cg_trans (cg_of_eq (by ring)) h2) (cg_of_eq ?_)
    unfold hG; ring

theorem cg_gadd (x y : GI) : hG (gaddZ x y) = hG x + hG y := by
  unfold hG gaddZ; ring

theorem Cblk_cg (n lo : Nat) (hn : 0 < n) : ∀ m, lo + m < n → Cg (Cblk n lo m) (hG (Sblk n lo m))
  | 0, _ => cg_of_eq (by show (0 : Int) = hG (0, 0); unfold hG; ring)
  | m + 1, h => by
    have ih := Cblk_cg n lo hn m (by omega)
    have ht := termR_cg (lo + m + 1) n hn (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    change Cg (((Cblk n lo m + termR (lo + m + 1) n : Nat) : Int))
      (hG ((Sblk n lo m).1 + leg (lo + m + 1) n * (kappa (lo + m + 1) n).1,
        (Sblk n lo m).2 + leg (lo + m + 1) n * (kappa (lo + m + 1) n).2))
    rw [Nat.cast_add]
    refine cg_trans (cg_add ih ht) (cg_of_eq ?_)
    unfold hG; ring

theorem Cbs_cg (n : Nat) (hn : 0 < n) : ∀ j, 1000 * j < n → Cg (Cbs n j) (hG (Ssum n (1000 * j)))
  | 0, _ => cg_of_eq (by show (0 : Int) = hG (0, 0); unfold hG; ring)
  | j + 1, h => by
    have ih := Cbs_cg n hn j (by omega)
    have hb := Cblk_cg n (1000 * j) hn 1000 (by omega)
    change Cg (((Cbs n j + Cblk n (1000 * j) 1000 : Nat) : Int)) _
    rw [Nat.cast_add, show 1000 * (j + 1) = 1000 * j + 1000 by ring, Ssum_blk, cg_gadd]
    exact cg_add ih hb

/-- **`Cfull n ≡ h(S_n) (mod M)`.** -/
theorem Cfull_cg (n : Nat) (hn : 0 < n) : Cg (Cfull n) (hG (S n)) := by
  have h1 := Cbs_cg n hn ((n - 1) / 1000) (by omega)
  have h2 := Cblk_cg n (1000 * ((n - 1) / 1000)) hn ((n - 1) % 1000) (by omega)
  have e : n - 1 = 1000 * ((n - 1) / 1000) + (n - 1) % 1000 := (Nat.div_add_mod _ _).symm
  unfold Cfull S
  change Cg (((Cbs n ((n - 1) / 1000) + Cblk n (1000 * ((n - 1) / 1000)) ((n - 1) % 1000) : Nat) : Int))
    (hG (Ssum n (n - 1)))
  rw [Nat.cast_add, e, Ssum_blk, cg_gadd, ← e]
  exact cg_add h1 h2

/-- **Soundness of the fast test.** -/
theorem fastNe_sound {n : Nat} (h : fastNe n = true) (hn : 0 < n) : S n ≠ (0, 0) := by
  intro h0
  have hc := Cfull_cg n hn
  rw [h0] at hc
  obtain ⟨c, hc⟩ := hc
  have hc' : (Cfull n : Int) = (MM : Int) * c := by
    rw [← hc]; unfold hG; ring
  have hd : (MM : Int) ∣ (Cfull n : Int) := ⟨c, hc'⟩
  have hd' : MM ∣ Cfull n := Int.ofNat_dvd.mp hd
  have hm : Cfull n % MM = 0 := Nat.mod_eq_zero_of_dvd hd'
  unfold fastNe at h
  rw [show Nat.mod (Cfull n) MM = 0 from hm] at h
  exact absurd h (by decide)

/-! ## 5. Assembling block values -/

theorem Cbs_zero (n : Nat) : Cbs n 0 = 0 := rfl

theorem Cbs_step {n j a b : Nat} (h1 : Cbs n j = a) (h2 : Cblk n (1000 * j) 1000 = b) :
    Cbs n (j + 1) = a + b := by
  rw [← h1, ← h2]; rfl

/-- `fastNe n` from the block values `Cbs n J = A`, `Cblk n (1000 J) r = B`. -/
theorem fastNe_of {n J r A B : Nat} (hJ : (n - 1) / 1000 = J) (hr : (n - 1) % 1000 = r)
    (hA : Cbs n J = A) (hB : Cblk n (1000 * J) r = B) (hc : Nat.beq ((A + B) % MM) 0 = false) :
    fastNe n = true := by
  unfold fastNe Cfull
  rw [hJ, hr, hA, hB]
  change (!(Nat.beq ((A + B) % MM) 0)) = true
  rw [hc]; rfl

end TDLean.Millennium.BSD.ZF

/-- info: 'TDLean.Millennium.BSD.ZF.kapR_cg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZF.kapR_cg

/-- info: 'TDLean.Millennium.BSD.ZF.Cfull_cg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZF.Cfull_cg

/-- info: 'TDLean.Millennium.BSD.ZF.fastNe_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZF.fastNe_sound
