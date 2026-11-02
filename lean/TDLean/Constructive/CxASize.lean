/-
  TDLean.Constructive.CxASize -- **the size of the zeta lower bound: `A ≤ c·(T+8)^e`**.

  `Cx.PolyB f` carries, as data, constants `c, e` with `f S ≤ c·(S+2)^e` for all `S`.  It is closed under
  sums, products, constant powers and `y^{k·blen f}` (since `2^{blen n} ≤ 2n + 2`).  Every parameter of the
  budget (`CxBudgetNat`) is assembled this way, giving `A = Cx.bpA z (T+6) ≤ c·(T+8)^e`: the line bound
  `Cx.zeta_lowT` is `|ζ| ≥ T^{−c'}` in the classical form.
  * `Cx.bpA_polyB`, `Cx.zA_le`: `A ≤ c·(T+8)^e` with `c, e` the fields of `Cx.bpA_polyB z_K`.
  * `Cx.zeta_lowP`: `1/(c·(T+8)^e) ≤ (T+7)·|ζ_E|` on the well-chosen line at every height `T ≥ 5`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaT
import TDLean.Constructive.CxZetaLowMu

namespace TDLean.Constructive

open Q

namespace Cx

/-- `f S ≤ c·(S+2)^e`, with `c` and `e` as data. -/
structure PolyB (f : Nat → Nat) : Type where
  c : Nat
  e : Nat
  le : ∀ S, f S ≤ c * (S + 2) ^ e

theorem PolyB.pow_mono_e (S : Nat) {e e' : Nat} (h : e ≤ e') : (S + 2) ^ e ≤ (S + 2) ^ e' :=
  Nat.pow_le_pow_right (by omega) h

def PolyB.mono {f g : Nat → Nat} (P : PolyB g) (h : ∀ S, f S ≤ g S) : PolyB f :=
  ⟨P.c, P.e, fun S => Nat.le_trans (h S) (P.le S)⟩

def PolyB.const (k : Nat) : PolyB (fun _ => k) :=
  ⟨k, 0, fun S => by rw [Nat.pow_zero, Nat.mul_one]⟩

def PolyB.lin : PolyB (fun S => S + 2) :=
  ⟨1, 1, fun S => by rw [Nat.pow_one, Nat.one_mul]⟩

def PolyB.add {f g : Nat → Nat} (P : PolyB f) (Q : PolyB g) : PolyB (fun S => f S + g S) :=
  ⟨P.c + Q.c, P.e + Q.e, fun S => by
    have h1 := Nat.le_trans (P.le S) (Nat.mul_le_mul_left P.c (PolyB.pow_mono_e S (Nat.le_add_right P.e Q.e)))
    have h2 := Nat.le_trans (Q.le S) (Nat.mul_le_mul_left Q.c (PolyB.pow_mono_e S (Nat.le_add_left Q.e P.e)))
    rw [Nat.add_mul]; exact Nat.add_le_add h1 h2⟩

def PolyB.mul {f g : Nat → Nat} (P : PolyB f) (Q : PolyB g) : PolyB (fun S => f S * g S) :=
  ⟨P.c * Q.c, P.e + Q.e, fun S => by
    refine Nat.le_trans (Nat.mul_le_mul (P.le S) (Q.le S)) (Nat.le_of_eq ?_)
    rw [Nat.pow_add]; ring⟩

def PolyB.pow {f : Nat → Nat} (P : PolyB f) (k : Nat) : PolyB (fun S => f S ^ k) :=
  ⟨P.c ^ k, P.e * k, fun S => by
    refine Nat.le_trans (Nat.pow_le_pow_left (P.le S) k) (Nat.le_of_eq ?_)
    rw [Nat.mul_pow, Nat.pow_mul]⟩

theorem pow_blen_le (n : Nat) : 2 ^ blen n ≤ 2 * n + 2 := by
  show 2 ^ (n.log2 + 1) ≤ 2 * n + 2
  rw [Nat.pow_succ]
  by_cases h : n = 0
  · rw [h]; decide
  · have := Nat.log2_self_le h; omega

/-- `y^{k·blen n} ≤ (2n+2)^{blen(y)·k}`. -/
theorem ypow_blen (y n k : Nat) : y ^ (k * blen n) ≤ (2 * n + 2) ^ (blen y * k) := by
  rw [Nat.mul_comm k, Nat.pow_mul, Nat.pow_mul]
  refine Nat.pow_le_pow_left ?_ k
  calc y ^ blen n ≤ (2 ^ blen y) ^ blen n := Nat.pow_le_pow_left (Nat.le_of_lt (lt_blen y)) _
    _ = (2 ^ blen n) ^ blen y := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
    _ ≤ (2 * n + 2) ^ blen y := Nat.pow_le_pow_left (pow_blen_le n) _

def PolyB.blenPow {f : Nat → Nat} (y k : Nat) (P : PolyB f) : PolyB (fun S => y ^ (k * blen (f S))) :=
  ((((PolyB.const 2).mul P).add (PolyB.const 2)).pow (blen y * k)).mono fun S => ypow_blen y (f S) k

open PolyB

/-! ### The parameters, polynomially -/

def pb_S : PolyB (fun S => S) := lin.mono fun S => Nat.le_add_right S 2
def pb_S1 : PolyB (fun S => S + 1) := lin.mono fun S => Nat.add_le_add_left (by decide) S

def pb_emCB : PolyB emCB :=
  ((pb_S1.add ((pb_S.mul pb_S1).add (pb_S.mul pb_S1))).add (const 1)).mono fun _ => Nat.le_refl _

def pb_emK : PolyB (fun S => emK S 0) :=
  (((const (2 * (0 + 1) * 2)).mul ((const 5).mul (pb_emCB.mul (const (eB 1))))).mul (lin.pow 5)).mono fun _ => Nat.le_refl _

def pb_zEB : PolyB (fun S => zEB S 0 15 S) :=
  ((((pb_S1.mul ((const 2).mul (pb_S1.pow 4))).add (((const 2).mul (lin.pow 4)).mul (const (2 * (0 + 1))))).add
    ((const 2).mul (lin.pow 4))).add (pb_S.mul ((const 2).mul (lin.pow 4)))).add
      ((pb_emK.mul (const (15 + 2))).add (const 2)) |>.mono fun _ => Nat.le_refl _

def pb_X : PolyB bpX := ((pb_S1.mul pb_zEB).add (const 1)).mono fun S => by unfold bpX; exact Nat.le_refl _

def pb_Z (z : Nat) : PolyB (fun S => 8 * (2 * z + 2) * (2 * z + 2) * (bpX S * bpX S)) :=
  (const (8 * (2 * z + 2) * (2 * z + 2))).mul (pb_X.mul pb_X)

theorem pow_B (z S : Nat) {y : Nat} (hy : 1 ≤ y) :
    y ^ bpB z S ≤ y ^ (5 * blen (8 * (2 * z + 2) * (2 * z + 2) * (bpX S * bpX S))) :=
  Nat.pow_le_pow_right hy (by unfold bpB bpb; omega)

def pb_Y (z : Nat) : PolyB (fun S => 16 * ((2 * z + 2) * (2 * z + 2)) * (bpX S * bpX S) * 1200 ^ bpB z S) :=
  (((const (16 * ((2 * z + 2) * (2 * z + 2)))).mul (pb_X.mul pb_X)).mul (blenPow 1200 5 (pb_Z z))).mono fun S =>
    Nat.mul_le_mul_left _ (pow_B z S (by decide))

def pb_A0 (z : Nat) : PolyB (bpA0 z) :=
  (((((const 4).mul (blenPow 3 5 (pb_Z z))).mul (const (8 * (2 * z + 2) * (2 * z + 2)))).mul
    ((blenPow (32 * (eN1 + 1)) 5 (pb_Z z)).mul (blenPow (32 * (eN1 + 1)) 5 (pb_Z z)))).mul (const 32)).mono fun S => by
    have h32 := pow_B z S (y := 32 * (eN1 + 1)) (by omega)
    unfold bpA0
    exact Nat.mul_le_mul_right 32 (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (pow_B z S (by decide))))
      (Nat.mul_le_mul h32 h32))

def pb_EL (z : Nat) : PolyB (fun S => E1 ^ (80 * (bpL1 z S + 2))) :=
  ((blenPow E1 80 (pb_Y z)).mul (const (E1 ^ (80 * 2)))).mono fun S => Nat.le_of_eq (by
    unfold bpL1; rw [Nat.mul_add, Nat.pow_add])

def pb_C (z : Nat) : PolyB (bpC z) :=
  ((((((((pb_S1.mul pb_emK).mul (const 17)).mul (const 4)).mul (pb_A0 z)).mul (pb_EL z)).add
    (((const 4).mul (pb_A0 z)).mul (pb_EL z))).add pb_S).add (const 2)).mono fun S => by unfold bpC; exact Nat.le_refl _

/-- The exponent `80m`, linear in `blen C`. -/
theorem bpm_exp (z S : Nat) : 80 * bpm z S =
    80 * (bpa + (168 * eB (9 + 1) + 1) * 5 + 24) + 80 * ((168 * eB (9 + 1) + 1) * ((8 * E1 + 7) * 16)) * blen (bpC z S) := by
  unfold bpm bpb' bpβ; generalize E1 = E; generalize eB (9 + 1) = c; generalize blen (bpC z S) = b; ring

/-- **`A` is polynomial in the box size**, with the constants as data. -/
def bpA_polyB (z : Nat) : PolyB (bpA z) :=
  (((pb_A0 z).mul (pb_EL z)).mul ((const (E1 ^ (80 * (bpa + (168 * eB (9 + 1) + 1) * 5 + 24)))).mul
    (blenPow E1 (80 * ((168 * eB (9 + 1) + 1) * ((8 * E1 + 7) * 16))) (pb_C z)))).mono fun S => Nat.le_of_eq (by
      rw [bpA_eq, bpm_exp, Nat.pow_add])

/-- `A ≤ c·(T+8)^e` at `z = z_K`, `S = T + 6`. -/
theorem zA_le (T : Nat) : bpA (zK 7) (T + 6) ≤ (bpA_polyB (zK 7)).c * (T + 8) ^ (bpA_polyB (zK 7)).e :=
  (bpA_polyB (zK 7)).le (T + 6)

/-- **`|ζ| ≥ T^{−O(1)}` on a well-chosen line**: `Cx.zeta_lowT` with `1/A` replaced by `1/(c·(T+8)^e)`. -/
theorem zeta_lowP (T : Nat) (hT : 5 ≤ T) :
    ∃ iy, iy ≤ zKc T ∧ ∀ x : Cx, R.Eqv x.im (R.ofQ (yC y0c (2 * zKc T - 1) iy)) → R.Le (norm x) (R.ofQ q910 * R.ofQ 1) →
      R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) →
      ∀ (hS' : R.Le (norm (ctr σc (mq T) + x)) (R.ofQ (mq (T + 6))))
        (hk' : R.Le (R.ofQ (invSucc 0)) (norm (ctr σc (mq T) + x + -ofR (R.ofQ 1))))
        (hσx : R.Le (R.ofQ 1 + R.ofQ (invSucc 15)) ((ctr σc (mq T) + x).re + R.ofQ (mq 4))),
        R.Le (R.ofQ (invSucc ((bpA_polyB (zK 7)).c * (T + 8) ^ (bpA_polyB (zK 7)).e - 1))) (R.ofQ (mq (T + 6 + 1)) * norm (zetaE (bpN0 (zK 7) (T + 6))
          (ctr σc (mq T) + x) ⟨0, hk'⟩ (emtail_dbound hS' hk' (Nat.add_le_add_right (bp_hN0 (zK 7) (T + 6)) 2) hσx))) := by
  obtain ⟨iy, hiy, h⟩ := zeta_lowT T hT
  have hA : bpA (zK 7) (T + 6) - 1 ≤ (bpA_polyB (zK 7)).c * (T + 8) ^ (bpA_polyB (zK 7)).e - 1 := Nat.sub_le_sub_right (zA_le T) 1
  exact ⟨iy, hiy, fun x h1 h2 h3 hS' hk' hσx => R.le_trans (R.ofQ_le (invSucc_anti hA)) (h x h1 h2 h3 hS' hk' hσx)⟩

end Cx

end TDLean.Constructive
