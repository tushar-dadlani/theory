/-
  TDLean.Constructive.CxRHReflect -- **Reflection: every verified rectangle is a prefix of the target.**

  `Cx.Verified A N D c T` packages the output of a height verification as one proposition: a rectangle (in `w = s/2`)
  containing `[0, 1] × [−T, T]` with margin `1/4`, of semi-perimeter `≤ D`, with `|ξ| ≥ 1/(c+1)` on its edges, exactly
  `N` zeros inside (winding number `2πi·N`), and those `N` zeros listed on the line and `1/(A+1)` apart. It is the
  hypothesis list of `Cx.mod_band` (W751) with the data existentially closed; only the five numbers stay visible, and
  they determine the levels.

  * **`Cx.refl_test`**: a verified rectangle makes `rhTest n K` pass for **every** box `n ≤ 2T − 4` and every level
    `K ≥ 3·modKbox (reflKB A N D c T n) + 2`. No box is checked one by one; the prefix grows with the rectangle.
  * `Cx.refl_iff`, **`Cx.refl_prefix`**: for any numbers `(A, N, D, c, T)`, RH is the Π⁰₁ sentence
    `∀ n, rhTest n (3·modKbox (kbX n + reflKB … n) + 2) = true`, and a verified rectangle with those numbers proves
    its first `2T − 3` instances.
  * `Cx.verified308`: the rectangle of W739 is verified with `(7, 286, 404, c₃₀₈, 153)`; `Cx.refl_prefix` on it is the
    prefix `n ≤ 302` of W755.

  * `Cx.rectSys`: **verified rectangles as a certificate system** (`Cx.CertSys`, W756): a certificate is the five
    numbers with a proof of `Verified`; the check of instance `n` is the comparison `n + 4 ≤ 2T`. So
    `Cx.rectSys_rh`: verified rectangles of unbounded height give RH. The converse needs the zeros to be simple
    (a `Verified` rectangle lists its zeros `1/(A+1)` apart), and is not proved.

  The edge index `c` is never evaluated. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHMono
import TDLean.Constructive.CxRHCert

namespace TDLean.Constructive

open Q

namespace Cx

/-- **A verified rectangle** with the numbers `(A, N, D, c, T)`: the data of `Cx.mod_band`, existentially closed. -/
def Verified (A N D c T : Nat) : Prop :=
  ∃ (r : Rct) (M : Nat) (hM : r.Bd M) (x0 y0 : Q) (K B0 : Nat) (zs : Nat → ZPt r M),
    1 ≤ M ∧ (∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) ∧
    Q.Le (Q.abs x0) (mq B0) ∧ Q.Le (Q.abs y0) (mq B0) ∧
    (∀ i, i < N → Eqv (Xi (zs i).z) (ofR (R.ofQ 0))) ∧
    (∀ i, i < N → R.Eqv (zs i).z.re (R.ofQ (invSucc 3))) ∧
    (∀ i j, i < N → j < N → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z))) ∧
    BdLowF r Xi c ∧ Eqv (xiCount hM c) (c2pi * ofR (R.ofQ (mq N))) ∧
    1 ≤ D ∧ Q.Le ((r.x2 + -r.x1) + (r.y2 + -r.y1)) (mq D) ∧
    Q.Le (r.x1 + invSucc 3) 0 ∧ Q.Le (mq 3 * invSucc 3 + invSucc 3) r.x2 ∧
    Q.Le (r.y1 + invSucc 3) (-mq T) ∧ Q.Le (mq T + invSucc 3) r.y2

/-- The band index of box `n` from the numbers of a verified rectangle. -/
def reflKB (A N D c T n : Nat) : Nat := modKB (modMx A N D c n) T

/-- **The band bound of every box inside a verified rectangle.** -/
theorem refl_band {A N D c T : Nat} (V : Verified A N D c T) {m S : Nat} (hST : S + 4 ≤ 2 * T) :
    BandBound m S (reflKB A N D c T m) := by
  obtain ⟨r, M, hM, x0, y0, K, B0, zs, hM1, hin, hx0, hy0, h0s, hre0, hap, hlow, hcount, hD1, hW, hx1, hx2, hy1, hy2⟩ := V
  exact mod_band hM hM1 hin hx0 hy0 N zs h0s hre0 hap hlow hcount hD1 hW hx1 hx2 hy1 hy2 hST

/-- **Reflection**: a verified rectangle makes the test of every box `n ≤ 2T − 4` pass at every level
  `K ≥ 3·modKbox (reflKB A N D c T n) + 2`. -/
theorem refl_test {A N D c T : Nat} (V : Verified A N D c T) {n : Nat} (hn : n + 4 ≤ 2 * T) {K : Nat}
    (hK : 3 * modKbox (reflKB A N D c T n) + 2 ≤ K) : rhTest n K = true :=
  rhTest_of_band_ge (refl_band V hn) hK

/-- The searches of the boxes inside a verified rectangle halt. -/
theorem refl_halts {A N D c T : Nat} (V : Verified A N D c T) {n : Nat} (hn : n + 4 ≤ 2 * T) :
    ∃ k, rhTest n k = true := ⟨_, refl_test V hn (Nat.le_refl _)⟩

/-- The modulus attached to the numbers `(A, N, D, c, T)`: `kbX n` plus the band index. -/
def reflY (A N D c T n : Nat) : Nat := kbX n + reflKB A N D c T n

/-- **RH as the Π⁰₁ sentence with the modulus `reflY`**, for any numbers. -/
theorem refl_iff (A N D c T : Nat) :
    RiemannHypothesis ↔ ∀ n, rhTest n (3 * modKbox (reflY A N D c T n) + 2) = true :=
  pi01_of_bands (reflY A N D c T) (fun hRH n => mono_band (band_of_rh hRH n) (Nat.le_add_right _ _))

/-- **A verified rectangle proves the first `2T − 3` instances of its Π⁰₁ sentence.** -/
theorem refl_prefix {A N D c T : Nat} (V : Verified A N D c T) :
    ∀ n, n + 4 ≤ 2 * T → rhTest n (3 * modKbox (reflY A N D c T n) + 2) = true :=
  fun _ hn => loc_modulus_gen (mono_band (refl_band V hn) (Nat.le_add_left _ _))

/-- A verified rectangle is one for every smaller height. -/
theorem verified_mono {A N D c T T' : Nat} (V : Verified A N D c T) (h : T' ≤ T) : Verified A N D c T' := by
  obtain ⟨r, M, hM, x0, y0, K, B0, zs, hM1, hin, hx0, hy0, h0s, hre0, hap, hlow, hcount, hD1, hW, hx1, hx2, hy1, hy2⟩ := V
  have hq : Q.Le (mq T') (mq T) := ofInt_le (Int.ofNat_le.mpr h)
  exact ⟨r, M, hM, x0, y0, K, B0, zs, hM1, hin, hx0, hy0, h0s, hre0, hap, hlow, hcount, hD1, hW, hx1, hx2,
    Q.le_trans hy1 (Q.neg_le_neg' hq), Q.le_trans (Q.add_le_add hq (Q.le_refl _)) hy2⟩

/-- **The rectangle of W739 is verified**, for any edge index with the edge bound and the count. -/
theorem verified308_gen {c : Nat} (hlow : BdLowF rW308 Xi c)
    (hcount : Eqv (xiCount rW308_bd c) (c2pi * ofR (R.ofQ (mq 286)))) : Verified 7 286 404 c 153 := by
  obtain ⟨Ls⟩ := lzsW3
  exact ⟨rW308, 173, rW308_bd, invSucc 3, 0, 806, 1, zsW3 Ls, by decide, hinW3, by decide, by decide, h0sW3 Ls,
    fun i hi => by rw [reW3 Ls hi]; exact R.eqv_refl _, hapW3 Ls, hlow, hcount, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- **The rectangle of W739 is verified.** -/
theorem verified308 : Verified 7 286 404 (cXW 0 (4 ^ 48 - 1) (GLA (173 + 173)) 3) 153 :=
  verified308_gen lowW308 count_exact_W308

/-- The prefix `n ≤ 302` by reflection. -/
theorem refl_prefix308 :
    ∀ n, n ≤ 302 → rhTest n (3 * modKbox (reflY 7 286 404 (cXW 0 (4 ^ 48 - 1) (GLA (173 + 173)) 3) 153 n) + 2) = true :=
  fun n hn => refl_prefix verified308 n (by omega)

/-! ## Verified rectangles as certificates -/

/-- A certificate: five numbers and a verified rectangle with them. -/
structure RectCert where
  A : Nat
  N : Nat
  D : Nat
  c : Nat
  T : Nat
  ver : Verified A N D c T

/-- The check of instance `n` against a rectangle: `n + 4 ≤ 2T`. -/
def rectChk (n : Nat) (C : RectCert) : Bool := Nat.ble (n + 4) (2 * C.T)

/-- The level a rectangle certifies for instance `n`. -/
def rectLvl (n : Nat) (C : RectCert) : Nat := 3 * modKbox (reflKB C.A C.N C.D C.c C.T n) + 2

theorem rect_sound (n : Nat) (C : RectCert) (h : rectChk n C = true) : rhTest n (rectLvl n C) = true :=
  refl_test C.ver (Nat.le_of_ble_eq_true h) (Nat.le_refl _)

/-- **Verified rectangles as a certificate system.** -/
def rectSys : CertSys := CertSys.mk RectCert rectChk rectLvl rect_sound

theorem rectSys_passes {A N D c T : Nat} (V : Verified A N D c T) {n : Nat} (hn : n + 4 ≤ 2 * T) : rectSys.Passes n :=
  Exists.intro (p := fun C => rectSys.chk n C = true) (RectCert.mk A N D c T V)
    ((CertSys.mk_chk RectCert rectChk rectLvl rect_sound n _).trans (Nat.ble_eq_true_of_le hn))

/-- **Verified rectangles of unbounded height give RH.** -/
theorem rectSys_rh (h : ∀ n, ∃ A N D c T, n + 4 ≤ 2 * T ∧ Verified A N D c T) : RiemannHypothesis :=
  rectSys.rh fun n => by
    obtain ⟨A, N, D, c, T, hn, V⟩ := h n
    exact rectSys_passes V hn

/-- The rectangle of W739 certifies the instances `n ≤ 302`. -/
theorem rectSys_prefix : ∀ n, n ≤ 302 → rectSys.Passes n :=
  fun _ hn => rectSys_passes verified308 (by omega)

end Cx

end TDLean.Constructive
