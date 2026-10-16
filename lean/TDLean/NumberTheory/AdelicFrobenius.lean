/-
  TDLean.NumberTheory.AdelicFrobenius

  ORACLE: number-theory/adelic_frobenius.v  (internal title "AdelicFrobenius_NAT.v")

  What the Rocq file proves. Everything proved is the Chinese remainder theorem for
  `6 = 3·2`, at the level of naturals below 6:
  * `frob_reconstruct`: for `n < 6`, `(4·(n mod 3) + 3·(n mod 2)) mod 6 = n`;
  * `adelic_frob_injective`: `n ↦ (n mod 3, n mod 2)` is injective on `{0,…,5}`;
  * `arc_class_unique`: `arc_crt_class` is well defined (equal fields give equal values);
  * `arc_class_is_adelic_frobenius`: `crt_reconstruct ∘ adelic_frobenius_2_3` fixes every
    value of `arc_crt_class` (as these are `< 6`);
  * `adelic_product_frob_is_crt_classifier`: two definitional unfoldings, `4 + 3 = 7`, and
    `gcd 2 3 = 1`.
  No theorem of the file mentions `tower_step`, `local_gauge_field` or `local_frobenius`.
  The file contains no `Admitted` (its last line says "Zero Admitted"; the coordinator's
  brief expected one).

  mathlib identification.
  * `crt : ZMod 6 ≃+* ZMod 3 × ZMod 2` (`ZMod.chineseRemainder`);
    `adelic_frobenius_2_3_eq_crt : adelic_frobenius_2_3 n = valPair (crt n)`;
    `crt_reconstruct_eq_crt_symm : crt_reconstruct r3 r2 = (crt.symm (r3, r2)).val`.
  * `ARC_Transform ≃ ZMod 3 × ZMod 2` (`arcEquiv`), and
    `arc_crt_class = ZMod.val ∘ crt.symm ∘ arcEquiv` (`arc_crt_class_eq`), so
    `arc_crt_class` is injective (`arc_crt_class_injective`) -- the honest "unique class".

  Findings.
  * "Frobenius" is a misnomer throughout. `frob_action p n = n mod p` is reduction mod `p`,
    not `x ↦ x^p`. The actual Frobenius of `𝔽_p = ZMod p` is the identity
    (`ZMod.frobenius_zmod`), so the only true link is `frob_action_pow`:
    `(n^p) mod p = n mod p` for prime `p` (Fermat), i.e. reduction mod `p` intertwines
    `x ↦ x^p` with the identity.
  * `local_frobenius p` is `tower_step` and ignores `p` (`local_frobenius_indep`).
    `tower_step` is degenerate: because `kernel ⊆ domain` is a field of `FormalSystem`, the
    new kernel `K ∧ ¬D` is always empty (`tower_step_kernel_empty`), the new domain `D ∨ K`
    equals `D` (`tower_step_domain_iff`), and `tower_step` is idempotent
    (`tower_step_idem`). So it generates no Galois-like group: it is a projection.
  * `arc_class_unique` is the congruence of a function (well-definedness), not
    uniqueness; the injectivity is `arc_crt_class_injective`.
  * "Bezout: 4 + 3 = 7": `4, 3` are the CRT orthogonal idempotents of `ZMod 6`
    (`crt.symm (1,0) = 4`, `crt.symm (0,1) = 3`); `4 + 3 = 7 ≡ 1 (mod 6)` is
    `idempotents_sum_one`. The number 7 itself carries no meaning.
-/
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import TDLean.NumberTheory.ZModChoiceFree

namespace TDLean.NumberTheory.AdelicFrobenius

/-! ## Formal systems and the tower step -/

/-- ORACLE: adelic_frobenius.v : FormalSystem. -/
structure FormalSystem where
  domain : ℕ → Prop
  kernel : ℕ → Prop
  kernel_in_domain : ∀ p, kernel p → domain p

/-- ORACLE: adelic_frobenius.v : tower_step. -/
def tower_step (F : FormalSystem) : FormalSystem where
  domain p := F.domain p ∨ F.kernel p
  kernel p := F.kernel p ∧ ¬ F.domain p
  kernel_in_domain _ h := Or.inr h.1

/-- ORACLE: adelic_frobenius.v : local_gauge_field. -/
def local_gauge_field (p : ℕ) : FormalSystem where
  domain n := n > 0
  kernel n := n > 0 ∧ n % p = 0
  kernel_in_domain _ h := h.1

/-- ORACLE: adelic_frobenius.v : local_frobenius. Note: does not use `p`. -/
def local_frobenius (_p : ℕ) : FormalSystem → FormalSystem := tower_step

/-- ORACLE: adelic_frobenius.v : frob_action. Reduction mod `p`, not `x ↦ x^p`. -/
def frob_action (p n : ℕ) : ℕ := n % p

/-- Finding: the "local Frobenius at `p`" is the same map for every `p`. -/
theorem local_frobenius_indep (p q : ℕ) : local_frobenius p = local_frobenius q := rfl

/-- Finding: `tower_step` always has empty kernel (since `kernel ⊆ domain`). -/
theorem tower_step_kernel_empty (F : FormalSystem) (n : ℕ) : ¬ (tower_step F).kernel n :=
  fun h => h.2 (F.kernel_in_domain n h.1)

/-- Finding: `tower_step` does not change the domain. -/
theorem tower_step_domain_iff (F : FormalSystem) (n : ℕ) :
    (tower_step F).domain n ↔ F.domain n :=
  ⟨fun h => h.elim id (F.kernel_in_domain n), Or.inl⟩

theorem FormalSystem.ext' {F G : FormalSystem} (hd : ∀ n, F.domain n ↔ G.domain n)
    (hk : ∀ n, F.kernel n ↔ G.kernel n) : F = G := by
  obtain ⟨d, k, _⟩ := F
  obtain ⟨d', k', _⟩ := G
  have h1 : d = d' := funext fun n => propext (hd n)
  have h2 : k = k' := funext fun n => propext (hk n)
  subst h1 h2; rfl

/-- Finding: `tower_step` (hence every `local_frobenius p`) is idempotent: a projection
  onto systems with empty kernel, not a generator of a Galois group. -/
theorem tower_step_idem (F : FormalSystem) : tower_step (tower_step F) = tower_step F :=
  FormalSystem.ext' (fun n => tower_step_domain_iff _ n)
    (fun n => iff_of_false (tower_step_kernel_empty _ n) (tower_step_kernel_empty F n))

/-- `tower_step F` is `F` with its kernel erased. -/
theorem tower_step_eq (F : FormalSystem) :
    tower_step F = ⟨F.domain, fun _ => False, fun _ h => h.elim⟩ :=
  FormalSystem.ext' (tower_step_domain_iff F)
    (fun n => iff_of_false (tower_step_kernel_empty F n) id)

/-- The true Frobenius `x ↦ x^p` on `ZMod p` is the identity (mathlib). -/
theorem frobenius_zmod_eq_id (p : ℕ) [Fact p.Prime] :
    frobenius (ZMod p) p = RingHom.id (ZMod p) :=
  ZMod.frobenius_zmod p

/-- The only honest link between `frob_action` and Frobenius: reduction mod a prime `p`
  turns `x ↦ x^p` into the identity (Fermat's little theorem, via `ZMod.pow_card`). -/
theorem frob_action_pow (p n : ℕ) [Fact p.Prime] : frob_action p (n ^ p) = frob_action p n := by
  unfold frob_action
  rw [← ZModChoiceFree.natCast_eq_natCast_iff', Nat.cast_pow, ZMod.pow_card]

/-! ## The CRT pair and its reconstruction -/

/-- ORACLE: adelic_frobenius.v : adelic_frobenius_2_3. -/
def adelic_frobenius_2_3 (n : ℕ) : ℕ × ℕ := (n % 3, n % 2)

/-- ORACLE: adelic_frobenius.v : crt_reconstruct. -/
def crt_reconstruct (r3 r2 : ℕ) : ℕ := (4 * r3 + 3 * r2) % 6

/-- ORACLE: number-theory/adelic_frobenius.v : frob_reconstruct. CRT inversion on `{0,…,5}`;
  general form `crt_reconstruct_mod`. -/
theorem frob_reconstruct (n : ℕ) (hn : n < 6) : crt_reconstruct (n % 3) (n % 2) = n := by
  unfold crt_reconstruct; omega

/-- For all `n`, the reconstruction returns `n mod 6`. -/
theorem crt_reconstruct_mod (n : ℕ) : crt_reconstruct (n % 3) (n % 2) = n % 6 := by
  unfold crt_reconstruct; omega

/-- ORACLE: number-theory/adelic_frobenius.v : adelic_frob_injective. -/
theorem adelic_frob_injective (a b : ℕ) (ha : a < 6) (hb : b < 6)
    (h : adelic_frobenius_2_3 a = adelic_frobenius_2_3 b) : a = b := by
  simp only [adelic_frobenius_2_3, Prod.ext_iff] at h
  omega

/-! ## ARC transforms -/

/-- ORACLE: adelic_frobenius.v : ARC_Transform. -/
structure ARC_Transform where
  size_class : ℕ
  color_class : ℕ
  size_valid : size_class < 3
  color_valid : color_class < 2

/-- ORACLE: adelic_frobenius.v : arc_crt_class. -/
def arc_crt_class (T : ARC_Transform) : ℕ := crt_reconstruct T.size_class T.color_class

/-- ORACLE: number-theory/adelic_frobenius.v : arc_class_unique. This is only the
  congruence of `arc_crt_class` (well-definedness); the converse, injectivity, is
  `arc_crt_class_injective`. -/
theorem arc_class_unique (T1 T2 : ARC_Transform) (hs : T1.size_class = T2.size_class)
    (hc : T1.color_class = T2.color_class) : arc_crt_class T1 = arc_crt_class T2 := by
  simp only [arc_crt_class, hs, hc]

/-- ORACLE: number-theory/adelic_frobenius.v : arc_class_is_adelic_frobenius. Holds because
  `arc_crt_class T < 6` and `frob_reconstruct`. -/
theorem arc_class_is_adelic_frobenius (T : ARC_Transform) :
    arc_crt_class T = crt_reconstruct (adelic_frobenius_2_3 (arc_crt_class T)).1
      (adelic_frobenius_2_3 (arc_crt_class T)).2 :=
  (frob_reconstruct _ (Nat.mod_lt _ (by norm_num))).symm

/-- ORACLE: number-theory/adelic_frobenius.v : adelic_product_frob_is_crt_classifier.
  Two definitional unfoldings plus two numerical facts; nothing about Frobenius. -/
theorem adelic_product_frob_is_crt_classifier :
    (∀ T : ARC_Transform, arc_crt_class T = crt_reconstruct T.size_class T.color_class) ∧
    (∀ r3 r2, crt_reconstruct r3 r2 = (4 * r3 + 3 * r2) % 6) ∧
    4 + 3 = 7 ∧ Nat.gcd 2 3 = 1 :=
  ⟨fun _ => rfl, fun _ _ => rfl, rfl, by decide⟩

/-! ## mathlib: `ZMod.chineseRemainder` -/

/-- The CRT ring isomorphism `ℤ/6 ≃+* ℤ/3 × ℤ/2` (order as in `adelic_frobenius_2_3`). -/
def crt : ZMod 6 ≃+* ZMod 3 × ZMod 2 := ZMod.chineseRemainder (by decide : Nat.Coprime 3 2)

/-- Read a pair of residues as naturals. -/
def valPair {a b : ℕ} (x : ZMod a × ZMod b) : ℕ × ℕ := (x.1.val, x.2.val)

theorem crt_natCast (n : ℕ) : crt n = ((n : ZMod 3), (n : ZMod 2)) := by
  rw [map_natCast]; rfl

/-- `adelic_frobenius_2_3` is `ZMod.chineseRemainder` applied to `n mod 6`. -/
theorem adelic_frobenius_2_3_eq_crt (n : ℕ) :
    adelic_frobenius_2_3 n = valPair (crt (n : ZMod 6)) := by
  simp [valPair, adelic_frobenius_2_3, ZMod.val_natCast]

/-- `crt_reconstruct` is the inverse CRT map, for all `r3 r2` (not only `r3 < 3`, `r2 < 2`). -/
theorem crt_symm_natCast (r3 r2 : ℕ) :
    crt.symm ((r3 : ZMod 3), (r2 : ZMod 2)) = ((crt_reconstruct r3 r2 : ℕ) : ZMod 6) := by
  rw [RingEquiv.symm_apply_eq, crt_natCast, Prod.mk.injEq, ZModChoiceFree.natCast_eq_natCast_iff',
    ZModChoiceFree.natCast_eq_natCast_iff']
  unfold crt_reconstruct
  omega

theorem crt_reconstruct_eq_crt_symm (r3 r2 : ℕ) :
    crt_reconstruct r3 r2 = (crt.symm ((r3 : ZMod 3), (r2 : ZMod 2))).val := by
  rw [crt_symm_natCast, ZMod.val_natCast]
  unfold crt_reconstruct
  omega

/-- `4` and `3` are the CRT idempotents of `ZMod 6`: `crt.symm (1,0) = 4`, `crt.symm (0,1) = 3`,
  `4² = 4`, `3² = 3`, `4·3 = 0`, `4 + 3 = 1`. This is what "Bezout sum 4+3=7" means. -/
theorem idempotents_sum_one :
    crt.symm (1, 0) = 4 ∧ crt.symm (0, 1) = 3 ∧
    (4 : ZMod 6) * 4 = 4 ∧ (3 : ZMod 6) * 3 = 3 ∧ (4 : ZMod 6) * 3 = 0 ∧ (4 : ZMod 6) + 3 = 1 := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩
  · simpa [crt_reconstruct] using crt_symm_natCast 1 0
  · simpa [crt_reconstruct] using crt_symm_natCast 0 1

/-- An ARC transform is exactly a pair of residues in `ZMod 3 × ZMod 2`. -/
def arcEquiv : ARC_Transform ≃ ZMod 3 × ZMod 2 where
  toFun T := ((T.size_class : ZMod 3), (T.color_class : ZMod 2))
  invFun x := ⟨x.1.val, x.2.val, ZMod.val_lt _, ZMod.val_lt _⟩
  left_inv T := by
    obtain ⟨s, c, hs, hc⟩ := T
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hc]
  right_inv x := by simp

/-- `arc_crt_class` is `ZMod.val ∘ crt.symm ∘ arcEquiv`. -/
theorem arc_crt_class_eq (T : ARC_Transform) :
    arc_crt_class T = (crt.symm (arcEquiv T)).val :=
  crt_reconstruct_eq_crt_symm _ _

/-- Honest uniqueness: distinct ARC transforms get distinct classes in `{0,…,5}`. -/
theorem arc_crt_class_injective : Function.Injective arc_crt_class := by
  intro T1 T2 h
  rw [arc_crt_class_eq, arc_crt_class_eq] at h
  exact arcEquiv.injective (crt.symm.injective (ZMod.val_injective _ h))

/-- And every class in `{0,…,5}` is hit: `arc_crt_class` is a bijection onto `Fin 6`. -/
theorem arc_crt_class_surjective (n : ℕ) (hn : n < 6) : ∃ T, arc_crt_class T = n :=
  ⟨arcEquiv.symm (crt (n : ZMod 6)), by
    rw [arc_crt_class_eq, Equiv.apply_symm_apply, RingEquiv.symm_apply_apply,
      ZMod.val_natCast, Nat.mod_eq_of_lt hn]⟩

end TDLean.NumberTheory.AdelicFrobenius
