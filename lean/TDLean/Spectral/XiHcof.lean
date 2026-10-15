/-
  TDLean.Spectral.XiHcof

  ORACLE: spectral-theory/XiHcof.v

  WHAT THE ROCQ FILE PROVES. `ZeroEnumG ρ Gseq` is `ZeroEnum ρ` with the cofactors packaged as
  a family: `ξ = prodfac (takeN ρ N) · Gseq N` with `Gseq N` entire for every `N`, and for each
  `R > 0` all `Gseq N` with `N ≥ N0` are zero-free on `‖z‖ < R`. With the entire cofactor
  `Hcof ρ Gseq N z = [∏_{k ≤ N} (−ρₖ)] · e^{−z Σ_{k ≤ N} ρₖ⁻¹} · Gseq (N+1) z`:
  * `CUn_cv_ext`; `ZeroEnumG_ZeroEnum` (the packaged form implies `ZeroEnum`);
  * `Hcof_id`: `ξ z = Hcof N z · ∏_{k ≤ N} Efac z ρₖ`; `Hcof_holo`, `Hcof_ptcont` (entire);
  * `Hcof_ne0`: for each `R > 0`, eventually `Hcof N` has no zero in `‖z‖ < R`;
  * `Hcof_eq_Hseq`: off the zeros of the partial product, `Hcof N = XiProdLimit.Hseq N`;
  * `Hcof_cv_off`: for `z` off the `ρₙ` (and `‖ρₙ‖ ≥ 1`), `Hcof N z → ξ z · P⁻¹`.
  All 8 results and the definitions `ZeroEnumG`, `Hcof` are ported with their names.

  BEYOND ROCQ.
  * `zeroEnumG_of_zeroEnum`, `zeroEnumG_exists`: the packaged hypothesis is CONSISTENT. Every
    `ZeroEnum ρ` admits a family `Gseq` with `ZeroEnumG ρ Gseq`; clause 4 holds because every
    choice of `Gseq N` is forced (the complement of a finite set is dense), so
    `Gseq N₁ = prodfac (ρ_{N₁}, …, ρ_{N−1}) · Gseq N` and a zero of `Gseq N` in the disc would
    be a zero of `Gseq N₁`.
  * `Hcof_eq_tail`: `Hcof N z = H z · hadProd (rsh ρ N) z` for EVERY `z` (zeros included), for
    any entire `H` with `ξ = hadProd ρ · H`; in particular `Hcof` does not depend on `Gseq`.
  * `Hcof_tendsto`: the item the Rocq header leaves open ("convergence of `Hcof` ACROSS the
    zeros") is proved: there are `A B` with `ξ = e^{A+Bz} hadProd ρ` and
    `Hcof N z → e^{A+Bz}` for every `z ∈ ℂ` — an entire zero-free limit (Hadamard's cofactor,
    `XiProdFactor.xi_hadamard`). The tail factor `hadProd (rsh ρ N) z → 1` is
    `tail_hadProd_tendsto_one` (from `XiTailProd.tail_prod_near1`).

  FINDINGS. All true as stated; none vacuous (`zeroEnumG_exists`). The extra hypothesis
  `‖ρₙ‖ ≥ 1` of `Hcof_cv_off` holds for every `ZeroEnum` (`XiHadamardProd.zeroEnum_hadSeq`).
  The Rocq header's claim that `ZeroEnumG` "asks for nothing false" is confirmed by
  `zeroEnumG_of_zeroEnum` (via `Classical.choice`, which the Rocq file avoids by hypothesis).
  Nothing about where the zeros lie. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiProdLimit
import TDLean.Spectral.XiTailProd

namespace TDLean.Spectral.XiHcof

open Finset Filter Topology
open TDLean.Spectral.CInfProd (Pprod)
open TDLean.Spectral.XiZeroEnum (ZeroEnum takeN)
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.CZeroListFactor (ptcont ptcont_iff disk_holo)
open TDLean.Spectral.XiHadamardProd (Efac hadProd HadSeq zeroEnum_hadSeq)
open TDLean.Spectral.XiProdFactor (Wlist Slist prodfac_Wlist Wlist_takeN)
open TDLean.Spectral.XiProdLimit (Hseq)
open TDLean.Spectral.XiTailProd (rsh)

/-- ORACLE: spectral-theory/XiHcof.v : CUn_cv_ext. -/
theorem CUn_cv_ext (u v : ℕ → ℂ) (l : ℂ) (heq : ∀ n, u n = v n)
    (hcv : Tendsto u atTop (𝓝 l)) : Tendsto v atTop (𝓝 l) :=
  hcv.congr heq

/-! ## A. The enumeration, with its cofactors packaged -/

/-- ORACLE (definition): spectral-theory/XiHcof.v : ZeroEnumG.
`ZeroEnum` with the per-`N` cofactors given as a family `Gseq`, eventually zero-free on
every disc. -/
def ZeroEnumG (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ) : Prop :=
  (∀ n, rho n ≠ 0) ∧
  (∀ B : ℝ, ∃ N, ∀ n, N ≤ n → B ≤ ‖rho n‖) ∧
  (∀ N, (∀ z, XiC z = prodfac (takeN rho N) z * Gseq N z) ∧ ptcont (Gseq N) ∧
    ∀ R2, disk_holo (Gseq N) R2) ∧
  (∀ R : ℝ, 0 < R → ∃ N0, ∀ N, N0 ≤ N → ∀ z, ‖z‖ < R → Gseq N z ≠ 0)

/-- ORACLE: spectral-theory/XiHcof.v : ZeroEnumG_ZeroEnum. -/
theorem ZeroEnumG_ZeroEnum (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ) (h : ZeroEnumG rho Gseq) :
    ZeroEnum rho := by
  obtain ⟨hne, hesc, hpre, hfree⟩ := h
  refine ⟨hne, hesc, fun N => ⟨Gseq N, hpre N⟩, fun R hR => ?_⟩
  obtain ⟨N0, hN0⟩ := hfree R hR
  obtain ⟨hid, hptc, hhol⟩ := hpre N0
  exact ⟨N0, Gseq N0, hid, hptc, hhol, hN0 N0 le_rfl⟩

/-- An entire-on-every-disc function is `Differentiable`. -/
theorem differentiable_of_disk_holo {G : ℂ → ℂ} (h : ∀ R2, disk_holo G R2) :
    Differentiable ℂ G := fun z =>
  (h (‖z‖ + 1) z (by linarith)).choose_spec.differentiableAt

/-! ## B. The entire cofactor -/

/-- ORACLE (definition): spectral-theory/XiHcof.v : Hcof.
`[∏_{k ≤ N} (−ρₖ)] · e^{−z Σ_{k ≤ N} ρₖ⁻¹} · Gseq (N+1) z`. -/
noncomputable def Hcof (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  prodfac (takeN rho (N + 1)) 0 * Complex.exp (-(z * Slist (takeN rho (N + 1)))) *
    Gseq (N + 1) z

theorem takeN_ne0 {rho : ℕ → ℂ} (hne : ∀ n, rho n ≠ 0) (N : ℕ) :
    ∀ r ∈ takeN rho N, r ≠ 0 := fun r hr => by
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 hr; exact hne n

/-- ORACLE: spectral-theory/XiHcof.v : Hcof_id. `ξ z = Hcof N z · ∏_{k ≤ N} Efac z ρₖ`. -/
theorem Hcof_id (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ) (h : ZeroEnumG rho Gseq) (N : ℕ) (z : ℂ) :
    XiC z = Hcof rho Gseq N z * Pprod (fun k => Efac z (rho k)) N := by
  rw [(h.2.2.1 (N + 1)).1 z, prodfac_Wlist _ z (takeN_ne0 h.1 _), Wlist_takeN, Hcof]
  ring

/-- `Hcof N` is entire (mathlib's `Differentiable`). -/
theorem Hcof_differentiable (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ) (h : ZeroEnumG rho Gseq)
    (N : ℕ) : Differentiable ℂ (Hcof rho Gseq N) := by
  have hG := differentiable_of_disk_holo (h.2.2.1 (N + 1)).2.2
  unfold Hcof
  fun_prop

/-- ORACLE: spectral-theory/XiHcof.v : Hcof_holo. -/
theorem Hcof_holo (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ) (h : ZeroEnumG rho Gseq) (N : ℕ)
    (z : ℂ) : ∃ d, HasDerivAt (Hcof rho Gseq N) d z :=
  ⟨_, (Hcof_differentiable rho Gseq h N z).hasDerivAt⟩

/-- ORACLE: spectral-theory/XiHcof.v : Hcof_ptcont. -/
theorem Hcof_ptcont (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ) (h : ZeroEnumG rho Gseq) (N : ℕ) :
    ptcont (Hcof rho Gseq N) :=
  (ptcont_iff _).2 (Hcof_differentiable rho Gseq h N).continuous

/-! ## C. Eventually zero-free on every disc -/

/-- ORACLE: spectral-theory/XiHcof.v : Hcof_ne0. -/
theorem Hcof_ne0 (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ) (h : ZeroEnumG rho Gseq) (R : ℝ)
    (hR : 0 < R) : ∃ N0, ∀ N, N0 ≤ N → ∀ z, ‖z‖ < R → Hcof rho Gseq N z ≠ 0 := by
  obtain ⟨N0, hN0⟩ := h.2.2.2 R hR
  refine ⟨N0, fun N hN z hz => ?_⟩
  unfold Hcof
  refine mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) (hN0 _ (by omega) z hz)
  intro h0
  exact takeN_ne0 h.1 _ 0 ((CZeroFree.prodfac_eq_zero_iff _ 0).1 h0) rfl

/-! ## D. Off the zero set, `Hcof` is the naive quotient — and converges -/

/-- ORACLE: spectral-theory/XiHcof.v : Hcof_eq_Hseq. -/
theorem Hcof_eq_Hseq (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ) (h : ZeroEnumG rho Gseq) (N : ℕ)
    (z : ℂ) (hne : Pprod (fun k => Efac z (rho k)) N ≠ 0) :
    Hcof rho Gseq N z = Hseq rho N z :=
  XiProdLimit.Hseq_eq rho N z _ (Hcof_id rho Gseq h N) hne

/-- ORACLE: spectral-theory/XiHcof.v : Hcof_cv_off.
For `z` off the `ρₙ`, `Hcof N z → ξ z · P⁻¹`, `P` the limit of the partial products. -/
theorem Hcof_cv_off (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ) (h : ZeroEnumG rho Gseq)
    (hlow : ∀ n, 1 ≤ ‖rho n‖) (z : ℂ) (hz : ∀ n, z ≠ rho n) (P : ℂ)
    (hP : Tendsto (Pprod fun k => Efac z (rho k)) atTop (𝓝 P)) :
    Tendsto (fun N => Hcof rho Gseq N z) atTop (𝓝 (XiC z * P⁻¹)) := by
  have hZE := ZeroEnumG_ZeroEnum rho Gseq h
  have hfne : ∀ k, Efac z (rho k) ≠ 0 := fun k =>
    XiProdLimit.Efac_ne0 z _ (XiProdLimit.rho_ne0 hlow k) (hz k)
  refine CUn_cv_ext (fun N => Hseq rho N z) _ _ (fun N => ?_)
    (XiProdLimit.Hseq_cv rho hZE hlow z hz P hP)
  exact (Hcof_eq_Hseq rho Gseq h N z (XiProdLimit.Pprod_ne0 _ N hfne)).symm

/-! ## Beyond Rocq: the packaged hypothesis is consistent -/

theorem takeN_add (rho : ℕ → ℂ) (a b : ℕ) :
    takeN rho (a + b) = takeN rho a ++ (List.range b).map fun i => rho (a + i) := by
  simp [takeN, List.range_add, Function.comp_def]

/-- Two cofactors of `ξ` along nested prefixes: `G₁ = prodfac (extra) · G₂` everywhere. -/
theorem cofactor_nested {l e : List ℂ} {G1 G2 : ℂ → ℂ} (h1 : Continuous G1)
    (h2 : Continuous G2) (hid1 : ∀ z, XiC z = prodfac l z * G1 z)
    (hid2 : ∀ z, XiC z = prodfac (l ++ e) z * G2 z) :
    ∀ z, G1 z = prodfac e z * G2 z := by
  have hd : Dense {z : ℂ | z ∈ l}ᶜ := (List.finite_toSet l).countable.dense_compl ℂ
  have hc : Continuous fun z => prodfac e z * G2 z :=
    (XiZeroDensity.differentiable_prodfac e).continuous.mul h2
  refine congrFun (Continuous.ext_on hd h1 hc fun z hz => ?_)
  have h0 : prodfac l z ≠ 0 := fun h0 => hz ((CZeroFree.prodfac_eq_zero_iff l z).1 h0)
  refine mul_left_cancel₀ h0 ?_
  rw [← hid1, hid2, XiZeroEnum.prodfac_append, mul_assoc]

/-- **Every `ZeroEnum` carries a cofactor family**: `ZeroEnumG` is satisfiable from
`ZeroEnum` alone. -/
theorem zeroEnumG_of_zeroEnum {rho : ℕ → ℂ} (h : ZeroEnum rho) :
    ∃ Gseq : ℕ → ℂ → ℂ, ZeroEnumG rho Gseq := by
  choose G hG using h.2.2.1
  refine ⟨G, h.1, h.2.1, hG, fun R hR => ?_⟩
  obtain ⟨N1, G1, hid1, hptc1, -, hne1⟩ := h.2.2.2 R hR
  refine ⟨N1, fun N hN z hz h0 => hne1 z hz ?_⟩
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hN
  obtain ⟨hidN, hptcN, -⟩ := hG (N1 + b)
  rw [takeN_add] at hidN
  rw [cofactor_nested ((ptcont_iff _).1 hptc1) ((ptcont_iff _).1 hptcN) hid1 hidN z, h0,
    mul_zero]

/-- **`ZeroEnumG` is consistent**: a pair `(ρ, Gseq)` satisfying it exists. -/
theorem zeroEnumG_exists : ∃ (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ), ZeroEnumG rho Gseq := by
  obtain ⟨rho, h, -⟩ := XiZeroEnum.zeroEnum_exists
  obtain ⟨G, hG⟩ := zeroEnumG_of_zeroEnum h
  exact ⟨rho, G, hG⟩

/-! ## Beyond Rocq: `Hcof N = H · (tail product)` everywhere, and its limit -/

/-- **`Hcof N = H · hadProd (rsh ρ N)` on all of `ℂ`**, for any continuous `H` with
`ξ = hadProd ρ · H`. -/
theorem Hcof_eq_tail {rho : ℕ → ℂ} {Gseq : ℕ → ℂ → ℂ} (h : ZeroEnumG rho Gseq) {H : ℂ → ℂ}
    (hH : Continuous H) (hid : ∀ z, XiC z = hadProd rho z * H z) (N : ℕ) (z : ℂ) :
    Hcof rho Gseq N z = H z * hadProd (rsh rho N) z := by
  have hZE := ZeroEnumG_ZeroEnum rho Gseq h
  have hs := zeroEnum_hadSeq hZE
  have hd : Dense (Set.range rho)ᶜ := (Set.countable_range rho).dense_compl ℂ
  have hc : Continuous fun z => H z * hadProd (rsh rho N) z :=
    hH.mul (XiHadamardProd.hadProd_differentiable (XiTailProd.hadSeq_rsh hZE N)).continuous
  refine congrFun (Continuous.ext_on hd (Hcof_differentiable rho Gseq h N).continuous hc
    fun w hw => ?_) z
  have hne : Pprod (fun k => Efac w (rho k)) N ≠ 0 :=
    XiProdLimit.Pprod_ne0 _ N fun k => XiProdLimit.Efac_ne0 w _ (h.1 k)
      fun e => hw ⟨k, e.symm⟩
  refine mul_right_cancel₀ hne ?_
  change Hcof rho Gseq N w * _ = H w * hadProd (rsh rho N) w * _
  rw [← Hcof_id rho Gseq h N w, hid w, XiTailProd.hadProd_head_tail hZE N w]
  ring

/-- **The tail factor tends to `1`**: `hadProd (rsh ρ M) z → 1` as `M → ∞`, for every `z`. -/
theorem tail_hadProd_tendsto_one {rho : ℕ → ℂ} (Henum : ZeroEnum rho) (z : ℂ) :
    Tendsto (fun M => hadProd (rsh rho M) z) atTop (𝓝 1) := by
  have hlow := XiTailProd.Hlow_of_enum Henum
  set Rr := ‖z‖ + 1
  have hR : 0 < Rr := by positivity
  have hb : ∀ M, ‖hadProd (rsh rho M) z - 1‖ ≤
      Real.exp (XiHadamardProd.KR Rr * XiTailProd.Ttl rho M) - 1 := fun M =>
    le_of_tendsto ((XiTailProd.tail_prod_tendsto Henum M z).sub_const 1).norm
      (Eventually.of_forall fun k =>
        XiTailProd.tail_prod_near1 rho Henum hlow Rr hR M z (by linarith) k)
  have h0 : Tendsto (fun M => Real.exp (XiHadamardProd.KR Rr * XiTailProd.Ttl rho M) - 1)
      atTop (𝓝 0) := by
    have := ((XiTailProd.Ttl_tendsto rho Henum hlow).const_mul
      (XiHadamardProd.KR Rr)).rexp.sub_const 1
    simpa using this
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) hb h0)

/-- **`Hcof N z → e^{A + Bz}` for EVERY `z ∈ ℂ`, zeros of `ξ` included**, with `A B` the
constants of Hadamard's factorisation `ξ = e^{A+Bz} hadProd ρ`. The limit is entire and
zero-free. -/
theorem Hcof_tendsto {rho : ℕ → ℂ} {Gseq : ℕ → ℂ → ℂ} (h : ZeroEnumG rho Gseq) :
    ∃ A B : ℂ, (∀ z, XiC z = Complex.exp (A + B * z) * hadProd rho z) ∧
      ∀ z, Tendsto (fun N => Hcof rho Gseq N z) atTop (𝓝 (Complex.exp (A + B * z))) := by
  have hZE := ZeroEnumG_ZeroEnum rho Gseq h
  obtain ⟨A, B, hAB⟩ := XiProdFactor.xi_hadamard hZE
  refine ⟨A, B, hAB, fun z => ?_⟩
  have hid : ∀ w, XiC w = hadProd rho w * Complex.exp (A + B * w) := fun w => by
    rw [hAB, mul_comm]
  have he := Hcof_eq_tail h (by fun_prop) hid
  simp only [he]
  simpa using (tail_hadProd_tendsto_one hZE z).const_mul (Complex.exp (A + B * z))

end TDLean.Spectral.XiHcof
