/-
  TDLean.Spectral.CDirichletTail

  ORACLE: spectral-theory/CDirichletTail.v

  WHAT IS PROVED. All ten Rocq results and both definitions. For nonnegative `a, b : ℕ → ℝ`
  whose partial sums `Σ_{n≤N}` (from `1`) tend to `SA`, `SB`, the corner sum
  `Rbound N = Σ_{d≤N} a_d Σ_{N/d<m≤N} b_m` tends to `0` (`corner_cv0`). Route (as in Rocq):
  with `K = ⌊√N⌋`, the terms `d ≤ K` have `N/d ≥ K`, so their inner sums lie in the `b`-tail
  beyond `K`; the terms `d > K` lie in the `a`-tail; hence
  `Rbound N ≤ Gtail K = SA (SB − PB K) + (SA − PA K) SB` (`Rbound_le`), and `Gtail K → 0`
  (`Gtail_cv`), composed with `√` (`Un_cv_comp_sqrt`). The list toolkit: `Rls_split`,
  `Rls_seq_nonneg`, `PA_mono`, `PA_le_lim` (partial sums of a nonnegative series are below the
  limit), `SA_nonneg`, `SB_nonneg`.

  MATHLIB IDENTIFICATIONS. Rocq's `Un_cv u l` is `Tendsto u atTop (𝓝 l)` (`CoqReals.Un_cv_iff`)
  and is stated so here; `Rls (seq 1 N) g` is `Σ_{n ∈ Icc 1 N} g n`; `Nat.sqrt` is Rocq's
  `Nat.sqrt`. With wave 14's `CDirichletExhaustion.sq_sub_dirichlet_bound`, `corner_cv0` closes
  the exhaustion: for absolutely summable `f g : ArithmeticFunction ℂ`, the partial sums
  `Σ_{n≤N} (f * g) n` tend to `(Σ' f)(Σ' g)` (`tendsto_sum_dirichlet_mul`) — the product of
  two absolutely convergent Dirichlet series, summed in the natural (hyperbolic) order.

  FINDINGS. All true as stated, none vacuous. `SA_nonneg`, `SB_nonneg` depend only on the
  section hypotheses for `a` (resp. `b`), as in Rocq. Axioms: the standard three.
-/
import TDLean.Spectral.CDirichletExhaustion
import TDLean.Spectral.CoqReals

namespace TDLean.Spectral.CDirichletTail

open Finset Filter Topology
open TDLean.Spectral.RealMobius (Rls Rls_app Rls_scal Rls_ext Rls_eq_finset_sum)

/-- ORACLE: spectral-theory/CDirichletTail.v : Rls_split. -/
theorem Rls_split (g : ℕ → ℝ) (N K : ℕ) (hK : K ≤ N) :
    Rls (List.range' 1 N) g = Rls (List.range' 1 K) g + Rls (List.range' (K + 1) (N - K)) g := by
  rw [CDirichletExhaustion.range'_split hK, Rls_app]

/-- ORACLE: spectral-theory/CDirichletTail.v : Rls_seq_nonneg. -/
theorem Rls_seq_nonneg (g : ℕ → ℝ) (s n : ℕ) (hg : ∀ k, 0 ≤ g k) :
    0 ≤ Rls (List.range' s n) g :=
  List.sum_nonneg fun x hx => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx; exact hg k

/-- ORACLE: spectral-theory/CDirichletTail.v : PA_mono. -/
theorem PA_mono (g : ℕ → ℝ) (K M : ℕ) (hg : ∀ k, 0 ≤ g k) (hKM : K ≤ M) :
    Rls (List.range' 1 K) g ≤ Rls (List.range' 1 M) g := by
  rw [Rls_split g M K hKM]
  linarith [Rls_seq_nonneg g (K + 1) (M - K) hg]

/-- ORACLE: spectral-theory/CDirichletTail.v : PA_le_lim.
Partial sums of a nonnegative series lie below the limit. -/
theorem PA_le_lim (g : ℕ → ℝ) (S' : ℝ) (hg : ∀ k, 0 ≤ g k)
    (hcv : Tendsto (fun N => Rls (List.range' 1 N) g) atTop (𝓝 S')) (N : ℕ) :
    Rls (List.range' 1 N) g ≤ S' :=
  (monotone_nat_of_le_succ fun n => PA_mono g n (n + 1) hg (Nat.le_succ n)).ge_of_tendsto hcv N

/-- `Nat.sqrt` tends to infinity. -/
theorem tendsto_sqrt : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨b * b, fun _ h => Nat.le_sqrt.2 h⟩

/-- ORACLE: spectral-theory/CDirichletTail.v : Un_cv_comp_sqrt. -/
theorem Un_cv_comp_sqrt (u : ℕ → ℝ) (l : ℝ) (hu : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun N => u (Nat.sqrt N)) atTop (𝓝 l) :=
  hu.comp tendsto_sqrt

section Tail

variable (a b : ℕ → ℝ) (SA SB : ℝ)

/-- ORACLE: spectral-theory/CDirichletTail.v : SA_nonneg. -/
theorem SA_nonneg (Ha : ∀ d, 0 ≤ a d)
    (HA : Tendsto (fun N => Rls (List.range' 1 N) a) atTop (𝓝 SA)) : 0 ≤ SA := by
  simpa [Rls] using PA_le_lim a SA Ha HA 0

/-- ORACLE: spectral-theory/CDirichletTail.v : SB_nonneg. -/
theorem SB_nonneg (Hb : ∀ m, 0 ≤ b m)
    (HB : Tendsto (fun N => Rls (List.range' 1 N) b) atTop (𝓝 SB)) : 0 ≤ SB :=
  SA_nonneg b SB Hb HB

/-- ORACLE: spectral-theory/CDirichletTail.v : Gtail.
`SA (SB − PB K) + (SA − PA K) SB`. -/
noncomputable def Gtail (K : ℕ) : ℝ :=
  SA * (SB - Rls (List.range' 1 K) b) + (SA - Rls (List.range' 1 K) a) * SB

/-- ORACLE: spectral-theory/CDirichletTail.v : Gtail_cv. -/
theorem Gtail_cv (HA : Tendsto (fun N => Rls (List.range' 1 N) a) atTop (𝓝 SA))
    (HB : Tendsto (fun N => Rls (List.range' 1 N) b) atTop (𝓝 SB)) :
    Tendsto (Gtail a b SA SB) atTop (𝓝 0) := by
  have h := ((tendsto_const_nhds (x := SA)).mul ((tendsto_const_nhds (x := SB)).sub HB)).add
    (((tendsto_const_nhds (x := SA)).sub HA).mul (tendsto_const_nhds (x := SB)))
  simpa [Gtail] using h

/-- ORACLE: spectral-theory/CDirichletTail.v : Rbound.
The corner majorant `Σ_{d≤N} a_d Σ_{N/d<m≤N} b_m`. -/
noncomputable def Rbound (N : ℕ) : ℝ :=
  Rls (List.range' 1 N) (fun d => a d * Rls (List.range' (N / d + 1) (N - N / d)) b)

/-- The inner corner sum is `PB N − PB (N/d)`. -/
theorem corner_inner (N d : ℕ) :
    Rls (List.range' (N / d + 1) (N - N / d)) b
      = Rls (List.range' 1 N) b - Rls (List.range' 1 (N / d)) b := by
  rw [Rls_split b N (N / d) (Nat.div_le_self N d)]; ring

/-- ORACLE: spectral-theory/CDirichletTail.v : Rbound_le. -/
theorem Rbound_le (Ha : ∀ d, 0 ≤ a d) (Hb : ∀ m, 0 ≤ b m)
    (HA : Tendsto (fun N => Rls (List.range' 1 N) a) atTop (𝓝 SA))
    (HB : Tendsto (fun N => Rls (List.range' 1 N) b) atTop (𝓝 SB)) (N : ℕ) :
    Rbound a b N ≤ Gtail a b SA SB (Nat.sqrt N) := by
  have hSA := SA_nonneg a SA Ha HA
  have hSB := SB_nonneg b SB Hb HB
  set K := Nat.sqrt N with hKdef
  have HKK : K * K ≤ N := Nat.sqrt_le N
  have HKN : K ≤ N := Nat.sqrt_le_self N
  have hPBN := PA_le_lim b SB Hb HB N
  have hPAN := PA_le_lim a SA Ha HA N
  have hPAK := PA_le_lim a SA Ha HA K
  have hPBK := PA_le_lim b SB Hb HB K
  unfold Rbound Gtail
  rw [Rls_split _ N K HKN]
  apply add_le_add
  · -- d ≤ K : the inner sum lies in the b-tail beyond K
    calc Rls (List.range' 1 K) (fun d => a d * Rls (List.range' (N / d + 1) (N - N / d)) b)
        ≤ Rls (List.range' 1 K) (fun d => (SB - Rls (List.range' 1 K) b) * a d) := by
          refine List.sum_le_sum fun d hd => ?_
          rw [List.mem_range'_1] at hd
          rw [corner_inner, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (Ha d)
          have HKd : K ≤ N / d := (Nat.le_div_iff_mul_le (by omega)).2
            (le_trans (Nat.mul_le_mul_left K (by omega)) HKK)
          linarith [PA_mono b K (N / d) Hb HKd]
      _ = (SB - Rls (List.range' 1 K) b) * Rls (List.range' 1 K) a := (Rls_scal _ _ _).symm
      _ ≤ (SB - Rls (List.range' 1 K) b) * SA := mul_le_mul_of_nonneg_left hPAK (by linarith)
      _ = _ := mul_comm _ _
  · -- d > K : the outer sum lies in the a-tail beyond K
    calc Rls (List.range' (K + 1) (N - K))
          (fun d => a d * Rls (List.range' (N / d + 1) (N - N / d)) b)
        ≤ Rls (List.range' (K + 1) (N - K)) (fun d => SB * a d) := by
          refine List.sum_le_sum fun d _ => ?_
          rw [corner_inner, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (Ha d)
          linarith [Rls_seq_nonneg b 1 (N / d) Hb]
      _ = SB * (Rls (List.range' 1 N) a - Rls (List.range' 1 K) a) := by
          rw [← Rls_scal, Rls_split a N K HKN]; ring
      _ ≤ SB * (SA - Rls (List.range' 1 K) a) :=
          mul_le_mul_of_nonneg_left (by linarith) hSB
      _ = _ := mul_comm _ _

/-- ORACLE: spectral-theory/CDirichletTail.v : corner_cv0.
The corner sum `Σ_{d≤N} a_d Σ_{N/d<m≤N} b_m` tends to `0`. -/
theorem corner_cv0 (Ha : ∀ d, 0 ≤ a d) (Hb : ∀ m, 0 ≤ b m)
    (HA : Tendsto (fun N => Rls (List.range' 1 N) a) atTop (𝓝 SA))
    (HB : Tendsto (fun N => Rls (List.range' 1 N) b) atTop (𝓝 SB)) :
    Tendsto (fun N => Rls (List.range' 1 N)
      (fun d => a d * Rls (List.range' (N / d + 1) (N - N / d)) b)) atTop (𝓝 0) :=
  squeeze_zero
    (fun N => Rls_seq_nonneg _ 1 N fun d => mul_nonneg (Ha d) (Rls_seq_nonneg b _ _ Hb))
    (Rbound_le a b SA SB Ha Hb HA HB)
    (Un_cv_comp_sqrt _ 0 (Gtail_cv a b SA SB HA HB))

end Tail

/-- `corner_cv0` with Rocq's `Un_cv` (`CoqReals.Un_cv_iff`). -/
theorem corner_cv0_Un_cv (a b : ℕ → ℝ) (SA SB : ℝ) (Ha : ∀ d, 0 ≤ a d) (Hb : ∀ m, 0 ≤ b m)
    (HA : CoqReals.Un_cv (fun N => Rls (List.range' 1 N) a) SA)
    (HB : CoqReals.Un_cv (fun N => Rls (List.range' 1 N) b) SB) :
    CoqReals.Un_cv (fun N => Rls (List.range' 1 N)
      (fun d => a d * Rls (List.range' (N / d + 1) (N - N / d)) b)) 0 :=
  (CoqReals.Un_cv_iff _ _).2 (corner_cv0 a b SA SB Ha Hb ((CoqReals.Un_cv_iff _ _).1 HA)
    ((CoqReals.Un_cv_iff _ _).1 HB))

/-! ## The exhaustion assembled -/

/-- A series with vanishing `0`-th term: its `Icc 1 N` partial sums tend to the sum. -/
theorem tendsto_sum_Icc {E : Type*} [NormedAddCommGroup E] {h : ℕ → E} {S : E}
    (h0 : h 0 = 0) (hS : HasSum h S) :
    Tendsto (fun N => ∑ n ∈ Icc 1 N, h n) atTop (𝓝 S) := by
  have e : ∀ N, ∑ n ∈ Icc 1 N, h n = ∑ n ∈ range (N + 1), h n := by
    intro N
    induction N with
    | zero => simp [h0]
    | succ N ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ _ (N + 1)]
  simp only [e]
  exact (tendsto_add_atTop_iff_nat 1).2 hS.tendsto_sum_nat

/-- The product of two absolutely convergent series, summed in the hyperbolic order: for
`f g : ArithmeticFunction ℂ` with `Σ ‖f n‖`, `Σ ‖g n‖` finite,
`Σ_{n≤N} (f * g) n → (Σ' f)(Σ' g)`. -/
theorem tendsto_sum_dirichlet_mul (f g : ArithmeticFunction ℂ)
    (hf : Summable fun n => ‖f n‖) (hg : Summable fun n => ‖g n‖) :
    Tendsto (fun N => ∑ n ∈ Icc 1 N, (f * g) n) atTop
      (𝓝 ((∑' n, f n) * ∑' n, g n)) := by
  have Rls_Icc : ∀ (u : ℕ → ℝ) N, Rls (List.range' 1 N) u = ∑ n ∈ Icc 1 N, u n := by
    intro u N
    rw [Rls_eq_finset_sum _ _ List.nodup_range']
    congr 1; ext x; simp only [List.mem_toFinset, List.mem_range'_1, mem_Icc]; omega
  have hA := tendsto_sum_Icc (by simp) hf.hasSum
  have hB := tendsto_sum_Icc (by simp) hg.hasSum
  have hP := (tendsto_sum_Icc f.map_zero (hf.of_norm).hasSum).mul
    (tendsto_sum_Icc g.map_zero (hg.of_norm).hasSum)
  have hC := corner_cv0 (fun n => ‖f n‖) (fun n => ‖g n‖) _ _ (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) (by simpa only [Rls_Icc] using hA)
    (by simpa only [Rls_Icc] using hB)
  have hD : Tendsto (fun N => (∑ n ∈ Icc 1 N, f n) * (∑ n ∈ Icc 1 N, g n)
      - ∑ n ∈ Icc 1 N, (f * g) n) atTop (𝓝 0) :=
    squeeze_zero_norm (fun N => CDirichletExhaustion.sq_sub_dirichlet_bound N f g) hC
  simpa using hP.sub hD

end TDLean.Spectral.CDirichletTail
