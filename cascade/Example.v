(* ============================================================================
   The theory's own worked example, made executable.

   theory/divisibility_lattice_theory.md, lines 42-53:

     "In a healthy cell, pyruvate has two upward factorization paths:
        Pyruvate -> Acetyl-CoA -> TCA cycle (high yield, oxygen-dependent)
        Pyruvate -> Lactate (low yield, oxygen-independent)

      When the Acetyl-CoA bridge breaks, the first path does not exist within
      the cancer cell's sub-lattice. Acetyl-CoA has no prime at this depth --
      it is not reachable via any GCD-LCM relationship available to the cancer
      cell. Lactate becomes the only factorization path pyruvate can take."

   Two towers are built below, identical except that the healthy one has an
   acetyl-CoA bridge and the cancer one does not. Everything is then decided by
   computation (`reflexivity`), not by hand.

   Zero axioms. Zero Admitted.
   ========================================================================== *)

From Stdlib Require Import Arith.Arith.
From Stdlib Require Import micromega.Lia.
From Cascade Require Import Tower Cascade Observable.

(* -------------------------------------------------------------------------- *)
(* Level 0: elements.   Level 1: small molecules.   Level 2: pathways.        *)
(* -------------------------------------------------------------------------- *)

(* Level 0 generators (elements) *)
Definition C_ : nat := 0.
Definition H_ : nat := 1.
Definition O_ : nat := 2.

(* Level 1 generators (small molecules) *)
Definition pyruvate  : nat := 0.
Definition acetylCoA : nat := 1.
Definition lactate   : nat := 2.

(* Level 2 generators (pathways) *)
Definition TCA        : nat := 0.
Definition fermentation : nat := 1.

Definition vec3 (a b c : nat) : Vec :=
  fun i => match i with 0 => a | 1 => b | 2 => c | _ => 0 end.

Definition levels (l : nat) : nat :=
  match l with 0 => 3 | 1 => 3 | 2 => 2 | _ => 0 end.

(* Elemental compositions, schematic but distinct. *)
Definition bridge1 (g : nat) : option Vec :=
  match g with
  | 0 => Some (vec3 3 4 3)   (* pyruvate  *)
  | 1 => Some (vec3 2 3 1)   (* acetyl-CoA *)
  | 2 => Some (vec3 3 6 3)   (* lactate   *)
  | _ => None
  end.

(** HEALTHY: the TCA pathway rests on pyruvate and acetyl-CoA; fermentation
    rests on pyruvate and lactate. Both bridges are intact. *)
Definition br_healthy (lvl g : nat) : option Vec :=
  match lvl with
  | 1 => bridge1 g
  | 2 => match g with
         | 0 => Some (vec3 1 1 0)   (* TCA          <- pyruvate + acetyl-CoA *)
         | 1 => Some (vec3 1 0 1)   (* fermentation <- pyruvate + lactate    *)
         | _ => None
         end
  | _ => None
  end.

(** CANCER: identical, except acetyl-CoA has no bridge to the element level --
    it is the ORPHANED PRIME. *)
Definition br_cancer (lvl g : nat) : option Vec :=
  match lvl with
  | 1 => match g with
         | 1 => None            (* acetyl-CoA: THE BREAK *)
         | _ => bridge1 g
         end
  | 2 => match g with
         | 0 => Some (vec3 1 1 0)
         | 1 => Some (vec3 1 0 1)
         | _ => None
         end
  | _ => None
  end.

Definition Healthy : Tower := mkTower levels br_healthy.
Definition Cancer  : Tower := mkTower levels br_cancer.

(* -------------------------------------------------------------------------- *)
(* Both towers are well formed                                                *)
(* -------------------------------------------------------------------------- *)

Lemma wf_healthy : WF Healthy.
Proof.
  intros lvl g v Hbr i Hi. cbn in *.
  destruct lvl as [|[|l]]; cbn in *.
  - destruct g as [|[|[|g']]]; inversion Hbr; subst; cbn;
      destruct i as [|[|[|i']]]; cbn in *; try lia; reflexivity.
  - destruct g as [|[|g']]; inversion Hbr; subst; cbn;
      destruct i as [|[|[|i']]]; cbn in *; try lia; reflexivity.
  - discriminate.
Qed.

Lemma wf_cancer : WF Cancer.
Proof.
  intros lvl g v Hbr i Hi. cbn in *.
  destruct lvl as [|[|l]]; cbn in *.
  - destruct g as [|[|[|g']]]; inversion Hbr; subst; cbn;
      destruct i as [|[|[|i']]]; cbn in *; try lia; reflexivity.
  - destruct g as [|[|g']]; inversion Hbr; subst; cbn;
      destruct i as [|[|[|i']]]; cbn in *; try lia; reflexivity.
  - discriminate.
Qed.

(* -------------------------------------------------------------------------- *)
(* The break, decided by computation                                          *)
(* -------------------------------------------------------------------------- *)

(** In the healthy cell every small molecule is coherent. *)
Example healthy_pyruvate  : coh Healthy 1 pyruvate.  Proof. reflexivity. Qed.
Example healthy_acetylCoA : coh Healthy 1 acetylCoA. Proof. reflexivity. Qed.
Example healthy_lactate   : coh Healthy 1 lactate.   Proof. reflexivity. Qed.

(** And both pathways are available. *)
Example healthy_TCA          : coh Healthy 2 TCA.          Proof. reflexivity. Qed.
Example healthy_fermentation : coh Healthy 2 fermentation. Proof. reflexivity. Qed.

(** In the cancer cell acetyl-CoA is the orphaned prime. *)
Example cancer_orphan : Orphan Cancer 1 acetylCoA.
Proof. reflexivity. Qed.

Example cancer_acetylCoA_broken : Broken Cancer 1 acetylCoA.
Proof. reflexivity. Qed.

(** Pyruvate and lactate themselves are untouched -- the break is one bridge. *)
Example cancer_pyruvate : coh Cancer 1 pyruvate. Proof. reflexivity. Qed.
Example cancer_lactate  : coh Cancer 1 lactate.  Proof. reflexivity. Qed.

(** THE CASCADE. The TCA pathway is unreachable, because it rests on the
    orphaned prime -- while fermentation survives.

    "Lactate becomes the only factorization path pyruvate can take." *)
Example cancer_TCA_broken : Broken Cancer 2 TCA.
Proof. reflexivity. Qed.

Example cancer_fermentation_ok : coh Cancer 2 fermentation.
Proof. reflexivity. Qed.

(** The same conclusion via the general theorem rather than by computation:
    TCA descends to the orphaned acetyl-CoA, so it is broken. *)
Example cancer_TCA_via_cascade : Broken Cancer 2 TCA.
Proof.
  apply (proj2 (broken_iff_orphan Cancer wf_cancer 2 TCA)).
  exists 0, acetylCoA. split.
  - apply desc_step with (v := vec3 1 1 0) (h := acetylCoA).
    + reflexivity.
    + unfold supp, vec3, acetylCoA. cbn. lia.
    + apply desc_refl.
  - reflexivity.
Qed.

(** No object built on the TCA pathway is reachable in the cancer cell. *)
Example cancer_cannot_reach_TCA :
  ~ Reach Cancer 2 (delta TCA).
Proof.
  apply (orphan_confines Cancer wf_cancer 2 TCA 0 acetylCoA (delta TCA)).
  - apply desc_step with (v := vec3 1 1 0) (h := acetylCoA).
    + reflexivity.
    + unfold supp, vec3, acetylCoA. cbn. lia.
    + apply desc_refl.
  - reflexivity.
  - unfold supp. rewrite delta_self. lia.
Qed.

(** And that conclusion survives normalisation: the TCA pathway is absent, not
    merely reduced, so an assay that divides out a global factor can still see
    it. This is the prediction the theory should have been making. *)
Example cancer_TCA_absent_observably : forall c,
  0 < c -> ~ Reach Cancer 2 (scaled c (delta TCA)).
Proof.
  intros c Hc HR.
  apply cancer_cannot_reach_TCA.
  assert (Hb : bounded (S TCA) (delta TCA)).
  { intros i Hi. unfold delta, TCA in *.
    destruct (Nat.eq_dec i 0); [lia|reflexivity]. }
  assert (Hbs : bounded (S TCA) (scaled c (delta TCA))).
  { intros i Hi. unfold scaled, delta, TCA in *.
    destruct (Nat.eq_dec i 0); lia. }
  exact (proj2 (confinement_observable Cancer 2 (S TCA) (delta TCA) c Hc Hb Hbs) HR).
Qed.
