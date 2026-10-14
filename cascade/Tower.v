(* ============================================================================
   The graded tower: levels, bridges, coherence, reachability.

   Formalises the structure in theory/divisibility_lattice_theory.md:

     Level 0  elements          H, C, O, N, P, S
     Level 1  small molecules   glucose, ATP, pyruvate, acetyl-CoA, lactate
     Level 2  macromolecules
     Level 3  pathways
     Level 4  cell state

   "Each level receives fresh prime assignments ... but they can bridge back to
   the level below via the same GCD-LCM structure."  A cancer cell is one where
   a bridge fails, orphaning a prime.

   An object at a level is a multiset of that level's generators -- the
   exponent-vector presentation of a divisor. This mirrors
   spectral-theory/BiViewProduct.v (GVec / gle / gmeet / gjoin), restated over
   nat so this development stands alone.

   TWO DESIGN CHOICES THAT KEEP THIS AXIOM-FREE:

   1. Objects are functions, so proving two objects equal would need functional
      extensionality. The Reach constructors are therefore stated up to
      POINTWISE equality (veq) instead.

   2. Coherence is BOOL-valued over a bounded generator range. Cascade.v has to
      extract "some sub-generator is broken" from "not all are coherent", which
      is classical for an unbounded Prop-valued quantifier but constructive for
      a decidable bounded one.

   Zero axioms. Zero Admitted.
   ========================================================================== *)

From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import micromega.Lia.

(* -------------------------------------------------------------------------- *)
(* SECTION 1: objects at a level                                              *)
(* -------------------------------------------------------------------------- *)

Definition Vec := nat -> nat.

Definition vzero : Vec := fun _ => 0.
Definition vadd (x y : Vec) : Vec := fun i => x i + y i.
Definition delta (g : nat) : Vec := fun i => if Nat.eq_dec i g then 1 else 0.

(** Pointwise equality, used in place of function equality throughout. *)
Definition veq (x y : Vec) : Prop := forall i, x i = y i.

(** Divisibility = componentwise <=; meet = gcd, join = lcm. *)
Definition vle   (x y : Vec) : Prop := forall i, x i <= y i.
Definition vmeet (x y : Vec) : Vec  := fun i => Nat.min (x i) (y i).
Definition vjoin (x y : Vec) : Vec  := fun i => Nat.max (x i) (y i).

Definition supp (x : Vec) (g : nat) : Prop := 0 < x g.
Definition bounded (n : nat) (x : Vec) : Prop := forall i, n <= i -> x i = 0.

(* --- lattice laws (nat analogues of BiViewProduct.v, all Qed there too) --- *)

Lemma vle_refl : forall x, vle x x.
Proof. intros x i. lia. Qed.

Lemma vle_trans : forall x y z, vle x y -> vle y z -> vle x z.
Proof. intros x y z H1 H2 i. specialize (H1 i); specialize (H2 i); lia. Qed.

Lemma vmeet_lb_l : forall x y, vle (vmeet x y) x.
Proof. intros x y i. unfold vmeet. lia. Qed.

Lemma vmeet_lb_r : forall x y, vle (vmeet x y) y.
Proof. intros x y i. unfold vmeet. lia. Qed.

Lemma vmeet_glb : forall x y z, vle z x -> vle z y -> vle z (vmeet x y).
Proof.
  intros x y z H1 H2 i. specialize (H1 i); specialize (H2 i); unfold vmeet; lia.
Qed.

Lemma vjoin_ub_l : forall x y, vle x (vjoin x y).
Proof. intros x y i. unfold vjoin. lia. Qed.

Lemma vjoin_ub_r : forall x y, vle y (vjoin x y).
Proof. intros x y i. unfold vjoin. lia. Qed.

Lemma vjoin_lub : forall x y z, vle x z -> vle y z -> vle (vjoin x y) z.
Proof.
  intros x y z H1 H2 i. specialize (H1 i); specialize (H2 i); unfold vjoin; lia.
Qed.

(** gcd * lcm = product, in exponent form. The nat analogue of
    spectral-theory/ProductFormula.deg_gcd_lcm. *)
Lemma vmeet_vjoin_vadd : forall x y i, vmeet x y i + vjoin x y i = x i + y i.
Proof. intros. unfold vmeet, vjoin. lia. Qed.

Lemma delta_self : forall g, delta g g = 1.
Proof. intro g. unfold delta. destruct (Nat.eq_dec g g); [reflexivity|congruence]. Qed.

Lemma delta_other : forall g i, i <> g -> delta g i = 0.
Proof. intros g i H. unfold delta. destruct (Nat.eq_dec i g); [congruence|reflexivity]. Qed.

(* -------------------------------------------------------------------------- *)
(* SECTION 2: the tower                                                       *)
(* -------------------------------------------------------------------------- *)

(** `size lvl` bounds the generators at that level; `br lvl g` is the
    factorisation of generator `g` into the level below, with `None` meaning the
    bridge is broken and `g` is an ORPHANED PRIME -- the theory's break.

    Level 0 generators are primitive: nothing below them to bridge to. *)
Record Tower : Type := mkTower {
  size : nat -> nat;
  br   : nat -> nat -> option Vec
}.

Definition Orphan (T : Tower) (lvl g : nat) : Prop := br T lvl g = None.

(** COHERENCE, decidable: the bridge is defined and every generator it factors
    into is itself coherent, recursively down to level 0.

    "A healthy cell has a complete lattice tower. Every level can be bridged to
    the one below via consistent GCD-LCM relationships." *)
(** Bounded "every generator in v's support is coherent" check. Kept as a named
    top-level fixpoint rather than inlined so that Cascade.v can reason about
    it; Coq's guard checker accepts `cohb` being passed as its `f` argument. *)
Fixpoint chk_aux (f : nat -> bool) (v : Vec) (n : nat) : bool :=
  match n with
  | O => true
  | S k => andb (orb (negb (0 <? v k)) (f k)) (chk_aux f v k)
  end.

Fixpoint cohb (T : Tower) (lvl : nat) (g : nat) {struct lvl} : bool :=
  match lvl with
  | O => true
  | S l =>
    match br T (S l) g with
    | None => false
    | Some v => chk_aux (cohb T l) v (size T l)
    end
  end.

(** The defining equation at a successor level, for use in proofs. *)
Lemma cohb_S : forall T l g,
  cohb T (S l) g =
    match br T (S l) g with
    | None => false
    | Some v => chk_aux (cohb T l) v (size T l)
    end.
Proof. intros. reflexivity. Qed.

Definition coh    (T : Tower) (lvl g : nat) : Prop := cohb T lvl g = true.
Definition Broken (T : Tower) (lvl g : nat) : Prop := cohb T lvl g = false.

Lemma coh_dec : forall T lvl g, {coh T lvl g} + {Broken T lvl g}.
Proof.
  intros. unfold coh, Broken. destruct (cohb T lvl g); [left|right]; reflexivity.
Defined.

Lemma not_coh_broken : forall T lvl g, ~ coh T lvl g <-> Broken T lvl g.
Proof.
  intros T lvl g. unfold coh, Broken.
  destruct (cohb T lvl g) eqn:E; split; intro H.
  - exfalso. apply H. reflexivity.
  - discriminate.
  - reflexivity.
  - discriminate.
Qed.

(** An orphaned prime is broken, immediately. *)
Lemma orphan_broken : forall T l g, Orphan T (S l) g -> Broken T (S l) g.
Proof.
  intros T l g H. unfold Broken, Orphan in *. cbn. rewrite H. reflexivity.
Qed.

Lemma coh_zero : forall T g, coh T 0 g.
Proof. intros. reflexivity. Qed.

(* -------------------------------------------------------------------------- *)
(* SECTION 3: reachability                                                    *)
(* -------------------------------------------------------------------------- *)

(** What the cell can build: the submonoid generated by the coherent generators
    at that level. The formal content of "confined to a proper sub-lattice".

    Constructors are stated up to pointwise equality, which is what keeps this
    axiom-free. *)
Inductive Reach (T : Tower) (lvl : nat) : Vec -> Prop :=
| reach_unit : forall x, veq x vzero -> Reach T lvl x
| reach_gen  : forall g x, coh T lvl g -> veq x (delta g) -> Reach T lvl x
| reach_add  : forall x y z,
    Reach T lvl x -> Reach T lvl y -> veq z (vadd x y) -> Reach T lvl z.

(** SUPPORT CONFINEMENT.

    Everything reachable is supported entirely on coherent generators.
    Contrapositive: an object whose support contains an orphaned prime is
    unreachable -- it "cannot be escaped by internal chemistry alone".

    This is the theorem the theory has needed throughout and never had. *)
Theorem support_confinement : forall T lvl x,
  Reach T lvl x -> forall g, supp x g -> coh T lvl g.
Proof.
  intros T lvl x H.
  induction H as [x Hz | g0 x Hcoh Hx | x y z Hx IHx Hy IHy Hz]; intros g Hs.
  - unfold supp in Hs. rewrite (Hz g) in Hs. unfold vzero in Hs. lia.
  - unfold supp in Hs. rewrite (Hx g) in Hs.
    destruct (Nat.eq_dec g g0) as [->|Hne]; [assumption|].
    rewrite delta_other in Hs by assumption. lia.
  - unfold supp in Hs. rewrite (Hz g) in Hs. unfold vadd in Hs.
    destruct (Nat.eq_dec (x g) 0) as [Hx0|Hx0].
    + apply IHy. unfold supp. lia.
    + apply IHx. unfold supp. lia.
Qed.

(** The contrapositive, stated directly. *)
Corollary orphan_blocks_reach : forall T lvl x g,
  supp x g -> Broken T lvl g -> ~ Reach T lvl x.
Proof.
  intros T lvl x g Hs Hb HR.
  apply (proj2 (not_coh_broken T lvl g) Hb).
  exact (support_confinement T lvl x HR g Hs).
Qed.

(** Converse: coherent support is sufficient as well as necessary, for finitely
    supported objects. Together these characterise Reach exactly -- the analogue
    of spectral-theory/PrimeFactorizationExists.code_surj, which supplies the
    surjectivity half of the factorisation bijection. *)

Lemma reach_scaled : forall T lvl g k x,
  coh T lvl g -> (forall i, x i = if Nat.eq_dec i g then k else 0) ->
  Reach T lvl x.
Proof.
  intros T lvl g k. induction k as [|k IH]; intros x Hc Hx.
  - apply reach_unit. intro i. rewrite Hx.
    destruct (Nat.eq_dec i g); reflexivity.
  - apply reach_add with
      (x := delta g) (y := fun i => if Nat.eq_dec i g then k else 0).
    + apply reach_gen with g; [assumption | intro i; reflexivity].
    + apply IH; [assumption | intro i; reflexivity].
    + intro i. rewrite Hx. unfold vadd, delta.
      destruct (Nat.eq_dec i g); reflexivity.
Qed.

Theorem reach_complete : forall T lvl n x,
  bounded n x -> (forall g, supp x g -> coh T lvl g) -> Reach T lvl x.
Proof.
  intros T lvl n. induction n as [|m IH]; intros x Hb Hc.
  - apply reach_unit. intro i. apply Hb. lia.
  - apply reach_add with
      (x := fun i => if Nat.eq_dec i m then 0 else x i)
      (y := fun i => if Nat.eq_dec i m then x m else 0).
    + apply IH.
      * intros i Hi. destruct (Nat.eq_dec i m) as [->|Hne]; [reflexivity|].
        apply Hb. lia.
      * intros g Hs. apply Hc. unfold supp in *.
        destruct (Nat.eq_dec g m); [lia|assumption].
    + destruct (Nat.eq_dec (x m) 0) as [Hz|Hnz].
      * apply reach_unit. intro i. unfold vzero.
        destruct (Nat.eq_dec i m); [assumption|reflexivity].
      * apply reach_scaled with (g := m) (k := x m).
        -- apply Hc. unfold supp. lia.
        -- intro i. reflexivity.
    + intro i. unfold vadd. destruct (Nat.eq_dec i m) as [->|Hne]; lia.
Qed.

(** Reach is exactly "supported on coherent generators". *)
Corollary reach_iff : forall T lvl n x,
  bounded n x -> (Reach T lvl x <-> forall g, supp x g -> coh T lvl g).
Proof.
  intros T lvl n x Hb. split.
  - intros H g Hs. exact (support_confinement T lvl x H g Hs).
  - intro H. exact (reach_complete T lvl n x Hb H).
Qed.
