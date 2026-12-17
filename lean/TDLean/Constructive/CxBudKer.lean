/-
  TDLean.Constructive.CxBudKer -- **W1248: fewer integer constraints than dimensions always leave a nonzero kernel
  vector** (move 20, axis B, item C1′: the interlacing step, in exact integer arithmetic).

  * `Cx.idot`: the integer dot product (truncating); `Cx.idot_scale`, `Cx.idot_comb`;
  * **`Cx.int_kernel`**: for `c < m` integer rows of length `m` there is an integer `y` of length `m` with
    `⟨ℓ, y⟩ = 0` for every row and `⟨y, y⟩ > 0` (fraction-free Gaussian elimination: pivot on a row with nonzero
    head, eliminate, recurse on `c − 1` rows of length `m − 1`, back-substitute; constructive, decided pivots);
  * `Cx.icomb V y = Σ_a y_a v_a` and **`Cx.idot_icomb`**: `⟨ℓ, Σ_a y_a v_a⟩ = ⟨(⟨ℓ, v_a⟩)_a, y⟩` (constraints on the
    coefficient vector restrict to constraints on the subspace coordinates).

  Rational constraints reduce to integer ones by clearing denominators. Pure linear algebra; nothing about ζ.
  Not progress on RH; RH stays open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBudMom
import TDLean.Core.Ring

namespace TDLean.Constructive

set_option linter.unusedSimpArgs false
set_option Elab.async false

namespace Cx

/-- The integer dot product (truncating to the shorter list). -/
def idot : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + idot xs ys
  | _, _ => 0

theorem idot_nil_r : ∀ (u : List Int), idot u [] = 0
  | [] => rfl
  | _ :: _ => rfl

theorem idot_scale (a : Int) : ∀ (u z : List Int), idot u (z.map (fun x => a * x)) = a * idot u z
  | [], _ => by show (0 : Int) = a * 0; rw [Int.mul_zero]
  | _ :: _, [] => by show (0 : Int) = a * 0; rw [Int.mul_zero]
  | x :: u, w :: z => by
    show x * (a * w) + idot u (z.map (fun x => a * x)) = a * (x * w + idot u z)
    rw [idot_scale a u z]; iring

/-- The eliminated row `a·u − b·t`. -/
def icomb2 (a b : Int) : List Int → List Int → List Int
  | x :: u, y :: t => (a * x - b * y) :: icomb2 a b u t
  | _, _ => []

theorem icomb2_len (a b : Int) : ∀ (u t : List Int), u.length = t.length → (icomb2 a b u t).length = u.length
  | [], [], _ => rfl
  | _ :: u, _ :: t, h => congrArg Nat.succ (icomb2_len a b u t (Nat.succ.inj h))

theorem idot_comb (a b : Int) : ∀ (u t z : List Int), u.length = t.length →
    idot (icomb2 a b u t) z = a * idot u z - b * idot t z
  | [], [], _, _ => by show (0 : Int) = a * 0 - b * 0; rw [Int.mul_zero, Int.mul_zero, Int.sub_self]
  | x :: u, y :: t, [], _ => by show (0 : Int) = a * 0 - b * 0; rw [Int.mul_zero, Int.mul_zero, Int.sub_self]
  | x :: u, y :: t, w :: z, h => by
    show (a * x - b * y) * w + idot (icomb2 a b u t) z = a * (x * w + idot u z) - b * (y * w + idot t z)
    rw [idot_comb a b u t z (Nat.succ.inj h)]; iring

theorem isq_nn (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)

theorem idot_self_nonneg : ∀ (u : List Int), 0 ≤ idot u u
  | [] => Int.le_refl 0
  | x :: u => Int.add_nonneg (isq_nn x) (idot_self_nonneg u)

theorem idot_head (a : Int) (z : List Int) (hz : 0 < idot z z) (ha : a ≠ 0) (c : Int) :
    0 < idot (c :: z.map (fun x => a * x)) (c :: z.map (fun x => a * x)) := by
  show 0 < c * c + idot (z.map (fun x => a * x)) (z.map (fun x => a * x))
  have e : ∀ (w : List Int), idot (w.map (fun x => a * x)) (w.map (fun x => a * x)) = (a * a) * idot w w := by
    intro w; induction w with
    | nil => show (0 : Int) = a * a * 0; rw [Int.mul_zero]
    | cons x w ih =>
      show a * x * (a * x) + idot (w.map (fun x => a * x)) (w.map (fun x => a * x)) = a * a * (x * x + idot w w)
      rw [ih]; iring
  rw [e z]
  have haa : 0 < a * a := by
    rcases Int.lt_or_gt_of_ne ha with h | h
    · exact Int.mul_pos_of_neg_of_neg h h
    · exact Int.mul_pos h h
  exact Int.add_pos_of_nonneg_of_pos (isq_nn c) (Int.mul_pos haa hz)

/-- The tail-elimination of the rows by the pivot row `a₀ :: t₀`. -/
def ielim (a0 : Int) (t0 : List Int) (s : List Int) : List Int := icomb2 a0 (s.headD 0) s.tail t0

theorem idot_replicate0 : ∀ (u : List Int) (n : Nat), idot u (List.replicate n 0) = 0
  | u, 0 => idot_nil_r u
  | [], _ + 1 => rfl
  | x :: u, n + 1 => by
    show x * 0 + idot u (List.replicate n 0) = 0
    rw [idot_replicate0 u n, Int.mul_zero, Int.add_zero]

/-- A pivot row or none. -/
theorem pivot_split : ∀ (L : List (List Int)),
    (∃ pre r post, L = pre ++ r :: post ∧ r.headD 0 ≠ 0) ∨ (∀ s ∈ L, s.headD 0 = 0)
  | [] => Or.inr fun _ h => nomatch h
  | r :: L =>
    if h : r.headD 0 = 0 then
      match pivot_split L with
      | Or.inl ⟨pre, r', post, e, h'⟩ => Or.inl ⟨r :: pre, r', post, by rw [e]; rfl, h'⟩
      | Or.inr h' => Or.inr fun s hs => by
          rcases List.mem_cons.1 hs with rfl | hs'
          · exact h
          · exact h' s hs'
    else Or.inl ⟨[], r, L, rfl, h⟩

/-- **Fewer rows than columns: a nonzero integer kernel vector.** -/
theorem int_kernel : ∀ (m : Nat) (L : List (List Int)), L.length < m → (∀ r ∈ L, r.length = m) →
    ∃ y : List Int, y.length = m ∧ (∀ r ∈ L, idot r y = 0) ∧ 0 < idot y y
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, L, hL, hr =>
    match pivot_split L with
    | Or.inr hz => by
      refine ⟨1 :: List.replicate m 0, by rw [List.length_cons, List.length_replicate], ?_, ?_⟩
      · intro r hm
        have hr0 := hz r hm
        match r, hr0 with
        | [], _ => rfl
        | x :: t, hx =>
          show x * 1 + idot t (List.replicate m 0) = 0
          rw [idot_replicate0 t m, Int.add_zero, Int.mul_one]; exact hx
      · show 0 < 1 * 1 + idot (List.replicate m 0) (List.replicate m 0)
        exact Int.add_pos_of_pos_of_nonneg (by decide) (idot_self_nonneg _)
    | Or.inl ⟨pre, r, post, e, hp⟩ => by
      subst e
      match r, hp, hr with
      | [], hp, _ => exact absurd rfl hp
      | a0 :: t0, hp, hr =>
        have ha0 : a0 ≠ 0 := hp
        have hmem : ∀ s, s ∈ pre ++ (a0 :: t0) :: post → s = a0 :: t0 ∨ s ∈ pre ++ post := by
          intro s hs
          rcases List.mem_append.1 hs with h | h
          · exact Or.inr (List.mem_append.2 (Or.inl h))
          · rcases List.mem_cons.1 h with h | h
            · exact Or.inl h
            · exact Or.inr (List.mem_append.2 (Or.inr h))
        have hlen : ∀ s ∈ pre ++ post, s.length = m + 1 := fun s h => hr s (by
          rcases List.mem_append.1 h with h | h
          · exact List.mem_append.2 (Or.inl h)
          · exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ h)))
        have ht0 : t0.length = m := Nat.succ.inj (hr _ (List.mem_append.2 (Or.inr (List.mem_cons_self ..))))
        have hL' : ((pre ++ post).map (ielim a0 t0)).length < m := by
          rw [List.length_map, List.length_append]
          have : (pre ++ (a0 :: t0) :: post).length = pre.length + post.length + 1 := by
            rw [List.length_append, List.length_cons, Nat.add_assoc]
          rw [this] at hL; exact Nat.lt_of_succ_lt_succ hL
        have hr' : ∀ s ∈ (pre ++ post).map (ielim a0 t0), s.length = m := by
          intro s hs
          rcases List.mem_map.1 hs with ⟨s0, h0, rfl⟩
          have hl := hlen s0 h0
          match s0, hl with
          | b :: u, hl =>
            show (icomb2 a0 b u t0).length = m
            rw [icomb2_len a0 b u t0 (by rw [ht0]; exact Nat.succ.inj hl)]; exact Nat.succ.inj hl
        obtain ⟨z, hzl, hz0, hzp⟩ := int_kernel m _ hL' hr'
        refine ⟨(-idot t0 z) :: z.map (fun x => a0 * x), by rw [List.length_cons, List.length_map, hzl], ?_,
          idot_head a0 z hzp ha0 _⟩
        intro s hs
        rcases hmem s hs with rfl | hs'
        · show a0 * -idot t0 z + idot t0 (z.map (fun x => a0 * x)) = 0
          rw [idot_scale]; iring
        · have hl := hlen s hs'
          match s, hl with
          | b :: u, hl =>
            have h1 := hz0 _ (List.mem_map.2 ⟨b :: u, hs', rfl⟩)
            have h2 : idot (icomb2 a0 b u t0) z = a0 * idot u z - b * idot t0 z :=
              idot_comb a0 b u t0 z (by rw [ht0]; exact Nat.succ.inj hl)
            have h3 : a0 * idot u z - b * idot t0 z = 0 := by rw [← h2]; exact h1
            show b * -idot t0 z + idot u (z.map (fun x => a0 * x)) = 0
            rw [idot_scale]
            calc b * -idot t0 z + a0 * idot u z = a0 * idot u z - b * idot t0 z := by iring
              _ = 0 := h3

/-- `Σ_a y_a v_a` (columns of length `k`). -/
def icomb (k : Nat) : List (List Int) → List Int → List Int
  | v :: V, b :: y => icomb2 b (-1) v (icomb k V y)
  | _, _ => List.replicate k 0

theorem icomb_len (k : Nat) : ∀ (V : List (List Int)) (y : List Int), (∀ v ∈ V, v.length = k) → (icomb k V y).length = k
  | [], _, _ => List.length_replicate ..
  | _ :: _, [], _ => List.length_replicate ..
  | v :: V, b :: y, h => by
    show (icomb2 b (-1) v (icomb k V y)).length = k
    rw [icomb2_len _ _ _ _ (by rw [h v (List.mem_cons_self ..), icomb_len k V y (fun w hw => h w (List.mem_cons_of_mem _ hw))])]
    exact h v (List.mem_cons_self ..)

/-- **Constraints restrict to the subspace**: `⟨ℓ, Σ_a y_a v_a⟩ = Σ_a y_a ⟨ℓ, v_a⟩`. -/
theorem idot_icomb (k : Nat) (l : List Int) : ∀ (V : List (List Int)) (y : List Int), (∀ v ∈ V, v.length = k) →
    idot l (icomb k V y) = idot (V.map (idot l)) y
  | [], _, _ => idot_replicate0 l k
  | _ :: _, [], _ => by show idot l (List.replicate k 0) = 0; exact idot_replicate0 l k
  | v :: V, b :: y, h => by
    have hl : v.length = (icomb k V y).length := by
      rw [h v (List.mem_cons_self ..), icomb_len k V y (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    have e1 : idot (icomb2 b (-1) v (icomb k V y)) l = b * idot v l - (-1) * idot (icomb k V y) l :=
      idot_comb b (-1) v _ l hl
    have comm : ∀ (u w : List Int), idot u w = idot w u := by
      intro u; induction u with
      | nil => intro w; show (0 : Int) = idot w []; rw [idot_nil_r]
      | cons x u ih => intro w; match w with
        | [] => rfl
        | y :: w => show x * y + idot u w = y * x + idot w u; rw [ih w, Int.mul_comm]
    show idot l (icomb2 b (-1) v (icomb k V y)) = idot l v * b + idot (V.map (idot l)) y
    rw [comm l (icomb2 b (-1) v (icomb k V y)), e1, comm (icomb k V y) l, idot_icomb k l V y (fun w hw => h w (List.mem_cons_of_mem _ hw)), comm v l]
    iring

end Cx

end TDLean.Constructive
