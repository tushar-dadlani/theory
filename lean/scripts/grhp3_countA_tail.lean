/-- **`|Λ_3| ≥ 1/10` on the boundary of the rectangle.** -/
theorem bdA : BdLowF rA FG eA :=
  bdlow_of_sides (F3Line.E.holo rA_bd) rA_bd sBA_ok sRA_ok sTA_ok sLA_ok

/-- **The winding number of `Λ_3` around the rectangle is `0`.** -/
theorem windA : Eqv (windI (F3Line.E.holo rA_bd) (2 * (2 * eA + 1) + 1 + 1) rA_bd) (c2pi * ofR (R.ofQ (mq 0))) :=
  wind_count (F3Line.E.holo rA_bd) rA_bd (by decide) (Nat.le_refl _) bdA sBA_ok sRA_ok sTA_ok sLA_ok
    (d1 := 0) (d2 := 0) (d3 := 0) (d4 := 0) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem rA_x1 : Q.Eqv rA.x1 (invSucc 3 + -(mq 3 * invSucc 3)) := by decide
theorem rA_x2 : Q.Eqv rA.x2 (invSucc 3 + mq 3 * invSucc 3) := by decide
theorem rA_y1 : Q.Eqv rA.y1 (0 + -(1 : Q)) := by decide
theorem rA_y2 : Q.Eqv rA.y2 (0 + (1 : Q)) := by decide

theorem hinA : ∀ z, rA.In z → R.Le (norm (z + -ctr (invSucc 3) 0)) (R.ofQ (mq (6 + 1) * invSucc 3)) := fun z hz =>
  R.le_trans (R.add_le_add (abs_le_half_width (c := invSucc 3) (e := mq 3 * invSucc 3)
    (R.le_of_eqv_of_le (R.eqv_symm (R.ofQ_eqv rA_x1)) hz.1.1) (R.le_of_le_of_eqv hz.1.2 (R.ofQ_eqv rA_x2)))
    (abs_le_half_width (c := 0) (e := 1) (R.le_of_eqv_of_le (R.eqv_symm (R.ofQ_eqv rA_y1)) hz.2.1)
      (R.le_of_le_of_eqv hz.2.2 (R.ofQ_eqv rA_y2))))
    (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (by decide)))

/-- **`F(z) = Λ_3(3/4 + z)` has no zero in the rectangle `[−1/2, 1] × [−1, 1]`.** -/
theorem FG_nozeroA {z : Cx} (hz : rA.In z) (h0 : Eqv (FG z) (ofR (R.ofQ 0))) : False := by

  have hmar := margin_sides (F3Line.E.holo rA_bd) bdA hz h0
  obtain ⟨j, hj, _⟩ := zero_listed rA_bd (by decide) hinA (A := 0) 0 (F3Line.E.holo rA_bd)
    (fun H => F3Line.E.holo (bigSq_bd (B0 := 1) (by decide) (by decide) H)) (fun _ => ZPt.ofMargin rA_bd hz hmar)
    (fun i hi => absurd hi (Nat.not_lt_zero _)) (fun i _ hi => absurd hi (Nat.not_lt_zero _)) bdA windA hz h0
  exact absurd hj (Nat.not_lt_zero _)

/-- **GRH for `E_3 : y² = x³ − 9x`, first rung: `Λ(E_3, w)` has no zero with `1/4 ≤ Re w ≤ 7/4`, `|Im w| ≤ 1`.**
  `Λ(E_3, ·)` is the completed `L`-function of `L_Wp_cf` (`w = s`, functional equation `w ↦ 2 − w`); the rectangle
  contains the part `1/2 < Re w < 3/2`, `|Im w| ≤ 1` of the critical strip, the real segment included. -/
theorem E3_nozero_lowG {w : Cx} (h1 : R.Le (R.ofQ ⟨1, 4, by decide⟩) w.re) (h2 : R.Le w.re (R.ofQ ⟨7, 4, by decide⟩))
    (h3 : R.Le (R.ofQ (-1)) w.im) (h4 : R.Le w.im (R.ofQ 1))
    (h0 : Eqv (LamP 3 (rootNP 3) (cP 3) (cP_bd (by decide)) w) (ofR (R.ofQ 0))) : False := by
  have hr : rootNP 3 = 1 := by decide
  rw [hr] at h0
  have e : Eqv (z34 + ofR (R.ofQ (mq 1)) * (w + -z34)) w :=
    ⟨RE.eqv [w.re, w.im] (e1 := .add (.const ⟨3, 4, by decide⟩) (.add (.mul (.const (mq 1))
        (.add (.var 0) (.neg (.const ⟨3, 4, by decide⟩)))) (.neg (.mul (.const 0) (.add (.var 1) (.neg (.const 0)))))))
        (e2 := .var 0) fun v => by qrcG,
      RE.eqv [w.re, w.im] (e1 := .add (.const 0) (.add (.mul (.const (mq 1)) (.add (.var 1) (.neg (.const 0))))
        (.mul (.const 0) (.add (.var 0) (.neg (.const ⟨3, 4, by decide⟩)))))) (e2 := .var 1) fun v => by qrcG⟩
  refine FG_nozeroA (z := w + -z34) ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ (eqv_trans (LamP3_resp e) h0)
  · show R.Le (R.ofQ ⟨-1, 2, by decide⟩) (w.re + -R.ofQ ⟨3, 4, by decide⟩)
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ⟨-1, 2, by decide⟩)
      (e2 := .add (.const ⟨1, 4, by decide⟩) (.neg (.const ⟨3, 4, by decide⟩))) fun v => by qrcG))
      (R.add_le_add h1 (R.le_refl _))
  · show R.Le (w.re + -R.ofQ ⟨3, 4, by decide⟩) (R.ofQ ⟨1, 1, by decide⟩)
    exact R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const ⟨7, 4, by decide⟩) (.neg (.const ⟨3, 4, by decide⟩))) (e2 := .const ⟨1, 1, by decide⟩)
      fun v => by qrcG))
  · show R.Le (R.ofQ (-1)) (w.im + -R.ofQ 0)
    exact R.le_trans h3 (R.le_of_eqv (RE.eqv [w.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0)))
      fun v => by qrcG))
  · show R.Le (w.im + -R.ofQ 0) (R.ofQ 1)
    exact R.le_trans (R.le_of_eqv (RE.eqv [w.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
      fun v => by qrcG)) h4

end TDLean.Millennium.BSD.MCx
