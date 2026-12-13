import Target

theorem wishpool_solution : wishpool_target_prop := by
  intro h w hh hn tiles htiling hsmall t ht hseven
  obtain ⟨_, hleft, hbottom, hright, htop⟩ := htiling.1 t ht
  have htop7 : t.bottom + 7 ≤ (h : ℝ) := by simpa [hseven] using htop
  have hge : 7 ≤ h := by
    have hr : (7 : ℝ) ≤ (h : ℝ) := by linarith
    exact_mod_cast hr
  have h8 : h = 8 := by omega
  have hb1 : t.bottom ≤ 1 := by
    have hr : t.bottom + 7 ≤ (8 : ℝ) := by simpa [h8] using htop7
    linarith
  let x : ℝ := t.left + 1 / 2
  have hx0 : 0 ≤ x := by dsimp [x]; linarith
  have hxw : x < (w : ℝ) := by
    have hr : t.left + 7 ≤ (w : ℝ) := by simpa [hseven] using hright
    dsimp [x]
    linarith
  have htx0 : t.left ≤ x := by dsimp [x]; linarith
  have htx1 : x < t.left + (t.side : ℝ) := by
    dsimp [x]
    simp only [hseven, Nat.cast_ofNat]
    linarith
  have same (y : ℝ) (hy0 : 0 ≤ y) (hyh : y < (h : ℝ))
      (u : SquareTile) (hu : u ∈ tiles)
      (huc : u.covers x y) (htc : t.covers x y) : u = t := by
    obtain ⟨v, _, hv⟩ := htiling.2 x y hx0 hxw hy0 hyh
    exact (hv u ⟨hu, huc⟩).trans (hv t ⟨ht, htc⟩).symm
  by_cases hb0 : t.bottom = 0
  · have hy0 : (0 : ℝ) ≤ 15 / 2 := by norm_num
    have hyh : (15 / 2 : ℝ) < (h : ℝ) := by norm_num [h8]
    obtain ⟨u, ⟨hu, hucov⟩, _⟩ := htiling.2 x (15 / 2) hx0 hxw hy0 hyh
    obtain ⟨_, _, _, _, hutop⟩ := htiling.1 u hu
    have huside : (2 : ℝ) ≤ (u.side : ℝ) := by exact_mod_cast hsmall u hu
    have hubottom : u.bottom ≤ 6 := by
      have hr : u.bottom + (u.side : ℝ) ≤ (8 : ℝ) := by simpa [h8] using hutop
      linarith
    rcases hucov with ⟨hux0, hux1, huy0, huy1⟩
    have hucmid : u.covers x (13 / 2) :=
      ⟨hux0, hux1, by linarith, by linarith⟩
    have htcmid : t.covers x (13 / 2) :=
      ⟨htx0, htx1, by norm_num [hb0], by norm_num [hb0, hseven]⟩
    have heq := same (13 / 2) (by norm_num) (by norm_num [h8]) u hu hucmid htcmid
    subst u
    norm_num [hb0, hseven] at huy1
  · have hbpos : 0 < t.bottom := by
      rcases lt_or_eq_of_le hbottom with hpos | hzero
      · exact hpos
      · exact False.elim (hb0 hzero.symm)
    have hy0 : 0 ≤ t.bottom / 2 := by linarith
    have hyh : t.bottom / 2 < (h : ℝ) := by rw [h8]; linarith
    obtain ⟨u, ⟨hu, hucov⟩, _⟩ := htiling.2 x (t.bottom / 2) hx0 hxw hy0 hyh
    obtain ⟨_, _, hubottom, _, _⟩ := htiling.1 u hu
    have huside : (2 : ℝ) ≤ (u.side : ℝ) := by exact_mod_cast hsmall u hu
    rcases hucov with ⟨hux0, hux1, huy0, huy1⟩
    have hucmid : u.covers x (t.bottom + 1 / 2) :=
      ⟨hux0, hux1, by linarith, by linarith⟩
    have htcmid : t.covers x (t.bottom + 1 / 2) :=
      ⟨htx0, htx1, by linarith, by simp only [hseven, Nat.cast_ofNat]; linarith⟩
    have hz0 : 0 ≤ t.bottom + 1 / 2 := by linarith
    have hzh : t.bottom + 1 / 2 < (h : ℝ) := by rw [h8]; linarith
    have heq := same (t.bottom + 1 / 2) hz0 hzh u hu hucmid htcmid
    subst u
    linarith
