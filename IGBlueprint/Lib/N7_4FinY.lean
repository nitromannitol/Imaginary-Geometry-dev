import IGBlueprint.Lib.N7_4FinX

/-!
# Node 7.4: the state after a piece, seen from the region beyond the piece

`inner_gen`: the word of the second line in the pocket of the first. `match_next`: the state of the pass
after a piece has the same value as the starting state in the region beyond this piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Cst Emb Fit Side1 Stop Trav Cls closed_cases realPt_mem realPt_inj sign_ne sign_opp realPt_zero
  shut realPt_not_half)
open IGBlueprint.Lib.N8_1Fin (bk fill_bk bk_congr ch arcOf actS conS sit nxt mvW)
open IGBlueprint.Lib.N3_2 (fillChart)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {w : Word} {e : ℝ}

/-- **The word of the second line in the pocket of the first**: nothing below `avoid k` on the opposite
side, and at the root the partial sum of the side `s` is that of the ambient word. -/
theorem inner_gen (hk : ordinary k) (hlow : Low k s w e) {m : Curve} (hm : Line m) (hg : m ∈ Gd s)
    {x₀ : ℝ} (hx : (pk s m).chart (realPt x₀) = realPt e) (h0 : 0 ≤ s.sign * x₀) :
    Cls k s (wdOf k (hin k s w m) x₀) ∧
      (wdOf k (hin k s w m) x₀).cum s 0 = (oword k s w e).cum s 0 := by
  have hq := side1_pk hm hg
  have hqs := pk_side hq
  have hray : (pk s m).side.ray = s.ray := by rw [hqs]
  have hsq := N7_3Fin.sign_sq s
  have hmono : ∀ y ∈ s.ray, ∀ z ∈ s.ray, y < z → (pk s m).atReal y < (pk s m).atReal z := by
    have h3 := atReal_mono hq.chord
    rw [hray] at h3
    exact fun y hy z hz h => h3 hy hz h
  have hin' : ∀ y ∈ s.ray, (pk s m).pocketHeights w k y = w.heights k ((pk s m).atReal y) := fun y hy => by
    unfold Pocket.pocketHeights
    rw [ite_eq_left (by rw [hray]; exact hy)]
  have hstp : Stp (hin k s w m) := (stp_pocket hq.chord w k).add (hh k s)
  have hat : (pk s m).atReal x₀ = e := by unfold Pocket.atReal; rw [hx]; rfl
  -- the order on the ray, with the root
  have hms : ∀ y, 0 < s.sign * y → s.sign * x₀ < s.sign * y → s.sign * e < s.sign * (pk s m).atReal y := by
    intro y hy hxy
    rcases h0.lt_or_eq with h1 | h1
    · rw [← hat]
      cases s
      · have := hmono y hy x₀ h1 (by simp only [Side.sign] at hxy; linarith)
        simp only [Side.sign]; linarith
      · have := hmono x₀ h1 y hy (by simp only [Side.sign] at hxy; linarith)
        simp only [Side.sign]; linarith
    · have h2 : x₀ = 0 := (mul_eq_zero.1 h1.symm).resolve_left (sign_ne s)
      have h3 : e = 0 := by
        rw [h2, realPt_zero, hq.ends.1, ← realPt_zero] at hx
        exact (realPt_inj hx).symm
      rw [h3, mul_zero]
      exact (pk_ray hm hg hy).2
  refine ⟨⟨wdOf_ordered _ _ _, fun r hr => ?_⟩, ?_⟩
  · obtain ⟨S, hS, hlow⟩ := hlow
    refine cum_ge hk.1 hstp hr ?_
    have hfin : ((pk s m).atReal ⁻¹' S ∩ s.ray).Finite := by
      refine Set.Finite.of_finite_image (f := (pk s m).atReal) (hS.subset ?_) ?_
      · rintro _ ⟨y, hy, rfl⟩; exact hy.1
      · intro y hy z hz h
        rcases lt_trichotomy y z with h3 | h3 | h3
        · exact absurd h (hmono y hy.2 z hz.2 h3).ne
        · exact h3
        · exact absurd h (hmono z hz.2 y hy.2 h3).ne'
    filter_upwards [sgn_fin s.opp x₀ r hfin, self_mem_nhdsWithin] with z hz hzr
    have hz0 : 0 < z := lt_of_le_of_lt hr hzr
    show lam k * (1 + avoid k) ≤ s.opp.sign * ((pk s m).pocketHeights w k (s.opp.sign * z + x₀) + hh k s)
    by_cases hy : s.opp.sign * z + x₀ ∈ s.ray
    · rw [hin' _ hy]
      have hy' : 0 < s.sign * (s.opp.sign * z + x₀) := hy
      have hx0 : 0 < s.sign * x₀ := by
        rw [sign_opp] at hy'
        have h4 : s.sign * (-s.sign * z + x₀) = s.sign * x₀ - (s.sign * s.sign) * z := by ring
        rw [h4, hsq] at hy'; linarith
      have hlt : s.sign * (pk s m).atReal (s.opp.sign * z + x₀) < s.sign * e := by
        rw [← hat]
        cases s
        · have := hmono _ hx0 _ hy (by simp only [Side.sign, Side.opp]; linarith)
          simp only [Side.sign] at this ⊢; linarith
        · have := hmono _ hy _ hx0 (by simp only [Side.sign, Side.opp]; linarith)
          simp only [Side.sign] at this ⊢; linarith
      have h3 := hlow _ (fun hm => hz ⟨hm, hy⟩) (pk_ray hm hg hy').2 hlt
      rw [sign_opp]
      rw [sign_opp] at h3
      set v := w.heights k ((pk s m).atReal (-s.sign * z + x₀)) with hv
      unfold hh avoid
      rw [lp_eq hk.1]
      have h4 : -s.sign * (v + -(s.sign * (2 * (lam k * k / 4)))) =
          -(s.sign * v) + (s.sign * s.sign) * (lam k * k / 2) := by ring
      rw [h4, hsq]
      linarith
    · unfold Pocket.pocketHeights
      rw [ite_eq_right (by rw [hray]; exact hy), hqs, bank_height hk.1, sign_opp]
      have h4 : -s.sign * -(s.sign * lam k * (1 + avoid k)) = (s.sign * s.sign) * (lam k * (1 + avoid k)) := by
        ring
      rw [h4, hsq, one_mul]
  · -- the same heights just beyond the root
    have n1 := near_word hk.1 hstp x₀ s (le_refl (0 : ℝ))
    have n2 := near_word hk.1 (stp_up (k := k) (s := s) w) e s (le_refl (0 : ℝ))
    rw [← oword_eq] at n2
    have hcont : ContinuousAt (pk s m).atReal x₀ := rv_cont hq.emb x₀
    have h3 : Tendsto (fun z : ℝ => s.sign * ((pk s m).atReal (s.sign * z + x₀) - e)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have t0 := sgn_tend s x₀ 0
        rw [mul_zero, zero_add] at t0
        have t1 := (hcont.tendsto.comp t0).sub_const e
        rw [hat, sub_self] at t1
        simpa using t1.const_mul s.sign
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have hz0 : 0 < z := hz
        have h4 : s.sign * (s.sign * z + x₀) = z + s.sign * x₀ := by
          rw [mul_add, ← mul_assoc, hsq, one_mul]
        have := hms (s.sign * z + x₀) (by rw [h4]; linarith) (by rw [h4]; linarith)
        show 0 < s.sign * ((pk s m).atReal (s.sign * z + x₀) - e)
        linarith [mul_sub s.sign ((pk s m).atReal (s.sign * z + x₀)) e]
    obtain ⟨z, hz, g1, g2⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (n1.and (h3.eventually n2))).exists
    have hz0 : 0 < z := hz
    have h4 : s.sign * (s.sign * z + x₀) = z + s.sign * x₀ := by rw [mul_add, ← mul_assoc, hsq, one_mul]
    have h5 : s.sign * z + x₀ ∈ s.ray := by show 0 < s.sign * _; rw [h4]; linarith
    have h6 : s.sign * (s.sign * ((pk s m).atReal (s.sign * z + x₀) - e)) + e = (pk s m).atReal (s.sign * z + x₀) := by
      rw [← mul_assoc, hsq, one_mul, sub_add_cancel]
    rw [h6, ← hin' _ h5] at g2
    have h7 : s.sign * lam k * (1 + (wdOf k (hin k s w m) x₀).cum s 0) =
        s.sign * lam k * (1 + (oword k s w e).cum s 0) := g1.symm.trans g2
    have h8 := mul_left_cancel₀ (mul_ne_zero (sign_ne s) (lam_pos hk.1).ne') h7
    linarith

/-- The words of the second line in the pocket and in the half-plane are ready together. -/
theorem inner_ready (hk : ordinary k) (hlow : Low k s w e) {m : Curve} (hm : Line m) (hg : m ∈ Gd s)
    {x₀ : ℝ} (hx : (pk s m).chart (realPt x₀) = realPt e) (h0 : 0 ≤ s.sign * x₀) :
    (wdOf k (hin k s w m) x₀).ready ↔ -2 < (oword k s w e).cum s 0 := by
  obtain ⟨h1, h2⟩ := inner_gen hk hlow hm hg hx h0
  rw [N42_1Fin.ready_iff, ← h2]
  refine ⟨fun h => h.2 s, fun h => ⟨h1.1, fun σ => ?_⟩⟩
  have h3 : -2 < avoid k := by unfold avoid; linarith [hk.1]
  rcases (show σ = s ∨ σ = s.opp by cases σ <;> cases s <;> simp [Side.opp]) with rfl | rfl
  · exact h
  · exact h3.trans_le (h1.2 0 le_rfl)

end IGBlueprint.Lib.N7_4Fin
