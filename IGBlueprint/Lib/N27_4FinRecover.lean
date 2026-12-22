import IGBlueprint.GateLines
import IGBlueprint.S27Secant
import IGBlueprint.Lib.N24_1FinLaw
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N5_2FinF

/-!
# Node 27.4: the path up to the unit circle is read from the field of the cap of radius two

`through_outer`: for a chord from `0` in the closed half-plane, the first time outside the open
disc of radius `R` is the first time on the edge of the half-disc cap. `recovers_reference`:
the law of the cut path and the restricted field recovers the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint

theorem firstTime_eq_of_cofinal {c : Curve} {A B : Set Sph} (hAB : A ⊆ B)
    (h : ∀ t ∈ unitInterval, c.run t ∈ B → ∃ s ∈ unitInterval, s ≤ t ∧ c.run s ∈ A) :
    c.firstTime A = c.firstTime B := by
  have hbdA : BddBelow (insert (1 : ℝ) {t ∈ unitInterval | c.run t ∈ A}) :=
    ⟨0, by rintro _ (rfl | hx); exacts [zero_le_one, hx.1.1]⟩
  have hbdB : BddBelow (insert (1 : ℝ) {t ∈ unitInterval | c.run t ∈ B}) :=
    ⟨0, by rintro _ (rfl | hx); exacts [zero_le_one, hx.1.1]⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf (insert_nonempty _ _) ?_
    rintro t (rfl | ht)
    · exact csInf_le hbdA (mem_insert _ _)
    · obtain ⟨s, hs, hst, hsA⟩ := h t ht.1 ht.2
      exact (csInf_le hbdA (mem_insert_of_mem _ ⟨hs, hsA⟩)).trans hst
  · exact csInf_le_csInf hbdB (insert_nonempty _ _)
      (insert_subset_insert fun t ht => ⟨ht.1, hAB ht.2⟩)

theorem closure_half_im' {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := by
  have hcl : IsClosed (pt '' {z : ℂ | z.im < 0})ᶜ :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _
      (isOpen_lt Complex.continuous_im continuous_const)).isClosed_compl
  have hsub : half ⊆ (pt '' {z : ℂ | z.im < 0})ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, he⟩
    rw [OnePoint.coe_injective he] at hv
    exact absurd (show 0 < w.im from hw) (not_lt.2 (le_of_lt hv))
  by_contra hne
  exact hcl.closure_subset_iff.2 hsub h ⟨z, not_le.1 hne, rfl⟩

theorem isClosed_pt_closedBall (R : ℝ) : IsClosed (pt '' Metric.closedBall (0 : ℂ) R) :=
  ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed

/-- **The exit of the disc is on the edge of the cap.** -/
theorem through_outer {c : Curve} (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half) {R : ℝ}
    (hR : 0 < R) :
    c.through (N6_3Nest.semiCap R).edge.trace = c.through (outerCircle R) := by
  have hrc := N17_2Window.continuous_run c
  have hcl := N24_1Fin.isClosed_outer R
  suffices h : c.firstTime (N6_3Nest.semiCap R).edge.trace = c.firstTime (outerCircle R) by
    unfold Curve.through; rw [h]
  refine firstTime_eq_of_cofinal ?_ ?_
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := N6_3Nest.mem_arc_trace hx
    rw [N24_1Fin.pt_mem_outer, N6_3Nest.norm_arcF hR.le]
  · intro t ht htB
    set S := {s ∈ Icc (0 : ℝ) t | c.run s ∈ outerCircle R} with hS
    have hSc : IsCompact S := (isCompact_Icc).inter_right (hcl.preimage hrc)
    have hSn : S.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, htB⟩
    have hm := hSc.sInf_mem hSn
    set s := sInf S with hs
    have hsI : s ∈ unitInterval := ⟨hm.1.1, hm.1.2.trans ht.2⟩
    have hs0 : 0 < s := by
      rcases hm.1.1.lt_or_eq with h | h
      · exact h
      · exfalso
        have := hm.2
        rw [← h, show c.run 0 = pt 0 from h0, N24_1Fin.pt_mem_outer, norm_zero] at this
        exact absurd this (not_le.2 hR)
    have hin : ∀ u ∈ Ico (0 : ℝ) s, c.run u ∈ pt '' Metric.closedBall (0 : ℂ) R := by
      intro u hu
      by_contra hne
      have hu' : u ∈ S := ⟨⟨hu.1, hu.2.le.trans hm.1.2⟩, fun hx => hne
        (image_mono Metric.ball_subset_closedBall hx)⟩
      exact absurd (csInf_le hSc.bddBelow hu') (not_le.2 hu.2)
    have hsc : c.run s ∈ pt '' Metric.closedBall (0 : ℂ) R := by
      have hsm : s ∈ closure (Ico (0 : ℝ) s) := by
        rw [closure_Ico hs0.ne]; exact ⟨hs0.le, le_rfl⟩
      exact (isClosed_pt_closedBall R).closure_subset_iff.2 (by rintro _ ⟨u, hu, rfl⟩; exact hin u hu)
        (image_closure_subset_closure_image hrc ⟨s, hsm, rfl⟩)
    obtain ⟨z, hz, hze⟩ := hsc
    have hz1 : R ≤ ‖z‖ := by
      have := hm.2
      rwa [← hze, N24_1Fin.pt_mem_outer] at this
    have hz2 : ‖z‖ = R := le_antisymm (mem_closedBall_zero_iff.1 hz) hz1
    have him : 0 ≤ z.im := closure_half_im' (hze ▸ hc ⟨s, hsI, rfl⟩)
    exact ⟨s, hsI, hm.1.2, hze ▸ N6_3Nest.pt_mem_arc_trace hz2 him⟩

/-- **The reference law of the cap recovers its path from its field.** -/
theorem recovers_reference {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ready) :
    Recovers (localReference k w) Prod.snd Prod.fst := by
  have hN := N5_2Fin.nst_valid (one_pos : (0 : ℝ) < 1) one_lt_two (by norm_num : (2 : ℝ) < 3)
  obtain ⟨G, hGm, hG⟩ := N37_3.exists_atOpening hk hw hN
  have hMC := N37_3.MC k w (N5_2Fin.nst 1 2 3) hN
  have hrm : Measurable (restrictField (hCap 2) : HField → Fld (hCap 2)) :=
    N2_3R.measurable_restrictField (N24_1Fin.hCap_le_hWin _)
  have e : localReference k w = (paired k w).map fun x : Curve × HField =>
      (x.1.through (N5_2Fin.nst 1 2 3).inner.edge.trace, restrictField (hCap 2) x.2) := by
    unfold localReference
    refine Measure.map_congr ?_
    filter_upwards [N37_3.ae_paired_geom hk hw.1] with x hx
    rw [show x.1.through (N5_2Fin.nst 1 2 3).inner.edge.trace = _ from
      through_outer hx.1 hx.2 one_pos]
  refine ⟨measurable_snd.aemeasurable, G, hGm, ?_⟩
  rw [e]
  exact (ae_map_iff (p := fun y : Curve × Fld (hCap 2) => G y.2 = y.1)
    (hMC.prodMk (hrm.comp measurable_snd).aemeasurable)
    (measurableSet_eq_fun (hGm.comp measurable_snd) measurable_fst)).2 hG

end IGBlueprint.Lib.N27_4Fin
