import IGBlueprint.Lib.N38_1FinSng

/-!
# Node 38.1: a triple point

`tripleStep`: after the cut at `-1` a side of the future is on the arc. By density the future has a double point on the open
arc, and the past visits it as well.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_1Fin (parts tn mob_tn)
open IGBlueprint.Lib.N19_1Rep (ccl)
open IGBlueprint.Lib.N19_3Fin (arcLaw)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {K : ℝ} {w : Word} {c d : Curve}

local notation "cl" => closure (half : Set Sph)

theorem vis_one {δ : ℝ} {z : Sph} : Vis c δ 1 z ↔ z ∈ c.trace := by
  refine ⟨fun h => vis_trace h one_pos, fun h => ?_⟩
  obtain ⟨-, -, t, h1, h2, -⟩ := many_one h
  exact ⟨t, h1, h2, fun i hi => absurd hi (by omega)⟩

/-- An interior double point of the second path on the first one. -/
theorem measurable_hit : MeasurableSet {x : Curve × Curve | ∃ z ∈ half, z ∈ x.1.trace ∧ Many x.2 2 z} := by
  obtain ⟨F, h1, -, h3, -⟩ := N1_1.isOpen_half.exists_iUnion_isClosed
  have e : {x : Curve × Curve | ∃ z ∈ half, z ∈ x.1.trace ∧ Many x.2 2 z} =
      ⋃ n : ℕ, ⋃ j : ℕ, {x | ∃ z, z ∈ F j ∧ Vis x.1 1 1 z ∧ Vis x.2 (1 / ((n : ℝ) + 1)) 2 z} := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, h4, δ, hδ, t, t1, t2, t3⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      rw [← h3] at hz
      obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      exact ⟨n, j, z, hj, vis_one.2 h4, t, t1, t2, fun i hi => hn.le.trans (t3 i hi)⟩
    · rintro ⟨n, j, z, hj, h4, h5⟩
      exact ⟨z, h3 ▸ mem_iUnion.2 ⟨j, hj⟩, vis_one.1 h4, _, by positivity, h5⟩
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun j => (IsClosed.measurableSet ?_)
  refine isClosed_ex (S := {x : (Curve × Curve) × Sph | x.2 ∈ F j ∧ Vis x.1.1 1 1 x.2 ∧
    Vis x.1.2 (1 / ((n : ℝ) + 1)) 2 x.2}) ?_
  have k1 := (isClosed_vis 1 1).preimage (by fun_prop : Continuous fun x : (Curve × Curve) × Sph => (x.1.1, x.2))
  have k2 := (isClosed_vis (1 / ((n : ℝ) + 1)) 2).preimage
    (by fun_prop : Continuous fun x : (Curve × Curve) × Sph => (x.1.2, x.2))
  exact ((h1 j).preimage continuous_snd).inter (k1.inter k2)

/-- Double points at real points of an interval. -/
theorem exists_double (h : ∀ s : Side, s.physicalRay ⊆ closure ({z | Many d 2 z} ∩ s.physicalRay)) {l r : ℝ}
    (hl : 0 ≤ l) (hr : l < r) : ∃ t ∈ Ioo l r, Many d 2 (realPt t) := by
  have h1 : (l + r) / 2 ∈ Side.right.ray := by show 0 < (1 : ℝ) * ((l + r) / 2); linarith
  have h2 := h .right (mem_image_of_mem realPt h1)
  have h3 : (l + r) / 2 ∈ closure (realPt ⁻¹' ({z | Many d 2 z} ∩ Side.right.physicalRay)) := by
    rw [N19_1Rep.inducing_real.closure_eq_preimage_closure_image, mem_preimage]
    refine closure_mono ?_ h2
    rintro z ⟨h4, t, h5, rfl⟩
    exact ⟨t, ⟨h4, t, h5, rfl⟩, rfl⟩
  obtain ⟨t, h4, h5⟩ := mem_closure_iff.1 h3 (Ioo l r) isOpen_Ioo ⟨by linarith, by linarith⟩
  exact ⟨t, h4, h5.1⟩

/-- **The future has a double point on the open arc.** -/
theorem arc_double {a : Curve} {y : ℝ} {h h' : SphereMap} {V V' : Region} {u u' : Word}
    (hc : Cell K a y h h' V V' u u') (hd : d.trace ⊆ cl)
    (hD : ∀ s : Side, s.physicalRay ⊆ closure ({z | Many d 2 z} ∩ s.physicalRay)) :
    ∃ z ∈ half, z ∈ a.trace ∧ Many (d.map h') 2 z := by
  obtain ⟨t₁, h1, m1⟩ := exists_double hD (l := 0) (r := 1 / 2) le_rfl (by norm_num)
  obtain ⟨t₂, h2, m2⟩ := exists_double hD (l := 1 / 2) (r := 1) (by norm_num) (by norm_num)
  have hr := fun t : ℝ => N9_8.realPt_mem_closure_half t
  have hi := hc.strip'.2
  have key : ∀ t ∈ Ioo (0 : ℝ) 1, Many d 2 (realPt t) → h' (realPt t) ≠ realPt y →
      ∃ z ∈ half, z ∈ a.trace ∧ Many (d.map h') 2 z := fun t ht hm hy => by
    have h3 := hc.near t ht
    refine ⟨h' (realPt t), ?_, h3, (chartStep h' d hc.strip'.1.1.2 hi hd _ (hr t) 2).2 hm⟩
    by_contra hn
    have h4 : h' (realPt t) ∈ frontier half := by
      rw [N19_1Rep.hopen.frontier_eq]; exact ⟨hc.arcIn h3, hn⟩
    rcases N17_2Far.frontier_half_cases h4 with h5 | ⟨r, h5⟩
    · exact hc.arcPole (h5 ▸ h3)
    · have h5 : h' (realPt t) = realPt r := h5
      rcases hc.arcReal r (h5 ▸ h3) with rfl | rfl
      · have h6 : h' (realPt t) = h' (pt 0) := by rw [h5, hc.strip'.1.2.1, N17_1Fin.pt_zero_real]
        have h7 := hi (hr t) N17_2Chart.pt_zero_mem h6
        rw [N17_1Fin.pt_zero_real] at h7
        exact ht.1.ne' (N9_8.realPt_injective h7)
      · exact hy h5
  by_cases hy : h' (realPt t₁) = realPt y
  · refine key t₂ ⟨by linarith [h2.1], h2.2⟩ m2 fun he => ?_
    have := N9_8.realPt_injective (hi (hr t₁) (hr t₂) (hy.trans he.symm))
    linarith [h1.2, h2.1]
  · exact key t₁ ⟨h1.1, by linarith [h1.2]⟩ m1 hy

/-- **A triple point.** -/
theorem tripleStep : TripleStep := by
  intro hD K hK w hw hl
  have hK0 : 0 < K := by linarith
  obtain ⟨κ, hκ, hm, h1, h2⟩ := cut_data hK hw hl
  have h3 : ∀ᵐ x ∂(chordal K w).map parts, ∃ z ∈ half, z ∈ x.1.trace ∧ Many x.2 2 z := by
    rw [← h1]
    refine (ae_map_iff measurable_snd.aemeasurable measurable_hit).2 ?_
    refine Measure.ae_compProd_of_ae_ae (measurable_snd measurable_hit) ?_
    filter_upwards [h2] with a ⟨y, h, h', V, V', u, u', hc, he, hF⟩
    have i1 := prob_in hK0 hc.fill.1.1 hc.strip.1.1.2
    have i2 := prob_in hK0 hc.fill'.1.1 hc.strip'.1.1.2
    have i3 := StageLaw.isProbabilityMeasure_chordal hK0 hc.fill'.1.1
    have ht := N3_2.ae_trace hK0 hc.fill'.1.1
    have h4 : ∀ᵐ q ∂inChart h' (chordal K u'), ∃ z ∈ half, z ∈ a.trace ∧ Many q 2 z :=
      N19_1Cor.frame_ae (N17_2Chart.aemeasurable_map ccl hc.strip'.1.1.2 ht) (by
        filter_upwards [ht, hD K hK u' hc.fill'] with d k1 k2
        exact arc_double hc k1 k2)
    have q2 : Measure.QuasiMeasurePreserving Prod.snd ((inChart h (chordal K u)).prod (inChart h' (chordal K u')))
      (inChart h' (chordal K u')) := Measure.quasiMeasurePreserving_snd
    rw [he, chordIn, chordIn] at hF ⊢
    filter_upwards [hF, q2.ae h4] with x k1 ⟨z, k2, k3, k4⟩
    exact ⟨z, k2, k1.arc k3, k4⟩
  filter_upwards [ae_of_ae_map (N19_1Rep.joint_law hK hw).1 h3, N19_1Cor.fill_facts (by linarith) hw]
    with c ⟨z, k1, k2, k3⟩ h5
  obtain ⟨g1, g2, -⟩ := join_parts h5
  obtain ⟨ζ, hζ, rfl⟩ := mob_tn.half.surjOn k1
  refine ⟨ζ, hζ, (chartStep tn c mob_tn.cont.continuousOn mob_tn.bij.1.injOn h5.half.2.2 _ (subset_closure hζ) 3).1 ?_⟩
  rw [g2]
  refine join_many (g1.finish.trans g1.start.symm) (fun he => ?_) k2 k3
  rw [g1.finish, N17_1Fin.pt_zero_real] at he
  exact N7_3Fin.realPt_not_half 0 (he ▸ k1)

end IGBlueprint.Lib.N38_1Fin
