import IGBlueprint.Lib.N61_4FinDefs

/-!
# Node 61.4: `NullAt` is invariant under `z ↦ -1/z`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N61_4Fin

/-- **Step 6.** -/
theorem moveStep : MoveStep := by
  rintro A E z hz ⟨O, hO, D, hD, hM⟩
  set f : ℂ → ℂ := fun w => -w⁻¹ with hf
  have hff : ∀ w, f (f w) = w := fun w => by simp [hf, inv_neg]
  have hc : ∀ w, w ≠ 0 → ContinuousAt f w := fun w hw => (continuousAt_inv₀ hw).neg
  have hd : ∀ w, w ≠ 0 → DifferentiableAt ℂ f w := fun w hw => (differentiableAt_inv hw).neg
  have hz' : f z ≠ 0 := neg_ne_zero.2 (inv_ne_zero hz)
  have hne : IsOpen {w : ℂ | w ≠ 0} := isOpen_ne
  refine ⟨f ⁻¹' O ∩ {w | w ≠ 0}, inter_mem ((hc _ hz') (by rwa [hff])) (hne.mem_nhds hz'),
    fun i => {w | w ≠ 0} ∩ f ⁻¹' D i, fun i => ?_, fun M hMO hMc hMA => ?_⟩
  · obtain ⟨h1, v, h2, h3, h4⟩ := hD i
    have hoD : IsOpen ({w : ℂ | w ≠ 0} ∩ f ⁻¹' D i) :=
      ContinuousOn.isOpen_inter_preimage (fun w hw => (hc w hw).continuousWithinAt) hne h1
    refine ⟨hoD, v ∘ f, LQGMetric.harmonicOnNhd_comp_holo h1 hoD h2 (fun w hw => (hd w hw.1).differentiableWithinAt)
      fun w hw => hw.2, fun w hw => h3 _ hw.2, ?_⟩
    rintro e ⟨heE, heO, he0⟩
    refine (h4 (f e) ⟨heE, heO⟩).comp (tendsto_nhdsWithin_iff.2 ⟨(hc e he0).mono_left nhdsWithin_le_nhds, ?_⟩)
    exact eventually_nhdsWithin_of_forall fun w hw => hw.2
  · obtain ⟨i, hi⟩ := hM (f '' M) (by rintro _ ⟨w, hw, rfl⟩; exact (hMO hw).1)
      (hMc.image _ fun w hw => (hc w (hMO hw).2).continuousWithinAt) (by
        rw [disjoint_left]
        rintro _ ⟨w, hw, rfl⟩ h
        exact disjoint_left.1 hMA hw h)
    exact ⟨i, fun w hw => ⟨(hMO hw).2, hi ⟨w, hw, rfl⟩⟩⟩

end IGBlueprint.Lib.N61_4Fin
