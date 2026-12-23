import IGBlueprint.Lib.N38_2FinDefs

/-!
# Node 38.2 from its steps

`free_map`: a double point of the chord in a chart, on the boundary, comes from a real double point of the half-plane chord,
or from the target. `n38_2_of`: the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N38_1Fin

attribute [-instance] curveTopology

variable {f : SphereMap} {U : Region} {x y : Sph} {K : ℝ} {w : Word} {c : Curve} {A : Region}

local notation "cl" => closure (half : Set Sph)

/-- **The double points in the chart.** -/
theorem free_map (h : Counts c) (hf : StripChart f U x y) (hA : A ⊆ frontier U)
    (hN : ∀ t : ℝ, f (realPt t) ∈ A → ¬ Many c 2 (realPt t)) : Disjoint A (c.map f).multiple := by
  have hfc := hf.1.1.2
  have hsub : c.trace ⊆ cl := h.tr.le
  have hc1 : (c.map f).start ≠ (c.map f).finish := by
    rw [N6_4Fin.start_map_on hsub hfc, N6_4Fin.finish_map_on hsub hfc, h.st, h.fin]
    intro he
    exact OnePoint.coe_ne_infty _ (hf.2 N17_2Chart.pt_zero_mem N17_2Chart.pole_mem he)
  refine disjoint_left.2 fun p hp hm => ?_
  have h1 := hA hp
  rw [(frontier_strip hf).1] at h1
  obtain ⟨z, hz, rfl⟩ := h1
  have h2 := (chartStep f c hfc hf.2 hsub z (frontier_subset_closure hz) 2).1 ((many_iff_one_lt countStep hc1 _).2 hm)
  rcases N17_2Far.frontier_half_cases hz with rfl | ⟨t, ht⟩
  · exact h.one1 h2
  · obtain rfl : z = realPt t := ht
    exact hN t hp h2

/-- **Node 38.2 from its steps.** -/
theorem n38_2_of (hL : LandStep) (hP : PullStep) (hQ : PartStep) (hC : CutOf) (hF : FreeStep)
    (K : ℝ) (w : Word) (hK : 8 ≤ K) (hw : w.filling K) (hl : w.nonneg)
    {Y : Type} [MeasurableSpace Y] (P : Measure Y) (F : Y → SphereMap)
    (U A : Y → Region) (h : ∀ᵐ z ∂P, (∃ x y, StripChart (F z) (U z) x y) ∧
      A z ⊆ frontier (U z) ∧ nullShore (F z) (A z)) :
    ∀ᵐ z ∂P, ∀ᵐ c ∂chordIn (F z) K w, Disjoint (A z) c.multiple := by
  filter_upwards [h] with z ⟨⟨x, y, hf⟩, hA, hN⟩
  have hK0 : 0 < K := by linarith
  have := StageLaw.isProbabilityMeasure_chordal hK0 hw.1.1
  have hm : AEMeasurable (fun c : Curve => c.map (F z)) (chordal K w) :=
    N17_2Chart.aemeasurable_map N19_1Rep.ccl hf.1.1.2 (N3_2.ae_trace hK0 hw.1.1)
  have h1 : ∀ᵐ c ∂chordal K w, ∀ n : ℕ, Free (1 / ((n : ℝ) + 1)) id {t | F z (realPt t) ∈ A z} c :=
    ae_all_iff.2 fun n => hF (hC hL hP hQ) K hK w hw hl _ hN _ (by positivity)
  refine N19_1Cor.frame_ae hm ?_
  filter_upwards [h1, half_counts singleStep cutStep goodStep denseStep tripleStep hK hw hl] with c h2 h3
  refine free_map h3 hf hA fun t ht hv => ?_
  obtain ⟨n, hn⟩ := many_scale hv
  exact h2 n t ht hn

end IGBlueprint.Lib.N38_2Fin
