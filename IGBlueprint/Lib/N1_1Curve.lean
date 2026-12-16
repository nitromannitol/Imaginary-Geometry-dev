import IGBlueprint.Lib.N1_2Mark

/-!
# Node 1.1, step 1: a chord as a path on `[0, ∞)`

A chord of `half` from `0` to the pole that reaches the pole only at its end is read as a
path `cf c : ℝ → ℂ`, `cf c u = c.run (u / (1 + u))` ("stretching the preterminal interval to
`[0, ∞)`", IG.tex 215). It is continuous on `[0, ∞)`, starts at `0`, stays in `Hbar` and tends to infinity (`cf_props`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint

/-- The chord on `[0, ∞)`. -/
def cf (c : Curve) (u : ℝ) : ℂ := value (c.run (u / (1 + u)))

theorem stretch_mem {u : ℝ} (hu : 0 ≤ u) : u / (1 + u) ∈ Ico (0 : ℝ) 1 :=
  ⟨div_nonneg hu (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

theorem continuousAt_value (z : ℂ) : ContinuousAt value (pt z) := by
  show ContinuousAt value ((z : OnePoint ℂ))
  rw [OnePoint.continuousAt_coe]
  exact continuousAt_id

theorem mem_closure_half {z : ℂ} (h : pt z ∈ closure half) : z ∈ QuantumZipper.Hbar := by
  have hind : Topology.IsInducing ((↑) : ℂ → OnePoint ℂ) := OnePoint.isOpenEmbedding_coe.isInducing
  have : z ∈ closure QuantumZipper.H := by
    rw [hind.closure_eq_preimage_closure_image]
    exact h
  rwa [show closure QuantumZipper.H = QuantumZipper.Hbar from Complex.closure_setOfPred_lt_im 0]
    at this

/-- **The chord as a path.** -/
theorem cf_props {c : Curve} (hc : IsChord half (pt 0) pole c) (hfirst : c.times pole = {1}) :
    ContinuousOn (cf c) (Ici 0) ∧ cf c 0 = 0 ∧ MapsTo (cf c) (Ici 0) QuantumZipper.Hbar ∧
      Tendsto (fun u => ‖cf c u‖) atTop atTop := by
  have hne : ∀ v ∈ Ico (0 : ℝ) 1, c.run v ≠ pole := fun v hv h => by
    have : v ∈ c.times pole := ⟨⟨hv.1, hv.2.le⟩, h⟩
    rw [hfirst] at this
    exact absurd (mem_singleton_iff.1 this) hv.2.ne
  have hpt : ∀ v ∈ Ico (0 : ℝ) 1, pt (value (c.run v)) = c.run v := fun v hv => by
    obtain ⟨w, h⟩ := OnePoint.ne_infty_iff_exists.1 (hne v hv)
    rw [← h]
    rfl
  have hrunC : ContinuousOn c.run unitInterval := N1_2.continuousOn_run c
  have hvC : ContinuousOn (fun u : ℝ => u / (1 + u)) (Ici 0) :=
    continuousOn_id.div (continuousOn_const.add continuousOn_id) fun u hu => by
      have : (0 : ℝ) ≤ u := hu
      positivity
  refine ⟨fun u hu => ?_, ?_, fun u hu => ?_, ?_⟩
  · have hv := stretch_mem (show (0 : ℝ) ≤ u from hu)
    have hmaps : MapsTo (fun u : ℝ => u / (1 + u)) (Ici 0) unitInterval := fun w hw =>
      ⟨(stretch_mem (show (0 : ℝ) ≤ w from hw)).1, (stretch_mem (show (0 : ℝ) ≤ w from hw)).2.le⟩
    have h1 := ContinuousWithinAt.comp (g := c.run) (f := fun u : ℝ => u / (1 + u))
      (hrunC (u / (1 + u)) ⟨hv.1, hv.2.le⟩) (hvC u hu) hmaps
    have h2 : ContinuousAt value (c.run (u / (1 + u))) := by
      rw [← hpt _ hv]
      exact continuousAt_value _
    exact ContinuousAt.comp_continuousWithinAt (f := c.run ∘ fun u : ℝ => u / (1 + u)) h2 h1
  · simp only [cf, zero_div]
    rw [show c.run 0 = pt 0 from hc.1]
    rfl
  · have hv := stretch_mem (show (0 : ℝ) ≤ u from hu)
    apply mem_closure_half
    rw [show pt (cf c u) = c.run (u / (1 + u)) from hpt _ hv]
    exact hc.2.2 ⟨_, ⟨hv.1, hv.2.le⟩, rfl⟩
  · -- the run tends to the pole
    have hv1 : Tendsto (fun u : ℝ => u / (1 + u)) atTop (𝓝[unitInterval] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
          (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop 1 tendsto_id)
            (f := fun _ : ℝ => (1 : ℝ)))
        rw [sub_zero] at h
        refine h.congr' ?_
        filter_upwards [eventually_ge_atTop 0] with u hu
        show 1 - 1 / (1 + u) = u / (1 + u)
        rw [one_sub_div (by linarith : (1 : ℝ) + u ≠ 0)]
        congr 1
        ring
      · filter_upwards [eventually_ge_atTop 0] with u hu
        exact ⟨(stretch_mem hu).1, (stretch_mem hu).2.le⟩
    have hrun1 : Tendsto c.run (𝓝[unitInterval] 1) (𝓝 pole) := by
      have := hrunC 1 ⟨zero_le_one, le_rfl⟩
      rw [ContinuousWithinAt, show c.run 1 = pole from hc.2.1] at this
      exact this
    have hrun := hrun1.comp hv1
    have hcf : Tendsto (fun u => (cf c u : OnePoint ℂ)) atTop (𝓝 (OnePoint.infty : OnePoint ℂ)) := by
      refine hrun.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with u hu
      exact (hpt _ (stretch_mem hu)).symm
    have hcc : Tendsto (cf c) atTop (Filter.cocompact ℂ) := by
      rw [← Filter.coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
      exact tendsto_comap_iff.2 hcf
    exact tendsto_norm_cocompact_atTop.comp hcc

end IGBlueprint.Lib.N1_1
