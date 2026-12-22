import IGBlueprint.Lib.N27_4_LinkFacts
import IGBlueprint.Lib.N27_4_SlitInverse
import IGBlueprint.Lib.N27_4_SlotDefs

/-! Boundary data of the slot at the tip of a slit (Node 27.4, card 191). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem slot_boundary {a : Stage} (ha : InnerStage a) {s : ℝ≥0} (hs : 0 < s)
    {K : Set ℂ} {x δ w : ℝ} {f τ : ℂ → ℂ} (hf : MapsTo f H (H \ fillH (a.track s)))
    (hl : Tendsto f (𝓝[H] (x : ℂ)) (𝓝 (a.η s))) (hd : 0 < δ)
    (he : EqOn τ (fun z => ConformalImage.mapOut (fillH (a.track s)) (f z) - (w : ℂ)) H)
    (ht : R16.IsRealBoundaryConformal τ x δ) (hz : τ (x : ℂ) = 0)
    (hang : ∀ t ∈ Ioo (x - δ) (x + δ),
      Tendsto (fun z => (Restart.canonDerivLog (fillH (a.track s)) (f z)).im -
        (Restart.canonDerivLog K (f z)).im) (𝓝[H] (t : ℂ)) (𝓝 0)) :
    SlotBoundary a s x f (fun z => -(Restart.canonDerivLog K (f z)).im) := by
  obtain ⟨-, -, -, -, -, -, -, hlast⟩ := slit_inverse ha hs
  have hx : (x : ℂ) ∈ QuantumZipper.Hbar := by
    change 0 ≤ (x : ℂ).im
    rw [Complex.ofReal_im]
  haveI : (𝓝[H] (x : ℂ)).NeBot :=
    N27_4CapBoundary.neBot_nhdsWithin_H (by rw [Complex.ofReal_im])
  have h1 : Tendsto f (𝓝[H] (x : ℂ)) (𝓝[H \ fillH (a.track s)] (a.η s)) :=
    tendsto_nhdsWithin_iff.2 ⟨hl, eventually_mem_nhdsWithin.mono fun z hz => hf hz⟩
  have h2 : Tendsto (fun z => slitForward a s (f z)) (𝓝[H] (x : ℂ)) (𝓝 0) := hlast.comp h1
  have h3 : Tendsto τ (𝓝[H] (x : ℂ)) (𝓝 0) := by
    have h := (ht.2.1 (x : ℂ) ⟨hx, Metric.mem_ball_self hd⟩).tendsto
    rw [hz] at h
    refine h.mono_left (nhdsWithin_le_iff.2 ?_)
    exact inter_mem (mem_of_superset self_mem_nhdsWithin QuantumZipper.H_subset_Hbar)
      (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hd))
  have h4 : Tendsto (fun z => slitForward a s (f z)) (𝓝[H] (x : ℂ))
      (𝓝 (0 + ((w : ℂ) - (a.W s : ℂ)))) := by
    refine (h3.add_const _).congr' (eventually_mem_nhdsWithin.mono fun z hz' => ?_)
    have h := he hz'
    simp only at h
    simp only [slitForward, h]
    ring
  have hw : (w : ℂ) = (a.W s : ℂ) := by
    have h := tendsto_nhds_unique h2 h4
    rw [zero_add] at h
    exact sub_eq_zero.1 h.symm
  refine ⟨hf, hl, δ, hd, τ, fun z hz' => ?_, ht, hz, fun u hu => ?_⟩
  · have h := he hz'
    simp only at h
    simp only [slitForward, h, hw]
  · have hu' : u + x ∈ Ioo (x - δ) (x + δ) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine ((hang (u + x) hu').comp (link_shift rfl)).congr fun z => ?_
    simp only [postCutArg, Function.comp]
    ring

end IGBlueprint.Lib.N27_4
