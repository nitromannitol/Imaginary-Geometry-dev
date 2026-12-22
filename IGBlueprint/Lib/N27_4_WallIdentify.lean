import IGBlueprint.Lib.N27_4_SlitDefs
import IGBlueprint.Lib.N27_4_SlotDefs

/-! The launch after a cut agrees with the boundary values of the transition map (Node 27.4, card 156). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem wall_identify {a : Stage} {s : ℝ≥0} {x : ℝ} {f F : ℂ → ℂ}
    (hh : IsHPHull (fillH (a.track s)))
    (hc : ContinuousOn F QuantumZipper.Hbar) (he : EqOn F f H)
    (hf : MapsTo f H (H \ fillH (a.track s)))
    (ht : Tendsto (cutTransition a s f x) (𝓝[H] (0 : ℂ)) (𝓝 0)) :
    EqOn (postCutEmbed a s F x) (wallEmbed (cutTransition a s f x)) (closure half) := by
  intro p hp
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    have him : 0 ≤ z.im := N1_1.mem_closure_half hp
    change postCutEmbed a s F x (pt z) =
      pt (N4_6LaunchGeometry.closedValue (cutTransition a s f x) z)
    haveI : (𝓝[QuantumZipper.H] z).NeBot := N27_4CapBoundary.neBot_nhdsWithin_H him
    by_cases h0 : z = 0
    · have e1 : postCutEmbed a s F x (pt z) = pt 0 := if_pos h0
      have h1 : z ∉ QuantumZipper.H := fun h => by
        rw [h0] at h
        exact lt_irrefl (0 : ℝ) h
      have e2 : N4_6LaunchGeometry.closedValue (cutTransition a s f x) z =
          limUnder (𝓝[QuantumZipper.H] z) (cutTransition a s f x) := if_neg h1
      have ht' : Tendsto (cutTransition a s f x) (𝓝[QuantumZipper.H] z) (𝓝 0) := by
        rw [h0]
        exact ht
      rw [e1, e2, ht'.limUnder_eq]
    by_cases hz : z ∈ QuantumZipper.H
    · have h2 : F (z + (x : ℂ)) = f (z + (x : ℂ)) := he (add_real_mem_H (x := x) hz)
      have h3 : F (z + (x : ℂ)) ∈ QuantumZipper.H \ fillH (a.track s) := by
        rw [h2]
        exact hf (add_real_mem_H (x := x) hz)
      have e1 : postCutEmbed a s F x (pt z) =
          pt (ConformalImage.mapOut (fillH (a.track s)) (F (z + (x : ℂ))) - (a.W s : ℂ)) :=
        (if_neg h0).trans (if_pos h3)
      have e2 : N4_6LaunchGeometry.closedValue (cutTransition a s f x) z =
          cutTransition a s f x z := if_pos hz
      rw [e1, e2, h2]
      rfl
    · have e2 : N4_6LaunchGeometry.closedValue (cutTransition a s f x) z =
          limUnder (𝓝[QuantumZipper.H] z) (cutTransition a s f x) := if_neg hz
      have ev : ∀ᶠ w in 𝓝[QuantumZipper.H] z, cutTransition a s f x w =
          ConformalImage.mapOut (fillH (a.track s)) (F (w + (x : ℂ))) - (a.W s : ℂ) :=
        eventually_mem_nhdsWithin.mono fun w hw => by
          change ConformalImage.mapOut (fillH (a.track s)) (f (w + (x : ℂ))) - (a.W s : ℂ) = _
          rw [he (add_real_mem_H (x := x) hw)]
      by_cases h3 : F (z + (x : ℂ)) ∈ QuantumZipper.H \ fillH (a.track s)
      · have e1 : postCutEmbed a s F x (pt z) =
            pt (ConformalImage.mapOut (fillH (a.track s)) (F (z + (x : ℂ))) - (a.W s : ℂ)) :=
          (if_neg h0).trans (if_pos h3)
        have hzb : z + (x : ℂ) ∈ QuantumZipper.Hbar := by
          change 0 ≤ (z + (x : ℂ)).im
          rw [Complex.add_im, Complex.ofReal_im, add_zero]
          exact him
        have hadd : Tendsto (fun w : ℂ => w + (x : ℂ)) (𝓝[QuantumZipper.H] z)
            (𝓝[QuantumZipper.Hbar] (z + (x : ℂ))) := by
          have h4 : Continuous fun w : ℂ => w + (x : ℂ) := continuous_id.add continuous_const
          refine tendsto_nhdsWithin_iff.2 ⟨(h4.tendsto z).mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun w hw => ?_⟩
          have h5 : 0 < (w + (x : ℂ)).im := add_real_mem_H (x := x) hw
          exact h5.le
        have l1 : Tendsto (fun w : ℂ => F (w + (x : ℂ))) (𝓝[QuantumZipper.H] z)
            (𝓝 (F (z + (x : ℂ)))) := (hc _ hzb).tendsto.comp hadd
        have l2 : ContinuousAt (ConformalImage.mapOut (fillH (a.track s))) (F (z + (x : ℂ))) :=
          (ConformalImage.isMapOut_mapOut hh).1.1.continuousOn.continuousAt (hh.isOpen.mem_nhds h3)
        have l3 : Tendsto (cutTransition a s f x) (𝓝[QuantumZipper.H] z)
            (𝓝 (ConformalImage.mapOut (fillH (a.track s)) (F (z + (x : ℂ))) - (a.W s : ℂ))) :=
          ((l2.tendsto.comp l1).sub_const _).congr' (ev.mono fun w h => h.symm)
        rw [e1, e2, l3.limUnder_eq]
      · have e1 : postCutEmbed a s F x (pt z) = pt (limUnder (𝓝[QuantumZipper.H] z) fun w =>
            ConformalImage.mapOut (fillH (a.track s)) (F (w + (x : ℂ))) - (a.W s : ℂ)) :=
          (if_neg h0).trans (if_neg h3)
        rw [e1, e2]
        exact congrArg (fun G : Filter ℂ => pt (lim G)) (Filter.map_congr ev).symm

end IGBlueprint.Lib.N27_4
