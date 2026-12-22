import IGBlueprint.Lib.N17_1Fin
import IGBlueprint.Lib.N17_3FinPath
import IGBlueprint.Lib.N15_8FinGaps

/-!
# Node 17.3: the law of the critical path given the arms

`arms_kernel`: the critical path in the strip is a mixture over the pair of arms; for almost every pair the path passes
the gaps of the arms and its pieces in the gaps are independent critical paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N17_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N15_8Fin hiding glue
open IGBlueprint.Lib.N17_1Fin (armsLaw both split_data arms measurable_arms path measurable_path pair_ae lawA lawB
  fine_pieces)

variable {K : ℝ}

/-- **The critical path given the arms.** -/
theorem arms_kernel (hK : narrow K) : ∃ κ : Kernel Arms Curve, IsMarkovKernel κ ∧
    stripCounter K = (stripArms (dual K)).bind κ ∧
    ∀ᵐ a ∂stripArms (dual K), (∀ᵐ c ∂κ a, Passes a c) ∧
      independentPieces (κ a) (allGaps a) fun C => inChart C.chart (critical K) := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨θ, η, t1, e1, hind, ⟨α, β, hα, hβ, hfit⟩, hP, -⟩ := split_data hK
  have pA := lawA hK
  have pB := lawB hK
  have pm : IsProbabilityMeasure (armsLaw K) := by unfold armsLaw; infer_instance
  obtain ⟨r, hr, -, hr'⟩ := AeFactor.ae_factor (P := armsLaw K) measurable_arms measurable_id
    (ψ := fun a => (a.1, a.2.map (InverseOn (incomingChart a.1) (closure half)))) (by
    filter_upwards [pair_ae hK] with x hx
    have h1 := hx.1.back_path
    exact Prod.ext rfl h1.symm)
  have hlaw : stripArms (dual K) = (armsLaw K).map arms := by
    rw [strip_eq (dual_range hK).1.1 (par_near hK).land]; rfl
  have hp := measurable_path
  let κ : Kernel Arms Curve := ((Kernel.id ×ₖ both θ η).map path).comap r hr
  have hκ : ∀ a, κ a = (both θ η (r a)).map fun y => path (r a, y) := by
    intro a
    show (((Kernel.id ×ₖ both θ η).map path).comap r hr) a = _
    rw [Kernel.comap_apply, Kernel.map_apply _ hp, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hp measurable_prodMk_left]
    rfl
  have mκ : IsMarkovKernel κ := by
    have h1 : IsMarkovKernel ((Kernel.id ×ₖ both θ η).map path) := Kernel.IsMarkovKernel.map _ hp
    exact Kernel.IsMarkovKernel.comap _ hr
  refine ⟨κ, mκ, ?_, ?_⟩
  · rw [hP, hlaw]
    ext s hs
    rw [Measure.map_apply hp hs, Measure.compProd_apply (hp hs),
      Measure.bind_apply hs κ.measurable.aemeasurable, lintegral_map (κ.measurable_coe hs) measurable_arms]
    refine lintegral_congr_ae ?_
    filter_upwards [hr'] with x hx
    have hx' : r (arms x) = x := hx.symm
    rw [hκ, hx']
    exact (Measure.map_apply (hp.comp measurable_prodMk_left) hs).symm
  · rw [hlaw]
    refine AeFactor.ae_map_of_ae measurable_arms ?_
    filter_upwards [hind, hr', Measure.ae_ae_of_ae_compProd hfit] with x h1 h2 h3
    have hx' : r (arms x) = x := h2.symm
    rw [hκ]
    refine ⟨?_, fine_pieces hK0 hx' h1 (h3.mono fun y hy => hy.1)⟩
    rw [hx']
    refine AeFactor.ae_map_of_ae (hp.comp measurable_prodMk_left) ?_
    filter_upwards [h3] with y hy
    exact passes hy.1

/-- The gaps of the reflected arms. -/
theorem gaps_reflect (hK : narrow K) : ∀ᵐ a ∂stripArms (dual K),
    (fun C : Chamber => C.flip.image stripMirror) '' allGaps a = allGaps (reflectArms a) := by
  filter_upwards [pockets_ae hK] with a ha
  unfold allGaps
  rw [image_union, ha.1, ha.2, union_comm]

end IGBlueprint.Lib.N17_3Fin
