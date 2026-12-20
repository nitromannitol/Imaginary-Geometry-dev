import IGBlueprint.Lib.N24_4JointTests
import IGBlueprint.Lib.N24_4ComplexWeight
import IGBlueprint.Lib.N24_4TestMix

/-! Every stationary entrance coupling mixes at every positive dilation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N24_4

theorem pair_mix {p : Seed} (hp : p.good) {J : Measure (PlanePair p)} (hJ : IsEntrance p J)
    {d : ℝ} (hd : 0 < d) (hT : MeasurePreserving (rescale p d) J J) :
    HasLawOn J (rescale p d) J ∧ ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (corr J (rescale p d) A B) atTop (𝓝 (J.real A * J.real B)) := by
  haveI := hJ.2.1.1
  have hs := joint_tests_bound hp
  have hc := joint_tests_conj (p := p)
  have hr : Measurable[readSigma J Prod.fst] (@Prod.fst PlaneRay (WPField p.r)) :=
    N21_3.measurable_readSigma J measurable_id measurable_fst (fun _ => rfl)
  have ht : ∀ u ∈ jointTests p, ∀ v ∈ jointTests p, factors J (rescale p d) u v := by
    rintro _ ⟨A,hA,φ,hφ,rfl⟩ _ ⟨B,hB,ψ,hψ,rfl⟩
    exact test_mix hp hJ hd hT (hr hA) (hr hB) hφ hψ
  refine ⟨⟨hT.measurable.aemeasurable,hT.map_eq⟩,?_⟩
  intro A B hA hB
  apply (event_factors_iff hT.measurable hA hB).1
  have he (S : Set (PlanePair p)) (hS : MeasurableSet S) :
      separates J (jointTests p) (S.indicator (fun _ => (1 : ℂ))) :=
    separates_complex (joint_determines hp) hs hc (measurable_const.indicator hS)
      (fun x => (norm_indicator_le_norm_self _ _).trans (norm_one.le))
  refine extend_tests hT (fun u hu => MemLp.of_bound (hs u hu).1.aestronglyMeasurable 1
    (.of_forall (hs u hu).2)) hc ht ((memLp_const _).indicator hA)
    ((memLp_const _).indicator hB) (he A hA) ?_
  have eq : (fun x => conj (B.indicator (fun _ => (1 : ℂ)) x)) =
      B.indicator (fun _ => (1 : ℂ)) := by
    funext x
    by_cases h : x ∈ B <;> simp [h]
  rw [eq]
  exact he B hB

end IGBlueprint.Lib.N24_4
