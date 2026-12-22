import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3_NoPlaneGreen
import IGBlueprint.Lib.N25_3_PlaneReader
import IGBlueprint.Lib.N25_3_PlaneVersions
import IGBlueprint.Lib.N25_3_ReaderReturn
import IGBlueprint.Lib.N30_2ContainmentEvent

/-! 25.3: a local experiment implies containment for a plane background. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem PlaneForward {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Gauge} (hg : g.plane) {h : Ω → Fld ⊤}
    (hh : HasLawOn P h (⟨⊤, 0, g⟩ : Background).law)
    {D : Ω → Window} (hd : AEMeasurable D P)
    (hal : ∀ᵐ x ∂P, (⟨⊤, 0, g⟩ : Background).allowed (D x))
    (he : LocalExperiment (⟨⊤, 0, g⟩ : Background) P h D) :
    Containment (⟨⊤, 0, g⟩ : Background) P h D := by
  intro O _ B₀ hB₀
  obtain ⟨e, h', M, A', hlaw, hsm⟩ := he
  set Q := e.law with hQ
  have hpair : AEMeasurable (fun x => (h x, D x)) P := hh.1.prodMk hd
  have hpair' : AEMeasurable (fun x => (h' x, A' x)) Q := hlaw.1
  haveI : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    have h1 : Q.map (fun x => (h' x, A' x)) univ = P.map (fun x => (h x, D x)) univ := by
      rw [hlaw.2]
    rwa [Measure.map_apply_of_aemeasurable hpair' MeasurableSet.univ,
      Measure.map_apply_of_aemeasurable hpair MeasurableSet.univ, preimage_univ, preimage_univ,
      measure_univ (μ := P)] at h1
  obtain ⟨F, N, W, hF, hN, hW, e1, _, e3, hsV⟩ := PlaneVersions hg hpair'.fst hsm
  have hj : Q.map (fun x => (F x, W x)) = P.map (fun x => (h x, D x)) := by
    rw [← hlaw.2]
    refine Measure.map_congr ?_
    filter_upwards [e1, e3] with x h1 h2
    exact Prod.ext h1.symm h2.symm
  have hFW : Measurable fun x => (F x, W x) := hF.prodMk hW
  have hFlaw : Q.map F = g.planeLaw ⊤ := by
    have h1 := congrArg (Measure.map Prod.fst) hj
    rw [Measure.map_map measurable_fst hFW,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair] at h1
    change Q.map F = P.map h at h1
    rw [h1, hh.2]
    exact if_pos rfl
  have hWlaw : Q.map W = P.map D := by
    have h1 := congrArg (Measure.map Prod.snd) hj
    rw [Measure.map_map measurable_snd hFW,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpair] at h1
    exact h1
  have had : ∀ᵐ x ∂P, ZBAdmissible (D x) := hal.mono fun x hx => hx.2 rfl
  set B : Set Window := {V : Window | points (⊤ : Window) \ points V ⊆ points O} ∩ B₀ with hBdef
  have hB : MeasurableSet B :=
    (N30_2ContainmentEvent.measurableSet_wall_subset_open ⊤ O.isOpen).inter hB₀
  have hcover : ∀ V ∈ B, (Set.univ : Set ℂ) ⊆ points V ∪ points O := by
    intro V hV z _
    by_cases hz : z ∈ points V
    · exact Or.inl hz
    · exact Or.inr (hV.1 ⟨trivial, hz⟩)
  change condExp (readSigma P h) P ((D ⁻¹' B).indicator (1 : Ω → ℝ)) =ᵐ[P]
    condExp (readSigma P (g.localize O ∘ h)) P ((D ⁻¹' B).indicator (1 : Ω → ℝ))
  by_cases hO : (points O).Nonempty
  · have hp := PlaneReader hg hF hFlaw hW hN hsV hd hWlaw had hO hB hcover
    exact ReaderReturn hg hF hFlaw hW hd hh.1 hj hO hB hp
  · have hY : (D ⁻¹' B).indicator (1 : Ω → ℝ) =ᵐ[P] 0 := by
      filter_upwards [had] with x hx
      refine indicator_of_notMem (fun hxB => ?_) _
      have hD : D x = ⊤ := by
        refine top_le_iff.1 fun z _ => ?_
        rcases hcover _ hxB (mem_univ z) with h1 | h1
        · exact h1
        · exact absurd ⟨z, h1⟩ hO
      exact NoPlaneGreen (hD ▸ hx)
    have z : ∀ m : MeasurableSpace Ω,
        condExp m P ((D ⁻¹' B).indicator (1 : Ω → ℝ)) =ᵐ[P] 0 := fun m =>
      (condExp_congr_ae hY).trans (by rw [condExp_zero])
    exact (z _).trans (z _).symm

end IGBlueprint.Lib.N25_3
