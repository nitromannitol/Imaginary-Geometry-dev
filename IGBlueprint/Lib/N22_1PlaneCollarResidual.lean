import IGBlueprint.Lib.N22_1PlaneCollarRange

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
namespace IGBlueprint.Lib.N22_1
open N30_2EnergyDistribution N30_2CompletedMultiplier LQGMetric.MarkovGermVer

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h : Ω→DistC}

/-- The whole-plane image of disjoint domain energies is orthogonal. -/
theorem cmIso_disjoint (hh : IsWholePlaneGFF h P) {A D : Opens ℂ}
    (hAD : Disjoint (A:Set ℂ) (D:Set ℂ)) (u : gradClosure A (zeroSpace A))
    (v : gradClosure D (zeroSpace D)) : ⟪cmIso hh D v,cmIso hh A u⟫=0 := by
  let U : Opens ℂ := ⊤
  let u' := inclEnergy (le_top : A≤U) u
  let v' := inclEnergy (le_top : D≤U) v
  have hu : u'∈supportedEnergy U (A:Set ℂ) := by
    rw [supportedEnergy_eq_range (le_top : A≤U)];exact ⟨u,rfl⟩
  have hv : v'∈supportedEnergy U (D:Set ℂ) := by
    rw [supportedEnergy_eq_range (le_top : D≤U)];exact ⟨v,rfl⟩
  rw [←cmIso_inclEnergy hh (le_top : D≤U) v,←cmIso_inclEnergy hh (le_top : A≤U) u,
    LinearIsometry.inner_map_map]
  exact (Submodule.mem_orthogonal _ _).1 (supportedEnergy_orthogonal hAD hu) _ hv

/-- If a plane test is disjoint from the inner side of the collar,
its Gaussian regression residual lies entirely on the outer side.
Every appearance of the inner domain can therefore be replaced by
the corresponding proper-domain or obstacle geometry. -/
theorem plane_collar_inner_residual_zero (hh : IsWholePlaneGFF h P)
    {A D : Opens ℂ} (hAD : Disjoint (A:Set ℂ) (D:Set ℂ)) {X : Set ℂ}
    (φ : TestC0) (hφ : EqOn φ.1 (fun _=>0) (A:Set ℂ))
    (u : gradClosure A (zeroSpace A)) (v : gradClosure D (zeroSpace D))
    (hu : cmIso hh A u∈(germSpan hh X)ᗮ) :
    let S := germSpan hh X
    letI : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    let f := (memLp_pair hh φ).toLp (pairProc h φ)
    f-S.starProjection f=cmIso hh A u+cmIso hh D v → u=0 := by
  intro S f hs
  letI : CompleteSpace ↥S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hF : ⟪f,cmIso hh A u⟫=0 := cmIso_inner_pair_zero hh φ hφ u
  have hP : ⟪S.starProjection f,cmIso hh A u⟫=0 :=
    (Submodule.mem_orthogonal _ _).1 hu _ (S.starProjection_apply_mem f)
  have he : ⟪cmIso hh A u,cmIso hh A u⟫=0 := by
    have hh' : ⟪f-S.starProjection f,cmIso hh A u⟫=0 := by rw [inner_sub_left,hF,hP,sub_zero]
    rw [hs,inner_add_left,cmIso_disjoint hh hAD u v,add_zero] at hh'
    exact hh'
  exact (cmIso hh A).injective (by rw [map_zero];exact inner_self_eq_zero.1 he)

end IGBlueprint.Lib.N22_1
