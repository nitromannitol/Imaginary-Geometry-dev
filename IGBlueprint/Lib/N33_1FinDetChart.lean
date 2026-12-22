import IGBlueprint.Lib.N33_1FinDefs
import IGBlueprint.Lib.N14_4ChartLaw
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N27_1Q9

/-!
# Node 33.1: reading in the chart loses nothing

`chartStep`: a strip chart is a homeomorphism from the closed half-plane onto the closed domain and conformal inside.
So curves are read back with the inverse map, fields with the pullback by the chart.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N33_1FinDet

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N33_1Fin

variable {U : Window} {x y : Sph} {f : SphereMap}

theorem pole_notMem (U : Window) : pole ∉ onSphere U := by
  rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h

theorem pt_mem {z : ℂ} : pt z ∈ onSphere U ↔ z ∈ points U :=
  ⟨fun ⟨_, hw, h⟩ => OnePoint.coe_injective h ▸ hw, fun h => ⟨z, h, rfl⟩⟩

/-- The chart and its inverse, in the plane. -/
theorem chart_facts (hf : StripChart f (onSphere U) x y) :
    DifferentiableOn ℂ (localCoord f) H ∧ BijOn (localCoord f) H (points U) ∧
    DifferentiableOn ℂ (localCoord (InverseOn f half)) (points U) ∧
    BijOn (localCoord (InverseOn f half)) (points U) H ∧
    (∀ z ∈ H, localCoord (InverseOn f half) (localCoord f z) = z) ∧
    (∀ z ∈ H, f (pt z) = pt (localCoord f z)) := by
  have h1 := N17_2Chart.conformal (pole_notMem U) hf
  have hU : {w | pt w ∈ onSphere U} = points U := ext fun z => pt_mem
  rw [hU] at h1
  have h2 := InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H h1
  have h3 : ∀ z ∈ H, f (pt z) = pt (localCoord f z) := fun z hz => N17_2Chart.chart_pt (pole_notMem U) hf hz
  have h4 : ∀ z ∈ H, localCoord (InverseOn f half) (localCoord f z) = z := fun z hz => by
    have h5 : InverseOn f half (f (pt z)) = pt z := by
      have h : ∃ y, y ∈ half ∧ f y = f (pt z) := ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
      exact hf.1.1.1.2.2.1.injOn (Classical.epsilon_spec h).1 ⟨z, hz, rfl⟩ (Classical.epsilon_spec h).2
    show value (InverseOn f half (pt (localCoord f z))) = z
    rw [← h3 z hz, h5]; rfl
  have h5 : EqOn (localCoord (InverseOn f half)) (Function.invFunOn (localCoord f) QuantumZipper.H) (points U) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := h1.2.surjOn hw
    rw [h4 z hz, h1.2.injOn.leftInvOn_invFunOn hz]
  exact ⟨h1.1, h1.2, h2.1.congr h5, h2.2.congr h5.symm, h4, h3⟩

/-- **Step 6: nothing is lost in the chart.** -/
theorem _root_.IGBlueprint.Lib.N33_1Fin.chartStep : ChartStep := by
  intro K U x y f hf
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hc : ContinuousOn f (closure half) := hf.1.1.2
  constructor
  · have hi := N14_1.continuousOn_inverseOn hK hc hf.2
    have hK' := hK.image_of_continuousOn hc
    refine ⟨N14_4.mapOnTrace (f '' closure half) (InverseOn f (closure half)), N14_4.measurable_mapOnTrace hK' hi, fun c hct => ?_⟩
    have h1 : (c.map f).trace ⊆ f '' closure half := by
      rw [N19_2.trace_map_eq hct hc]; exact image_mono hct
    rw [N14_4.mapOnTrace_apply h1, N17_2Chart.map_map hK hK' hct hc (mapsTo_image _ _) hi,
      N17_2Chart.map_congr (g := id) hct, N17_2Chart.map_eq (K := univ) isCompact_univ (subset_univ _) continuousOn_id]
    · exact N17_2Chart.ofRaw_rep c
    · intro p hp
      exact hf.2 (N14_1.inverseOn_spec (mem_image_of_mem f hp)).1 hp (N14_1.inverseOn_spec (mem_image_of_mem f hp)).2
  · intro a ha
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := chart_facts hf
    have h6 : ContinuousOn (fun z => -chi K * a z) (points U) := continuousOn_const.mul ha.1
    have h7 : ContinuousOn (fun z => chi K * a (localCoord f z)) (points hWin) :=
      continuousOn_const.mul (ha.1.comp h1.continuousOn h2.mapsTo)
    refine ⟨N27_1Q9.meas_pull h3 h4.injOn h4.mapsTo h6, pullAdd hWin (localCoord f) fun z => chi K * a (localCoord f z),
      N27_1Q9.meas_pull h1 h2.injOn h2.mapsTo h7, fun h => ?_⟩
    refine (N4_6FieldCompose.pullAdd_comp (U := hWin) h3 h4.injOn h4.mapsTo h6 h1 h2.injOn h2.mapsTo h7 h).trans
      (Eq.trans ?_ (N27_1Q9.pull_id h))
    exact N14_1.pullAdd_congrOn (V := hWin) (fun z hz => h5 z hz) (fun z _ => by ring) h

end IGBlueprint.Lib.N33_1FinDet
