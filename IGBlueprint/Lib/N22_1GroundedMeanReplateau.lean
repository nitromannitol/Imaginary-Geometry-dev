import IGBlueprint.Lib.N22_1GroundedPlateauAmbient
import IGBlueprint.Lib.N22_1GroundedMean

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Real
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 N30_2EnergyDistribution

/-- A full grounded distribution obtained with one plateau can be
expressed with any other plateau, keeping its trace component exactly. -/
theorem grounded_mean_change_plateau {e : PlaneRay} {U D : Window}
    (p : Seed) (s : ℝ) (hUne : (points U).Nonempty) (hU : ZBAdmissible U)
    (hDU : D≤U) (hD : points D=points U\e.trace s)
    {m ψ χ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hK : IsClosed (e.trace s)) (hKU : e.trace s⊆points U)
    (hψ : plateau (e.trace s) U ψ 1) (hχ : plateau (e.trace s) U χ 1)
    {MW : PlaneField} {MP : Fld U} (S : Test U)
    (hS : (S:ℂ→ℝ)=e.sourceTerm p s m ψ) (hSsup : tsupport S⊆points U\e.trace s)
    (hM : MP=restrictField U MW+regular U (fun z=>(1-ψ z)*(m z-e.mean p s z))+
        ambientCovDist hUne hU hDU S) :
    ∃ T : Test U,(T:ℂ→ℝ)=e.sourceTerm p s m χ ∧ tsupport T⊆points U\e.trace s ∧
      MP=restrictField U MW+regular U (fun z=>(1-χ z)*(m z-e.mean p s z))+
        ambientCovDist hUne hU hDU T := by
  obtain ⟨T,hT,hTs⟩ := sourceTerm_test p s hm hb hK hKU hχ
  refine ⟨T,hT,hTs,?_⟩
  apply N25_2.fld_ext
  intro φ
  rw [hM]
  let d (a : ℂ→ℝ) := fun z=>(1-a z)*(m z-e.mean p s z)
  have hd (a : ℂ→ℝ) (ha : plateau (e.trace s) U a 1) : LocallyIntegrableOn (d a) (points U) volume :=
    (show ContinuousOn (d a) (points U) from fun z hz=>
      ((grounded_correction_smooth p s hm hb ha z hz).continuousAt).continuousWithinAt).locallyIntegrableOn U.isOpen.measurableSet
  change restrictField U MW φ+regular U (d ψ) φ+ambientCovDist hUne hU hDU S φ=
    restrictField U MW φ+regular U (d χ) φ+ambientCovDist hUne hU hDU T φ
  rw [regular_apply (hd ψ hψ),regular_apply (hd χ hχ),ambientCovDist_apply hUne hU hDU S φ,
    ambientCovDist_apply hUne hU hDU T φ]
  have he := grounded_plateau_ambient_identity p s hU hm hb hK hKU hψ hχ S T hS hT hSsup hTs φ
  rw [←hD] at he
  change (∫ z,d ψ z*φ z)+greenCov (points D) S φ=(∫ z,d χ z*φ z)+greenCov (points D) T φ at he
  change _+_+greenCov (points D) S φ=_+_+greenCov (points D) T φ
  linarith

end IGBlueprint.Lib.N22_1
