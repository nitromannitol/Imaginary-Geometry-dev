import IGBlueprint.Lib.N21_2PlaneCode
import IGBlueprint.Lib.N21_3Third

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint
open InteractingSLE.Sec2.Assembly (PCode)

instance : StandardBorelSpace PlaneCode := by
  letI : StandardBorelSpace (ℕ→ℝ) := StandardBorelSpace.pi_countable
  letI : StandardBorelSpace PCode := StandardBorelSpace.pi_countable
  letI : StandardBorelSpace RealPathCode := StandardBorelSpace.prod
  letI : StandardBorelSpace (RealPathCode × RealPathCode) := StandardBorelSpace.prod
  letI : StandardBorelSpace (RealPathCode × (RealPathCode × RealPathCode)) := StandardBorelSpace.prod
  exact StandardBorelSpace.prod

/-- One measurable set of plane codes supports the whole generated
ray law, simultaneously at every real capacity time. -/
theorem exists_good_plane_codes (p : Seed) (hp : p.good) :
    ∃ E : Set PlaneCode,MeasurableSet E ∧
      (∀ c∈E,(decodePlane c).generated ∧ Continuous (decodePlane c).X ∧ (decodePlane c).normalized) ∧
      (∀ᵐ e∂p.rayLaw,encodePlane e∈E) := by
  let μ := p.rayLaw.map encodePlane
  have hPL := N21_3.rayLaw_planeLaw p hp
  have ha : ∀ᵐ c∂μ,(decodePlane c).generated ∧ Continuous (decodePlane c).X ∧ (decodePlane c).normalized := by
    have h : ∀ᵐ a∂μ.map decodePlane,a.generated ∧ Continuous a.X ∧ a.normalized :=
      (rayLaw_decode_encode p hp).symm ▸ hPL.2.1
    exact ae_of_ae_map measurable_decodePlane.aemeasurable h
  let E := (toMeasurable μ {c | ¬((decodePlane c).generated ∧ Continuous (decodePlane c).X ∧ (decodePlane c).normalized)})ᶜ
  have hE : MeasurableSet E := (measurableSet_toMeasurable _ _).compl
  have hfull : ∀ᵐ c∂μ,c∈E := by
    rw [ae_iff,show {c | c∉E}=toMeasurable μ {c | ¬((decodePlane c).generated ∧ Continuous (decodePlane c).X ∧ (decodePlane c).normalized)} by ext c;simp [E],measure_toMeasurable]
    exact ae_iff.1 ha
  refine ⟨E,hE,?_ ,ae_of_ae_map measurable_encodePlane.aemeasurable hfull⟩
  intro c hc
  by_contra h
  exact hc (subset_toMeasurable _ _ h)

end IGBlueprint.Lib.N21_2
