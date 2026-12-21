import IGBlueprint.Lib.N21_1DiskJoint
import IGBlueprint.Lib.N21_1DiskMeasureLimit

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open LQGMetric
open IGBlueprint.Lib.N2_2Ito

/-- The terminal integrals in an experiment are limits in probability of
Borel reads on its radial law, and the limits agree after pullback. -/
theorem disk_terminal_read_limit {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ}
    {q b : ℝ} {a : CircleWord} (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B)
    (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (φ : DiskTest) {J : Ω → ℝ}
    (hJ : TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (X ω).life))
      (diskIntegrand a.data.length X φ)) atTop J) :
    ∃ j : Radial → ℝ, Measurable j ∧
      TendstoInMeasure (radial q (b/Real.sqrt q) a)
        (fun n r => diskPredRead a q b Radial.life φ n (encodeRadial r)) atTop j ∧
      (j ∘ X)=ᵐ[P] J := by
  letI : IsProbabilityMeasure P := hs.1
  have hτ := IGBlueprint.Lib.OneUnique.measurable_life
  have hg := ae_of_ae_map hs.2.1.aemeasurable (hLaw.symm ▸ ae_radialValidityEvent hq ha)
  obtain ⟨j,hjm,hj⟩ := exists_diskPredRead_limit hq hc hs.2.2.2.2 hg hτ
    (ae_of_all _ fun _ => le_rfl) hJ
  refine ⟨j,hjm,?_,hj⟩
  rw [← hLaw]
  apply (disk_tendstoInMeasure_map_iff hs.2.1
    (fun n => (measurable_diskPredRead a q b hτ φ n).comp measurable_encodeRadial) hjm).2
  apply (hJ.congr_right hj.symm).congr_left
  intro n
  filter_upwards [hs.2.2.2.2,hg] with ω hsol hgood
  have h := radial_predictableSum_eq (G := univ) (mem_univ ω) (hc ω).1 hgood hq hsol
    (Radial.life ∘ X) le_rfl φ n
  have he : WholeField.noiseOn B univ=B := by funext t ω; simp [WholeField.noiseOn]
  rw [he] at h
  change _=diskPredRead a q b Radial.life φ n (encodeRadial (X ω))
  rw [diskPredRead_encode a q b Radial.life φ n (hc ω)]
  exact h.symm

end IGBlueprint.Lib.N21_1Pair

#print axioms IGBlueprint.Lib.N21_1Pair.disk_terminal_read_limit
