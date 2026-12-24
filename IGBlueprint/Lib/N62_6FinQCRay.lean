import IGBlueprint.Lib.N43_1Fin
import IGBlueprint.Lib.N43_2FinAsm

/-!
# Node 62.6: the rays of the half-plane from a list of seeds

Copies, with the proof, of `N47_3Fin.rays`, `N65_4Fin.indep_fun` and `N65_4Fin.ordinary_half`, so that node 62.6 does not have to import the files of the nodes
47.3 and 65.4 for them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_6Fin.QC

open IGBlueprint IGBlueprint.Lib

/-- The rays with the angle `θ` of the field `ω`, from the seeds `z`. -/
def rays (k θ : ℝ) (b' : Steps) (z : ℕ → ℂ) (ω : HField) (j : ℕ × ℕ) : Curve :=
  Ray.geometry hWin (z j.1) (halfRay k θ b' (z j.1) ω) j.2

/-- **Functions of the field are independent over the field.** -/
theorem indep_fun {Ω X Y ι : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → X} (hF : AEMeasurable F P) {G : X → ι → Y} (hG : Measurable G) : IndependentOver P F fun ω => G (F ω) := by
  refine ⟨fun x => Measure.dirac (G x), ⟨hF, hG.comp_aemeasurable hF, (Measure.measurable_dirac.comp hG).aemeasurable,
    ae_of_all _ fun x => inferInstance, fun A B hA hB => ?_⟩, ae_of_all _ fun x => ?_⟩
  · have h1 : ∀ ω, Measure.dirac (G (F ω)) B = (F ⁻¹' (G ⁻¹' B)).indicator 1 ω := fun ω => by
      rw [Measure.dirac_apply' _ hB]; rfl
    simp only [h1]
    have h2 : NullMeasurableSet (F ⁻¹' (G ⁻¹' B)) P := hF.nullMeasurable (hG hB)
    rw [lintegral_indicator_one₀ (h2.mono_ac Measure.restrict_le_self.absolutelyContinuous),
      Measure.restrict_apply₀ (h2.mono_ac Measure.restrict_le_self.absolutelyContinuous), inter_comm]
    rfl
  · show iIndepFun (fun i (z : ι → Y) => z i) (Measure.dirac (G x))
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S B hB
    have h1 : ∀ i ∈ S, Measure.dirac (G x) ((fun z : ι → Y => z i) ⁻¹' B i) = (if G x i ∈ B i then 1 else 0) := fun i hi => by
      rw [Measure.dirac_apply' _ ((hB i hi).preimage (measurable_pi_apply i))]; simp [indicator]
    have h2 : MeasurableSet (⋂ i ∈ S, (fun z : ι → Y => z i) ⁻¹' B i) := S.measurableSet_biInter fun i hi => (hB i hi).preimage (measurable_pi_apply i)
    rw [Finset.prod_congr rfl h1, Measure.dirac_apply' _ h2, Finset.prod_ite_zero]
    simp [indicator]

/-- **The rays of the half-plane are a family over the field.** -/
theorem ordinary_half {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {z : ℕ → ℂ} (hz : ∀ i, z i ∈ H) (θ : ℝ) :
    OrdinaryFamily (.proper hWin b.mean) k b.law z (fun _ => θ) id fun h i => halfRay k θ b (z i) h := by
  have := N43_2Fin.isProb_law hk hb
  have hv := fun i => N43_2Fin.version (θ := θ) hk hb (hz i)
  exact ⟨hk, N43_1Fin.half_fits hb, this, ⟨aemeasurable_id, by
    rw [show (Background.proper hWin b.mean).law = b.law from ite_eq_right N43_1Fin.half_greenian.2.1]; exact Measure.map_id⟩, fun i => (hv i).2,
    indep_fun (F := id) aemeasurable_id (measurable_pi_iff.2 fun i => (hv i).1)⟩

end IGBlueprint.Lib.N62_6Fin.QC
