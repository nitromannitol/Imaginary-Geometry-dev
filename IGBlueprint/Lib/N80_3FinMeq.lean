import IGBlueprint.Lib.N80_3FinPts
import IGBlueprint.Lib.N7_4AmbientTerminal
import IGBlueprint.Lib.N7_3FinWallB
import IGBlueprint.Lib.N8_1FinSb

/-!
# Node 80.3: equality of annular cuts is measurable

Hence an almost sure property of the grown cut holds for almost every value under its law (`ae_grown`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin

open IGBlueprint

theorem meq_of_inj {A B : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableEq B] {f : A → B} (h : Measurable f)
    (hf : Function.Injective f) : MeasurableEq A := by
  have e : diagonal A = (Prod.map f f) ⁻¹' diagonal B := by
    ext ⟨a, b⟩; exact hf.eq_iff.symm
  exact ⟨by rw [e]; exact (h.prodMap h) measurableSet_diagonal⟩

/-- The six records of the outer observation. -/
def outerCode (M : OuterObservation) := (M.paths,M.receiverEnds,M.jumps,M.offsets,M.seeds,M.spots)

theorem measurable_outerCode : Measurable outerCode := comap_measurable _

theorem outerCode_inj : Function.Injective outerCode := fun M N h => by
  cases M; cases N; simp only [outerCode, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; rfl

def cutCode (I : AnnularCut) := (outerCode I.outer,I.stub,I.time,I.modulus,I.driver,I.force)

theorem measurable_cutCode : Measurable cutCode := by
  have h : Measurable fun I : AnnularCut => (I.outer,I.stub,I.time,I.modulus,I.driver,I.force) := comap_measurable _
  exact (measurable_outerCode.comp h.fst).prodMk h.snd

theorem cutCode_inj : Function.Injective cutCode := fun I J h => by
  cases I; cases J
  simp only [cutCode, Prod.mk.injEq] at h
  obtain ⟨h1, rfl, rfl, rfl, rfl, rfl⟩ := h
  rw [outerCode_inj h1]

instance : MeasurableEq AnnularCut := by
  have i1 : StandardBorelSpace DirectedPair := inferInstanceAs (StandardBorelSpace (Curve × Curve))
  have i2 : StandardBorelSpace ((Bool → ℂ) × (Bool → ℂ × ℝ)) := inferInstance
  have i3 : StandardBorelSpace (Marks × (Bool → ℤ) × (Bool → ℂ) × (Bool → ℂ × ℝ)) := inferInstance
  have i4 : StandardBorelSpace (DirectedPair × (Bool → ℝ × ℝ) × Marks × (Bool → ℤ) × (Bool → ℂ) × (Bool → ℂ × ℝ)) := inferInstance
  have i5 : StandardBorelSpace (Curve × ℝ × ℝ × ℝ × ℝ) := inferInstance
  exact meq_of_inj measurable_cutCode cutCode_inj

/-- An almost sure property of the grown cut holds for almost every value. -/
theorem ae_grown {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → AnnularCut}
    (hF : AEMeasurable F P) {q : AnnularCut → Prop} (h : ∀ᵐ ω ∂P, q (F ω)) : ∀ᵐ J ∂P.map F, q J := by
  rw [Measure.map_congr hF.ae_eq_mk]
  refine N7_4.ae_map_of_ae hF.measurable_mk ?_
  filter_upwards [h, hF.ae_eq_mk] with ω h1 h2
  rwa [← h2]

end IGBlueprint.Lib.N80_3Fin
