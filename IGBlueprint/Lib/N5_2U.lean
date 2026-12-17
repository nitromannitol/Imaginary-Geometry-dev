import IGBlueprint.Lib.N5_2Q
import IGBlueprint.Lib.N2_3Couple

/-!
# Node 5.2, step 1 closed: the coupled law of an a.e. measurable completed coupling

The uniqueness of 2.3 (`N2_3.isCoupledLaw_unique`) uses of a completed coupling only its optional
hull coupling, the a.e. regularity of its stage and the measurability of its field: Leo's common
graph of the killed histories (`Determination.exists_common_graph`) reads the stage off the field
by one Borel map, and the field law is fixed (`Determination.map_field_eq`). The measurability of
the stage map is not used. So the law of every completed coupling, with an a.e. measurable (or
any) stage map, is the coupled law (`coupledByLaw`), and `pathOf_boundary` holds without
hypothesis (`pathOf_boundary'`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2

open IGBlueprint

/-- **The coupled law is the law of every completed coupling.** -/
theorem coupledByLaw {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) : CoupledByLaw k w := by
  intro Ω mΩ P _ F X B h _ hS hfg
  obtain ⟨-, hC, -⟩ := hS
  obtain ⟨e₂, X₂, h₂, F₂, B₂, hP₂, -, hC₂, hr₂, he⟩ :=
    N2_3.isCoupledLaw_data (N37_3.coupled_spec hk hw)
  have hr₁ : ∀ᵐ ω ∂P, N2_3.Regular w (X ω) := by
    filter_upwards [hfg, hC.1.2.2.2.2] with ω hω hp
    exact ⟨hω.1, hω.2, hp.1, hp.2.1, hp.2.2.1⟩
  have hdet : InteractingSLE.LP.HasFieldDeterminedHistories.{0} k w.xL w.xR w.ρL w.ρR :=
    InteractingSLE.Exist.Param12.hasFieldDeterminedHistories N2_3.theorem12 N2_3.theorem13 hk hw
  obtain ⟨Ψ, hΨ, g₁, g₂⟩ := InteractingSLE.Determination.exists_common_graph hdet hC hC₂
  obtain ⟨G, hG⟩ : ∃ G : HField → Stage × HField, G = fun f => (N2_3.stageOfPaths w (Ψ f), f) :=
    ⟨_, rfl⟩
  have hGm : Measurable G := by
    rw [hG]
    exact (N2_3.measurable_stageOfPaths.comp hΨ).prodMk measurable_id
  have a₁ : (fun ω => (X ω, h ω)) =ᵐ[P] G ∘ h := by
    filter_upwards [g₁, hr₁] with ω hω hr
    rw [hG]
    exact Prod.ext (N2_3.stageOfPaths_eq hr ⟨hω.1, hω.2⟩).symm rfl
  have a₂ : (fun ω => (X₂ ω, h₂ ω)) =ᵐ[e₂.law] G ∘ h₂ := by
    filter_upwards [g₂, hr₂] with ω hω hr
    rw [hG]
    exact Prod.ext (N2_3.stageOfPaths_eq hr ⟨hω.1, hω.2⟩).symm rfl
  refine ⟨(hGm.comp hC.2.1).aemeasurable.congr a₁.symm, ?_⟩
  rw [he, Measure.map_congr a₁, Measure.map_congr a₂, ← Measure.map_map hGm hC.2.1,
    ← Measure.map_map hGm hC₂.2.1, InteractingSLE.Determination.map_field_eq hC hC₂]

/-- **Step 1 (`pathOf_boundary`), without hypothesis.** A legal boundary line moved to its root,
with the moved field of its flow line, is a path of the word. -/
theorem pathOf_boundary' {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} (hk : 0 < k) {b : Steps}
    {x θ : ℝ} (hleg : (b.word k x θ).legal) {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → HField} {A : Ω → Curve} (hA : BoundaryLine k b x θ P h A) :
    ∃ h' : Ω → HField,
      (∀ ω, InteractingSLE.IsTranslateAddConst x (θ * QuantumZipper.chiC k) (h ω) (h' ω)) ∧
      PathOf k (b.word k x θ) P h' (fun ω => (A ω).map (translate (-x))) :=
  pathOf_boundary hk hleg hA (coupledByLaw hk hleg.1)

end IGBlueprint.Lib.N5_2

