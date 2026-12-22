import IGBlueprint.Lib.N25_3_BothDirections
import IGBlueprint.Lib.N25_3Union

/-! 25.3: the root, with the statement of `IGBlueprint.n25_3`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

variable {Ω : Type} [MeasurableSpace Ω]

/-- 25.3. The set code is its relatively open complement. -/
theorem n25_3 (b : Background) (P : Measure Ω) (h : Ω → Fld b.U)
    (hb : b.valid) (hp : IsProbabilityMeasure P) (hh : HasLawOn P h b.law) :
    (∀ A : Ω → Window, AEMeasurable A P → (∀ᵐ x ∂P, b.allowed (A x)) →
      (LocalExperiment b P h A ↔ Containment b P h A)) ∧
    ∀ (n : ℕ) (A : Ω → Fin n → Window), IndependentOver P h A →
      (∀ i, (∀ᵐ x ∂P, b.allowed (A x i)) ∧ Containment b P h (fun x => A x i)) →
        Containment b P h (fun x => leaveOpen b.U (A x)) := by
  letI : IsProbabilityMeasure P := hp
  exact ⟨fun A ha hal => BothDirections b h hb hh A ha hal,
    fun n A hi hA => containment_leaveOpen b P h hb n A hi (fun i => (hA i).2)⟩

end IGBlueprint.Lib.N25_3
