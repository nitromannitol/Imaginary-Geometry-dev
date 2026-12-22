import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_LocalChange

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem SnocSlots {m : ℕ} {b : Fin m → ℝ} {θ : ℝ} {f : ℝ → ℝ}
    (hm : StrictMono b) (hi : ∀ j, b j ∈ Ioo (0 : ℝ) 1)
    (hf : StrictMonoOn f (Ioo 0 1)) (hr : ∀ t ∈ Ioo (0 : ℝ) 1, f t ∈ Ioo (0 : ℝ) θ)
    (ht : θ ∈ Ioo (0 : ℝ) 1) :
    let a : Fin (m+1) → ℝ := Fin.snoc (f ∘ b) θ
    StrictMono a ∧ (∀ j, a j ∈ Ioo (0 : ℝ) 1) ∧
    (∀ i : Fin (m+1), ∀ r, Slot8 a i.castSucc r → r < θ ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, f t = r → Slot8 b i t) ∧
    ∀ r, Slot8 a (Fin.last (m+1)) r → θ < r := by
  intro a
  have hlast : a (Fin.last m) = θ := Fin.snoc_last _ _
  have hcast : ∀ j : Fin m, a j.castSucc = f (b j) := fun j =>
    Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    induction j using Fin.lastCases with
    | last =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast i => rw [hcast, hlast]; exact (hr _ (hi i)).2
    | cast j =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (not_lt.2 (Fin.le_last _))
        | cast i =>
            rw [hcast, hcast]
            exact hf (hi i) (hi j) (hm (Fin.castSucc_lt_castSucc_iff.1 hij))
  · intro j
    induction j using Fin.lastCases with
    | last => rw [hlast]; exact ht
    | cast j => rw [hcast]; exact ⟨(hr _ (hi j)).1, (hr _ (hi j)).2.trans ht.2⟩
  · intro i r ⟨h1, h2⟩
    refine ⟨?_, fun t htt hft => ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
    · have h := h2 (Fin.last m) (by simp only [Fin.val_castSucc, Fin.val_last]; omega)
      rwa [hlast] at h
    · have h := h1 j.castSucc (by simpa using hj)
      rw [hcast, ← hft] at h
      exact (hf.lt_iff_lt (hi j) htt).1 h
    · have h := h2 j.castSucc (by simpa using hj)
      rw [hcast, ← hft] at h
      exact (hf.lt_iff_lt htt (hi j)).1 h
  · intro r ⟨h1, _⟩
    have h := h1 (Fin.last m) (by simp)
    rwa [hlast] at h

end IGBlueprint.Lib.N8_1StageAlign
