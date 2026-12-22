import IGBlueprint.S19Data
import IGBlueprint.S17Refine
import IGBlueprint.S03
import IGBlueprint.Lib.N19_2
import IGBlueprint.Lib.N19_3Fin
import IGBlueprint.Lib.N19_4Fin
import IGBlueprint.Lib.N19_5Fin
import IGBlueprint.Lib.N19_1RepMain

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 19.1. The old readings are inherited, including on connectors.
The new banks use d before the cut and zero afterwards. -/
theorem n19_1 (K : ℝ) (hK : 8 ≤ K) (w : Word) (hw : w.filling K) (s : Side)
    (x : ℝ) (hx : x ∈ s.ray) (hfree : x ∉ w.marks) :
    let μ := chordal K w
    ∃ A : Curve → WideSplit, AEMeasurable A μ ∧
      (∀ᵐ c ∂μ, (A c).divides w x s ∧ (A c).traversed c) ∧
      Conditional μ A id (fun a P => a.childLaws w K P) := by
  exact Lib.N19_1Rep.n19_1_rep K hK w hw s x hx hfree

/-- 19.2. Filling of the full closed Jordan domain. -/
theorem n19_2 (K : ℝ) (hK : 8 ≤ K) (w : Word) (hw : w.filling K)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y) :
    ∀ᵐ c ∂chordIn f K w, c.trace = closure U := by
  refine IGBlueprint.Lib.N19_2.fill_closure (K := K) (by linarith) (arcOf := WideSplit.arc)
    (ordOf := WideSplit.order) ?_ (Filling := fun v => v.filling K) (fun v h => h.1) ?_ hw hf
  · exact measurable_fst.comp (measurable_snd.comp (comap_measurable _))
  · intro v hv s x hx hfree
    obtain ⟨A, hA, hae, hcond⟩ := n19_1 K hK v hv s x hx hfree
    refine ⟨A, hA, hae.mono fun c h => ⟨h.1.1, h.1.2.1, h.1.2.2.2.2.1, h.1.2.2.2.2.2.1, h.2.1,
      h.2.2.1⟩, ?_⟩
    obtain ⟨κ, hG, hR⟩ := hcond
    exact ⟨κ, hG, hR.mono fun a h i hi => by
      obtain ⟨v', hv', hl⟩ := h.1 i hi
      exact ⟨v', hv'.1, hl⟩⟩

/-- 19.3. Each physical interval changes from s to d-s. The separated
increments in reverse order therefore keep their sign. -/
theorem n19_3 (K : ℝ) (hK : 8 ≤ K) (w : Word) (hw : w.filling K) (hn : w.nonneg)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y) :
    backwards (chordIn f K w) = chordIn (f ∘ exchange) K (w.complement K) := by
  exact Lib.N19_3Fin.n19_3 K hK w hw hn U x y f hf

/-- 19.4. Ordinary adjacent chords at strictly super-eight variance. -/
theorem n19_4 (K a b : ℝ) (hK : 8 < K) (ha : -2 < a) (hb : -2 < b) :
    antiSymmetric (adjLaw K a b) ↔ a = K/4-2 ∧ b = K/4-2 := by
  exact Lib.N19_4Fin.n19_4 K a b hK ha hb

/-- 19.5. At the endpoint, every pair of nonnegative weights qualifies. -/
theorem n19_5 (a b : ℝ) (ha : -2 < a) (hb : -2 < b) :
    antiSymmetric (adjLaw 8 a b) ↔ 0 ≤ a ∧ 0 ≤ b := by
  exact Lib.N19_5Fin.n19_5 a b ha hb

end IGBlueprint
