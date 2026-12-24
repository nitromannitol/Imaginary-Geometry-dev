import IGBlueprint.Lib.WideChildLaws
import IGBlueprint.Lib.N4_5B

/-!
# Node 19.1, repaired: the statement

`Chamber.inherits` is the author's own repair of the clause of 19.1: an old reading is asked for only at a point which
has a neighbourhood sent into one physical ray. `inherits_of`: the clause `inherits'` implies it, so the
node in the form `WideChildLaws.Corrected` gives the node in the author's form (`rep_of_corrected`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N19_1Rep

open IGBlueprint IGBlueprint.Lib

theorem hopen : IsOpen half := N1_1.isOpen_half

theorem ray_frontier {t : Side} {z : Sph} (h : z ∈ t.physicalRay) : z ∈ frontier half := by
  obtain ⟨y, -, rfl⟩ := h
  rw [hopen.frontier_eq]; exact N4_5B.realPt_mem_frontier y

theorem frontier_not_half {z : Sph} (h : z ∈ frontier half) : z ∉ half := by
  rw [hopen.frontier_eq] at h
  exact h.2

/-- **The audit's repair implies the author's.** -/
theorem inherits_of {C : Chamber} {K : ℝ} {w v : Word} {past : Bool} (h : WideChildLaws.inherits' C K w v past) :
    Chamber.inherits C K w v past := by
  refine ⟨h.1, fun s x hx hm => ⟨fun hz => (h.2 s x hx hm).1 fun hj => ?_, fun t y hy hz hyw ⟨a, b, hab, hI⟩ =>
    (h.2 s x hx hm).2 ?_ t y hy hz hyw⟩⟩
  · exact frontier_not_half (show C.chart (realPt x) ∈ frontier half from interior_subset (s := {r : ℝ | C.chart (realPt r) ∈ frontier half}) hj) hz
  · exact mem_interior.2 ⟨Ioo a b, fun u hu => ray_frontier (hI u hu), isOpen_Ioo, hab⟩

/-- **The node in the audit's form gives the node in the author's form.** -/
theorem rep_of_corrected (h : WideChildLaws.Corrected) (K : ℝ) (hK : 8 ≤ K) (w : Word) (hw : w.filling K) (s : Side)
    (x : ℝ) (hx : x ∈ s.ray) (hfree : x ∉ w.marks) :
    let μ := chordal K w
    ∃ A : Curve → WideSplit, AEMeasurable A μ ∧
      (∀ᵐ c ∂μ, (A c).divides w x s ∧ (A c).traversed c) ∧
      Conditional μ A id (fun a P => WideSplit.childLaws a w K P) := by
  obtain ⟨A, h1, h2, κ, h3, h4⟩ := h K hK w hw s x hx hfree
  refine ⟨A, h1, h2, κ, h3, h4.mono fun a ha => ⟨fun i hi => ?_, ha.2⟩⟩
  obtain ⟨v, hv, hl⟩ := ha.1 i hi
  exact ⟨v, inherits_of hv, hl⟩

end IGBlueprint.Lib.N19_1Rep
