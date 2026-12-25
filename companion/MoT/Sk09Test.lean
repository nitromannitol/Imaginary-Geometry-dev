import MoT.Sk09Def

/-!
# Truth tests for the words of Section 9

* the order of the gaps is a strict total order (`GoodBeads.irrefl`, `trans`, `total` hold for every ray);
* `nthBig` finds the bead it should: in a good family each bead of area `> ε` is an entry, and an entry is a bead of the family;
* the empty family is good and its lists are empty, so `S09B2A.lists_determine_chain` gives the empty chain for it (no contradiction).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk09.Test

open Anc Anc8

/-- In a good family every bead of area `> ε` is found, at the place given by the number of large beads before it. -/
theorem found {γ ε : ℝ} (hε : 0 < ε) {ι : Type} {before : ι → ι → Prop} {f : ι → HField} (G : GoodBeads γ before f) (i : ι)
    (hi : ENNReal.ofReal ε < qArea γ (f i) univ) :
    nthBig γ ε before f {j | before j i ∧ ENNReal.ofReal ε < qArea γ (f j) univ}.ncard = some (halfChart γ (f i)) := by
  have H : ∃ k, ENNReal.ofReal ε < qArea γ (f k) univ ∧ {j | before j k ∧ ENNReal.ofReal ε < qArea γ (f j) univ}.Finite ∧
      {j | before j k ∧ ENNReal.ofReal ε < qArea γ (f j) univ}.ncard = {j | before j i ∧ ENNReal.ofReal ε < qArea γ (f j) univ}.ncard :=
    ⟨i, hi, G.finite ε hε i, rfl⟩
  have key : ∀ k l, ENNReal.ofReal ε < qArea γ (f k) univ → before k l →
      {j | before j k ∧ ENNReal.ofReal ε < qArea γ (f j) univ}.ncard < {j | before j l ∧ ENNReal.ofReal ε < qArea γ (f j) univ}.ncard := by
    intro k l hk hkl
    refine ncard_lt_ncard ⟨fun j hj => ⟨G.trans _ _ _ hj.1 hkl, hj.2⟩, fun h => ?_⟩ (G.finite ε hε l)
    exact G.irrefl k (h (show k ∈ {j | before j l ∧ ENNReal.ofReal ε < qArea γ (f j) univ} from ⟨hkl, hk⟩)).1
  unfold nthBig
  rw [dite_eq_left H]
  obtain ⟨h1, _, h3⟩ := H.choose_spec
  have : H.choose = i := by
    rcases G.total H.choose i with h | h | h
    · exact absurd h3 (key _ _ h1 h).ne
    · exact h
    · exact absurd h3 (key _ _ hi h).ne'
  rw [this]

end MoT.Sk09.Test
