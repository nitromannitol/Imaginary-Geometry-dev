import IGBlueprint.Lib.N29_11Defs

/-!
# Node 29.11: visits on both sides of a persistent line force a switch
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_11

open N29_1

variable {f q : ℝ → ℂ}

/-- A visit to one side followed by a visit to the other side forces a switch at some time, even
when the path follows the line for an interval. -/
theorem exists_switch_of_persists (hf : ProperLine f) (hq : Continuous q) (hp : Persists f q)
    {S T : Set ℂ} (hST : SidePair f S T) {u v : ℝ} (huv : u < v) (hu : q u ∈ S) (hv : q v ∈ T) :
    ∃ t, Switches q S T t := by
  obtain ⟨hS, hT, hdisj, hcov⟩ := hST.props hf
  let A : Set ℝ := {r | r ∈ Icc u v ∧ q r ∈ T}
  have hvA : v ∈ A := ⟨⟨huv.le, le_rfl⟩, hv⟩
  have hAne : A.Nonempty := ⟨v, hvA⟩
  have hAbdd : BddBelow A := ⟨u, fun r hr => hr.1.1⟩
  let t := sInf A
  have hut : u ≤ t := le_csInf hAne fun r hr => hr.1.1
  have hafter : ∀ ε > 0, ∃ a ∈ A, t ≤ a ∧ a < t + ε := by
    intro ε hε
    obtain ⟨a, ha, hlt⟩ := exists_lt_of_csInf_lt hAne (show sInf A < t + ε by
      change t < t + ε; linarith)
    exact ⟨a, ha, csInf_le hAbdd ha, hlt⟩
  have hbefore : ∀ a, u ≤ a → a < t → q a ∉ T := fun a hua hat haT =>
    (not_le_of_gt hat) (csInf_le hAbdd ⟨⟨hua, hat.le.trans (csInf_le hAbdd hvA)⟩, haT⟩)
  have hut' : u < t := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hS.preimage hq) u hu
    by_contra h
    obtain ⟨a, ha, -, hlt⟩ := hafter ε hε
    have haS : q a ∈ S := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := ha.1.1
      constructor <;> linarith [not_lt.1 h])
    exact Set.disjoint_left.1 hdisj haS ha.2
  have hnotT : q t ∉ T := by
    intro htT
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hT.preimage hq) t htT
    let a := max (t - ε / 2) u
    have hat : a < t := max_lt (by linarith) hut'
    refine hbefore a (le_max_right _ _) hat (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : t - ε / 2 ≤ a := le_max_left _ _
    constructor <;> linarith
  have hnotS : q t ∉ S := by
    intro htS
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hS.preimage hq) t htS
    obtain ⟨a, ha, hta, hlt⟩ := hafter ε hε
    have haS : q a ∈ S := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith)
    exact Set.disjoint_left.1 hdisj haS ha.2
  have hfreq : ∃ᶠ r in 𝓝[>] t, q r ∈ T := by
    intro h
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
    obtain ⟨a, ha, hta, hlt⟩ := hafter ε hε
    have hta' : t < a := lt_of_le_of_ne hta (fun h => hnotT (h.symm ▸ ha.2))
    exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) hta' ha.2
  refine ⟨t, ?_, hfreq⟩
  by_contra h
  have h' : ∀ᶠ r in 𝓝[<] t, q r ∉ S := not_frequently.1 h
  have hline : ∀ᶠ r in 𝓝[<] t, q r ∈ range f := by
    filter_upwards [h', Ioo_mem_nhdsLT hut'] with r h1 h2
    by_contra hr
    exact hbefore r h2.1.le h2.2 (hST.mem hf hr h1)
  obtain ⟨r, hrT, hrf⟩ := (hfreq.and_eventually (hp t hline)).exists
  have : q r ∈ (range f)ᶜ := hcov ▸ Or.inr hrT
  exact this hrf

end IGBlueprint.Lib.N29_11
