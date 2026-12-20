import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-! A countable criterion for uniform continuity of the normalized chart on its open parameter
disk. It is the continuity condition for extending the chart to the closed disk. -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N4_5BoundaryMeas

variable {α β Ω : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]

private theorem uniformContinuous_iff_dense {d : ℕ → α} (hd : DenseRange d) {f : α → β}
    (hf : Continuous f) :
    UniformContinuous f ↔ ∀ m : ℕ, ∃ n : ℕ, ∀ i j : ℕ,
      dist (d i) (d j) ≤ 1 / ((n : ℝ) + 1) → dist (f (d i)) (f (d j)) ≤ 1 / ((m : ℝ) + 1) := by
  constructor
  · intro h m
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff_le.1 h (1 / ((m : ℝ) + 1)) (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    exact ⟨n, fun i j hij => h (hij.trans hn.le)⟩
  · intro h
    refine Metric.uniformContinuous_iff.2 fun ε hε => ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := h m
    refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
    intro x y hxy
    obtain ⟨a, ha, halim⟩ := mem_closure_iff_seq_limit.1 (hd x)
    obtain ⟨b, hb, hblim⟩ := mem_closure_iff_seq_limit.1 (hd y)
    have hlim := ((hf.tendsto x).comp halim).dist ((hf.tendsto y).comp hblim)
    apply lt_of_le_of_lt (le_of_tendsto hlim ?_) hm
    filter_upwards [(halim.dist hblim).eventually_lt_const hxy] with i hi
    obtain ⟨j, hj⟩ := ha i
    obtain ⟨l, hl⟩ := hb i
    change dist (a i) (b i) < 1 / ((n : ℝ) + 1) at hi
    change dist (f (a i)) (f (b i)) ≤ 1 / ((m : ℝ) + 1)
    rw [← hj, ← hl] at hi ⊢
    exact hn j l hi.le

/-- Uniform continuity of a family of continuous charts is measurable if evaluations at a fixed
dense sequence are measurable. -/
theorem measurableSet_uniformContinuous [MeasurableSpace Ω] [MeasurableSpace β] [BorelSpace β]
    [SecondCountableTopology β] {d : ℕ → α} (hd : DenseRange d) {F : Ω → α → β}
    (hF : ∀ ω, Continuous (F ω)) (hm : ∀ i, Measurable fun ω => F ω (d i)) :
    MeasurableSet {ω | UniformContinuous (F ω)} := by
  have e : {ω | UniformContinuous (F ω)} = ⋂ m : ℕ, ⋃ n : ℕ, ⋂ i : ℕ, ⋂ j : ℕ,
      {ω | dist (d i) (d j) ≤ 1 / ((n : ℝ) + 1) →
        dist (F ω (d i)) (F ω (d j)) ≤ 1 / ((m : ℝ) + 1)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, uniformContinuous_iff_dense hd (hF ω)]
  rw [e]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases h : dist (d i) (d j) ≤ 1 / ((n : ℝ) + 1)
  · simpa only [h, true_implies] using
      measurableSet_le ((hm i).dist (hm j)) (measurable_const (a := 1 / ((m : ℝ) + 1)))
  · have he : {ω : Ω | dist (d i) (d j) ≤ 1 / ((n : ℝ) + 1) →
        dist (F ω (d i)) (F ω (d j)) ≤ 1 / ((m : ℝ) + 1)} = univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact fun hh => (h hh).elim
    rw [he]
    exact MeasurableSet.univ

/-- On the event of uniform continuity, extension to the closure preserves measurable point
evaluations. Apply this with the open disk as a dense subset of the closed disk. -/
theorem exists_measurable_extension [MeasurableSpace Ω] [MeasurableSpace β] [BorelSpace β]
    [SecondCountableTopology β] [T0Space β] [CompleteSpace β] {s : Set α} (hs : Dense s)
    {F : Ω → s → β} (hF : ∀ ω, UniformContinuous (F ω))
    (hm : ∀ x : s, Measurable fun ω => F ω x) :
    ∃ G : Ω → α → β, (∀ ω, Continuous (G ω)) ∧ (∀ ω (x : s), G ω x = F ω x) ∧
      ∀ x, Measurable fun ω => G ω x := by
  let G := fun ω => hs.extend (F ω)
  have hc : ∀ ω, Continuous (G ω) := fun ω => (hs.uniformContinuous_extend (hF ω)).continuous
  have he : ∀ ω (x : s), G ω x = F ω x := fun ω x => hs.extend_of_ind (hF ω) x
  refine ⟨G, hc, he, fun x => ?_⟩
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.1 (hs x)
  refine measurable_of_tendsto_metrizable (fun n => hm ⟨a n, ha n⟩) ?_
  refine tendsto_pi_nhds.2 fun ω => ?_
  refine (((hc ω).tendsto x).comp hlim).congr fun n => ?_
  exact he ω ⟨a n, ha n⟩

end IGBlueprint.Lib.N4_5BoundaryMeas
