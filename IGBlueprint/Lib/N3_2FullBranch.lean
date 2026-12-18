import IGBlueprint.Lib.N3_2FreeShore
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N1_1Prefix

/-!
# Node 14.1: a pasted path in a single pocket is the chart image of its branch

When a holder chord has one pocket on side `s`, from `pt 0` to `pole` (`OnePocket`), a simple
half-plane chord `y` that follows the pocket is recovered from its branch:
`(p.branch y).map p.chart = y`. So the conditional law of `y` is the chart image of the branch law.

* `continuousOn_inverseOn`: the inverse of a continuous injective map on a compact set is
  continuous on the image;
* `between_chord`: a simple chord from `pt 0` to `pole` is its own piece between those points;
* `map_branch`: the identity above.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

theorem inverseOn_spec {f : SphereMap} {K : Set Sph} {y : Sph} (hy : y ∈ f '' K) :
    InverseOn f K y ∈ K ∧ f (InverseOn f K y) = y := by
  obtain ⟨x, hx, hxy⟩ := hy
  exact Classical.epsilon_spec (p := fun x => x ∈ K ∧ f x = y) ⟨x, hx, hxy⟩

/-- The inverse of a continuous injective map on a compact set is continuous on the image. -/
theorem continuousOn_inverseOn {f : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hi : InjOn f K) : ContinuousOn (InverseOn f K) (f '' K) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨f '' (K ∩ t), ((hK.inter_right ht).image_of_continuousOn
    (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨hyt, hyK⟩
    obtain ⟨h1, h2⟩ := inverseOn_spec hyK
    exact ⟨⟨_, ⟨h1, hyt⟩, h2⟩, hyK⟩
  · rintro ⟨⟨x, ⟨hxK, hxt⟩, rfl⟩, hyK⟩
    obtain ⟨h1, h2⟩ := inverseOn_spec hyK
    refine ⟨?_, hyK⟩
    rw [hi h1 hxK h2]
    exact hxt

theorem firstTime_start {y : Curve} {x : Sph} (h0 : y.run 0 = x) : y.firstTime {x} = 0 := by
  unfold Curve.firstTime
  refine le_antisymm (csInf_le ⟨0, ?_⟩ (Or.inr ⟨⟨le_rfl, zero_le_one⟩, h0⟩)) ?_
  · rintro t (rfl | ⟨ht, -⟩)
    · exact zero_le_one
    · exact ht.1
  · refine le_csInf ⟨1, mem_insert _ _⟩ ?_
    rintro t (rfl | ⟨ht, -⟩)
    · exact zero_le_one
    · exact ht.1

theorem firstTime_finish {y : Curve} (hs : y.Simple) {x : Sph} (h1 : y.run 1 = x) :
    y.firstTime {x} = 1 := by
  unfold Curve.firstTime
  have e : insert (1 : ℝ) {t ∈ unitInterval | y.run t ∈ ({x} : Set Sph)} = {1} := by
    ext t
    simp only [mem_insert_iff, mem_setOf_eq, mem_singleton_iff]
    constructor
    · rintro (h | ⟨ht, hx⟩)
      · exact h
      · exact hs ht ⟨zero_le_one, le_rfl⟩ (hx.trans h1.symm)
    · exact Or.inl
  rw [e, csInf_singleton]

/-- A simple chord from `x` to `x'` is its own piece between them. -/
theorem between_chord {y : Curve} (hs : y.Simple) {x x' : Sph} (h0 : y.run 0 = x)
    (h1 : y.run 1 = x') : y.between x x' = y := by
  unfold Curve.between
  rw [firstTime_start h0, firstTime_finish hs h1]
  exact N1_1.part_zero_one y

/-- **A path following the single pocket is the chart image of its branch.** -/
theorem map_branch {c : Curve} {p : Pocket} (hp : p.ofChord c) (hfl : p.first = 0 ∧ p.last = 1)
    (hc0 : c.run 0 = pt 0) (hc1 : c.run 1 = pole) {y : Curve} (hys : y.Simple)
    (hy0 : y.run 0 = pt 0) (hy1 : y.run 1 = pole) (hf : p.follows y) :
    (p.branch y).map p.chart = y := by
  have hsc := hp.2.2.2.2.1
  have hen : p.entry = pt 0 := by
    show p.chart (pt 0) = pt 0
    rw [hsc.1.2.1, hfl.1, hc0]
  have hex : p.exit = pole := by
    show p.chart pole = pole
    rw [hsc.1.2.2, hfl.2, hc1]
  have hbet : y.between p.entry p.exit = y := by
    rw [hen, hex]
    exact between_chord hys hy0 hy1
  have htr : y.trace ⊆ p.chart '' closure half := by
    have := hf.2
    rw [hbet] at this
    exact this.trans (N19_2.closure_subset_image hsc)
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hcont := hsc.1.1.2
  have hKi : IsCompact (p.chart '' closure half) := hK.image_of_continuousOn hcont
  unfold Pocket.branch
  rw [hbet, N17_2Chart.map_map hKi hK htr (continuousOn_inverseOn hK hcont hsc.2)
    (fun z hz => (inverseOn_spec hz).1) hcont]
  rw [N17_2Chart.map_congr (f := p.chart ∘ InverseOn p.chart (closure half)) (g := id) htr
    fun z hz => (inverseOn_spec hz).2]
  exact N1_1.map_id y

end IGBlueprint.Lib.N14_1
