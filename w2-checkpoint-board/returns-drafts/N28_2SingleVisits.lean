import IGBlueprint.Traversals

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Local simplicity throughout a compact prefix makes its repeated
visit relation compact. The diagonal is avoided even in the closure. -/
theorem compact_repeat_relation {f : ℝ → ℂ} {K : Set ℝ}
    (hK : IsCompact K) (hf : Continuous f)
    (hl : ∀ s ∈ K, ∃ N ∈ 𝓝 s, InjOn f (N ∩ K)) :
    IsCompact {z : ℝ × ℝ | z.1 ∈ K ∧ z.2 ∈ K ∧ z.1 ≠ z.2 ∧ f z.1 = f z.2} := by
  let D := {z : ℝ × ℝ | z.1 ∈ K ∧ z.2 ∈ K ∧ z.1 ≠ z.2 ∧ f z.1 = f z.2}
  have hD : IsClosed D := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.2
    intro z hz
    change ¬ (z.1 ∈ K ∧ z.2 ∈ K ∧ z.1 ≠ z.2 ∧ f z.1 = f z.2) at hz
    by_cases h1 : z.1 ∈ K
    · by_cases h2 : z.2 ∈ K
      · by_cases he : z.1 = z.2
        · obtain ⟨N,hN,hi⟩ := hl z.1 h1
          have hN' : N ∈ 𝓝 z.2 := he ▸ hN
          filter_upwards [(continuous_fst.tendsto z).eventually_mem hN,
            (continuous_snd.tendsto z).eventually_mem hN'] with w hw1 hw2
          intro hw
          exact hw.2.2.1 (hi ⟨hw1,hw.1⟩ ⟨hw2,hw.2.1⟩ hw.2.2.2)
        · have hne : f z.1 ≠ f z.2 := fun h => hz ⟨h1,h2,he,h⟩
          have hO : IsOpen {w : ℝ × ℝ | f w.1 ≠ f w.2} :=
            isOpen_ne_fun (hf.comp continuous_fst) (hf.comp continuous_snd)
          filter_upwards [hO.mem_nhds hne] with w hw
          exact fun h => hw h.2.2.2
      · filter_upwards [(continuous_snd.tendsto z).eventually_mem (hK.isClosed.isOpen_compl.mem_nhds h2)] with w hw
        exact fun h => hw h.2.1
    · filter_upwards [(continuous_fst.tendsto z).eventually_mem (hK.isClosed.isOpen_compl.mem_nhds h1)] with w hw
      exact fun h => hw h.1
  exact (hK.prod hK).of_isClosed_subset hD fun z hz => ⟨hz.1,hz.2.1⟩

/-- The set of times with another visit on a compact prefix is closed,
so all single visits form a relatively open set of the prefix. -/
theorem closed_repeat_times {f : ℝ → ℂ} {K : Set ℝ}
    (hK : IsCompact K) (hf : Continuous f)
    (hl : ∀ s ∈ K, ∃ N ∈ 𝓝 s, InjOn f (N ∩ K)) :
    IsClosed {s | s ∈ K ∧ ∃ t ∈ K, s ≠ t ∧ f s = f t} := by
  have h := (compact_repeat_relation hK hf hl).image continuous_fst
  have he : Prod.fst '' {z : ℝ × ℝ | z.1 ∈ K ∧ z.2 ∈ K ∧ z.1 ≠ z.2 ∧ f z.1 = f z.2} =
      {s | s ∈ K ∧ ∃ t ∈ K, s ≠ t ∧ f s = f t} := by
    ext s
    constructor
    · rintro ⟨⟨x,y⟩,hx,rfl⟩
      exact ⟨hx.1,y,hx.2.1,hx.2.2⟩
    · rintro ⟨hs,t,ht,hne,he⟩
      exact ⟨(s,t),⟨hs,ht,hne,he⟩,rfl⟩
  rw [← he]
  exact h.isClosed

end IGBlueprint.Lib.N28_2
