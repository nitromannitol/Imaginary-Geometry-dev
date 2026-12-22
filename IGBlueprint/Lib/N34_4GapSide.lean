import IGBlueprint.Lib.N29_1W

/-! Node 34.4, the planar step of `mark_event`. Three proper lines in the log plane,
`f'` below `f` below `g`. In a piece `W` of the gap between `f'` and `g`, a point off `f`
is above `f` exactly when it can reach `g` (off `f`) inside `W` without crossing `f`.
So the side of `f` is read from `f` inside `W` alone, with no chart. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N29_1

theorem closure_upSet_diff {f : ℝ → ℂ} (hf : ProperLine f) {p : ℂ}
    (hp : p ∈ closure (upSet f)) (hn : p ∉ range f) : p ∈ upSet f := by
  obtain ⟨-, hD, hdisj, hcov, -⟩ := hf.sides
  have : p ∈ upSet f ∪ downSet f := by rw [hcov]; exact hn
  rcases this with h | h
  · exact h
  · exact absurd h (fun h => (hdisj.closure_left hD).le_bot ⟨hp, h⟩)

theorem closure_downSet_diff {f : ℝ → ℂ} (hf : ProperLine f) {p : ℂ}
    (hp : p ∈ closure (downSet f)) (hn : p ∉ range f) : p ∈ downSet f := by
  obtain ⟨hU, -, hdisj, hcov, -⟩ := hf.sides
  have : p ∈ upSet f ∪ downSet f := by rw [hcov]; exact hn
  rcases this with h | h
  · exact absurd h (fun h => (hdisj.closure_right hU).le_bot ⟨h, hp⟩)
  · exact h

/-- **The side of the middle line is read inside the gap.** -/
theorem mem_upSet_iff_reaches {f' f g : ℝ → ℂ} (hf' : ProperLine f') (hf : ProperLine f)
    (hg : ProperLine g) (hfg : upSet g ⊆ upSet f) (hf'f : downSet f' ⊆ downSet f)
    {W : Set ℂ} (hW : IsOpen W) (hWg : W ⊆ downSet g)
    (hfr : closure W ⊆ W ∪ range f' ∪ range g) {u : ℂ} (hu : u ∈ W) (huf : u ∉ range f) :
    u ∈ upSet f ↔
      (closure (connectedComponentIn (W \ range f) u) ∩ (range g \ range f)).Nonempty := by
  obtain ⟨hU, hD, hdisj, hcov, hUc, -, ⟨Y, hY⟩, -⟩ := hf.sides
  set C := connectedComponentIn (W \ range f) u with hC
  have huC : u ∈ C := mem_connectedComponentIn ⟨hu, huf⟩
  have hCsub : C ⊆ W \ range f := connectedComponentIn_subset _ _
  have hCpre : IsPreconnected C := isPreconnected_connectedComponentIn
  have hcl : IsClosed (range f) := by
    rw [← isOpen_compl_iff, ← hcov]
    exact hU.union hD
  have hCo : IsOpen C := (hW.sdiff hcl).connectedComponentIn
  have hCside : C ⊆ upSet f ∪ downSet f := by
    rw [hcov]
    exact fun p hp => (hCsub hp).2
  constructor
  · intro huU
    by_contra hcon
    have hCU : C ⊆ upSet f :=
      hCpre.subset_left_of_subset_union hU hD hdisj hCside ⟨u, huC, huU⟩
    have hclC : ∀ p ∈ closure C, p ∈ upSet f → p ∈ C := by
      intro p hp hpU
      have hpf : p ∉ range f := by
        have : p ∈ upSet f ∪ downSet f := Or.inl hpU
        rwa [hcov] at this
      have hpW : p ∈ W := by
        rcases hfr (closure_mono (hCsub.trans sdiff_subset) hp) with (h | h) | h
        · exact h
        · have h1 : p ∈ closure (downSet f) :=
            closure_mono hf'f (hf'.subset_closure_sides h).2
          exact absurd (closure_downSet_diff hf h1 hpf) (fun h => hdisj.le_bot ⟨hpU, h⟩)
        · exact absurd ⟨p, hp, h, hpf⟩ hcon
      have hins : IsPreconnected (insert p C) :=
        hCpre.subset_closure (subset_insert _ _) (insert_subset hp subset_closure)
      exact hins.subset_connectedComponentIn (mem_insert_of_mem _ huC)
        (insert_subset (show p ∈ W \ range f from ⟨hpW, hpf⟩) hCsub) (mem_insert _ _)
    have hUC : upSet f ⊆ C := by
      refine hUc.subset_left_of_subset_union hCo (isClosed_closure (s := C)).isOpen_compl
        ?_ ?_ ⟨u, huU, huC⟩
      · exact disjoint_compl_right.mono_left subset_closure
      · intro p hp
        by_cases h : p ∈ closure C
        · exact Or.inl (hclC p h hp)
        · exact Or.inr h
    obtain ⟨-, -, hdg, -, -, -, ⟨Yg, hYg⟩, -⟩ := hg.sides
    have h1 := hY (max Y Yg) (le_max_left _ _)
    have h2 := hYg (max Y Yg) (le_max_right _ _)
    exact hdg.le_bot ⟨h2, hWg (hCsub (hUC h1)).1⟩
  · rintro ⟨v, hvC, hvg, hvf⟩
    have hv : v ∈ upSet f :=
      closure_upSet_diff hf (closure_mono hfg (hg.subset_closure_sides hvg).1) hvf
    obtain ⟨c, hcU, hcC⟩ := mem_closure_iff.1 hvC _ hU hv
    exact hCpre.subset_left_of_subset_union hU hD hdisj hCside ⟨c, hcC, hcU⟩ huC

/-- A component of the gap has its frontier on the two walls, so the criterion applies
to it (the lens at the mark is such a component). -/
theorem gap_component_frontier {f' g : ℝ → ℂ} (hf' : ProperLine f') (hg : ProperLine g)
    (u₀ : ℂ) :
    let W := connectedComponentIn (upSet f' ∩ downSet g) u₀
    IsOpen W ∧ W ⊆ downSet g ∧ closure W ⊆ W ∪ range f' ∪ range g := by
  intro W
  obtain ⟨hU, -, hdisj', hcov', -⟩ := hf'.sides
  obtain ⟨-, hD, hdisjg, hcovg, -⟩ := hg.sides
  have hsub : W ⊆ upSet f' ∩ downSet g := connectedComponentIn_subset _ _
  refine ⟨(hU.inter hD).connectedComponentIn, hsub.trans inter_subset_right, ?_⟩
  intro p hp
  by_cases h1 : p ∈ range f'
  · exact Or.inl (Or.inr h1)
  by_cases h2 : p ∈ range g
  · exact Or.inr h2
  refine Or.inl (Or.inl ?_)
  have hpU := closure_upSet_diff hf' (closure_mono (hsub.trans inter_subset_left) hp) h1
  have hpD := closure_downSet_diff hg (closure_mono (hsub.trans inter_subset_right) hp) h2
  have hne : W.Nonempty := closure_nonempty_iff.1 ⟨p, hp⟩
  obtain ⟨w, hw⟩ := hne
  have hu₀ : u₀ ∈ upSet f' ∩ downSet g := connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩
  have hins : IsPreconnected (insert p W) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hp subset_closure)
  exact hins.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hu₀))
    (insert_subset (show p ∈ upSet f' ∩ downSet g from ⟨hpU, hpD⟩) hsub) (mem_insert _ _)

end IGBlueprint.Lib.N34_4
