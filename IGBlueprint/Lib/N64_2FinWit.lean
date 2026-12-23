import IGBlueprint.Lib.N64_2FinFrm
import IGBlueprint.Lib.N49_4FinBra

/-!
# Node 64.2: the target lies in a cell

`witStep`: the step `WitStep`. Outside the filled band the target is joined to the boundary off the branch, and then the past of the fusion
has a free boundary point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (pole_cdisc isRegion_disc)

local notation "I" => unitInterval

/-- **The step `WitStep`.** -/
theorem witStep : WitStep := by
  intro d u he h0 hB hA hr hpre
  by_contra hn
  have hcont := par_cont he h0
  have hinj := par_inj he h0
  obtain ⟨x, hx, hxu⟩ : pt u ∈ d.toParent '' disc := by rw [par_open he h0]; exact ⟨u, hA.hu, rfl⟩
  have hYs : d.Y.trace ⊆ closure disc := fun _ hx => hB.1.2.2.1 (by rw [hB.1.2.1]; exact N47_2Fin.subset_fill _ hx)
  have hX : (X d).trace = d.toParent '' d.Y.trace := by
    obtain ⟨σ, hσ⟩ := N47_2Fin.exists_seen hcont.continuousOn (hinj.mono hYs)
    rw [← hB.2, hσ.trace]
  have hcY : IsClosed d.Y.trace := (N19_2.isCompact_trace _).isClosed
  have hxF : x ∉ planarFill d.Y.trace := by
    rw [← hB.1.2.1]
    rintro (h | h)
    · obtain ⟨C, hC, hx'⟩ := mem_iUnion₂.1 h
      exact hn ⟨C, hC, hxu ▸ mem_image_of_mem _ hx'⟩
    · exact hr (hxu ▸ mem_image_of_mem _ h)
  have hxO : x ∈ connectedComponentIn d.Y.traceᶜ pole := by rw [← N47_2Fin.compl_fill]; exact hxF
  have hxY := connectedComponentIn_subset _ _ hxO
  have hpO : pole ∈ connectedComponentIn d.Y.traceᶜ pole := mem_connectedComponentIn fun h => pole_cdisc (hYs h)
  -- the component in the disc
  set V := connectedComponentIn (disc \ d.Y.trace) x with hV
  have hopen : IsOpen (disc \ d.Y.trace) := isRegion_disc.1.sdiff hcY
  have hVs : V ⊆ disc \ d.Y.trace := connectedComponentIn_subset _ _
  have hxV : x ∈ V := mem_connectedComponentIn ⟨hx, hxY⟩
  obtain ⟨z, hz, hzV⟩ : ∃ z, z ∈ closure V ∧ z ∉ V ∪ d.Y.trace := by
    by_contra hno
    push Not at hno
    have h3 := (isPreconnected_connectedComponentIn (x := pole) (F := d.Y.traceᶜ)).subset_or_subset hopen.connectedComponentIn
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left (subset_closure (s := V))) fun y hy => by
        by_cases h4 : y ∈ V
        · exact Or.inl h4
        · exact Or.inr fun h5 => (hno y h5).elim h4 (connectedComponentIn_subset _ _ hy)
    rcases h3 with h3 | h3
    · exact pole_cdisc (subset_closure (hVs (h3 hpO)).1)
    · exact h3 hxO (subset_closure hxV)
  have hzd : z ∈ closure disc := closure_mono (fun y hy => (hVs hy).1) hz
  have hzn : z ∉ disc := fun h => by
    have h1 : z ∈ disc \ d.Y.trace := ⟨h, fun h => hzV (Or.inr h)⟩
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hz _ hopen.connectedComponentIn (mem_connectedComponentIn h1)
    refine hzV (Or.inl ?_)
    rw [hV, connectedComponentIn_eq hy2, ← connectedComponentIn_eq hy1]
    exact mem_connectedComponentIn h1
  set P := Fusion.past (fusedAt d.K d.w d.g u) with hP
  have hPX : P.trace ⊆ d.toParent '' d.Y.trace := by rw [← hX]; exact N49_3Fin.trace_prefix hpre
  have hoff : ∀ y ∈ closure disc, y ∉ d.Y.trace → d.toParent y ∉ P.trace := fun y hy h1 h2 => by
    obtain ⟨y', hy', e⟩ := hPX h2
    exact h1 (hinj (hYs hy') hy e ▸ hy')
  refine hA.cut.no ⟨d.toParent z, ⟨?_, hoff z hzd fun h => hzV (Or.inr h)⟩, ?_⟩
  · rw [N36_2Fin.isOpen_half.frontier_eq]
    refine ⟨par_image he h0 ▸ mem_image_of_mem _ hzd, fun h => ?_⟩
    rw [← par_open he h0] at h
    obtain ⟨y, hy, e⟩ := h
    exact hzn (hinj (subset_closure hy) hzd e ▸ hy)
  · have h1 : d.toParent '' V ⊆ P.atPoint u := by
      refine (isPreconnected_connectedComponentIn.image _ hcont.continuousOn).subset_connectedComponentIn ⟨x, hxV, hxu⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨par_open he h0 ▸ mem_image_of_mem _ (hVs hy).1, hoff y (subset_closure (hVs hy).1) (hVs hy).2⟩
    exact closure_mono h1 (hcont.continuousOn.image_closure ⟨z, hz, rfl⟩)

end IGBlueprint.Lib.N64_2Fin
