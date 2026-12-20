import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Compactness.Compact

/-! A compact lifted traversal has a finite subdivision meeting at most one of a finite
family of disjoint closed boundary curves per block. -/

set_option autoImplicit false

open Set Topology
open scoped unitInterval

namespace IGBlueprint.Lib.N30_1ArcBlocks

/-- The subdivision allows repeated terminal times. On each block, any two hits of members
of the family must be hits of the same member. -/
theorem exists_blocks_meeting_at_most_one {X : Type*} [TopologicalSpace X]
    {ι : Type*} [Finite ι] (K : ι → Set X) (hK : ∀ i, IsClosed (K i))
    (hdis : Pairwise fun i j => Disjoint (K i) (K j))
    {w : I → X} (hw : Continuous w) :
    ∃ t : ℕ → I, t 0 = 0 ∧ Monotone t ∧ (∃ m, ∀ n ≥ m, t n = 1) ∧
      ∀ n (u v : I), u ∈ Icc (t n) (t (n + 1)) → v ∈ Icc (t n) (t (n + 1)) →
        ∀ i j, w u ∈ K i → w v ∈ K j → i = j := by
  let U : I → Set I := fun x => ⋂ i ∈ {i | w x ∉ K i}, (w ⁻¹' K i)ᶜ
  have hUo (x : I) : IsOpen (U x) :=
    (Set.toFinite _).isOpen_biInter (fun i _ => ((hK i).preimage hw).isOpen_compl)
  have hU (x : I) : x ∈ U x := mem_iInter₂.mpr fun _ hi => hi
  have hcov : univ ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x, hU x⟩
  obtain ⟨t, h0, hinc, hlast, hblocks⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hUo hcov
  refine ⟨t, h0, hinc, hlast, ?_⟩
  intro n u v hu hv i j hi hj
  obtain ⟨x, hx⟩ := hblocks n
  have hxi : w x ∈ K i := by
    by_contra hn
    exact (mem_iInter₂.mp (hx hu) i hn) hi
  have hxj : w x ∈ K j := by
    by_contra hn
    exact (mem_iInter₂.mp (hx hv) j hn) hj
  by_contra hij
  exact disjoint_left.mp (hdis hij) hxi hxj

end IGBlueprint.Lib.N30_1ArcBlocks
