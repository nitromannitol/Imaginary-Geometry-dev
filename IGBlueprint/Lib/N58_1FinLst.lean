import IGBlueprint.Lib.N58_1FinRea
import IGBlueprint.Lib.N51_1FinTreGeo
import IGBlueprint.Lib.N36_2FinTarEnd
import IGBlueprint.Lib.N30_2Trace

/-!
# Node 58.1, the steps `ListStep` and `FaceStep`

`witness_of`: a listed boundary point of the interval is a witness. The past of the target is a beginning of the branch to the point, since both
targets are available before the fusion; it is a proper beginning, since the branch ends at the point; and the branch does not come back to the
cell of the target (`Cut.miss`, node 51.1). `faceStep`: plane topology.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N58_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N51_1Fin
open IGBlueprint.Lib.N51_1Fin.Tre (Av av_time Cut cut_ae split_ae branch_runs split_prefix prefix_of_strict pt_closure frontier_ne atPoint_sub)
open IGBlueprint.Lib.N49_3Fin (trace_prefix toH)
open IGBlueprint.Lib.StrongMarkov (prefix_trans prefix_self_part)
open IGBlueprint.Lib.N36_2Fin (Ends)

/-- The branch to an interior target comes to the target. -/
theorem target_mem_trace {K : ℝ} {w : Word} {u : ℂ} {g : HField} (hu : u ∈ H)
    (hR : N49_3Fin.Run (w.circular K u) (radialTarget K w u g)) : pt u ∈ (interiorTarget K w u g).trace := by
  have hw := hR.whole
  have h1 : pt 0 ∈ (radialTarget K w u g).path.trace :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, (N36_2Fin.radial_end hw.life hw.valid hw.lim).1⟩
  show pt u ∈ ((radialTarget K w u g).path.map (diskToHalf u)).trace
  rw [N30_2Trace.trace_map _ (N59_2Fin.continuous_diskToHalf u hu)]
  exact ⟨pt 0, h1, N58_1Fin.toH_zero u⟩

theorem branch_eq {K : ℝ} {w : Word} {u : ℂ} (g : HField) (hu : u ∈ H) : targetBranch K w (pt u) g = interiorTarget K w u g := by
  have h0 : pt u ≠ pt 0 := fun e => by
    rw [OnePoint.coe_injective e] at hu; exact lt_irrefl (0 : ℝ) hu
  unfold targetBranch
  rw [ite_eq_right h0, ite_eq_right (show pt u ≠ pole from OnePoint.coe_ne_infty _), ite_eq_left (show pt u ∈ half from ⟨u, hu, rfl⟩)]
  rfl

/-- **A boundary point of the interval is a witness**, for one field. -/
theorem witness_of {d : Fusion} (hu : d.u ∈ H) {v : Sph} (hv : v ∈ frontier half) (hvp : v ∉ (Fusion.past d).trace)
    (hav : ∀ t ∈ Ico (0 : ℝ) 1, availableTogether half v (pt d.u) (Fusion.past d) t)
    (hR : N49_3Fin.Run (d.w.circular d.K d.u) (radialTarget d.K d.w d.u d.g))
    (hc : Cut (targetBranch d.K d.w (pt d.u) d.g) (Fusion.past d) d.u) (hr : Tre.Runs (targetBranch d.K d.w v d.g) v)
    (hs : (targetBranch d.K d.w v d.g).toSplit half v (pt d.u) = (targetBranch d.K d.w (pt d.u) d.g).toSplit half v (pt d.u)) :
    witness d v := by
  have hpre : (Fusion.past d).Prefix (targetBranch d.K d.w v d.g) := prefix_of_strict hc.len fun t ht =>
    split_prefix hs (prefix_trans (prefix_self_part ⟨ht.1, ht.2.le⟩) hc.pre) (av_time.1 (hav t ht))
  have hmiss := hc.miss hv hr.1 hr.2 hs
  refine ⟨hv, hvp, ⟨hpre, fun e => hvp ?_⟩, ⟨?_, fun e => hc.off ?_⟩, hav, fun h => ?_, ?_⟩
  · rw [e]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, hr.1.1⟩
  · rw [← branch_eq d.g hu]; exact hc.pre
  · rw [e]; exact target_mem_trace hu hR
  · refine hc.none hv ?_
    have := av_time.1 h
    rwa [IGBlueprint.Lib.N1_1.part_zero_one] at this
  · have hm : pt d.u ∈ half \ (targetBranch d.K d.w v d.g).trace := ⟨⟨d.u, hu, rfl⟩, fun h => disjoint_left.1 hmiss hc.mem h⟩
    refine ⟨pt d.u, hm, Subset.antisymm ?_ ?_⟩
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hc.mem fun y hy =>
        ⟨(atPoint_sub hy).1, fun h => disjoint_left.1 hmiss hy h⟩
    · exact connectedComponentIn_mono _ fun y hy => ⟨hy.1, fun h => hy.2 (trace_prefix hpre h)⟩

/-- A dense list of the boundary meets every interval. -/
theorem list_meets {e : BoundaryList} (he : e.original) {a b : ℝ} (hab : a < b) : (realPt '' Ioo a b ∩ range e).Nonempty := by
  obtain ⟨y, hy⟩ := exists_between hab
  have hO : IsOpen (pt '' (Complex.re ⁻¹' Ioo a b)) := OnePoint.isOpenMap_coe _ (isOpen_Ioo.preimage Complex.continuous_re)
  obtain ⟨x, hx, i, rfl⟩ := mem_closure_iff.1 (he.2 (N17_2Far.pt_real_mem y)) _ hO ⟨(y : ℂ), by simpa using hy, rfl⟩
  refine ⟨e i, ?_, mem_range_self i⟩
  obtain ⟨z, hz, hz'⟩ := hx
  rcases N43_3Fin.real_or_pole (he.1 (mem_range_self i)) with h | ⟨x, h⟩
  · rw [h] at hz'; exact absurd hz' (OnePoint.coe_ne_infty z)
  · rw [h] at hz' ⊢
    have : z = (x : ℂ) := OnePoint.coe_injective hz'
    subst this
    exact ⟨x, by simpa using hz, rfl⟩

/-- **The branches to the listed points of the interval are witnesses.** -/
theorem listStep : ListStep := by
  intro h35 K w e hK hw he u hu
  have hmem := fun i => he.1 (mem_range_self i)
  have h1 : ∀ᵐ g ∂w.field K, ∀ i, e i ≠ pt 0 → Tre.Runs (targetBranch K w (e i) g) (e i) := ae_all_iff.2 fun i => by
    by_cases h0 : e i = pt 0
    · exact Eventually.of_forall fun g h => absurd h0 h
    · filter_upwards [branch_runs hK hw (hmem i) h0] with g hg _ using hg
  have h2 := ae_all_iff.2 fun i => split_ae h35 hK hw (frontier_subset_closure (hmem i)) (pt_closure hu) (frontier_ne (hmem i) hu)
  filter_upwards [h1, h2, cut_ae h35 hK hw hu, markStep h35 K w hK hw u hu] with g g1 g2 g3 g4
  rintro ⟨a, b, hab, h⟩
  refine ⟨g4, a, b, hab, list_meets he hab, ?_⟩
  rintro _ ⟨hI, i, rfl⟩
  obtain ⟨k1, k2, k3⟩ := h _ hI
  exact witness_of (d := fusedAt K w g u) hu (hmem i) k2 k3 g3.1 g3.2.2 (g1 i k1) (g2 i)

/-- **Every component off the skeleton is the cell of a listed target.** -/
theorem faceStep : FaceStep := by
  rintro T z C hz hm hC U ⟨x, hx, rfl⟩
  have hS : IsClosed T.skeleton := isClosed_closure
  have hO : IsOpen (half \ T.skeleton) := N17_2Far.isOpen_half.sdiff hS
  have hU : IsOpen (connectedComponentIn (half \ T.skeleton) x) := hO.connectedComponentIn
  obtain ⟨⟨q, hq, rfl⟩, -⟩ := id hx
  have hpre : IsOpen (pt ⁻¹' connectedComponentIn (half \ T.skeleton) (pt q)) := hU.preimage OnePoint.continuous_coe
  obtain ⟨_, hy, i, rfl⟩ := mem_closure_iff.1 (hz.2 (show q ∈ points hWin from hq)) _ hpre (mem_connectedComponentIn hx)
  refine ⟨i, ?_⟩
  have e := connectedComponentIn_eq hy
  have hiS : pt (z i) ∈ T.skeletonᶜ := (connectedComponentIn_subset _ _ hy).2
  have hih : pt (z i) ∈ half := (connectedComponentIn_subset _ _ hy).1
  have hF : frontier half ⊆ T.skeleton := subset_union_left.trans subset_closure
  have h3 : connectedComponentIn T.skeletonᶜ (pt (z i)) ⊆ half := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union N17_2Far.isOpen_half isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun x hx => ?_) ⟨pt (z i), mem_connectedComponentIn hiS, hih⟩
    by_cases hx' : x ∈ half
    · exact Or.inl hx'
    · refine Or.inr fun h' => connectedComponentIn_subset _ _ hx (hF ?_)
      rw [N17_2Far.isOpen_half.frontier_eq]; exact ⟨h', hx'⟩
  rw [e, hC i]
  refine Subset.antisymm ?_ ?_
  · have h4 : connectedComponentIn T.skeletonᶜ (pt (z i)) ⊆ half \ T.skeleton := fun y hy =>
      ⟨h3 hy, connectedComponentIn_subset _ _ hy⟩
    rintro y ⟨hy1, -⟩
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hiS) h4 hy1
  · intro y hy
    exact And.intro (connectedComponentIn_mono _ (fun y hy => hy.2) hy) (connectedComponentIn_subset _ _ hy).1

end IGBlueprint.Lib.N58_1Fin
