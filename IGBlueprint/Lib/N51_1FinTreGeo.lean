import IGBlueprint.Lib.N51_1FinTreBdy

/-!
# Node 51.1, the steps `TreeStep`, `PastStep`, `BranchStep`

`treeStep`: the cut to an interior target is read from the boundary branches, and its cell is a component off the skeleton. `pastStep`: the
boundary branches determine the cut. `branchStep`: the cuts to a dense set of interior targets determine each boundary branch.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N51_1Fin.Tre

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc part_run)
open IGBlueprint.Lib.N36_2Fin (exists_cell Past isClosed_past)
open IGBlueprint.Lib.N49_3Fin (trace_prefix)
open IGBlueprint.Lib.StrongMarkov (prefix_trans)

local notation "I" => unitInterval

theorem pt_closure {q : ℂ} (hq : q ∈ H) : pt q ∈ closure half := subset_closure ⟨q, hq, rfl⟩

theorem frontier_ne {v : Sph} (hv : v ∈ frontier half) {q : ℂ} (hq : q ∈ H) : v ≠ pt q := fun e => by
  rw [N36_2Fin.isOpen_half.frontier_eq] at hv
  exact hv.2 (e ▸ ⟨q, hq, rfl⟩)

variable {K : ℝ} {w : Word} {e : BoundaryList}

/-- What is used of one field, for one interior target. -/
theorem list_ae (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (he : e.good) {q : ℂ} (hq : q ∈ H) :
    ∀ᵐ g ∂w.field K, Cut (targetBranch K w (pt q) g) (Fusion.past (fusedAt K w g q)) q ∧
      ∀ i, (boundaryTree K w e g i).toSplit half (e i) (pt q) = (targetBranch K w (pt q) g).toSplit half (e i) (pt q) := by
  filter_upwards [cut_ae h35 hK hw hq, ae_all_iff.2 fun i => split_ae h35 hK hw (good_sub he (mem_range_self i)) (pt_closure hq)
    (frontier_ne (good_mem he i) hq)] with g h1 h2
  exact ⟨h1.2.2, h2⟩

/-- **The step `TreeStep`.** -/
theorem _root_.IGBlueprint.Lib.N51_1Fin.treeStep : TreeStep := by
  intro h35 K w e hK hw he q hq
  have h3 : ∀ i, ∀ᵐ g ∂w.field K, e i ≠ pt 0 → Runs (boundaryTree K w e g i) (e i) := fun i => by
    by_cases h : e i = pt 0
    · exact ae_of_all _ fun g h' => absurd h h'
    · filter_upwards [branch_runs hK hw (good_mem he i) h] with g hg _ using hg
  filter_upwards [list_ae h35 hK hw he hq, ae_all_iff.2 h3] with g ⟨h1, h2⟩ h3
  have h4 : (Fusion.past (fusedAt K w g q)).trace ⊆ (boundaryTree K w e g).skeleton :=
    (h1.trace_sub he h2).trans (closure_mono subset_union_right)
  refine ⟨h1.mem, cell_face h1 h4 fun i => ?_, h4, fun A hA => ?_⟩
  · by_cases h5 : e i = pt 0
    · have h6 : boundaryTree K w e g i = Curve.const (pt 0) := by
        show targetBranch K w (e i) g = _
        unfold targetBranch; exact ite_eq_left h5
      rw [h6, DefectA06.trace_const, disjoint_singleton_right]
      intro h7
      exact frontier_ne (h5 ▸ good_mem he i) (q := 0) (by obtain ⟨z, hz, e⟩ := (atPoint_sub h7).1; exact OnePoint.coe_injective e ▸ hz) rfl
    · exact h1.miss (good_mem he i) (h3 i h5).1 (h3 i h5).2 (h2 i)
  · obtain ⟨i, -, h5⟩ := h1.reads he h2 hA
    exact ⟨i, h5⟩

/-- **The step `PastStep`.** -/
theorem _root_.IGBlueprint.Lib.N51_1Fin.pastStep : PastStep := by
  intro h35 K w e hK hw he q hq
  refine ⟨_, list_ae h35 hK hw he hq, ?_⟩
  rintro g ⟨h1, h2⟩ g' ⟨h1', h2'⟩ h
  exact cut_unique he h1 h1' h2 fun i => by rw [h]; exact h2' i

/-- A boundary branch is a beginning of the other one if the cuts to a dense set of targets agree. -/
theorem branch_le {T T' : Curve} {x : Sph} (hx : x ∈ frontier half) (hE : N36_2Fin.Ends T x) {z : ℕ → ℂ} (hz : denseList hWin z)
    {c c' A A' : ℕ → Curve} (h : ∀ i, Cut (c i) (A i) (z i)) (h' : ∀ i, Cut (c' i) (A' i) (z i))
    (hs : ∀ i, T.toSplit half x (pt (z i)) = (c i).toSplit half x (pt (z i)))
    (hs' : ∀ i, T'.toSplit half x (pt (z i)) = (c' i).toSplit half x (pt (z i))) (hA : ∀ i, A i = A' i) : T.Prefix T' := by
  refine prefix_of_strict (N1_1.Lc_pos_of_ne hE.ne) fun t ht => ?_
  have htI : t ∈ I := ⟨ht.1, ht.2.le⟩
  have hxt : x ∉ Past T t := by
    rintro ⟨r, hr, e⟩
    exact absurd (hE.2 r ⟨hr.1, hr.2.trans ht.2.le⟩ e) (hr.2.trans_lt ht.2).ne
  have hc := exists_cell (isClosed_past T t) (frontier_subset_closure hx) hxt
  have hd : H ⊆ closure (range z) := hz.2
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := N36_2Fin.pick hd (hc.isOpen (isClosed_past T t)) hc.nonempty fun _ h => (hc.sub h).1
  have ha : Av x (pt (z i)) (T.part 0 t) := av_time.1 (N36_2Fin.avail htI hc hi)
  have h1 := split_prefix (hs i).symm ⟨t, htI, rfl⟩ ha
  have h2 := (h i).before hx h1 ha
  rw [hA i] at h2
  exact split_prefix (hs' i) (prefix_trans h2 (h' i).pre) ha

/-- **The step `BranchStep`.** -/
theorem _root_.IGBlueprint.Lib.N51_1Fin.branchStep : BranchStep := by
  intro h35 K w hK hw x hx z hz
  by_cases h0 : x = pt 0
  · refine ⟨univ, ae_of_all _ fun _ => mem_univ _, fun g _ g' _ _ => ?_⟩
    unfold targetBranch
    rw [ite_eq_left h0, ite_eq_left h0]
  have hzH : ∀ i, z i ∈ H := fun i => hz.1 (mem_range_self i)
  have h1 : ∀ᵐ g ∂w.field K, Runs (targetBranch K w x g) x ∧ (∀ i, Cut (targetBranch K w (pt (z i)) g) (Fusion.past (fusedAt K w g (z i))) (z i)) ∧
      ∀ i, (targetBranch K w x g).toSplit half x (pt (z i)) = (targetBranch K w (pt (z i)) g).toSplit half x (pt (z i)) := by
    filter_upwards [branch_runs hK hw hx h0, ae_all_iff.2 fun i => cut_ae h35 hK hw (hzH i), ae_all_iff.2 fun i =>
      split_ae h35 hK hw (frontier_subset_closure hx) (pt_closure (hzH i)) (frontier_ne hx (hzH i))] with g h1 h2 h3
    exact ⟨h1, fun i => (h2 i).2.2, h3⟩
  refine ⟨_, h1, ?_⟩
  rintro g ⟨a1, a2, a3⟩ g' ⟨b1, b2, b3⟩ h
  exact prefix_antisymm (N1_1.Lc_pos_of_ne a1.1.ne) (branch_le hx a1.1 hz a2 b2 a3 b3 h) (branch_le hx b1.1 hz b2 a2 b3 a3 fun i => (h i).symm)

end IGBlueprint.Lib.N51_1Fin.Tre
