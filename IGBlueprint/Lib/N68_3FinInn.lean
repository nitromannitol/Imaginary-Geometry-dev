import IGBlueprint.Lib.N68_3FinStg
import IGBlueprint.Lib.N68_3FinCel

/-!
# Node 68.3: a face without a collar (`innerStep`)

`p` is off the cell of `u`, and its region at the end of the past of `u` has no untouched boundary point. If this is so already at a proper beginning, then the region
of `p` was closed while `u` was still at the boundary, so it has a lift in the closed band. Otherwise `p` was in the region of `u` at each proper beginning; then
the past of `u` is the past of `p`, and `p` is in the cell of `u`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N68_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (trace_prefix)
open IGBlueprint.Lib.N51_1Fin.Tre (Cut Av av_iff mem_atPoint split_prefix prefix_of_strict strict_part cut_unique good_dense good_sub)
open IGBlueprint.Lib.N67_2Fin (mark_mem)
open IGBlueprint.Lib.StrongMarkov (prefix_trans)

local notation "I" => unitInterval

variable {R : Rooting} {K : ℝ} {w : Word} {g : HField} {e : BoundaryList} {z : SeedList} {A : Curve}

theorem Sit.stg (h : Sit R K w g e z A) (j : ℕ) : Stg (fusedAt K w g (z j)) (targetBranch K w (pt (z j)) g) := ⟨h.good j, h.cel.cut j⟩

/-- The banks and the lifted path. -/
theorem Sit.fill (h : Sit R K w g e z A) (j : ℕ) :
    (geometricBanks K w (z j) g).closed = coverFill (N57_2Fin.liftC (Fusion.r (fusedAt K w g (z j)))).trace := by
  rw [← lift_eq (h.good j)]; exact (h.shape j).2.2.2.2.1.2.1

/-- A seed is not on the past of another one. -/
theorem Sit.off_past (h : Sit R K w g e z A) {i j : ℕ} (hij : i ≠ j) : pt (z i) ∉ (Fusion.past (fusedAt K w g (z j))).trace := fun h' =>
  (h.off i j hij).2 (trace_prefix (h.cel.cut j).pre h')

/-- **If `p` is with `u` until the end, the two pasts agree.** -/
theorem Sit.same_past (h : Sit R K w g e z A) {i j : ℕ} (hij : i ≠ j) (hc : ¬ Collar K w g (z i) (z j))
    (hB : ∀ B : Curve, B.StrictPrefix (Fusion.past (fusedAt K w g (z j))) → B.collarAt (B.atPoint (z i)) ∧ B.atPoint (z i) = B.atPoint (z j)) :
    Fusion.past (fusedAt K w g (z i)) = Fusion.past (fusedAt K w g (z j)) := by
  have hcj := h.cel.cut j
  have hci := h.cel.cut i
  have hoff := h.off_past hij
  have hpre : (Fusion.past (fusedAt K w g (z j))).Prefix (targetBranch K w (pt (z i)) g) := by
    refine prefix_of_strict hcj.len fun t ht => ?_
    have hst := strict_part hcj.len ht
    obtain ⟨_, ⟨m, rfl⟩, h1⟩ := hcj.free (good_dense h.labels) (good_sub h.labels) hst
    have h2 := split_prefix (h.cel.split j m) (prefix_trans hst.1 hcj.pre) h1
    refine split_prefix (h.cel.split i m).symm h2 ?_
    have hi : pt (z i) ∉ ((Fusion.past (fusedAt K w g (z j))).part 0 t).trace := fun h' => hoff (trace_prefix hst.1 h')
    rw [av_iff hcj.hq (fun h' => hcj.off (trace_prefix hst.1 h'))] at h1
    exact (av_iff hci.hq hi).2 ⟨h1.1, by rw [(hB _ hst).2]; exact h1.2⟩
  have hcut : Cut (targetBranch K w (pt (z i)) g) (Fusion.past (fusedAt K w g (z j))) (z i) :=
    ⟨hci.hq, hpre, hcj.side, mem_atPoint hci.hq hoff, hc, fun B hB' => (hB B hB').1⟩
  exact cut_unique h.labels hci hcut (h.cel.split i) (h.cel.split i)

/-- **A face without a collar.** -/
theorem innerStep : InnerStep := by
  intro R K w g e z A _ h i j hij hne hc
  have hs := h.stg j
  have hcj := h.cel.cut j
  have hp := (h.good i).pos
  have hoff := h.off_past hij
  have hu : z j ∈ H := (h.good j).pos
  by_cases hB : ∃ B : Curve, B.StrictPrefix (Fusion.past (fusedAt K w g (z j))) ∧ ¬ B.collarAt (B.atPoint (z i))
  · obtain ⟨B, hB, hcB⟩ := hB
    obtain ⟨s, -, e1, e2⟩ := hs.stage hB
    obtain ⟨x, ⟨x1, x2⟩, x3⟩ := hcj.yes B hB
    have hpB : pt (z i) ∉ B.trace := fun h' => hoff (trace_prefix hB.1 h')
    have hx0 : x ≠ pt 0 := fun h' => x2 (h' ▸ hs.zero_mem e1)
    obtain ⟨γ, hγ, rfl⟩ := angle_of hu x1 hx0
    have hnot : pt (z i) ∉ B.atPoint (z j) := fun h' => hcB (by
      rw [show B.atPoint (z i) = B.atPoint (z j) from (connectedComponentIn_eq h').symm]; exact ⟨_, ⟨x1, x2⟩, x3⟩)
    obtain ⟨y, y1, y2⟩ := hs.closed_lift e1 e2 hγ x2 x3 hp hpB hnot hcB
    rw [← h.fill j] at y1
    exact ⟨y, y1.resolve_right fun h' => (h.off i j hij).1 ⟨y, h', y2⟩, y2⟩
  · push Not at hB
    exfalso
    have h1 := h.same_past hij hc fun B hB' => ⟨hB B hB', by
      obtain ⟨x, ⟨x1, x2⟩, x3⟩ := hB B hB'
      by_contra hcomp
      have hpB : pt (z i) ∉ B.trace := fun h' => hoff (trace_prefix hB'.1 h')
      obtain ⟨k1, k2⟩ := hs.keep hB' hp hpB (fun h' => hcomp (connectedComponentIn_eq h').symm) (frontier_subset_closure x1) x2 x3
      exact hc ⟨x, ⟨x1, k1⟩, k2⟩⟩
    refine hne ?_
    rw [← (h.cel.same i j).1 h1]
    obtain ⟨_, _, _, -, -, -, -, hins, -⟩ := h.tour
    obtain ⟨-, ⟨hm, -⟩, -⟩ := hins i
    exact mark_mem (d := fusedAt K w g (z i)) hm

end IGBlueprint.Lib.N68_3Fin
