import IGBlueprint.Lib.N68_3FinDefs
import IGBlueprint.Lib.N67_2FinSit
import IGBlueprint.Lib.N35_4FinRad
import IGBlueprint.Lib.N35_3Circular
import IGBlueprint.Lib.N49_1FinSur
import IGBlueprint.Lib.N47_2FinAsm
import IGBlueprint.Lib.N51_1FinAsm
import IGBlueprint.Lib.N48_2FinVis

/-!
# Node 68.3: a seed is not on the branch of another seed; the reversed filling

`miss_seed`: almost surely the branch to `u` misses a given point `p ≠ u` of the half-plane (`N35_4FinRad.ae_notMem_radial`). `rim_branch`: the image of the banks lies
on the branch. `rev_eq`: a filling whose order of visits is the opposite one is the reversed filling.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N68_3Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

variable {K : ℝ} {w : Word} {u p : ℂ} {g : HField} {z : SeedList}

/-- **The branch to `u` misses a given point.** -/
theorem miss_seed (h35 : N36_2Fin.Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hp : p ∈ H) (hpu : p ≠ u) :
    ∀ᵐ g ∂w.field K, pt p ∉ (targetBranch K w (pt u) g).trace := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨hleg, htot, -⟩ := N35_3.circular35 K w hK.1 hw u hu
  have hc : -2 < (w.circular K u).total := by rw [htot]; linarith [hK.1]
  obtain ⟨x, hx, hxp⟩ : pt p ∈ (fun z : ℂ => diskToHalf u (pt z)) '' D := by rw [N49_1Fin.toHalf_D hu]; exact ⟨p, hp, rfl⟩
  have hx0 : x ≠ 0 := fun e => by
    have h1 : diskToHalf u (pt x) = pt p := hxp
    rw [e, N49_1Fin.toHalf_zero] at h1
    exact hpu (OnePoint.coe_injective h1).symm
  have hi := ((h35 K w hK.1 hw half (pt 0) pole id N17_2Close.stripChart_id).2.1 u hu).1
  filter_upwards [N47_2Fin.of_radial hK0 hi (N35_4FinRad.ae_notMem_radial (μ := 0) hK0 hK.2 hleg hc hx hx0)] with g hg hmem
  have hcD := N59_2Fin.continuous_diskToHalf u hu
  rw [N51_1Fin.Krn.tb_eq hu, N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl hcD.continuousOn] at hmem
  obtain ⟨y, hy, e⟩ := hmem
  refine hg ?_
  suffices y = pt x from this ▸ hy
  induction y using OnePoint.rec with
  | infty =>
    exfalso
    have h1 : pt (star u) = pt p := e
    have h2 := OnePoint.coe_injective h1
    have h3 : 0 < p.im := hp
    have h4 : 0 < u.im := hu
    rw [← h2] at h3; simp at h3; linarith
  | coe y => exact congrArg pt ((N49_1Fin.isEmb hu).injective (e.trans hxp.symm))

/-- The image of the banks lies on the branch. -/
theorem rim_branch (hu : u ∈ H) (hs : properShape K w u g (geometricBanks K w u g)) :
    coverIn u '' (geometricBanks K w u g).rim ⊆ (targetBranch K w (pt u) g).trace := by
  have hZ := hs.2.2.2.2
  obtain ⟨⟨-, -, -, -, hc, e⟩, -⟩ := hs
  have e1 : targetBranch K w (pt u) g = (N56_9Fin.radialPath K w u g).map (diskToHalf u) := N51_1Fin.Krn.tb_eq hu
  have hD := N59_2Fin.continuous_diskToHalf u hu
  have hK := N4_1.isCompact_trace (N56_9Fin.fullLift K w u g)
  have e2 := N4_1.trace_map_compact hK subset_rfl hc
  rw [e1, ← e, N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl hD.continuousOn, e2, image_image]
  exact image_mono (N47_2Fin.rim_trace (N47_2Fin.pre_of_ordered hZ.1.1))

/-- **The reversed filling** is determined by the opposite order. -/
theorem rev_eq {A A' : Curve} (hs : N36_2Fin.Shape A) (hz : inHalf z) (hd : A.denseVisits z) (hd' : A'.denseVisits fun i => localCoord exchange (z i))
    (ho : ∀ i j, i ≠ j → (A'.visitOrder (fun i => localCoord exchange (z i)) i j ↔ A.visitOrder z j i)) : A.rev.map exchange = A' := by
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 (mem_range_self i)
  have h0 : ∀ i, localCoord exchange (z i) = -(z i)⁻¹ := fun i => by
    show value (exchange (pt (z i))) = _
    rw [N33_1Fin.exchange_pt (N43_5Fin.ne_zero_of_H (hzH i))]; rfl
  have h1 : (fun i => localCoord exchange (z i)) = fun i => -(z i)⁻¹ := funext h0
  rw [h1] at hd' ho
  have hz2 : (fun i => -(-(z i)⁻¹)⁻¹) = z := funext fun i => by rw [inv_neg, neg_neg, inv_inv]
  have hB : (N48_1Fin.pairG 0 (fun _ => A) (0 : HField)).denseVisits fun i => -(z i)⁻¹ :=
    N48_2Fin.rev_visits (K := 0) (G := fun _ => A) (g := 0) hs (N48_2Fin.inHalf_inv hz) (by rw [hz2]; exact hd)
  obtain ⟨e, he⟩ := N48_3Fin.pair_run (K := 0) (G := fun _ => A) (g := 0) hs
  set B := N48_1Fin.pairG 0 (fun _ => A) (0 : HField) with hBd
  have hBe : B = A.rev.map exchange := N48_1Fin.rev_exchange A
  let s : ℕ → I := fun i => ⟨A.firstTime {pt (z i)}, N44_1Fin.Cod.visit_mem A _⟩
  have ht : ∀ i, (e (unitInterval.symm (s i)) : ℝ) = B.firstTime {pt (-(z i)⁻¹)} := fun i =>
    N44_1Fin.Cod.visit_only hB (e _).2 (by
      have h2 : (1 : ℝ) - ((unitInterval.symm (s i) : I) : ℝ) = A.firstTime {pt (z i)} := sub_sub_cancel _ _
      rw [he, h2, N44_1Fin.Cod.visit_run hd i, N48_2Fin.exch_pt (N43_5Fin.ne_zero_of_H (hzH i))])
  have hord : ∀ i j, B.visitOrder (fun i => -(z i)⁻¹) i j ↔ A.visitOrder z j i := fun i j => by
    show B.firstTime _ < B.firstTime _ ↔ (s j : ℝ) < s i
    rw [← ht i, ← ht j]
    show e _ < e _ ↔ s j < s i
    rw [e.lt_iff_lt, unitInterval.symm_lt_symm]
  rw [← hBe]
  refine N44_1Fin.Cod.same_of_order hB hd' (funext fun i => funext fun j => propext ?_)
  by_cases hij : i = j
  · rw [hij]; exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  · exact (hord i j).trans (ho i j hij).symm

end IGBlueprint.Lib.N68_3Fin
