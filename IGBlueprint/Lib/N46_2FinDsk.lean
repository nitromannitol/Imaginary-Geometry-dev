import IGBlueprint.Lib.N46_2FinCrB
import IGBlueprint.Lib.N34_5FinRadB
import IGBlueprint.Lib.N30_1Component

/-!
# Node 46.2: the domain of zero is a disk (`DiskStep`)

The component of zero off a closed connected set through the pole is simply connected: a bounded component of its complement would be cut
off from the pole, but the complement in the sphere is connected.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "𝕀" => unitInterval

theorem disk_of {K : Region} (hK : IsClosed K) (hc : IsConnected K) (hp : pole ∈ K) (h0 : pt 0 ∉ K) (hn : ∃ w : ℂ, pt w ∈ K) :
    ∃ t f, normalizedDisk (win (pt ⁻¹' zeroComponent K)) t f := by
  have hlc : LocallyConnectedSpace Sph := inferInstance
  have hcs : ConnectedSpace Sph := inferInstance
  let U : Region := zeroComponent K
  let S : Set ℂ := pt ⁻¹' U
  have hUo : IsOpen U := hK.isOpen_compl.connectedComponentIn
  have hUK : U ⊆ Kᶜ := connectedComponentIn_subset _ _
  have hU0 : pt 0 ∈ U := mem_connectedComponentIn h0
  have hpU : pole ∈ Uᶜ := fun h => hUK h hp
  have hKU : K ⊆ Uᶜ := fun x hx h => hUK h hx
  have hUc : IsPreconnected Uᶜ := isPreconnected_of_forall pole fun y hy => by
    obtain ⟨x, hx, hxK⟩ := N30_1Component.component_compl_meets hK.isOpen_compl (A := U) ⟨pt 0, h0, rfl⟩ (C := connectedComponentIn Uᶜ y) ⟨y, hy, rfl⟩
    exact ⟨connectedComponentIn Uᶜ y ∪ K, union_subset (connectedComponentIn_subset _ _) hKU, Or.inr hp, Or.inl (mem_connectedComponentIn hy),
      isPreconnected_connectedComponentIn.union x hx (not_not.1 hxK) hc.isPreconnected⟩
  have hSo : IsOpen S := hUo.preimage OnePoint.continuous_coe
  have hUr : U ⊆ range pt := fun x hx => by
    induction x using OnePoint.rec with
    | infty => exact (hpU hx).elim
    | coe w => exact ⟨w, rfl⟩
  have hSc : IsConnected S := ⟨⟨0, hU0⟩, isPreconnected_connectedComponentIn.preimage_of_isOpenMap OnePoint.coe_injective
    OnePoint.isOpenEmbedding_coe.isOpenMap hUr⟩
  have hSs : IsSimplyConnected S := by
    refine InteractingSLE.isSimplyConnected_of_forall_not_isBounded hSo hSc fun a ha hb => ?_
    obtain ⟨L, hLS, hL, haL, hF⟩ := InteractingSLE.exists_isCompact_isClosed_diff_of_isBounded_connectedComponentIn hSo.isClosed_compl ha hb
    -- the complement in the sphere falls into two closed parts
    have h1 : IsClosed (pt '' L) := (hL.image OnePoint.continuous_coe).isClosed
    have h2 : IsClosed (insert pole (pt '' (Sᶜ \ L))) := by
      rw [← isOpen_compl_iff]
      have e : (insert pole (pt '' (Sᶜ \ L)))ᶜ = pt '' (Sᶜ \ L)ᶜ := by
        ext x
        induction x using OnePoint.rec with
        | infty => exact iff_of_false (fun h => h (Or.inl rfl)) (by rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty _ hw)
        | coe w =>
          constructor
          · exact fun h => ⟨w, fun h3 => h (Or.inr ⟨w, h3, rfl⟩), rfl⟩
          · rintro ⟨v, hv, e⟩
            obtain rfl := OnePoint.coe_injective e
            rintro (h3 | ⟨u, hu, e'⟩)
            · exact OnePoint.coe_ne_infty _ h3
            · obtain rfl := OnePoint.coe_injective e'; exact hv hu
      rw [e]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hF.isOpen_compl
    have h3 : Uᶜ ⊆ pt '' L ∪ insert pole (pt '' (Sᶜ \ L)) := fun x hx => by
      induction x using OnePoint.rec with
      | infty => exact Or.inr (Or.inl rfl)
      | coe w =>
        by_cases hw : w ∈ L
        · exact Or.inl ⟨w, hw, rfl⟩
        · exact Or.inr (Or.inr ⟨w, ⟨hx, hw⟩, rfl⟩)
    obtain ⟨x, -, ⟨v, hv, rfl⟩, h4⟩ := (isPreconnected_closed_iff.1 hUc) _ _ h1 h2 h3
      ⟨pt a, ha, a, haL, rfl⟩ ⟨pole, hpU, Or.inl rfl⟩
    rcases h4 with h4 | ⟨u, hu, e⟩
    · exact OnePoint.coe_ne_infty _ h4
    · obtain rfl := OnePoint.coe_injective e; exact hu.2 hv
  have hSu : S ≠ univ := fun h => by
    obtain ⟨w, hw⟩ := hn
    exact hUK (show w ∈ S from h ▸ mem_univ w) hw
  obtain ⟨f, hf⟩ := N34_5Fin.exists_nm hSo hSc hSs hSu hU0
  have e : points (win S) = S := hSo.interior_eq
  exact ⟨_, _, N34_5Fin.Nm.chart (U := win S) (by rw [e]; exact hf)⟩

/-- **`DiskStep`.** -/
theorem diskStep : DiskStep := by
  intro c z hz h0 h i hi
  have hT := first_mem c (pt (z i))
  rw [pre_part c hT]
  refine disk_of (pre_closed c _) (((isConnected_Icc hT.1).image _ (cont_run c).continuousOn)) ⟨0, ⟨le_rfl, hT.1⟩, run_zero h⟩ ?_
    ⟨z i, (mem_pre hT).2 ⟨hi, le_rfl⟩⟩
  rintro ⟨u, hu, h1⟩
  have h2 : u ∈ c.times (pt 0) := ⟨⟨hu.1, hu.2.trans hT.2⟩, h1⟩
  rw [h.2.2.1] at h2
  have h3 : u = 1 := h2
  exact absurd (h3 ▸ hu.2) (not_le.2 (lab_lt h h0 hi))

end IGBlueprint.Lib.N46_2Fin
