import IGBlueprint.S30AccessData
import IGBlueprint.Lib.N30_1Chart
import IGBlueprint.Lib.N30_1DiskFiber
import IGBlueprint.Lib.N30_1FiniteComponents
import IGBlueprint.Lib.N30_1Puncture

/-! The faces of finitely many arcs in a smooth window have finite connectivity and no
singleton complementary components. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open InteractingSLE.Foundations.ThetaCurve (arc)

namespace IGBlueprint.Lib.N30_1WindowConnectivity

/-- In the sphere, every complementary component of a bounded face contains a full
nondegenerate arc or a window boundary curve. -/
theorem finite_complementary_components_of_window_arcs {V : Window} (hV : smoothBoundary V)
    {n : ℕ} (w : Fin n → ℝ → ℂ) (hwc : ∀ i, ContinuousOn (w i) (Icc 0 1))
    (hwi : ∀ i, InjOn (w i) (Icc 0 1)) {A : Set ℂ}
    (hA : IsComp (points V \ ⋃ i, arc (w i)) A) (hAc : IsCompact (closure A)) :
    (componentsOf (pt '' A)ᶜ).Finite ∧ ∀ C ∈ componentsOf (pt '' A)ᶜ,
      IsCompact C ∧ IsConnected C ∧ C.Nontrivial := by
  obtain ⟨l, g, hVeq, _, hg⟩ := hV
  let K := ⋃ i, arc (w i)
  let L := frontier (points V) ∪ K
  let P : Fin l ⊕ Fin n → Region := Sum.elim (fun i => pt '' range (g i))
    (fun j => pt '' arc (w j))
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i =>
    (isCompact_Icc.image_of_continuousOn (hwc i)).isClosed
  have hL : IsClosed L := isClosed_frontier.union hK
  have hL' : IsComp Lᶜ A := N30_1Component.isComp_compl_frontier_union V.isOpen hK hA
  have hR := SphereTopology.isRegion_of_isComp hL.isOpen_compl hL'
  have hS : IsRegion (pt '' A) := ⟨OnePoint.isOpenMap_coe _ hR.1,
    hR.2.image pt OnePoint.continuous_coe.continuousOn⟩
  have hfr : frontier A ⊆ L := by
    simpa only [compl_compl] using SphereTopology.frontier_subset_compl_of_isComp
      hL.isOpen_compl hL'
  have hdis : Disjoint (pt '' A) (pt '' L) := by
    rw [disjoint_left]
    rintro x ⟨z, hz, rfl⟩ ⟨y, hy, he⟩
    exact SphereTopology.isComp_subset hL' hz (OnePoint.coe_injective he ▸ hy)
  have hEq : pt '' L = ⋃ i, P i := by
    rw [iUnion_sumElim]
    change pt '' (frontier (points V) ∪ K) = (⋃ i, pt '' range (g i)) ∪ ⋃ j, pt '' arc (w j)
    rw [image_union, hVeq, image_iUnion]
    congr 1
    exact image_iUnion
  have hPc : ∀ i, IsCompact (P i) ∧ IsConnected (P i) ∧ (P i).Nontrivial := by
    rintro (i | j)
    · have hT : 0 < fullTurn := Real.two_pi_pos
      have hgim : range (g i) = (g i) '' Icc 0 fullTurn := by
        rw [← (hg i).2.1.image_uIcc hT.ne' 0, zero_add, uIcc_of_le hT.le]
      change IsCompact (pt '' range (g i)) ∧ IsConnected (pt '' range (g i)) ∧
        (pt '' range (g i)).Nontrivial
      refine ⟨?_, ?_, ?_⟩
      · rw [hgim]
        exact (isCompact_Icc.image (hg i).1.continuous).image OnePoint.continuous_coe
      · rw [hgim]
        exact ((isConnected_Icc hT.le).image _ (hg i).1.continuous.continuousOn).image pt
          OnePoint.continuous_coe.continuousOn
      · have hin : (Ico (0 : ℝ) fullTurn).Nontrivial :=
          ⟨0, ⟨le_rfl, hT⟩, fullTurn / 2, ⟨(half_pos hT).le, half_lt_self hT⟩,
            (half_pos hT).ne⟩
        exact ((hin.image_of_injOn (hg i).2.2.2).mono (image_subset_range _ _)).image
          OnePoint.coe_injective
    · change IsCompact (pt '' arc (w j)) ∧ IsConnected (pt '' arc (w j)) ∧
        (pt '' arc (w j)).Nontrivial
      have hin : (Icc (0 : ℝ) 1).Nontrivial :=
        ⟨0, left_mem_Icc.mpr zero_le_one, 1, right_mem_Icc.mpr zero_le_one, zero_ne_one⟩
      exact ⟨(isCompact_Icc.image_of_continuousOn (hwc j)).image OnePoint.continuous_coe,
        ((isConnected_Icc zero_le_one).image _ (hwc j)).image pt
          OnePoint.continuous_coe.continuousOn,
        (hin.image_of_injOn (hwi j)).image OnePoint.coe_injective⟩
  have hLc' : IsClosed (pt '' L) := hEq.symm ▸ isClosed_iUnion_of_finite fun i => (hPc i).1.isClosed
  have hScomp : IsComp (pt '' L)ᶜ (pt '' A) :=
    N30_1DiskFiber.isComp_compl_of_frontier_subset hS hdis (by
      rw [N30_1Chart.frontier_pt_image hR.1 hAc]
      exact image_mono hfr)
  exact N30_1FiniteComponents.finite_complementary_components hLc'.isOpen_compl hScomp P
    (fun i => (hPc i).2) (by simpa only [compl_compl] using hEq)

end IGBlueprint.Lib.N30_1WindowConnectivity
