import IGBlueprint.Lib.N30_1Arc
import IGBlueprint.Lib.N30_1DiskFiber
import IGBlueprint.Lib.SphereRiemann
import Mathlib.Analysis.Normed.Module.Connected

/-! Extended disk charts for bounded Jordan domains, including the model collar half-disk. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric Bornology
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn JordanSides)

namespace IGBlueprint.Lib.N30_1JordanChart

open N30_1Arc

/-- The spherical image of a bounded planar Jordan domain has an extended disk chart. -/
theorem exists_extended_of_jordan_frontier {U Γ : Set ℂ} (hΓ : IsJordanCurve Γ)
    (hopen : IsOpen U) (hconnU : IsConnected U) (hbound : IsBounded U)
    (hfr : frontier U = Γ) : ∃ G, Extended G disc (pt '' U) := by
  obtain ⟨φ, hφc, hφi, hφ⟩ := hΓ
  let S := sphere (0 : ℂ) 1
  let f : ℂ → Sph := pt ∘ φ
  have himg : f '' S = pt '' Γ := by
    rw [← hφ, image_image]
    rfl
  have hf : ContinuousOn f S := OnePoint.continuous_coe.comp_continuousOn hφc
  have hfi : InjOn f S := OnePoint.coe_injective.comp_injOn hφi
  have hcard : (f '' S).Nontrivial := by
    have h1 : (1 : ℂ) ∈ S := by simp [S]
    have hn : (-1 : ℂ) ∈ S := by simp [S]
    exact ⟨_, mem_image_of_mem f h1, _, mem_image_of_mem f hn,
      fun he => (show (1 : ℂ) ≠ -1 by norm_num) (hfi h1 hn he)⟩
  have hSc : IsCompact S := isCompact_sphere _ _
  have hF : IsCompact (pt '' Γ) := himg ▸ hSc.image_of_continuousOn hf
  have hconn : IsConnected (pt '' Γ) := by
    have hS : IsConnected S := isConnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0
      zero_le_one
    exact himg ▸ hS.image f hf
  have hlocal : LocallyConnectedSpace (pt '' Γ) := by
    let : CompactSpace S := isCompact_iff_compactSpace.mp hSc
    let : LocallyConnectedSpace S := InteractingSLE.locallyConnectedSpace_sphere_one
    let g : S → pt '' Γ := fun z => ⟨f z, himg ▸ mem_image_of_mem f z.2⟩
    have hg : Continuous g := hf.domRestrict.subtype_mk _
    have hgb : Function.Bijective g := by
      refine ⟨fun x y h => Subtype.ext (hfi x.2 y.2 (congrArg Subtype.val h)), ?_⟩
      intro y
      have hy : (y : Sph) ∈ f '' S := himg.symm ▸ y.2
      obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    let e := (Equiv.ofBijective g hgb).toHomeomorphOfContinuousClosed hg hg.isClosedMap
    exact e.isQuotientMap.isCoinducing.locallyConnectedSpace
  have hU : IsRegion (pt '' U) := ⟨OnePoint.isOpenMap_coe _ hopen,
    hconnU.image _ OnePoint.continuous_coe.continuousOn⟩
  have hcl : closure (pt '' U) = pt '' closure U := by
    refine (closure_minimal (image_mono subset_closure) ?_).antisymm ?_
    · exact (hbound.isCompact_closure.image OnePoint.continuous_coe).isClosed
    · exact image_closure_subset_closure_image OnePoint.continuous_coe
  have hbdy : frontier (pt '' U) = pt '' Γ := by
    rw [hU.1.frontier_eq, hcl, ← hfr, hopen.frontier_eq]
    exact (Set.image_sdiff OnePoint.coe_injective _ _).symm
  have hdis : Disjoint (pt '' U) (pt '' Γ) := by
    rw [← hbdy]
    exact disjoint_left.mpr fun _ hy hf' => (hU.1.frontier_eq ▸ hf').2 hy
  exact SphereRiemann.exists_extended hF hconn (himg ▸ hcard) hlocal
    (N30_1DiskFiber.isComp_compl_of_frontier_subset hU hdis hbdy.subset)

/-- The bounded component of the complement of a Jordan curve has an extended disk chart. -/
theorem exists_extended_jordanIn {Γ : Set ℂ} (hΓ : IsJordanCurve Γ) :
    ∃ G, Extended G disc (pt '' jordanIn Γ) := by
  obtain ⟨hopen, hpre, hbound, hne, _, _, _, hfr, _⟩ := JordanSides hΓ
  exact exists_extended_of_jordan_frontier hΓ hopen ⟨hne, hpre⟩ hbound hfr

/-- The model half-disk has an extended disk chart. -/
theorem exists_extended_model : ∃ G, Extended G disc (pt '' (H ∩ D)) := by
  rw [← jordanIn_model]
  exact exists_extended_jordanIn (InteractingSLE.Foundations.ThetaCurve.isJordanCurve_arc_union
    isArc_u₀ isArc_v₀ disjoint_u₀_v₀)

end IGBlueprint.Lib.N30_1JordanChart
