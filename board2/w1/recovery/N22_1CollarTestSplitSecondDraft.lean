import IGBlueprint.Lib.N22_1CollarWindows
import IGBlueprint.Lib.N30_2BoundaryHilbertSchmidt

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric TopologicalSpace
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- A test overlapping the conditioning collar is the sum of a test
away from the unwanted side and a test directly observed on the collar. -/
theorem split_test_at_collar {U Y C : Window} (hYU : Y≤U)
    (φ : Test U) (hφ : tsupport φ∩closure (points C)⊆points Y) :
    ∃ f : Test U,∃ g : Test Y,
      φ=f+testIncl Y U g ∧ Disjoint (tsupport f) (points C) ∧ tsupport f⊆tsupport φ := by
  let K := tsupport φ∩closure (points C)
  have hK : IsCompact K := φ.hasCompactSupport.inter_right isClosed_closure
  obtain ⟨χ,_,hχ⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D:=Y) hK hφ
  let g : Test Y := ⟨fun z=>χ z*φ z,χ.contDiff.mul φ.contDiff,
    χ.hasCompactSupport.mul_right, tsupport_mul_subset_left.trans χ.tsupport_subset⟩
  let f := φ-testIncl Y U g
  refine ⟨f,g,by simp [f],?_,?_⟩
  have hfun : (f : ℂ→ℝ)=fun z=>(1-χ z)*φ z := by
    ext z
    change φ z-(testIncl Y U g) z=_
    rw [show (testIncl Y U g) z=g z from congrFun (coe_testIncl hYU g) z]
    change φ z-χ z*φ z=_
    ring
  have hfs : tsupport f⊆tsupport φ := by
    rw [hfun]
    exact tsupport_mul_subset_right
  · apply Set.disjoint_left.2
    intro z hzf hzC
    have hzK : z∈K := ⟨hfs hzf,subset_closure hzC⟩
    -- On C, every point in the support of φ belongs to K, where χ=1.
    have he : (f : ℂ→ℝ)=ᶠ[𝓝 z] 0 := by
      filter_upwards [C.isOpen.mem_nhds hzC] with w hw
      rw [hfun]
      change (1-χ w)*φ w=0
      by_cases hws : w∈tsupport φ
      · rw [hχ (show w∈K from ⟨hws,subset_closure hw⟩)]
        change (1-1)*φ w=0
        rw [sub_self,zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hws,mul_zero]
    exact (notMem_tsupport_iff_eventuallyEq.2 he) hzf
  · exact hfs

end IGBlueprint.Lib.N22_1
