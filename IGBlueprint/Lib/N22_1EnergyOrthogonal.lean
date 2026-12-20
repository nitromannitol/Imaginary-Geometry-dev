import IGBlueprint.Lib.N22_1EnergyCollar

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
namespace IGBlueprint.Lib.N22_1
open N30_2CompletedMultiplier

/-- Disjoint support gives orthogonal completed Dirichlet energies, by
Green's identity on the dense smooth test subspaces. -/
theorem supportedEnergy_orthogonal {U : Opens ℂ} {B C : Set ℂ} (hBC : Disjoint B C) :
    supportedEnergy U B ≤ (supportedEnergy U C)ᗮ := by
  let S (A : Set ℂ) := ((zsSub ((U:Set ℂ)∩A)).comap (zsSub U).subtype).map (gradLin U)
  change (S B).topologicalClosure ≤ (S C).topologicalClosureᗮ
  rw [Submodule.orthogonal_closure]
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
  intro x hx
  apply (Submodule.mem_orthogonal _ _).2
  rintro y ⟨g,hg,rfl⟩
  obtain ⟨f,hf,rfl⟩ := hx
  change f.1∈zeroSpace ((U:Set ℂ)∩B) at hf
  change g.1∈zeroSpace ((U:Set ℂ)∩C) at hg
  obtain ⟨Ω,_,P,h,hP,hh⟩ := GFFExist.exists_wholePlaneGFF
  letI := hP
  rw [inner_gradLin hh]
  have hD : ∀ z : ℂ,cmTest (zsTest g.2) z*f.1 z=0 := by
    intro z
    by_cases h : z∈B
    · have hn : z∉C := fun hc=>Set.disjoint_left.1 hBC h hc
      have hs : z∉tsupport (cmTest (zsTest g.2)) := fun hz=>hn (hg.2.2 (tsupport_cmTest_subset g.2 hz)).2
      rw [image_eq_zero_of_notMem_tsupport hs,zero_mul]
    · have hs : z∉tsupport f.1 := fun hz=>h (hf.2.2 hz).2
      rw [image_eq_zero_of_notMem_tsupport hs,mul_zero]
  simp [hD]

end IGBlueprint.Lib.N22_1
