import IGBlueprint.Lib.N24_4Ground

/-! On nested complements the earlier Green vector projects onto the later one. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace ENNReal
namespace IGBlueprint.Lib.N24_4

theorem ground_project {U V : Set ℂ} (h : V ⊆ U) {μ : Measure ℂ}
    (hμ : IsAdmissibleDual univ (zeroSpace U) μ) :
    (gradClosure univ (zeroSpace V)).starProjection (rieszVec univ (zeroSpace U) μ) =
      rieszVec univ (zeroSpace V) μ := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero rieszVec_mem ?_
  intro x hx
  by_cases hv : ∃ f ∈ zeroSpace V, 0 < dirichletEnergyOn univ f
  · have hu : ∃ f ∈ zeroSpace U, 0 < dirichletEnergyOn univ f := by
      obtain ⟨f,hf,hE⟩ := hv
      exact ⟨f,⟨hf.1,hf.2.1,hf.2.2.trans h⟩,hE⟩
    let y := rieszVec univ (zeroSpace U) μ - rieszVec univ (zeroSpace V) μ
    have hc : IsClosed {v | ⟪y,v⟫ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    refine closure_minimal ?_ hc (ground_dense hx)
    rintro _ ⟨f,hf,rfl⟩
    change ⟪y,gradFeat univ f⟫ = 0
    unfold y
    rw [inner_sub_left,
      pair_rieszVec (ground_space U) hμ hu f ⟨hf.1,hf.2.1,hf.2.2.trans h⟩,
      pair_rieszVec (ground_space V) (ground_bound h hμ) hv f hf,sub_self]
  · rw [eq_zero_of_mem_gradClosure_of_nopos (ground_space V) hv hx,inner_zero_right]

theorem ground_limit {U : ℕ → Set ℂ} (hU : Antitone U) {μ : Measure ℂ}
    (hμ : IsAdmissibleDual univ (zeroSpace (U 0)) μ) :
    ∃ x ∈ gradClosure univ (zeroSpace (U 0)),
      Tendsto (fun n => rieszVec univ (zeroSpace (U n)) μ) atTop (𝓝 x) := by
  let K := fun n => gradClosure univ (zeroSpace (U n))
  let L := ⨅ n, K n
  have hc (n) : IsClosed (K n : Set (GradSpace univ)) :=
    Submodule.isClosed_topologicalClosure _
  have hl : IsClosed (L : Set (GradSpace univ)) := by
    unfold L
    rw [Submodule.coe_iInf]
    exact isClosed_iInter hc
  let : CompleteSpace L := hl.completeSpace_coe
  let y := rieszVec univ (zeroSpace (U 0)) μ
  have hsub (n : ℕ) : L ≤ K n := iInf_le K n
  refine ⟨L.starProjection y,hsub 0 (Submodule.starProjection_apply_mem _ _),?_⟩
  have ht := N4_5O.tendsto_starProjection_anti K (fun _ _ h => ground_mono (hU h))
    hc L hsub (fun x hx h => ?_) y
  · exact ht.congr fun n => ground_project (hU (Nat.zero_le n)) hμ
  · exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp h x
      (by change x ∈ (L : Set (GradSpace univ)); unfold L; rw [Submodule.coe_iInf]; exact mem_iInter.mpr hx))

end IGBlueprint.Lib.N24_4
