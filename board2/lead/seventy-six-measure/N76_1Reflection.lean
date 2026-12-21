import IGBlueprint.Lib.N21_1DiskKilled
import LQGMetric.Statement.Field
import LQGMetric.Field.Measurable

/-! Reflection of a distribution through complex conjugation as a real
linear isometry, with the exact test pullback and normalized even part
used by the approved reflected-disk quantum reading. -/

set_option autoImplicit false
noncomputable section

open Set Complex MeasureTheory TopologicalSpace LQGMetric
open scoped Distributions Classical

namespace IGBlueprint.Lib.N76_1Reflection

/-- The reflected support of a compact set. -/
def conjK (K : Compacts ℂ) : Compacts ℂ := K.map star continuous_star

private theorem mem_conjK_of {K : Compacts ℂ} {z : ℂ} (hz : star z∈(K:Set ℂ)) :
    z∈(conjK K:Set ℂ) := ⟨star z,hz,star_star z⟩

/-- Pointwise conjugation as a linear map on compactly supported tests. -/
def conjPullK (K : Compacts ℂ) : 𝓓^{⊤}_{K}(ℂ,ℝ) →ₗ[ℝ] 𝓓^{⊤}_{conjK K}(ℂ,ℝ) where
  toFun φ := ⟨φ∘star,φ.contDiff.comp Complex.conjLIE.toContinuousLinearEquiv.contDiff,
    fun z hz=>φ.zero_on_compl (fun h=>hz (mem_conjK_of h))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The reflected test pullback is continuous on every fixed compact
support, by the derivative formula for a real linear change of variable. -/
theorem continuous_conjPullK (K : Compacts ℂ) : Continuous (conjPullK K) := by
  rw [ContDiffMapSupportedIn.continuous_iff_comp]
  intro i
  let A : ℂ →L[ℝ] ℂ := Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap
  let Ψ := (ContinuousMultilinearMap.compContinuousLinearMapL (𝕜:=ℝ)
    (E:=fun _ : Fin i=>ℂ) (E₁:=fun _ : Fin i=>ℂ) (F:=ℝ) (fun _=>A)).compLeftContinuousBounded ℂ
  have he : (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i∘conjPullK K) =
      (fun g=>(Ψ g).compContinuous ⟨star,continuous_star⟩)∘ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i := by
    funext φ
    ext z : 1
    simp only [Function.comp_apply,ContDiffMapSupportedIn.structureMapCLM_top_apply]
    rw [BoundedContinuousFunction.compContinuous_apply,ContinuousLinearMap.compLeftContinuousBounded_apply,
      ContDiffMapSupportedIn.structureMapCLM_top_apply]
    change iteratedFDeriv ℝ i (φ∘A) z = _
    exact A.iteratedFDeriv_comp_right φ.contDiff _ (by exact_mod_cast le_top)
  rw [he]
  exact ((BoundedContinuousFunction.continuous_compContinuous _).comp Ψ.continuous).comp
    (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i).continuous

/-- Reflection of a test on a conjugation-invariant open window. -/
def conjTestFun {U : Window} (hU : MapsTo star (points U) (points U)) (φ : Test U) : Test U :=
  ⟨φ∘star,φ.contDiff.comp Complex.conjLIE.toContinuousLinearEquiv.contDiff,
    HasCompactSupport.intro (K:=star '' tsupport φ) (φ.hasCompactSupport.isCompact.image continuous_star)
      (fun z hz=>image_eq_zero_of_notMem_tsupport (f:=φ) (fun h=>hz ⟨star z,h,star_star z⟩)),
    closure_minimal (fun z hz=>show z∈star '' tsupport φ from
      ⟨star z,subset_tsupport φ hz,star_star z⟩)
        ((φ.hasCompactSupport.isCompact.image continuous_star).isClosed) |>.trans
      (by rintro _ ⟨z,hz,rfl⟩;exact hU (φ.tsupport_subset hz))⟩

/-- Exact continuous linear map on the disk test space. -/
def conjTest {U : Window} (hU : MapsTo star (points U) (points U)) : Test U →L[ℝ] Test U :=
  TestFunction.mkCLM ℝ (conjTestFun hU) (fun _ _=>rfl) (fun _ _=>rfl) (fun K hK=>by
    have hsub : (conjK K:Set ℂ)⊆points U := by
      rintro _ ⟨z,hz,rfl⟩;exact hU (hK hz)
    have he : (conjTestFun hU∘TestFunction.ofSupportedIn hK)=
        TestFunction.ofSupportedInCLM ℝ hsub∘conjPullK K := by funext φ;ext z;rfl
    rw [he]
    exact (TestFunction.ofSupportedInCLM ℝ hsub).continuous.comp (continuous_conjPullK K))

/-- The exact choice of test in the frozen reflection encoding is the
actual conjugated test. -/
theorem conj_asTest {U : Window} (hU : MapsTo star (points U) (points U)) (φ : Test U) :
    asTest U (fun z=>φ (star z))=conjTest hU φ := by
  ext z
  exact Classical.epsilon_spec (show ∃ ψ : Test U,∀ z,ψ z=φ (star z) from
    ⟨conjTest hU φ,fun _=>rfl⟩) z

/-- The exact epsilon-selected normalized reflected distribution exists
for every input, and reads the two original pairings literally. -/
theorem reflected_choice_apply {U : Window} (hU : MapsTo star (points U) (points U)) (h : Fld U) (φ : Test U) :
    (Classical.epsilon fun G : Fld U=>∀ ψ : Test U,
      G ψ=(h ψ+h (asTest U (fun z=>ψ (star z))))/Real.sqrt 2) φ =
      (h φ+h (conjTest hU φ))/Real.sqrt 2 := by
  have hex : ∃ G : Fld U,∀ ψ : Test U,G ψ=(h ψ+h (asTest U (fun z=>ψ (star z))))/Real.sqrt 2 := by
    let h' : Fld U := h.comp (conjTest hU)
    refine ⟨(Real.sqrt 2)⁻¹ • (h+h'),?_⟩
    intro ψ
    rw [conj_asTest hU ψ]
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply]
    change (Real.sqrt 2)⁻¹*(h ψ+h (conjTest hU ψ)) = _
    ring
  rw [Classical.epsilon_spec hex,conj_asTest hU φ]

/-- Borel measurability of the exact normalized reflected field, for
all distribution samples. -/
theorem measurable_reflected_choice {U : Window} (hU : MapsTo star (points U) (points U)) :
    Measurable fun h : Fld U=>Classical.epsilon fun G : Fld U=>∀ φ : Test U,
      G φ=(h φ+h (asTest U (fun z=>φ (star z))))/Real.sqrt 2 := by
  apply measurable_distOn_iff.2
  intro φ
  simp_rw [reflected_choice_apply hU]
  exact ((measurable_distOn_apply φ).add (measurable_distOn_apply (conjTest hU φ))).div_const _

/-- The actual open unit disk is invariant under conjugation. -/
theorem disk_conj : MapsTo star (points dWin) (points dWin) := by
  rw [N21_1Pair.points_diskWin]
  intro z hz
  simpa [D] using hz

end IGBlueprint.Lib.N76_1Reflection

#print axioms IGBlueprint.Lib.N76_1Reflection.continuous_conjPullK
#print axioms IGBlueprint.Lib.N76_1Reflection.conj_asTest
#print axioms IGBlueprint.Lib.N76_1Reflection.reflected_choice_apply
#print axioms IGBlueprint.Lib.N76_1Reflection.measurable_reflected_choice
#print axioms IGBlueprint.Lib.N76_1Reflection.disk_conj
