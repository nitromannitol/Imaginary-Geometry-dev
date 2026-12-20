import IGBlueprint.Lib.N28_3UniformSobolev

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Distributions ContDiff

namespace IGBlueprint.Lib.N28_3
open IGBlueprint LQGMetric

/-- A real linear change of coordinates acting only on the vertical
coordinate. Positive scale preserves the upper half-plane. -/
def verticalScale (d : ℝ) (hd : d ≠ 0) : ℂ ≃L[ℝ] ℂ where
  toLinearEquiv :=
    { toFun := fun z => (z.re : ℂ)+(d*z.im : ℂ)*Complex.I
      invFun := fun z => (z.re : ℂ)+(d⁻¹*z.im : ℂ)*Complex.I
      left_inv := by
        intro z
        apply Complex.ext <;> simp [Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,← mul_assoc,hd]
      right_inv := by
        intro z
        apply Complex.ext <;> simp [Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,← mul_assoc,hd]
      map_add' := by
        intro z w
        apply Complex.ext <;> simp [Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im] <;> ring
      map_smul' := by
        intro a z
        apply Complex.ext <;> simp [Complex.smul_re,Complex.smul_im,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im] <;> ring }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem verticalScale_re (d : ℝ) (hd : d ≠ 0) (z : ℂ) : (verticalScale d hd z).re = z.re := by
  simp [verticalScale]

@[simp] theorem verticalScale_im (d : ℝ) (hd : d ≠ 0) (z : ℂ) : (verticalScale d hd z).im = d*z.im := by
  simp [verticalScale]

/-- Precomposition with a real linear equivalence as a test function on
the upper half-plane, for equivalences preserving the half-plane. -/
def halfPlaneCompFun (A : ℂ ≃L[ℝ] ℂ) (hA : ∀ z, A z ∈ points hWin ↔ z ∈ points hWin)
    (φ : HTest) : HTest where
  toFun := φ ∘ A
  contDiff' := φ.contDiff.comp A.toContinuousLinearMap.contDiff
  hasCompactSupport' := by
    change IsCompact (tsupport (φ ∘ A.toHomeomorph))
    rw [tsupport_comp_eq_preimage φ A.toHomeomorph]
    exact A.toHomeomorph.isCompact_preimage.2 φ.hasCompactSupport
  tsupport_subset' := by
    rw [show tsupport (φ ∘ A) = A ⁻¹' tsupport φ from tsupport_comp_eq_preimage φ A.toHomeomorph]
    exact fun z hz => (hA z).1 (φ.tsupport_subset hz)

def linearPreimageCompact (A : ℂ ≃L[ℝ] ℂ) (K : Compacts ℂ) : Compacts ℂ :=
  K.map A.symm A.symm.continuous

/-- The composition on a single compact support. -/
def linearCompK (A : ℂ ≃L[ℝ] ℂ) (K : Compacts ℂ) (φ : 𝓓^{⊤}_{K}(ℂ, ℝ)) :
    𝓓^{⊤}_{linearPreimageCompact A K}(ℂ, ℝ) where
  toFun := φ ∘ A
  contDiff' := φ.contDiff.comp A.toContinuousLinearMap.contDiff
  zero_on_compl' := fun z hz => φ.zero_on_compl (fun h => hz (show z ∈ A.symm '' (K : Set ℂ) from
    ⟨A z,h,A.symm_apply_apply z⟩))

theorem continuous_linearCompK (A : ℂ ≃L[ℝ] ℂ) (K : Compacts ℂ) : Continuous (linearCompK A K) := by
  rw [ContDiffMapSupportedIn.continuous_iff_comp]
  intro i
  let Ψ := (ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (E := fun _ : Fin i => ℂ) (E₁ := fun _ : Fin i => ℂ) (F := ℝ)
      (fun _ => A.toContinuousLinearMap)).compLeftContinuousBounded ℂ
  have he : ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i ∘ linearCompK A K =
      (fun G => (Ψ G).compContinuous ⟨A,A.continuous⟩) ∘ ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i := by
    funext φ
    ext z : 1
    simp only [Function.comp_apply,ContDiffMapSupportedIn.structureMapCLM_top_apply]
    rw [BoundedContinuousFunction.compContinuous_apply,ContinuousLinearMap.compLeftContinuousBounded_apply,
      ContDiffMapSupportedIn.structureMapCLM_top_apply]
    change iteratedFDeriv ℝ i (φ ∘ A.toContinuousLinearMap) z =
      (iteratedFDeriv ℝ i φ (A z)).compContinuousLinearMap (fun _ => A.toContinuousLinearMap)
    exact A.toContinuousLinearMap.iteratedFDeriv_comp_right φ.contDiff z (by exact_mod_cast le_top)
  rw [he]
  exact ((BoundedContinuousFunction.continuous_compContinuous _).comp Ψ.continuous).comp
    (ContinuousLinearMap.continuous _)

/-- The real linear change of coordinates acts continuously on the entire
upper-half-plane test function space. -/
def halfPlaneComp (A : ℂ ≃L[ℝ] ℂ) (hA : ∀ z, A z ∈ points hWin ↔ z ∈ points hWin) :
    HTest →L[ℝ] HTest :=
  TestFunction.mkCLM ℝ (halfPlaneCompFun A hA) (fun _ _ => by ext; rfl)
    (fun _ _ => by ext; rfl) (fun K hK => by
      have hK' : (linearPreimageCompact A K : Set ℂ) ⊆ points hWin := by
        rintro _ ⟨w,hw,rfl⟩
        have hw' : w ∈ points hWin := hK hw
        exact (hA (A.symm w)).1 (by simpa only [A.apply_symm_apply] using hw')
      have e : halfPlaneCompFun A hA ∘ TestFunction.ofSupportedIn hK =
        TestFunction.ofSupportedIn hK' ∘ linearCompK A K := by
        funext φ
        ext z
        rfl
      rw [e]
      exact (TestFunction.continuous_ofSupportedIn hK').comp (continuous_linearCompK A K))

@[simp] theorem halfPlaneComp_apply (A : ℂ ≃L[ℝ] ℂ)
    (hA : ∀ z, A z ∈ points hWin ↔ z ∈ points hWin) (φ : HTest) (z : ℂ) :
    halfPlaneComp A hA φ z = φ (A z) := rfl

/-- Rescale the transverse direction of a distribution, with the exact
Jacobian density in the pairing. This is a real linear operation on
distributions, without a conformal invariance assertion. -/
def transverseRescale (d : ℝ) (hd : 0 < d) (g : HField) : HField :=
  d • g.comp (halfPlaneComp (verticalScale d hd.ne') (fun z => by
    change 0 < (verticalScale d hd.ne' z).im ↔ 0 < z.im
    rw [verticalScale_im]
    exact mul_pos_iff_of_pos_left hd))

theorem transverseRescale_apply (d : ℝ) (hd : 0 < d) (g : HField) (φ : HTest) :
    transverseRescale d hd g φ = d*g (halfPlaneComp (verticalScale d hd.ne') (fun z => by
      change 0 < (verticalScale d hd.ne' z).im ↔ 0 < z.im
      rw [verticalScale_im]
      exact mul_pos_iff_of_pos_left hd) φ) := rfl

theorem measurable_transverseRescale (d : ℝ) (hd : 0 < d) : Measurable (transverseRescale d hd) :=
  N25_2.measurable_fld_iff.2 fun φ =>
    ((N25_2.measurable_eval _) : Measurable (fun g : HField => g _)).const_mul _

end IGBlueprint.Lib.N28_3
