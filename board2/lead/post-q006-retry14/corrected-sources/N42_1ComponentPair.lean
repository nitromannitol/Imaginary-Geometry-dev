import IGBlueprint.Lib.N42_1ComponentExtend
import IGBlueprint.Lib.N42_1CovSplit
import IGBlueprint.Lib.N42_1IndependentPart
import IGBlueprint.Lib.N42_1GaussianProcess

/-! Conditional law after an active-only observation under a fixed
prior Gaussian field law. The passive component retains the same
independent centered field, with its original Green covariance. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N42_1ComponentPair

open N42_1ComponentExtend N42_1CovSplit N42_1IndependentPart N42_1GaussianProcess
open N2_2Integrand QuantumZipper InteractingSLE.LocalExt

/-- The variance of a pair of component-supported tests splits in the
new surviving open set, even when the active test crosses the new trace. -/
theorem pair_covariance {C D C' : Set ℂ} (hC' : IsOpen C') (hD : IsOpen D)
    (hC'C : C' ⊆ C) (hCH : C ⊆ H) (hDH : D ⊆ H) (hdis : Disjoint C D)
    {a b : HTest} (ha : tsupport (a:ℂ→ℝ) ⊆ C) (hb : tsupport (b:ℂ→ℝ) ⊆ D) :
    greenCov (C'∪D) (a+b) (a+b) = greenCov C' a a + greenCov D b b := by
  have hC'H := hC'C.trans hCH
  have h₁ : Disjoint C' (tsupport (b:ℂ→ℝ)) := hdis.mono hC'C hb
  have h₂ : Disjoint D (tsupport (a:ℂ→ℝ)) := hdis.symm.mono_right ha
  have hz₁ := greenCov_off_right a b h₁
  have hz₂ := greenCov_off_right b b h₁
  have hz₃ := greenCov_off_right b a h₂
  have hz₄ := greenCov_off_right a a h₂
  change greenCov (C'∪D) (↑(a+b : HTest)) (↑(a+b : HTest)) = _
  rw [greenCov_union hC' hD hC'H hDH (hdis.mono_left hC'C)]
  simp only [zeroGFFTestCov_add_left hC' hC'H,zeroGFFTestCov_add_right hC' hC'H,
    zeroGFFTestCov_add_left hD hDH,zeroGFFTestCov_add_right hD hDH]
  rw [zeroGFFTestCov_comm hC' hC'H b a,zeroGFFTestCov_comm hD hDH a b]
  unfold greenCov at hz₁ hz₂ hz₃ hz₄ ⊢
  rw [hz₁,hz₂,hz₃,hz₄]
  ring

variable {P : Measure HField} [IsProbabilityMeasure P] (M : HField)

/-- Conditional Gaussian characters for all ambient tests after revealing
an active-only observation. The active supported tests use the exact
conditional law of the new physical trace, while the passive noise is
independent of the full active field and changes neither its mean nor its variance. -/
theorem all_ambient_after_active (C D : Window) (hCH : C ≤ hWin) (hDH : D ≤ hWin)
    (hdis : Disjoint (points C) (points D))
    (h : ∀ φ : HTest, P.map (fun g => g φ) =
      gaussianReal (M φ) (greenCov (points C∪points D) φ φ).toNNReal)
    {G : MeasurableSpace HField} (hG : G ≤ observed (restrictField (U:=hWin) C))
    {V : HField → Set ℂ} (hV : ∀ᵐ g ∂P, IsOpen (V g) ∧ V g ⊆ points C)
    (hactive : ∀ a : HTest, tsupport (a:ℂ→ℝ) ⊆ points C →
      letI := DistOn.measurableSpace hWin
      P[fun g => cis (g a-M a)|G] =ᵐ[P]
        fun g => charGaussian (P[fun g' => g' a-M a|G] g) (greenCov (V g) a a)) :
    letI := DistOn.measurableSpace hWin
    ∀ φ : HTest, P[fun g => cis (g φ-M φ)|G] =ᵐ[P]
      fun g => charGaussian (P[fun g' => g' φ-M φ|G] g) (greenCov (V g∪points D) φ φ) := by
  letI := DistOn.measurableSpace hWin
  have hOldO := C.isOpen.union D.isOpen
  have hOldH := union_subset hCH hDH
  refine all_ambient_tests M C D hCH hDH hdis h
    (hV.mono fun _ hg => ⟨hg.1.union D.isOpen,union_subset_union hg.2 subset_rfl⟩) ?_
  intro a b ha hb
  let A := observed (restrictField (U:=hWin) C)
  let X (g : HField) := g a-M a
  let Y (g : HField) := g b-M b
  let B := observed Y
  have hAm : A ≤ (DistOn.measurableSpace hWin) := (N25_2.measurable_restrictField hCH).comap_le
  have hYm : @Measurable HField ℝ (DistOn.measurableSpace hWin) _ Y := (measurable_distOn_apply b).sub_const _
  let a' : Test C := ⟨a,a.contDiff,a.hasCompactSupport,ha⟩
  have hXeq : X = (fun T : Fld C => T a'-M a) ∘ restrictField C := by
    funext g
    change g a-M a = restrictField C g a'-M a
    rw [N25_2.restrictField_eq hCH,InteractingSLE.GFF.restrictDist_apply]
    have he : InteractingSLE.GFF.testIncl C hWin a' = a := by
      ext z
      exact congrFun (InteractingSLE.GFF.coe_testIncl hCH a') z
    rw [he]
  have hXm : Measurable[A] X := by
    rw [hXeq]
    exact ((measurable_distOn_apply a').sub_const _).comp (comap_measurable _)
  have hind : Indep B A P :=
    (indep_passive_scalar hCH D.isOpen hDH hdis M h measurable_id hb).symm
  obtain ⟨hX2,_,_⟩ := centered_moments M hOldO hOldH h a
  obtain ⟨hY2,hY0,_⟩ := centered_moments M hOldO hOldH h b
  have hv : greenCov (points C∪points D) b b = greenCov (points D) b b := by
    change greenCov ((C:Set ℂ)∪(D:Set ℂ)) b b = greenCov (D:Set ℂ) b b
    rw [greenCov_union C.isOpen D.isOpen hCH hDH hdis]
    have hz : greenCov (C:Set ℂ) b b=0 := greenCov_off_right b b (hdis.mono_right hb)
    rw [hz,zero_add]
  have hYlaw : @Measure.map HField ℝ (DistOn.measurableSpace hWin) _ Y P = gaussianReal 0 (greenCov (points D) b b).toNNReal := by
    change @Measure.map HField ℝ (DistOn.measurableSpace hWin) _
      ((fun x : ℝ => x-M b) ∘ fun g : HField => g b) P = _
    rw [← Measure.map_map (by fun_prop : Measurable fun x : ℝ => x-M b) (measurable_distOn_apply b),h,hv,
      gaussianReal_map_sub_const,sub_self]
  have hc : ∫ g,cis (Y g)∂P = charGaussian 0 (greenCov (points D) b b) := by
    have he := charFun_gaussianReal (μ:=0) (v:=(greenCov (points D) b b).toNNReal) 1
    rw [← hYlaw,charFun_apply_real] at he
    have hi : AEStronglyMeasurable (fun x : ℝ => Complex.exp ((1:ℂ)*(x:ℂ)*Complex.I))
        (@Measure.map HField ℝ (DistOn.measurableSpace hWin) _ Y P) := by fun_prop
    change (∫ x : ℝ,Complex.exp ((1:ℂ)*(x:ℂ)*Complex.I) ∂(@Measure.map HField ℝ (DistOn.measurableSpace hWin) _ Y P))=_ at he
    rw [integral_map hYm.aemeasurable hi] at he
    have hvar : 0 ≤ greenCov (points D) b b := InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg D.isOpen hDH b
    have hcoe : ((↑((greenCov (points D) b b).toNNReal):ℝ):ℂ) = (greenCov (points D) b b:ℂ) :=
      congrArg Complex.ofReal (Real.coe_toNNReal _ hvar)
    simpa only [cis,charGaussian,one_mul,one_pow,Complex.ofReal_one,mul_one,Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,hcoe] using he
  have hpair := condExp_gaussian_add_of_indep (mΩ:=DistOn.measurableSpace hWin) (P:=P) (G:=G) (A:=A) (D:=B)
    (X:=X) (Y:=Y) hG hAm hYm.comap_le hind hXm (comap_measurable Y)
    (hX2.integrable one_le_two) (hY2.integrable one_le_two) hY0 hc (hactive a ha)
  have he : (fun g : HField => X g+Y g) = fun g => g (a+b)-M (a+b) := by
    funext g
    simp only [X,Y,map_add]
    ring
  have he' : (fun g => cis (X g+Y g)) = fun g => cis (g (a+b)-M (a+b)) := by
    funext g
    exact congrArg cis (congrFun he g)
  rw [he',he] at hpair
  filter_upwards [hpair,hV] with g hg hv'
  exact hg.trans (congrArg (charGaussian (P[fun g' => g' (a+b)-M (a+b)|G] g))
    (pair_covariance hv'.1 D.isOpen hv'.2 hCH hDH hdis ha hb).symm)

end IGBlueprint.Lib.N42_1ComponentPair

#print axioms IGBlueprint.Lib.N42_1ComponentPair.pair_covariance
#print axioms IGBlueprint.Lib.N42_1ComponentPair.all_ambient_after_active
