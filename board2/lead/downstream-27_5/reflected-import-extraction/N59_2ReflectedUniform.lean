import IGBlueprint.Lib.N59_2ReflectedDerivatives
import IGBlueprint.Lib.N59_2ParametricBounds
import IGBlueprint.Lib.N59_2RescaledChartDet
import IGBlueprint.Lib.N28_3MobiusRescaled

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Function Metric
open scoped ContDiff
open ComplexConjugate
namespace IGBlueprint.Lib.N59_2
open N28_3

/-- A regular reflected chart has uniformly bounded thin-strip
coordinate and physical Jacobian derivatives on a compact profile,
and a uniformly positive rescaled determinant. -/
theorem reflected_uniform_bounds {F : ℂ→ℂ} {x ε r₀ : ℝ} {L : Set ℂ}
    (hF : DifferentiableOn ℂ F (ball (x:ℂ) ε)) (hi : InjOn F (ball (x:ℂ) ε))
    (href : ∀ z∈ball (x:ℂ) ε,F (conj z)=conj (F z))
    (hL : IsCompact L) (hr₀ : 0<r₀) (hr₁ : r₀≤1)
    (hmap : ∀ t∈Icc 0 r₀,∀ z∈L,restoreHeight (t,z)∈ball (x:ℂ) ε) :
    ∃ D≥1,∃ δ>0,∀ (r : ℝ) (hr : r∈Ioc 0 r₀),∀ z∈L,
      (∀ j : ℕ,j≤3 →
        ‖iteratedFDeriv ℝ j (fun w => verticalScale r⁻¹ (inv_ne_zero hr.1.ne') (F (verticalScale r hr.1.ne' w))) z‖≤D ∧
        ‖iteratedFDeriv ℝ j (fun w => (Complex.normSq (deriv F (verticalScale r hr.1.ne' w)):ℂ)) z‖≤D) ∧
      δ≤|(fderiv ℝ (fun w => verticalScale r⁻¹ (inv_ne_zero hr.1.ne') (F (verticalScale r hr.1.ne' w))) z).det| := by
  let S := Icc 0 r₀×ˢL
  let O := restoreHeight ⁻¹' ball (x:ℂ) ε
  have hS : IsCompact S := isCompact_Icc.prod hL
  have hO : IsOpen O := isOpen_ball.preimage contDiff_restoreHeight.continuous
  have hSO : S⊆O := fun p hp => hmap _ hp.1 _ hp.2
  let K := restoreHeight '' S
  have hK : IsCompact K := hS.image contDiff_restoreHeight.continuous
  have hKb : K⊆ball (x:ℂ) ε := image_subset_iff.2 hSO
  have hvert (r : ℝ) (hr : r∈Ioc 0 r₀) (z : ℂ) (hz : z∈L) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      (z.re:ℂ)+(t*(r*z.im):ℝ)*I∈K := by
    have he : restoreHeight (t*r,z)=(z.re:ℂ)+(t*(r*z.im):ℝ)*I := by apply Complex.ext <;> simp [mul_assoc]
    rw [←he]
    exact ⟨(t*r,z),⟨⟨mul_nonneg ht.1 hr.1.le,(mul_le_of_le_one_left hr.1.le ht.2).trans hr.2⟩,hz⟩,rfl⟩
  have hD := hF.deriv isOpen_ball
  let W (p : ℝ × ℂ) := (Complex.normSq (deriv F (restoreHeight p)):ℂ)
  have hnorm : ContDiff ℝ ∞ Complex.normSq := by
    rw [show Complex.normSq=(fun z : ℂ => z.re^2+z.im^2) from funext fun z => by rw [Complex.normSq_apply]; ring]
    exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  have hW : ContDiffOn ℝ ∞ W O := (Complex.ofRealCLM.contDiff.comp hnorm).comp_contDiffOn
    (((hD.contDiffOn isOpen_ball).restrict_scalars ℝ).comp contDiff_restoreHeight.contDiffOn (fun p hp => hp))
  choose D₁ hD₁ hb₁ using fun j : Fin 4 => reflected_rescaled_derivative_uniform hF href hL hK hKb hr₁ hvert j.val
  choose D₂ hD₂ hb₂ using fun j : Fin 4 => compact_parameter_derivatives hO hS hSO hW j.val
  let D := 1+∑ j : Fin 4,(D₁ j+D₂ j)
  have hSum : 0≤∑ j : Fin 4,(D₁ j+D₂ j) := Finset.sum_nonneg fun j _ => add_nonneg (hD₁ j) (hD₂ j)
  have hWbounds (r : ℝ) (hr : r∈Ioc 0 r₀) (z : ℂ) (hz : z∈L) (j : ℕ) (hj : j≤3) :
      ‖iteratedFDeriv ℝ j (fun w => verticalScale r⁻¹ (inv_ne_zero hr.1.ne') (F (verticalScale r hr.1.ne' w))) z‖≤D ∧
      ‖iteratedFDeriv ℝ j (fun w => (Complex.normSq (deriv F (verticalScale r hr.1.ne' w)):ℂ)) z‖≤D := by
    let i : Fin 4 := ⟨j,by omega⟩
    have hbound : D₁ i+D₂ i≤∑ j : Fin 4,(D₁ j+D₂ j) := Finset.single_le_sum (fun j _ => add_nonneg (hD₁ j) (hD₂ j)) (Finset.mem_univ i)
    have he : (fun w => W (r,w))=fun w => (Complex.normSq (deriv F (verticalScale r hr.1.ne' w)):ℂ) := by
      funext w
      have he' : restoreHeight (r,w)=verticalScale r hr.1.ne' w := by apply Complex.ext <;> simp
      simp [W,he']
    refine ⟨(hb₁ i r hr z hz).trans (by dsimp [D]; linarith [hD₂ i]),?_⟩
    rw [←he]
    exact (hb₂ i r z ⟨⟨hr.1.le,hr.2⟩,hz⟩).trans (by dsimp [D]; linarith [hD₁ i])
  have hpos (z : ℂ) (hz : z∈K) : 0<Complex.normSq (deriv F z) :=
    Complex.normSq_pos.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hF hi (hKb hz))
  by_cases hne : K.Nonempty
  · obtain ⟨z₀,hz₀,hmin⟩ := hK.exists_isMinOn hne (Complex.continuous_normSq.continuousOn.comp (hD.continuousOn.mono hKb) (mapsTo_univ _ _))
    refine ⟨D,by dsimp [D]; linarith,Complex.normSq (deriv F z₀),hpos z₀ hz₀,fun r hr z hz => ⟨hWbounds r hr z hz,?_⟩⟩
    have he : restoreHeight (r,z)=verticalScale r hr.1.ne' z := by apply Complex.ext <;> simp
    have hzK : verticalScale r hr.1.ne' z∈K := by rw [←he]; exact ⟨(r,z),⟨⟨hr.1.le,hr.2⟩,hz⟩,rfl⟩
    rw [rescaled_chart_det hr.1.ne' z ((hF _ (hKb hzK)).differentiableAt (isOpen_ball.mem_nhds (hKb hzK))),abs_of_nonneg (Complex.normSq_nonneg _)]
    exact hmin hzK
  · refine ⟨D,by dsimp [D]; linarith,1,zero_lt_one,fun r hr z hz => (hne ⟨restoreHeight (0,z),⟨(0,z),⟨⟨le_rfl,hr₀.le⟩,hz⟩,rfl⟩⟩).elim⟩

end IGBlueprint.Lib.N59_2
