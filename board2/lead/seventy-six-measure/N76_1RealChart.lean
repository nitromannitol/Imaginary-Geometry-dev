import IGBlueprint.Lib.N76_1LengthActualWindow
import IGBlueprint.Lib.N76_1ChartPatch
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Exact real charts obtained by restricting the allowed complex chart
to its prescribed real interval. The real derivative has the same
absolute value as the holomorphic derivative. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory Complex
open scoped Classical

namespace IGBlueprint.Lib.N76_1RealChart
open N76_1LengthActualWindow N21_1Pair

/-- The real-valued condition on an open interval identifies the full
complex derivative, including the vanishing imaginary part. -/
theorem real_derivatives {J : Set ℝ} (hJ : IsOpen J) {V : Window} {f : ℝ→ℝ} {F : ℂ→ℂ}
    (hF : ∀ t∈J,(t:ℂ)∈points V ∧ F (t:ℂ)=(f t:ℂ))
    (hd : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V)) :
    ∀ t∈J,HasDerivAt f (deriv F (t:ℂ)).re t ∧
      |(deriv F (t:ℂ)).re|=‖deriv F (t:ℂ)‖ ∧ (deriv F (t:ℂ)).re≠0 := by
  intro t ht
  have hD := (hd.differentiableAt (V.isOpen.mem_nhds (hF t ht).1)).hasDerivAt.comp_ofReal
  have hEq : (fun x:ℝ=>F (x:ℂ))=ᶠ[𝓝 t] fun x=>(f x:ℂ) :=
    (hJ.mem_nhds ht).mono fun x hx=>(hF x hx).2
  have hDr := hD.congr_of_eventuallyEq hEq.symm
  have hR : HasDerivAt f (deriv F (t:ℂ)).re t := by
    simpa only [Complex.reCLM_apply,Complex.ofReal_re] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hDr
  have hDer : deriv F (t:ℂ)=((deriv F (t:ℂ)).re:ℂ) := hDr.deriv.symm.trans hR.ofReal_comp.deriv
  have hAbs : |(deriv F (t:ℂ)).re|=‖deriv F (t:ℂ)‖ := by
    conv_rhs=>rw [hDer,Complex.norm_real,Real.norm_eq_abs]
  refine ⟨hR,hAbs,?_⟩
  intro h0
  exact (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi (hF t ht).1) (by rw [hDer,h0,Complex.ofReal_zero])

/-- The derivative is continuous and nonzero on the real interval,
so the restriction admits a measurable extension and inverse on its
open image, including for disconnected intervals. -/
theorem real_chart {J : Set ℝ} (hJ : IsOpen J) {V : Window} {f : ℝ→ℝ} {F : ℂ→ℂ}
    (hF : ∀ t∈J,(t:ℂ)∈points V ∧ F (t:ℂ)=(f t:ℂ))
    (hd : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V)) :
    IsOpen (f '' J) ∧ ∃ f' g : ℝ→ℝ,Measurable f' ∧ Measurable g ∧ EqOn f' f J ∧
      ContinuousOn f' J ∧ ContinuousOn g (f '' J) ∧ MapsTo f' J (f '' J) ∧
      MapsTo g (f '' J) J ∧ (∀ t∈J,g (f' t)=t) ∧ (∀ y∈f '' J,f' (g y)=y) := by
  have hR := real_derivatives hJ hF hd hi
  have hI : InjOn f J := by
    intro a ha b hb hab
    apply Complex.ofReal_injective
    exact hi (hF a ha).1 (hF b hb).1 (by rw [(hF a ha).2,(hF b hb).2,hab])
  have hc : ContinuousOn f J := fun t ht=>(hR t ht).1.continuousAt.continuousWithinAt
  have hc' : ContinuousOn (fun t:ℝ=>(deriv F (t:ℂ)).re) J :=
    Complex.continuous_re.comp_continuousOn ((hd.deriv V.isOpen).continuousOn.comp Complex.continuous_ofReal.continuousOn (fun t ht=>(hF t ht).1))
  have hStrict (t:ℝ) (ht:t∈J) := hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    ((hJ.mem_nhds ht).mono fun u hu=>(hR u hu).1) ((hc' t ht).continuousAt (hJ.mem_nhds ht))
  have himg : ∀ {N : Set ℝ} {t : ℝ},t∈J→N∈𝓝 t→f '' N∈𝓝 (f t) := by
    intro N t ht hN
    rw [←(hStrict t ht).map_nhds_eq (hR t ht).2.2]
    exact Filter.mem_map.2 (mem_of_superset hN fun x hx=>⟨x,hx,rfl⟩)
  have hO : IsOpen (f '' J) := isOpen_iff_mem_nhds.2 fun _ ⟨t,ht,e⟩=>e ▸ himg ht (hJ.mem_nhds ht)
  let g₀ := Function.invFunOn f J
  have hgF : ∀ t∈J,g₀ (f t)=t := fun t ht=>hI.leftInvOn_invFunOn ht
  have hgc : ContinuousOn g₀ (f '' J) := by
    rintro _ ⟨t,ht,rfl⟩
    rw [ContinuousWithinAt,hgF t ht]
    intro N hN
    have h1 := himg ht (inter_mem hN (hJ.mem_nhds ht))
    refine Filter.mem_map.2 (mem_nhdsWithin_of_mem_nhds (mem_of_superset h1 ?_))
    rintro _ ⟨w,hw,rfl⟩
    change g₀ (f w)∈N
    rw [hgF w hw.2]
    exact hw.1
  let f' := J.piecewise f (fun _=>0)
  let g := (f '' J).piecewise g₀ (fun _=>0)
  have hfe : EqOn f' f J := fun x hx=>piecewise_eq_of_mem _ _ _ hx
  have hge : EqOn g g₀ (f '' J) := fun x hx=>piecewise_eq_of_mem _ _ _ hx
  refine ⟨hO,f',g,hc.measurable_piecewise continuousOn_const hJ.measurableSet,
    hgc.measurable_piecewise continuousOn_const hO.measurableSet,hfe,hc.congr hfe,hgc.congr hge,
    fun t ht=>?_,fun y hy=>?_,fun t ht=>?_,fun y hy=>?_⟩
  · rw [hfe ht];exact mem_image_of_mem f ht
  · obtain ⟨t,ht,rfl⟩ := hy
    rw [hge (mem_image_of_mem f ht),hgF t ht];exact ht
  · rw [hfe ht,hge (mem_image_of_mem f ht),hgF t ht]
  · obtain ⟨t,ht,rfl⟩ := hy
    rw [hge (mem_image_of_mem f ht),hgF t ht,hfe ht]

/-- The exact complex domain of the real-chart pullback in the frozen
statement is open and contains each prescribed real source point. -/
theorem real_window {J : Set ℝ} {f : ℝ→ℝ} {F : ℂ→ℂ} {W : Window}
    (hF : ∀ t∈J,(t:ℂ)∈points W ∧ F (t:ℂ)=(f t:ℂ))
    (hd : DifferentiableOn ℂ F (points W)) (hI : f '' J⊆Ioo (-1:ℝ) 1) :
    let V := win (points W∩F ⁻¹' points dWin)
    points V⊆points W ∧ MapsTo F (points V) (points dWin) ∧
      Complex.ofReal '' J⊆points V := by
  have hO : IsOpen (points W∩F ⁻¹' points dWin) :=
    hd.continuousOn.isOpen_inter_preimage W.isOpen dWin.isOpen
  have hV : points (win (points W∩F ⁻¹' points dWin))=points W∩F ⁻¹' points dWin := by
    change interior _=_;exact hO.interior_eq
  rw [hV]
  refine ⟨inter_subset_left,fun z hz=>hz.2,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  refine ⟨(hF t ht).1,?_⟩
  rw [(hF t ht).2,points_diskWin]
  have hy := hI (mem_image_of_mem f ht)
  change (f t:ℂ)∈ball (0:ℂ) 1
  rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_lt]
  exact hy

end IGBlueprint.Lib.N76_1RealChart

#print axioms IGBlueprint.Lib.N76_1RealChart.real_derivatives
#print axioms IGBlueprint.Lib.N76_1RealChart.real_chart
#print axioms IGBlueprint.Lib.N76_1RealChart.real_window
