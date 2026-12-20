import IGBlueprint.Lib.N5_2FullBoundary
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N4_1Mk
import InteractingSLE.Spec.Exist.CanonicalMain

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_6FieldCompose IGBlueprint.Lib.N4_6FieldRead IGBlueprint.Lib.N5_2L
open InteractingSLE

/-- The frozen pullback by a horizontal translation gives exactly the
upstream translation-and-height coupling, on every test. -/
theorem translate_pullAdd (x a : ℝ) (H₀ : HField) :
    IsTranslateAddConst x a H₀ (pullAdd hWin (fun z : ℂ=>z+x) (fun _=>a) H₀) := by
  have hd : DifferentiableOn ℂ (fun z : ℂ=>z+x) H := (differentiable_id.add_const _).differentiableOn
  have hi : InjOn (fun z : ℂ=>z+x) H := fun _ _ _ _ h=>add_right_cancel h
  have hm : MapsTo (fun z : ℂ=>z+x) H H := fun _ hz=>add_real_mem hz x
  obtain ⟨T,hTs,hT,_,hder⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin) hd hi hm
    (continuousOn_const : ContinuousOn (fun _ : ℂ=>a) H)
  intro φ φ' hφ
  have he : T φ'=φ := by
    ext y
    by_cases hy : y∈H
    · have hz : y-(x:ℂ)∈H := by
        change 0<y.im at hy
        change 0<(y-(x:ℂ)).im
        simpa using hy
      have hh := hder φ' (y-x) hz
      rw [deriv_add_const,deriv_id'',norm_one,one_pow,mul_one,sub_add_cancel,hφ,sub_add_cancel] at hh
      exact hh
    · rw [(T φ').zero_on_compl hy,φ.zero_on_compl hy]
  rw [hT,he,integral_const_mul]

/-- A translated field is uniquely the frozen pullback, including its
specified additive height. -/
theorem translate_eq_pullAdd {x a : ℝ} {H₀ H₁ : HField} (h : IsTranslateAddConst x a H₀ H₁) :
    H₁=pullAdd hWin (fun z : ℂ=>z+x) (fun _=>a) H₀ := by
  ext φ
  let ψ := InteractingSLE.Chart.pushTest (Exist.isConformal_shiftChart x) φ
  have hψ : ∀ z : ℂ,φ z=ψ (z+x) := by
    intro z
    change _=InteractingSLE.Chart.pushTest (Exist.isConformal_shiftChart x) φ (z+x)
    rw [Exist.pushTest_shiftChart_apply,add_sub_cancel_right]
  exact (h ψ φ hψ).trans ((translate_pullAdd x a H₀) ψ φ hψ).symm

/-- Horizontal recentering preserves the exact initial force-word field
law, with the field realized on its given probability space. -/
theorem law_recentered_field {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {H : Ω → HField}
    (hH : IsGFFWithBoundaryData P H b.value b.changes) (x θ : ℝ) :
    HasLawOn P (fun ω=>pullAdd hWin (fun z : ℂ=>z+x) (fun _=>θ*QuantumZipper.chiC k) (H ω))
      ((b.word k x θ).field k) := by
  obtain ⟨η,ζ,hη⟩ := Exist.exists_isFlowLine_of_thm12_thm13_only N2_3.theorem12 N2_3.theorem13
    hk.1 hk.2 hb (x := x) (θ := θ) hH
  obtain ⟨H',F,W,VL,VR,B,hT,hC,hgen⟩ := hη
  have hS := signed_flow hC hgen
  obtain ⟨-,hC',-⟩ := hS
  have hLaw : HasLawOn P H' ((b.word k x θ).field k) := by
    refine ⟨hC'.2.1.aemeasurable,?_⟩
    exact N4_1.map_eq_gffLaw' (N4_1.locInt_mean' k _) ⟨inferInstance,hC'.2.1,hC'.2.2.1 _ (N4_1.mean_spec' k _)⟩
  have he : H'=fun ω=>pullAdd hWin (fun z : ℂ=>z+x) (fun _=>θ*QuantumZipper.chiC k) (H ω) :=
    funext fun ω=>translate_eq_pullAdd (hT ω)
  rwa [he] at hLaw

end IGBlueprint.Lib.N5_2
