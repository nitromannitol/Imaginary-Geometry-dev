import IGBlueprint.Lib.N4_1Cap
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.AeFactor

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- The coordinate field of a conformal chart onto a physical component
determines the restriction to that component. -/
theorem restriction_eq_of_chart_eq {U V : Window} (hU : U ≤ hWin)
    {f : ℂ → ℂ} {g : ℂ → ℝ} (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (himage : f '' points V = points U) (hg : ContinuousOn g (points V))
    {H H' : HField} (he : pullAdd V f g H = pullAdd V f g H') :
    restrictField U H = restrictField U H' := by
  have hH : MapsTo f (points V) IGBlueprint.H := by
    intro z hz
    apply hU
    change f z ∈ points U
    rw [←himage]
    exact mem_image_of_mem f hz
  have hne (z : ℂ) (hz : z ∈ points V) : deriv f z ≠ 0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz
  apply N25_2.fld_ext
  intro φ
  let χ := asTest hWin φ
  have hχ : tsupport χ ⊆ f '' points V := by
    rw [himage,show (χ : ℂ → ℝ) = φ from funext (N4_7.asTest_apply hU φ)]
    exact φ.tsupport_subset
  obtain ⟨ψ,hψ⟩ := N4_1.pullAdd_of_image hd hi hH hne hg χ hχ
  have heψ := congrArg (fun T : Fld V => T ψ) he
  rw [hψ H,hψ H'] at heψ
  rw [N4_7.restrictField_apply hU,N4_7.restrictField_apply hU]
  linarith

/-- Reading a component through a conformal chart can be inverted measurably
almost surely under any finite field law. -/
theorem physical_field_factor {U V : Window} (hU : U ≤ hWin)
    {f : ℂ → ℂ} {g : ℂ → ℝ} (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (himage : f '' points V = points U) (hg : ContinuousOn g (points V))
    (P : Measure HField) [IsFiniteMeasure P] :
    ∃ R : Fld V → Fld U, Measurable R ∧
      ∀ᵐ H ∂P, restrictField U H = R (pullAdd V f g H) := by
  let A : HField → Fld V := pullAdd V f g
  have hm : Measurable A := N4_1.measurable_pullAdd hd hi
    (fun z hz => hU (show f z ∈ points U by rw [←himage]; exact mem_image_of_mem f hz))
    (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz) hg
  let ψ (T : Fld V) := restrictField U (Classical.epsilon fun H : HField => A H = T)
  have he (H : HField) : restrictField U H = ψ (A H) := by
    have h := Classical.epsilon_spec (show ∃ H' : HField, A H' = A H from ⟨H,rfl⟩)
    exact restriction_eq_of_chart_eq hU hd hi himage hg h.symm
  obtain ⟨R,hR,_,her⟩ := AeFactor.ae_factor (P := P) hm (N25_2.measurable_restrictField hU) (ae_of_all _ he)
  exact ⟨R,hR,her⟩

/-- The distribution of a normalized component field determines the
distribution of its physical restriction. -/
theorem physical_law_of_chart_law {U V : Window} (hU : U ≤ hWin)
    {f : ℂ → ℂ} {g : ℂ → ℝ} (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (himage : f '' points V = points U) (hg : ContinuousOn g (points V))
    {P Q : Measure HField} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (he : P.map (pullAdd V f g) = Q.map (pullAdd V f g)) :
    P.map (restrictField U) = Q.map (restrictField U) := by
  obtain ⟨R,hR,hEq⟩ := physical_field_factor hU hd hi himage hg (P+Q)
  have hm : Measurable (pullAdd V f g : HField → Fld V) := N4_1.measurable_pullAdd hd hi
    (fun z hz => hU (show f z ∈ points U by rw [←himage]; exact mem_image_of_mem f hz))
    (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz) hg
  have hP : restrictField U =ᵐ[P] R ∘ pullAdd V f g := ae_mono
    (Measure.le_add_right (le_refl P)) hEq
  have hQ : restrictField U =ᵐ[Q] R ∘ pullAdd V f g := ae_mono
    (Measure.le_add_left (le_refl Q)) hEq
  rw [Measure.map_congr hP,Measure.map_congr hQ,←Measure.map_map hR hm,
    ←Measure.map_map hR hm,he]

end IGBlueprint.Lib.N5_3
