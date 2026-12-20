import IGBlueprint.Lib.N4_1PairFieldActive
import IGBlueprint.Lib.N4_1PairFieldActiveRead

/-! The actual active field comparison supplies the precise character
and moment hypotheses for the full ambient conditional comparison. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
namespace IGBlueprint.Lib.N4_1
open LQGMetric N25_2

/-- Actual equivalent active laws and their pushed-test readings. -/
theorem actual_active_read_pair {O Ob : Window} {f₁ f₂ : ℂ → ℂ} {a₁ a₂ d : ℂ → ℝ}
    (hOH : points O ⊆ H) (hObO : points Ob ⊆ points O)
    (hObc : IsCompact (closure (points Ob))) (hclO : closure (points Ob) ∩ H ⊆ points O)
    (hne : (points Ob).Nonempty)
    (hd₁ : DifferentiableOn ℂ f₁ (points O)) (hi₁ : InjOn f₁ (points O))
    (hf₁ : MapsTo f₁ (points O) H) (hl₁ : Lift (points O) f₁ a₁) (hfl₁ : FlatAt O Ob f₁)
    (hd₂ : DifferentiableOn ℂ f₂ (points O)) (hi₂ : InjOn f₂ (points O))
    (hf₂ : MapsTo f₂ (points O) H) (hl₂ : Lift (points O) f₂ a₂) (hfl₂ : FlatAt O Ob f₂)
    (hd : InnerProductSpace.HarmonicOnNhd d (points O))
    (hlim : ∀ x : ℝ, (x : ℂ) ∈ closure (points Ob) → ∃ r : ℝ, 0 < r ∧
      ∀ t ∈ Ioo (x-r) (x+r), Tendsto d (𝓝[H] (t : ℂ)) (𝓝 0)) :
    let α := ((gffLaw hWin fun _ => 0).map (coordField Ob f₁ a₁ 0)).map (fun T => T + regular Ob d)
    let β := (gffLaw hWin fun _ => 0).map (coordField Ob f₂ a₂ 0)
    ∃ p₁ p₂ : Test Ob → HTest, IsProbabilityMeasure α ∧ IsProbabilityMeasure β ∧ Equivalent α β ∧
      (∀ u φ, against u (p₁ φ) = against (u ∘ f₁) φ) ∧
      (∀ u φ, against u (p₂ φ) = against (u ∘ f₂) φ) ∧
      (∀ φ, ∫ T, cis (T φ) ∂α = charGaussian (against d φ) (greenCov H (p₁ φ) (p₁ φ))) ∧
      (∀ φ, ∫ T, cis (T φ) ∂β = charGaussian 0 (greenCov H (p₂ φ) (p₂ φ))) ∧
      (∀ φ, MemLp (fun T => T φ) 2 β ∧ (∫ T, (T φ)^2 ∂β) = greenCov H (p₂ φ) (p₂ φ)) := by
  have he := equivalent_active_mean_difference hOH hObO hObc hclO hne hd₁ hi₁ hf₁ hl₁ hfl₁
    hd₂ hi₂ hf₂ hl₂ hfl₂ hd hlim
  have hdloc : LocallyIntegrableOn d (points Ob) :=
    (hd.continuousOn.mono hObO).locallyIntegrableOn Ob.isOpen.measurableSet
  obtain ⟨p₁,hα,-,hp₁,hχA,-⟩ := active_field_reads (hd₁.mono hObO) (hi₁.mono hObO)
    (hf₁.mono_left hObO) a₁ d hdloc
  obtain ⟨p₂,hβ,-,hp₂,hχB,hMom⟩ := active_field_reads (hd₂.mono hObO) (hi₂.mono hObO)
    (hf₂.mono_left hObO) a₂ (fun _ => 0) locallyIntegrableOn_zero
  have hz : (fun T : Fld Ob => T + regular Ob (fun _ => 0)) = id := by
    funext T
    simp [N25_2.regular_zero]
  rw [hz,Measure.map_id] at hβ hχB hMom
  refine ⟨p₁,p₂,hα,hβ,he,hp₁,hp₂,hχA,fun φ => ?_,fun φ => ?_⟩
  · simpa using hχB φ
  · simpa using hMom φ

end IGBlueprint.Lib.N4_1
