import IGBlueprint.Lib.N4_1Flat
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N4_1PairFieldActive
import IGBlueprint.Lib.N4_1PairFieldActiveRead

/-! Active fields can be compared after removing the entire reference
conditional mean. Only the harmonic difference on the buffered unzipped
observation must be realized as a Cameron--Martin shift. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
namespace IGBlueprint.Lib.N4_1
open LQGMetric N25_2

/-- The centered active laws in their two flat coordinates, with the
actual harmonic mean difference added in the first, are equivalent. -/
theorem equivalent_active_mean_difference_of_flat {O Ob : Window} {f₁ f₂ : ℂ → ℂ} {d : ℂ → ℝ}
    (hOH : points O ⊆ H) (hObO : points Ob ⊆ points O)
    (hObc : IsCompact (closure (points Ob))) (hclO : closure (points Ob) ∩ H ⊆ points O)
    (hne : (points Ob).Nonempty)
    (hd₁ : DifferentiableOn ℂ f₁ (points O)) (hi₁ : InjOn f₁ (points O))
    (hf₁ : MapsTo f₁ (points O) H) (hfl₁ : FlatAt O Ob f₁)
    (hd₂ : DifferentiableOn ℂ f₂ (points O)) (hi₂ : InjOn f₂ (points O))
    (hf₂ : MapsTo f₂ (points O) H) (hfl₂ : FlatAt O Ob f₂)
    (hd : InnerProductSpace.HarmonicOnNhd d (points O))
    (hlim : ∀ x : ℝ, (x : ℂ) ∈ closure (points Ob) → ∃ r : ℝ, 0 < r ∧
      ∀ t ∈ Ioo (x-r) (x+r), Tendsto d (𝓝[H] (t : ℂ)) (𝓝 0)) :
    Equivalent (((gffLaw hWin fun _ => 0).map (coordField Ob f₁ (fun _ => 0) 0)).map
      (fun T => T + regular Ob d)) ((gffLaw hWin fun _ => 0).map (coordField Ob f₂ (fun _ => 0) 0)) := by
  have e₁ := equivalent_pull_hWin (m := fun _ => 0) (a := fun _ => 0) (σ := 0) continuousOn_const hOH hObO hObc hclO hne
    hd₁ hi₁ hf₁ (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn O.isOpen hd₁ hi₁ hz) continuousOn_const hfl₁
  have e₂ := equivalent_pull_hWin (m := fun _ => 0) (a := fun _ => 0) (σ := 0) continuousOn_const hOH hObO hObc hclO hne
    hd₂ hi₂ hf₂ (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn O.isOpen hd₂ hi₂ hz) continuousOn_const hfl₂
  simp only [zero_mul,sub_zero] at e₁ e₂
  have hmap := equivalent_map (measurable_add_fld (regular Ob d)) e₁
  have href : (ref O Ob (fun _ => 0)).map (fun T => T + regular Ob d) = ref O Ob d := by
    unfold ref
    have hread : Measurable (fun T : Fld O => restrictField Ob T + regular Ob (fun _ => 0)) :=
      (measurable_add_fld _).comp (measurable_restrictField hObO)
    rw [Measure.map_map (measurable_add_fld _) hread]
    congr 1
    funext T
    simp [N25_2.regular_zero]
  rw [href] at hmap
  have hshift := equivalent_ref_shift hOH hObO hObc hclO (hne.mono hObO)
    (hd.continuousOn.mono hObO) (continuousOn_const : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points Ob))
    (by simpa only [sub_zero] using hd) (fun x hx => ?_)
  · exact ⟨hmap.1.trans (hshift.1.trans e₂.2),e₂.1.trans (hshift.2.trans hmap.2)⟩
  · obtain ⟨r,hr,hball,-⟩ := hfl₁ x hx
    obtain ⟨s,hs,hzero⟩ := hlim x hx
    refine ⟨min r s,lt_min hr hs,fun z hz => hball ⟨ball_subset_ball (min_le_left _ _) hz.1,hz.2⟩,?_⟩
    intro t ht
    simpa only [sub_zero] using hzero t ⟨by linarith [ht.1,min_le_right r s],by linarith [ht.2,min_le_right r s]⟩

end IGBlueprint.Lib.N4_1


/-! The actual active field comparison supplies the precise character
and moment hypotheses for the full ambient conditional comparison. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
namespace IGBlueprint.Lib.N4_1
open LQGMetric N25_2

/-- Actual equivalent active laws and their pushed-test readings. -/
theorem actual_active_read_pair_of_flat {O Ob : Window} {f₁ f₂ : ℂ → ℂ} {d : ℂ → ℝ}
    (hOH : points O ⊆ H) (hObO : points Ob ⊆ points O)
    (hObc : IsCompact (closure (points Ob))) (hclO : closure (points Ob) ∩ H ⊆ points O)
    (hne : (points Ob).Nonempty)
    (hd₁ : DifferentiableOn ℂ f₁ (points O)) (hi₁ : InjOn f₁ (points O))
    (hf₁ : MapsTo f₁ (points O) H) (hfl₁ : FlatAt O Ob f₁)
    (hd₂ : DifferentiableOn ℂ f₂ (points O)) (hi₂ : InjOn f₂ (points O))
    (hf₂ : MapsTo f₂ (points O) H) (hfl₂ : FlatAt O Ob f₂)
    (hd : InnerProductSpace.HarmonicOnNhd d (points O))
    (hlim : ∀ x : ℝ, (x : ℂ) ∈ closure (points Ob) → ∃ r : ℝ, 0 < r ∧
      ∀ t ∈ Ioo (x-r) (x+r), Tendsto d (𝓝[H] (t : ℂ)) (𝓝 0)) :
    let α := ((gffLaw hWin fun _ => 0).map (coordField Ob f₁ (fun _ => 0) 0)).map (fun T => T + regular Ob d)
    let β := (gffLaw hWin fun _ => 0).map (coordField Ob f₂ (fun _ => 0) 0)
    ∃ p₁ p₂ : Test Ob → HTest, IsProbabilityMeasure α ∧ IsProbabilityMeasure β ∧ Equivalent α β ∧
      (∀ u φ, against u (p₁ φ) = against (u ∘ f₁) φ) ∧
      (∀ u φ, against u (p₂ φ) = against (u ∘ f₂) φ) ∧
      (∀ φ, ∫ T, cis (T φ) ∂α = charGaussian (against d φ) (greenCov H (p₁ φ) (p₁ φ))) ∧
      (∀ φ, ∫ T, cis (T φ) ∂β = charGaussian 0 (greenCov H (p₂ φ) (p₂ φ))) ∧
      (∀ φ, MemLp (fun T => T φ) 2 β ∧ (∫ T, (T φ)^2 ∂β) = greenCov H (p₂ φ) (p₂ φ)) := by
  have he := equivalent_active_mean_difference_of_flat hOH hObO hObc hclO hne hd₁ hi₁ hf₁ hfl₁
    hd₂ hi₂ hf₂ hfl₂ hd hlim
  have hdloc : LocallyIntegrableOn d (points Ob) :=
    (hd.continuousOn.mono hObO).locallyIntegrableOn Ob.isOpen.measurableSet
  obtain ⟨p₁,hα,-,hp₁,hχA,-⟩ := active_field_reads (hd₁.mono hObO) (hi₁.mono hObO)
    (hf₁.mono_left hObO) (fun _ => 0) d hdloc
  obtain ⟨p₂,hβ,-,hp₂,hχB,hMom⟩ := active_field_reads (hd₂.mono hObO) (hi₂.mono hObO)
    (hf₂.mono_left hObO) (fun _ => 0) (fun _ => 0) locallyIntegrableOn_zero
  have hz : (fun T : Fld Ob => T + regular Ob (fun _ => 0)) = id := by
    funext T
    simp [N25_2.regular_zero]
  rw [hz,Measure.map_id] at hβ hχB hMom
  refine ⟨p₁,p₂,hα,hβ,he,hp₁,hp₂,hχA,fun φ => ?_,fun φ => ?_⟩
  · simpa using hχB φ
  · simpa using hMom φ

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.equivalent_active_mean_difference_of_flat
#print axioms IGBlueprint.Lib.N4_1.actual_active_read_pair_of_flat
