import LQGMetric.Complex.HarmonicComp
import InteractingSLE.Foundations.Harmonic.MaxPrinciple
import InteractingSLE.Foundations.Harmonic.HarmonicMeasure

/-!
# Node 43.4: boundary values of a map of the half-plane into itself and null sets

`null_values`: let `F` be holomorphic from the half-plane into itself and continuous up to the real line. Then the real points with
values in a given closed null set of the line are a null set. (Comparison of harmonic measures.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N43_4Fin

open InteractingSLE InteractingSLE.PrimeEnd
open QuantumZipper (H Hbar)

/-- The harmonic measure of a closed set is small near a real point outside it. -/
theorem harm_near {N : Set ℝ} (hN : IsClosed N) {t : ℝ} (ht : t ∉ N) :
    Tendsto (fun z => (harmonicMeasureH z N).toReal) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  have h1 : IsClosed ((((↑) : ℝ → OnePoint ℝ) '' Nᶜ)ᶜ) := (OnePoint.isOpen_image_coe.2 hN.isOpen_compl).isClosed_compl
  have h2 : ((t : ℝ) : OnePoint ℝ) ∉ (((↑) : ℝ → OnePoint ℝ) '' Nᶜ)ᶜ := fun h => h ⟨t, ht, rfl⟩
  have h3 := tendsto_harmonicMeasureH_approachH h1 h2
  have e : ((↑) : ℝ → OnePoint ℝ) ⁻¹' (((↑) : ℝ → OnePoint ℝ) '' Nᶜ)ᶜ = N := by
    rw [preimage_compl, preimage_image_eq _ OnePoint.coe_injective, compl_compl]
  rw [e] at h3
  exact h3

theorem harm_le_one (N : Set ℝ) {z : ℂ} (hz : z ∈ H) : (harmonicMeasureH z N).toReal ≤ 1 := by
  have := isProbabilityMeasure_harmonicMeasureH hz
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

/-- The comparison. -/
theorem harm_comp {F : ℂ → ℂ} (hF : ContinuousOn F Hbar) (hd : DifferentiableOn ℂ F H) (hm : MapsTo F H H) {C V : Set ℝ}
    (hC : IsClosed C) (hV : IsOpen V) (hCV : C ⊆ V) {z : ℂ} (hz : z ∈ H) :
    (harmonicMeasureH z {x : ℝ | ∃ c ∈ C, F x = c}).toReal ≤ (harmonicMeasureH (F z) V).toReal := by
  set N : Set ℝ := {x : ℝ | ∃ c ∈ C, F x = c} with hNdef
  have hFr : Continuous fun x : ℝ => F x := hF.comp_continuous Complex.continuous_ofReal fun x => by
    show (0 : ℝ) ≤ (x : ℂ).im; simp
  have hN : IsClosed N := by
    have : N = (fun x : ℝ => F x) ⁻¹' (((↑) : ℝ → ℂ) '' C) := by
      ext x; constructor
      · rintro ⟨c, hc, e⟩; exact ⟨c, hc, e.symm⟩
      · rintro ⟨c, hc, e⟩; exact ⟨c, hc, e.symm⟩
    rw [this]
    exact (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ hC).preimage hFr
  have h1 := harmonicOnNhd_harmonicMeasureH hN.measurableSet
  have h2 := LQGMetric.harmonicOnNhd_comp_holo QuantumZipper.isOpen_H QuantumZipper.isOpen_H (harmonicOnNhd_harmonicMeasureH hV.measurableSet) hd hm
  have key := le_zero_of_harmonicOnNhd_H (f := fun z => (harmonicMeasureH z N).toReal - (harmonicMeasureH (F z) V).toReal) ∅
    (fun z hz => (h1 z hz).sub (h2 z hz)) ⟨1, by
      rintro _ ⟨z, hz, rfl⟩
      have := harm_le_one N hz
      have h0 : 0 ≤ (harmonicMeasureH (F z) V).toReal := ENNReal.toReal_nonneg
      show _ - _ ≤ _
      linarith⟩ (fun t _ ε hε => by
      by_cases ht : t ∈ N
      · obtain ⟨c, hc, e⟩ := ht
        have h3 := harm_near (N := Vᶜ) hV.isClosed_compl (t := c) fun h => h (hCV hc)
        have h4 : Tendsto F (𝓝[H] (t : ℂ)) (𝓝[H] (c : ℂ)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hm⟩
          rw [← e]
          exact (hF t (by show (0 : ℝ) ≤ (t : ℂ).im; simp)).mono_left (nhdsWithin_mono _ fun z (hz : 0 < z.im) => show 0 ≤ z.im from hz.le)
        filter_upwards [(h3.comp h4).eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with z h5 hz
        have := isProbabilityMeasure_harmonicMeasureH (hm hz)
        have h6 : (harmonicMeasureH (F z) V).toReal + (harmonicMeasureH (F z) Vᶜ).toReal = 1 := by
          rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), prob_add_prob_compl hV.measurableSet, ENNReal.toReal_one]
        have h7 := harm_le_one N hz
        have h8 : (harmonicMeasureH (F z) Vᶜ).toReal < ε := h5
        show _ - _ ≤ _
        linarith
      · filter_upwards [(harm_near hN ht).eventually (gt_mem_nhds hε)] with z h5
        have h0 : 0 ≤ (harmonicMeasureH (F z) V).toReal := ENNReal.toReal_nonneg
        show _ - _ ≤ _
        linarith) z hz
  linarith

/-- **The real points with boundary values in a null set.** -/
theorem null_values {F : ℂ → ℂ} (hF : ContinuousOn F Hbar) (hd : DifferentiableOn ℂ F H) (hm : MapsTo F H H) {C : Set ℝ}
    (hC : IsClosed C) (h0 : volume C = 0) : volume {x : ℝ | ∃ c ∈ C, F x = c} = 0 := by
  have hI : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  set N : Set ℝ := {x : ℝ | ∃ c ∈ C, F x = c} with hNdef
  have hp := isProbabilityMeasure_harmonicMeasureH hI
  have hp' := isProbabilityMeasure_harmonicMeasureH (hm hI)
  have h1 : harmonicMeasureH (F Complex.I) C = 0 := withDensity_absolutelyContinuous _ _ h0
  have h2 : harmonicMeasureH Complex.I N = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    obtain ⟨V, hCV, hV, h3⟩ := C.exists_isOpen_lt_of_lt (μ := harmonicMeasureH (F Complex.I)) ε (by rw [h1]; exact_mod_cast hε)
    have h4 := harm_comp hF hd hm hC hV hCV hI
    rw [ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)] at h4
    rw [zero_add]
    exact h4.trans h3.le
  have h5 := (withDensity_apply_eq_zero' (integrable_poissonKernelH hI).aestronglyMeasurable.aemeasurable.ennreal_ofReal).1 h2
  refine measure_mono_null (fun x hx => ?_) h5
  exact ⟨(ENNReal.ofReal_pos.2 (poissonKernelH_pos hI x)).ne', hx⟩

end IGBlueprint.Lib.N43_4Fin
