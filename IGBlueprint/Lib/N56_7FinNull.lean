import IGBlueprint.Lib.N18_1FinMax
import IGBlueprint.Lib.N38_2FinPull
import IGBlueprint.Lib.N38_2FinMeas

/-!
# Node 56.7: a real null set is null in every chart

`null_pull`: let `f` be a strip chart of a region `U` in the half-plane and `N` a real null set. The real points which `f`
takes to `N` are a null set. The harmonic measure of a compact set of such points is at most the harmonic measure of an open
neighbourhood of `N`, seen from the image point (maximum principle).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open InteractingSLE InteractingSLE.YuanCharacterisation
open QuantumZipper (H)
open scoped ENNReal

namespace IGBlueprint.Lib.N56_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N18_1Fin

attribute [-instance] curveTopology

variable {f : SphereMap} {U : Region} {p q : Sph}

local notation "cl" => closure (half : Set Sph)

theorem hmSet_le_one (O : Set ℝ) {z : ℂ} (hz : z ∈ H) : hmSet O z ≤ 1 := by
  have := isProbabilityMeasure_harmonicMeasureH hz
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- Off a closed set the harmonic measure tends to zero. -/
theorem hmSet_far {K : Set ℝ} (hK : IsClosed K) {x : ℝ} (hx : x ∉ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[H] (x : ℂ), hmSet K z ≤ ε := by
  filter_upwards [hmSet_near hK.isOpen_compl hx hε, self_mem_nhdsWithin] with z h1 hz
  have := isProbabilityMeasure_harmonicMeasureH hz
  have h2 : hmSet K z = 1 - hmSet Kᶜ z := by
    have h3 := prob_add_prob_compl (μ := harmonicMeasureH z) hK.measurableSet
    have h4 := congrArg ENNReal.toReal h3
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h4
    unfold hmSet; linarith
  linarith

/-- A set without harmonic measure is null. -/
theorem null_of_hmSet {K : Set ℝ} (hK : MeasurableSet K) {z : ℂ} (hz : z ∈ H) (h : hmSet K z = 0) : volume K = 0 := by
  have := isProbabilityMeasure_harmonicMeasureH hz
  have h1 : harmonicMeasureH z K = 0 := (ENNReal.toReal_eq_zero_iff _).1 h |>.resolve_right (measure_ne_top _ _)
  unfold harmonicMeasureH at h1
  rw [withDensity_apply _ hK, lintegral_eq_zero_iff (by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold poissonKernelH
    fun_prop)] at h1
  by_contra h2
  have h3 : ∀ᵐ x ∂volume.restrict K, False := h1.mono fun x hx =>
    absurd hx (ENNReal.ofReal_pos.2 (poissonKernelH_pos hz x)).ne'
  exact h2 (Measure.restrict_eq_zero.1 (by simpa using h3))

theorem chart_coord (hf : StripChart f U p q) (hU : U ⊆ half) {z : ℂ} (hz : z ∈ H) :
    pt (localCoord f z) = f (pt z) ∧ localCoord f z ∈ H := by
  have h1 : f (pt z) ∈ half := hU (hf.1.1.1.2.2.1.mapsTo (mem_image_of_mem pt hz))
  have h2 : pt (localCoord f z) = f (pt z) := N4_5.pt_value' fun e => N17_2Comp.pole_not_mem_half (e ▸ h1)
  rw [← h2] at h1
  obtain ⟨w, hw, e⟩ := h1
  exact ⟨h2, OnePoint.coe_injective e ▸ hw⟩

theorem chart_diff (hf : StripChart f U p q) (hU : U ⊆ half) : DifferentiableOn ℂ (localCoord f) H := fun z hz =>
  (hf.1.1.1.2.2.2.2 z (mem_image_of_mem pt hz) fun e => N17_2Comp.pole_not_mem_half
    (e ▸ hU (hf.1.1.1.2.2.1.mapsTo (mem_image_of_mem pt hz)))).differentiableWithinAt

/-- The chart is continuous at a real point with a real value. -/
theorem chart_tendsto (hf : StripChart f U p q) (hU : U ⊆ half) {t x : ℝ} (h : f (realPt t) = realPt x) :
    Tendsto (localCoord f) (𝓝[H] (t : ℂ)) (𝓝[H] (x : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using (chart_coord hf hU hz).2⟩
  have h1 : ContinuousWithinAt (f ∘ pt) H (t : ℂ) :=
    (show ContinuousWithinAt f cl (pt (t : ℂ)) from hf.1.1.2 _ (N9_8.realPt_mem_closure_half t)).comp OnePoint.continuous_coe.continuousWithinAt
      fun z hz => subset_closure (mem_image_of_mem pt hz)
  have h2 : ContinuousAt value (f (pt (t : ℂ))) := WindSwap.continuousAt_value (by
    show f (realPt t) ≠ pole
    rw [h]; exact OnePoint.coe_ne_infty _)
  have h3 := ContinuousAt.comp_continuousWithinAt (g := value) (f := f ∘ pt) h2 h1
  have h4 : (value ∘ f ∘ pt) (t : ℂ) = x := by
    show value (f (realPt t)) = x
    rw [h]; rfl
  have h5 : Tendsto (value ∘ f ∘ pt) (𝓝[H] (t : ℂ)) (𝓝 ((value ∘ f ∘ pt) (t : ℂ))) := h3
  rwa [h4] at h5

theorem compact_null (hf : StripChart f U p q) (hU : U ⊆ half) {N K : Set ℝ} (hN : volume N = 0) (hK : IsCompact K)
    (hKN : ∀ t ∈ K, ∃ x ∈ N, f (realPt t) = realPt x) : volume K = 0 := by
  have hi : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  refine null_of_hmSet hK.isClosed.measurableSet hi (le_antisymm ?_ (hmSet_nonneg _ _))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, h1⟩ := hmSet_small _ (chart_coord hf hU hi).2 hε
  obtain ⟨O, hNO, hO, hOv⟩ := N.exists_isOpen_lt_of_lt δ (by rwa [hN])
  have h2 := h1 O hO.measurableSet hOv.le
  have hoH : IsOpen H := QuantumZipper.isOpen_H
  have hK' : IsOpen (univ : Set ℝ) := isOpen_univ
  have hKh : InnerProductSpace.HarmonicOnNhd (hmSet K) H :=
    PrimeEnd.harmonicOnNhd_harmonicMeasureH hK.isClosed.measurableSet
  have hOh : InnerProductSpace.HarmonicOnNhd (hmSet O ∘ localCoord f) H :=
    LQGMetric.harmonicOnNhd_comp_holo hoH hoH (hmSet_harmonic hO) (chart_diff hf hU)
      fun z hz => (chart_coord hf hU hz).2
  have h3 := le_zero_of_harmonicOnNhd_of_subset_H hoH subset_rfl (hKh.sub hOh) ⟨1, ?_⟩ ?_ _ hi
  · have h4 : hmSet K Complex.I - hmSet O (localCoord f Complex.I) ≤ 0 := h3
    linarith
  · rintro _ ⟨z, hz, rfl⟩
    show hmSet K z - hmSet O (localCoord f z) ≤ 1
    linarith [hmSet_le_one K hz, hmSet_nonneg O (localCoord f z)]
  · intro z hz hzH η hη
    have h5 : z = (z.re : ℂ) := Complex.ext (by simp) (by
      have h6 : 0 ≤ z.im := closure_minimal (t := {w : ℂ | 0 ≤ w.im}) (fun w (hw : 0 < w.im) => hw.le)
        (isClosed_le continuous_const Complex.continuous_im) hz
      have h7 : ¬ 0 < z.im := hzH
      simpa using le_antisymm (not_lt.1 h7) h6)
    rw [h5]
    by_cases hm : z.re ∈ K
    · obtain ⟨x, hx, he⟩ := hKN _ hm
      filter_upwards [(chart_tendsto hf hU he).eventually (hmSet_near hO (hNO hx) hη), self_mem_nhdsWithin] with w h6 h7
      show hmSet K w - hmSet O (localCoord f w) ≤ η
      linarith [hmSet_le_one K h7]
    · filter_upwards [hmSet_far hK.isClosed hm hη] with w h6
      show hmSet K w - hmSet O (localCoord f w) ≤ η
      linarith [hmSet_nonneg O (localCoord f w)]

/-- **A real null set is null in every chart.** -/
theorem null_pull (hf : StripChart f U p q) (hU : U ⊆ half) {N : Set ℝ} (hN : volume N = 0) :
    volume {t : ℝ | ∃ x ∈ N, f (realPt t) = realPt x} = 0 := by
  obtain ⟨V, hV, hA, hNV, -, hV0⟩ := N38_2Fin.exists_shrink hN 0 0
  set M : Set ℝ := {t | ∃ x ∈ ⋂ n, V n, f (realPt t) = realPt x} with hM
  have hc : Continuous fun t : ℝ => f (realPt t) :=
    hf.1.1.2.comp_continuous N8_1Fin.continuous_realPt N9_8.realPt_mem_closure_half
  have hMm : MeasurableSet M := by
    have h1 : M = ⋂ n, ({t | f (realPt t) ∈ frontier half} ∩
        ({t | f (realPt t) ≠ pole} ∩ (fun t => (value (f (realPt t))).re) ⁻¹' V n)) := by
      ext t
      simp only [hM, mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨x, hx, he⟩ n
        rw [he]
        refine ⟨N17_2Far.pt_real_mem x, OnePoint.coe_ne_infty _, ?_⟩
        show (x : ℂ).re ∈ V n
        rw [Complex.ofReal_re]; exact hx n
      · intro h
        rcases N17_2Far.frontier_half_cases (h 0).1 with h2 | ⟨r, hr⟩
        · exact absurd h2 (h 0).2.1
        · refine ⟨r, fun n => ?_, hr⟩
          have h3 := (h n).2.2
          rw [hr] at h3
          have h4 : (r : ℂ).re ∈ V n := h3
          rwa [Complex.ofReal_re] at h4
    rw [h1]
    refine MeasurableSet.iInter fun n => (isClosed_frontier.preimage hc).measurableSet.inter ?_
    have hO : IsOpen {t : ℝ | f (realPt t) ≠ pole} := isOpen_compl_singleton.preimage hc
    refine (ContinuousOn.isOpen_inter_preimage (fun t ht => ?_) hO (hV n)).measurableSet
    exact (Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (g := value) (f := fun t : ℝ => f (realPt t))
      (WindSwap.continuousAt_value ht) hc.continuousAt)).continuousWithinAt
  have hM0 : volume M = 0 := by
    by_contra h
    obtain ⟨K, hK1, hK2, hK3⟩ := hMm.exists_lt_isCompact (pos_iff_ne_zero.2 h)
    exact hK3.ne' (compact_null hf hU hV0 hK2 fun t ht => hK1 ht)
  have h2 : {t : ℝ | f (realPt t) = realPt 0}.Subsingleton := fun s hs t ht =>
    N9_8.realPt_injective (hf.2 (N9_8.realPt_mem_closure_half s) (N9_8.realPt_mem_closure_half t)
      ((show f (realPt s) = _ from hs).trans (show f (realPt t) = _ from ht).symm))
  refine measure_mono_null (t := M ∪ {t : ℝ | f (realPt t) = realPt 0}) ?_
    (measure_union_null hM0 (h2.measure_zero _))
  rintro t ⟨x, hx, he⟩
  by_cases h0 : x = 0
  · exact Or.inr (h0 ▸ he)
  · exact Or.inl ⟨x, mem_iInter.2 (hNV x hx h0 h0), he⟩

end IGBlueprint.Lib.N56_7Fin
