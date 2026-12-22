import IGBlueprint.Lib.N24_4DiskMeasure
import IGBlueprint.Lib.N24_4Signed
import IGBlueprint.Lib.N30_2PlanarSquare
import IGBlueprint.Lib.N21_2FinKnown

/-! # Node 21.2: the Green covariance outside the ray, for all tests of the plane

The trace meets all small circles about zero, so every continuous density with compact support
is a bounded functional on the Dirichlet space of the complement (`l2_bound`, `grounded_all`).
Hence the Green covariance is continuous under bounded changes near zero (`green_tendsto`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric QuantumZipper QuantumZipper.K3
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N21_2Fin

open N24_4 N30_2PlanarSquare

/-- The complement of `U` meets all small circles about zero. -/
def Crossed (U : Set ℂ) : Prop := ∃ b : ℝ, 0 < b ∧ ∀ r ∈ Ioc 0 b, ∃ z, ‖z‖ = r ∧ z ∉ U

theorem crossed_outside {e : PlaneRay} (he : e.generated) (s : ℝ) : Crossed (e.outside s) := by
  have h := N21_2FinK.not_forall_eta_eq_zero he s
  push Not at h
  obtain ⟨t, hts, ht⟩ := h
  refine ⟨‖e.η t‖, norm_pos_iff.2 ht, fun r hr => ?_⟩
  have h0 : Tendsto (fun u => ‖e.η u‖) atBot (𝓝 0) := by simpa using (he 0).1.norm
  obtain ⟨u, hu, hut⟩ := ((h0.eventually (gt_mem_nhds hr.1)).and (eventually_le_atBot t)).exists
  have hc : ContinuousOn (fun t => ‖e.η t‖) (Icc u t) := (he t).2.2.1.norm.mono Icc_subset_Iic_self
  obtain ⟨v, hv, hvr⟩ := intermediate_value_Icc hut hc ⟨hu.le, hr.2⟩
  exact ⟨e.η v, hvr, fun h => h (Or.inr ⟨v, hv.2.trans hts, rfl⟩)⟩

theorem closedBall_subset_meshSquare {m : ℝ} : closedBall (0 : ℂ) m ⊆ meshSquare (-(m + 1)) (-(m + 1)) (2 * (m + 1)) := by
  intro z hz
  have h : ‖z‖ ≤ m := by simpa using hz
  have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans h)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans h)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Complex.measurableEquivRealProd_apply] <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem volume_meshSquare_lt (a c l : ℝ) : volume (meshSquare a c l) < ⊤ := by
  have h : volume (meshSquare a c l) = volume (Ioc a (a+l) ×ˢ Ioc c (c+l)) :=
    Complex.volume_preserving_equiv_real_prod.measure_preimage (measurableSet_Ioc.prod measurableSet_Ioc).nullMeasurableSet
  rw [h, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top

theorem integrableOn_meshSquare {h : ℂ → ℝ} (hh : Continuous h) (a c l : ℝ) :
    IntegrableOn h (meshSquare a c l) := by
  have hb : Bornology.IsBounded (meshSquare a c l) := by
    refine isBounded_iff_forall_norm_le.2 ⟨|a| + |a + l| + (|c| + |c + l|), ?_⟩
    rintro z ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    simp only [Complex.measurableEquivRealProd_apply] at h1 h2 h3 h4
    refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ ?_)
    · refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [neg_abs_le a, le_abs_self (a + l), abs_nonneg (a + l), abs_nonneg a]
    · refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [neg_abs_le c, le_abs_self (c + l), abs_nonneg (c + l), abs_nonneg c]
  exact (hh.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

theorem grad_integral {f : ℂ → ℝ} (hf : f ∈ zeroSpace univ) :
    Integrable (fun z => ‖fderiv ℝ f z‖ ^ 2) ∧ ∫ z, ‖fderiv ℝ f z‖ ^ 2 = 2 * π * ‖gradFeat univ f‖ ^ 2 := by
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le one_le_smooth
  have hc : Continuous fun z => ‖fderiv ℝ f z‖ := (hf1.continuous_fderiv one_ne_zero).norm
  have hs : HasCompactSupport fun z => ‖fderiv ℝ f z‖ := (hf.2.1.fderiv ℝ).norm
  have h1 : Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 := by
    simp only [sq]
    exact (hc.mul hc).integrable_of_hasCompactSupport hs.mul_right
  refine ⟨h1, ?_⟩
  have h2 : ‖gradFeat univ f‖ ^ 2 = (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 :=
    (norm_gradFeat_sq hf1 h1.integrableOn).trans (energy_eq_of_tsupport_subset (subset_univ _))
  rw [h2, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- A mean-zero bound on a set and a bound on a part of it give a bound on the set. -/
theorem sq_of_average {S B : Set ℂ} (hBS : B ⊆ S) (hSf : volume S < ⊤) (hB0 : 0 < volume.real B)
    {f : ℂ → ℝ} (h0 : IntegrableOn f S) (hf2 : IntegrableOn (fun z => f z ^ 2) S) {X Y : ℝ}
    (h1 : ∫ z in S, (f z - (∫ z in S, f z) / volume.real S) ^ 2 ≤ X) (h2 : ∫ z in B, f z ^ 2 ≤ Y) :
    ∫ z in S, f z ^ 2 ≤ 2 * X + 2 * volume.real S * ((2 * Y + 2 * X) / volume.real B) := by
  set c := (∫ z in S, f z) / volume.real S with hc
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hBS).trans_lt hSf⟩
  have hg : IntegrableOn (fun z => (f z - c) ^ 2) S := by
    have h3 : (fun z => (f z - c) ^ 2) = fun z => f z ^ 2 - 2 * c * f z + c ^ 2 := by funext z; ring
    rw [h3]
    exact (hf2.sub (h0.const_mul (2 * c))).add (integrable_const _)
  have h3 : c ^ 2 * volume.real B ≤ 2 * Y + 2 * X := by
    have e1 : c ^ 2 * volume.real B = ∫ z in B, c ^ 2 := by
      simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
      ring
    have i1 : IntegrableOn (fun z => 2 * f z ^ 2) B := IntegrableOn.mono_set (t := S) (hf2.const_mul 2) hBS
    have i2 : IntegrableOn (fun z => 2 * (f z - c) ^ 2) B := IntegrableOn.mono_set (t := S) (hg.const_mul 2) hBS
    have e2 : ∫ z in B, c ^ 2 ≤ ∫ z in B, (2 * f z ^ 2 + 2 * (f z - c) ^ 2) :=
      integral_mono (integrable_const _) (i1.add i2) fun z => by
        show c ^ 2 ≤ 2 * f z ^ 2 + 2 * (f z - c) ^ 2
        nlinarith [sq_nonneg (2 * f z - c)]
    have e3 : ∫ z in B, (f z - c) ^ 2 ≤ ∫ z in S, (f z - c) ^ 2 :=
      setIntegral_mono_set hg (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hBS)
    rw [e1]
    refine e2.trans ?_
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
    linarith
  have h5 : ∫ z in S, f z ^ 2 ≤ 2 * X + 2 * c ^ 2 * volume.real S := by
    have i1 : IntegrableOn (fun z => 2 * (f z - c) ^ 2) S := hg.const_mul 2
    have i2 : IntegrableOn (fun _ : ℂ => 2 * c ^ 2) S := integrable_const _
    have e2 : ∫ z in S, f z ^ 2 ≤ ∫ z in S, (2 * (f z - c) ^ 2 + 2 * c ^ 2) :=
      integral_mono hf2 (i1.add i2) fun z => by
        show f z ^ 2 ≤ 2 * (f z - c) ^ 2 + 2 * c ^ 2
        nlinarith [sq_nonneg (f z - 2 * c)]
    refine e2.trans ?_
    rw [integral_add i1 i2, integral_const_mul]
    simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
    linarith
  have h6 : c ^ 2 ≤ (2 * Y + 2 * X) / volume.real B := by rwa [le_div_iff₀ hB0]
  have hA : 0 ≤ volume.real S := measureReal_nonneg
  calc _ ≤ 2 * X + 2 * c ^ 2 * volume.real S := h5
    _ ≤ 2 * X + 2 * ((2 * Y + 2 * X) / volume.real B) * volume.real S := by gcongr
    _ = _ := by ring

/-- **Poincaré inequality on large disks for functions vanishing off `U`.** -/
theorem l2_bound {U : Set ℂ} (hU : Crossed U) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ zeroSpace U, ∫ z in closedBall (0 : ℂ) R, f z ^ 2 ≤ C * ‖gradFeat univ f‖ ^ 2 := by
  obtain ⟨b, hb, hz⟩ := hU
  obtain ⟨m, hm0, hbm, hRm⟩ : ∃ m : ℝ, 0 < m ∧ b ≤ m ∧ R ≤ m :=
    ⟨max R b, hb.trans_le (le_max_right _ _), le_max_right _ _, le_max_left _ _⟩
  obtain ⟨S, hS⟩ : ∃ S, S = meshSquare (-(m + 1)) (-(m + 1)) (2 * (m + 1)) := ⟨_, rfl⟩
  have hSf : volume S < ⊤ := hS ▸ volume_meshSquare_lt _ _ _
  have hBS : closedBall (0 : ℂ) b ⊆ S :=
    hS ▸ (closedBall_subset_closedBall hbm).trans closedBall_subset_meshSquare
  have hRS : closedBall (0 : ℂ) R ⊆ S :=
    hS ▸ (closedBall_subset_closedBall hRm).trans closedBall_subset_meshSquare
  have hB0 : 0 < volume.real (closedBall (0 : ℂ) b) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume 0 hb).ne' measure_closedBall_lt_top.ne
  have hA0 : 0 ≤ volume.real S := measureReal_nonneg
  refine ⟨2 * (2 * (2 * (m + 1)) ^ 2 * (2 * π)) + 2 * volume.real S *
    ((2 * (4 * π ^ 2 * b ^ 2 * (2 * π)) + 2 * (2 * (2 * (m + 1)) ^ 2 * (2 * π))) / volume.real (closedBall (0 : ℂ) b)),
    by positivity, fun f hf => ?_⟩
  have hf' : f ∈ zeroSpace univ := ⟨hf.1, hf.2.1, subset_univ _⟩
  have hfc : Continuous f := hf.1.continuous
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le one_le_smooth
  obtain ⟨hgi, hgrad⟩ := grad_integral hf'
  have hi : IntegrableOn f S := hS ▸ integrableOn_meshSquare hfc _ _ _
  have hi2 : IntegrableOn (fun z => f z ^ 2) S := hS ▸ integrableOn_meshSquare (hfc.pow 2) _ _ _
  have hA1 : volume.real S ≠ 0 := (hB0.trans_le (measureReal_mono hBS hSf.ne)).ne'
  have h2 : ∫ z in closedBall (0 : ℂ) b, f z ^ 2 ≤ 4 * π ^ 2 * b ^ 2 * (2 * π * ‖gradFeat univ f‖ ^ 2) := by
    refine center_sq hf' fun r hr => ?_
    obtain ⟨z, hz', hn⟩ := hz r hr
    exact ⟨z, hz', not_not.mp fun h => hn (hf.2.2 (subset_tsupport f h))⟩
  have h1 : ∫ z in S, (f z - (∫ z in S, f z) / volume.real S) ^ 2 ≤
      2 * (2 * (m + 1)) ^ 2 * (2 * π * ‖gradFeat univ f‖ ^ 2) := by
    obtain ⟨c, hc⟩ : ∃ c, c = (∫ z in S, f z) / volume.real S := ⟨_, rfl⟩
    rw [← hc]
    have : IsFiniteMeasure (volume.restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    have hgz : ∫ z in S, (f z - c) = 0 := by
      rw [integral_sub hi (integrable_const c)]
      simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
      rw [hc]; field_simp; ring
    have hgc : ContDiff ℝ 1 fun z => f z - c := hf1.sub contDiff_const
    rw [hS] at hgz ⊢
    refine (planar_square_poincare hgc (by positivity) hgz).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← hgrad]
    simp only [fderiv_sub_const]
    exact setIntegral_le_integral hgi (Eventually.of_forall fun _ => by positivity)
  have h3 := sq_of_average hBS hSf hB0 hi hi2 h1 h2
  refine (setIntegral_mono_set hi2 (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall hRS)).trans (h3.trans (le_of_eq ?_))
  ring

end IGBlueprint.Lib.N21_2Fin
