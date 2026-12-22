import QuantumZipper.Proofs.Complex.JSArea
import IGBlueprint.Lib.N18_1FinInv

/-!
# Node 18.1: two elementary facts on thin strips

`fat_strip`: a univalent map with bounded image cannot stretch all the short vertical segments of a
thin strip. `cross`: a path entering a box low down sweeps out one of the two side strips.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal
open QuantumZipper (H)

namespace IGBlueprint.Lib.N18_1Fin

/-- Cauchy–Schwarz on an interval. -/
theorem sq_lint {h : ℝ} {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict (Ioo 0 h))) :
    (∫⁻ y in Ioo 0 h, g y) ^ 2 ≤ ENNReal.ofReal h * ∫⁻ y in Ioo 0 h, g y ^ 2 := by
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo 0 h))
    Real.HolderConjugate.two_two hg (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply,
    MeasurableSet.univ, univ_inter, Real.volume_Ioo, sub_zero, one_mul] at hcs
  have hsq : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc (∫⁻ y in Ioo 0 h, g y) ^ 2
      ≤ ((∫⁻ y in Ioo 0 h, g y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * ENNReal.ofReal h ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = ENNReal.ofReal h * ∫⁻ y in Ioo 0 h, g y ^ 2 := by
        rw [mul_pow, hsq, hsq, mul_comm]; simp only [ENNReal.rpow_two]

theorem fat_strip {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f H) (hi : InjOn f H) {a b h d R : ℝ}
    (hh : 0 < h) (hd : 0 ≤ d) (hR : 0 ≤ R) (hfR : ∀ z ∈ H, z.re ∈ Ioo a b → z.im < h → ‖f z‖ ≤ R)
    (hs : ∀ s ∈ Ioo a b, ∃ y ∈ Ioo 0 h, d ≤ ‖f (s + h * I) - f (s + y * I)‖) :
    (b - a) * d ^ 2 ≤ h * (π * R ^ 2) := by
  have hH : IsOpen H := QuantumZipper.isOpen_H
  have hD : ContinuousOn (deriv f) H := (hf.deriv hH).continuousOn
  have hmem : ∀ s y : ℝ, 0 < y → ((s : ℂ) + y * I) ∈ H := fun s y hy => by
    show 0 < ((s : ℂ) + y * I).im; simpa using hy
  set U : Set ℂ := Ioo a b ×ℂ Ioo 0 h with hU
  have hUo : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hUH : U ⊆ H := fun z hz => hz.2.1
  -- one vertical segment
  have h1 : ∀ s ∈ Ioo a b, ENNReal.ofReal (d ^ 2) ≤
      ENNReal.ofReal h * ∫⁻ y in Ioo 0 h, ‖deriv f (s + y * I)‖ₑ ^ 2 := by
    intro s hsab
    obtain ⟨y, hy, hdy⟩ := hs s hsab
    have hline : ContinuousOn (fun t : ℝ => deriv f (s + t * I)) (Ioi 0) :=
      hD.comp (by fun_prop) fun t ht => hmem s t ht
    have hder : ∀ t ∈ uIcc y h, HasDerivAt (fun t : ℝ => f (s + t * I)) (deriv f (s + t * I) * I) t := by
      intro t ht
      rw [uIcc_of_le hy.2.le] at ht
      have h2 := (hf.differentiableAt (hH.mem_nhds (hmem s t (hy.1.trans_le ht.1)))).hasDerivAt
      have h3 : HasDerivAt (fun t : ℝ => (s : ℂ) + t * I) I t := by
        simpa using ((hasDerivAt_id (t : ℂ)).comp_ofReal.mul_const I).const_add (s : ℂ)
      exact h2.comp t h3
    have hint : IntervalIntegrable (fun t : ℝ => deriv f (s + t * I) * I) volume y h := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hy.2.le]
      exact (hline.mono fun t ht => hy.1.trans_le ht.1).mul continuousOn_const
    have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
    have h5 : ENNReal.ofReal d ≤ ∫⁻ t in Ioo 0 h, ‖deriv f (s + t * I)‖ₑ := by
      calc ENNReal.ofReal d ≤ ‖f (s + h * I) - f (s + y * I)‖ₑ := by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hdy
        _ = ‖∫ t in Ioc y h, deriv f (s + t * I) * I‖ₑ := by
            rw [← h4, intervalIntegral.integral_of_le hy.2.le]
        _ ≤ ∫⁻ t in Ioc y h, ‖deriv f (s + t * I) * I‖ₑ := enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ t in Ioo y h, ‖deriv f (s + t * I)‖ₑ := by
            have hI : ‖I‖ₑ = 1 := by rw [← ofReal_norm, norm_I, ENNReal.ofReal_one]
            rw [restrict_Ioo_eq_restrict_Ioc]; simp only [enorm_mul, hI, mul_one]
        _ ≤ ∫⁻ t in Ioo 0 h, ‖deriv f (s + t * I)‖ₑ :=
            lintegral_mono_set (Ioo_subset_Ioo_left hy.1.le)
    have hm : AEMeasurable (fun t : ℝ => ‖deriv f (s + t * I)‖ₑ) (volume.restrict (Ioo 0 h)) :=
      ((hline.mono fun t ht => ht.1).aestronglyMeasurable measurableSet_Ioo).enorm
    calc ENNReal.ofReal (d ^ 2) = ENNReal.ofReal d ^ 2 := ENNReal.ofReal_pow hd 2
      _ ≤ _ := by gcongr
      _ ≤ _ := sq_lint hm
  -- the area
  have h2 : ∫⁻ s in Ioo a b, ∫⁻ y in Ioo 0 h, ‖deriv f (s + y * I)‖ₑ ^ 2 ≤ ENNReal.ofReal (π * R ^ 2) := by
    have hG : Measurable (U.indicator fun z => ‖deriv f z‖ₑ ^ 2) :=
      ((measurable_deriv f).enorm.pow_const 2).indicator hUo.measurableSet
    have e1 : ∫⁻ z in U, ‖deriv f z‖ₑ ^ 2 =
        ∫⁻ s in Ioo a b, ∫⁻ y in Ioo 0 h, ‖deriv f (s + y * I)‖ₑ ^ 2 := by
      rw [← lintegral_indicator hUo.measurableSet,
        ← (Complex.volume_preserving_equiv_real_prod.symm).lintegral_comp hG]
      rw [Measure.volume_eq_prod, lintegral_prod (fun p : ℝ × ℝ => U.indicator (fun z => ‖deriv f z‖ₑ ^ 2) (measurableEquivRealProd.symm p))
          (hG.comp measurableEquivRealProd.symm.measurable).aemeasurable,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun s => ?_
      by_cases hsab : s ∈ Ioo a b
      · rw [indicator_of_mem hsab, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ Ioo 0 h
        · rw [indicator_of_mem hy, indicator_of_mem]
          · have e : measurableEquivRealProd.symm (s, y) = (s : ℂ) + y * I :=
              Complex.ext (by simp [measurableEquivRealProd]) (by simp [measurableEquivRealProd])
            rw [e]
          · exact ⟨hsab, hy⟩
        · rw [indicator_of_notMem hy, indicator_of_notMem]
          exact fun hU' => hy hU'.2
      · rw [indicator_of_notMem hsab]
        refine (lintegral_congr fun y => ?_).trans lintegral_zero
        exact indicator_of_notMem (fun hU' => hsab hU'.1) _
    rw [← e1, ← QuantumZipper.JS.volume_image_eq_lintegral_normSq_deriv hUo (hf.mono hUH) (hi.mono hUH)]
    refine (measure_mono (t := closedBall 0 R) ?_).trans ?_
    · rintro _ ⟨z, hz, rfl⟩
      simpa using hfR z (hUH hz) hz.1 hz.2.2
    · rw [Complex.volume_closedBall, mul_comm π, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hR]
      gcongr
      rw [← ENNReal.ofReal_coe_nnreal]; rfl
  have h3 : ENNReal.ofReal ((b - a) * d ^ 2) ≤ ENNReal.ofReal (h * (π * R ^ 2)) := by
    calc ENNReal.ofReal ((b - a) * d ^ 2) = ∫⁻ _s in Ioo a b, ENNReal.ofReal (d ^ 2) := by
          rw [setLIntegral_const, Real.volume_Ioo, mul_comm, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ∫⁻ s in Ioo a b, ENNReal.ofReal h * ∫⁻ y in Ioo 0 h, ‖deriv f (s + y * I)‖ₑ ^ 2 :=
          setLIntegral_mono' measurableSet_Ioo h1
      _ = ENNReal.ofReal h * ∫⁻ s in Ioo a b, ∫⁻ y in Ioo 0 h, ‖deriv f (s + y * I)‖ₑ ^ 2 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal h * ENNReal.ofReal (π * R ^ 2) := by gcongr
      _ = _ := (ENNReal.ofReal_mul hh.le).symm
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3

/-- A path from outside a box to its inner half, avoiding the part of the box above the height `δ`, sweeps out
one of the two side strips, below the height `δ`. -/
theorem cross {g : ℝ → ℂ} {U x r δ : ℝ} (hU : 0 ≤ U) (hg : ContinuousOn g (Icc 0 U)) (hr : 0 < r)
    (h0 : r ≤ |(g 0).re - x|) (h1 : |(g U).re - x| ≤ r / 2)
    (hK : ∀ u ∈ Icc 0 U, |(g u).re - x| ≤ r → (g u).im ≤ r → (g u).im < δ) (h1i : (g U).im ≤ r) (hδr : δ ≤ r) :
    ∃ a ∈ Icc 0 U, (∀ u ∈ Icc a U, (g u).im < δ ∧ |(g u).re - x| ≤ r) ∧
      ((∀ s ∈ Icc (x + r / 2) (x + r), ∃ u ∈ Icc a U, (g u).re = s) ∨
       ∀ s ∈ Icc (x - r) (x - r / 2), ∃ u ∈ Icc a U, (g u).re = s) := by
  have hre : ContinuousOn (fun u => (g u).re) (Icc 0 U) := continuous_re.comp_continuousOn hg
  have him : ContinuousOn (fun u => (g u).im) (Icc 0 U) := continuous_im.comp_continuousOn hg
  set S : Set ℝ := {u ∈ Icc 0 U | r ≤ |(g u).re - x| ∨ δ ≤ (g u).im} with hS
  have hSc : IsClosed S := by
    have e : S = (Icc 0 U ∩ (fun u => |(g u).re - x|) ⁻¹' Ici r) ∪ (Icc 0 U ∩ (fun u => (g u).im) ⁻¹' Ici δ) := by
      ext u; simp only [hS, mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_Ici]; tauto
    rw [e]
    exact ((hre.sub continuousOn_const).abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).union
      (him.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have hSne : S.Nonempty := ⟨0, ⟨le_rfl, hU⟩, Or.inl h0⟩
  have hSb : BddAbove S := ⟨U, fun u hu => hu.1.2⟩
  set a := sSup S with ha
  have haS : a ∈ S := hSc.csSup_mem hSne hSb
  have hUS : U ∉ S := by
    rintro ⟨-, h | h⟩
    · linarith
    · linarith [hK U ⟨hU, le_rfl⟩ (h1.trans (by linarith)) h1i]
  have haU : a < U := lt_of_le_of_ne haS.1.2 fun h => hUS (h ▸ haS)
  have hafter : ∀ u ∈ Ioc a U, |(g u).re - x| < r ∧ (g u).im < δ := fun u hu => by
    have h2 : u ∉ S := fun h => absurd (le_csSup hSb h) (not_le.2 hu.1)
    have h3 : u ∈ Icc 0 U := ⟨haS.1.1.trans hu.1.le, hu.2⟩
    simp only [hS, mem_ofPred_eq, not_and, not_or, not_le] at h2
    exact h2 h3
  have hNe : (𝓝[Ioc a U] a).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT haU]; infer_instance
  have hsub : Ioc a U ⊆ Icc 0 U := fun u hu => ⟨haS.1.1.trans hu.1.le, hu.2⟩
  have hlr : |(g a).re - x| ≤ r := by
    refine le_of_tendsto (((hre a haS.1).mono hsub).sub continuousWithinAt_const).abs ?_
    filter_upwards [self_mem_nhdsWithin] with u hu using (hafter u hu).1.le
  have hli : (g a).im ≤ δ := by
    refine le_of_tendsto ((him a haS.1).mono hsub) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu using (hafter u hu).2.le
  have hli' : (g a).im < δ := hK a haS.1 hlr (hli.trans hδr)
  have hreq : |(g a).re - x| = r := le_antisymm hlr (by
    rcases haS.2 with h | h
    · exact h
    · exact absurd hli' (not_lt.2 h))
  refine ⟨a, haS.1, fun u hu => ?_, ?_⟩
  · rcases hu.1.eq_or_lt with h | h
    · rw [← h]; exact ⟨hli', hlr⟩
    · exact ⟨(hafter u ⟨h, hu.2⟩).2, (hafter u ⟨h, hu.2⟩).1.le⟩
  have hc : ContinuousOn (fun u => (g u).re) (Icc a U) := hre.mono (Icc_subset_Icc_left haS.1.1)
  have h1' := abs_le.1 h1
  rcases abs_eq hr.le |>.1 hreq with h | h
  · left
    intro s hs
    obtain ⟨u, hu, hus⟩ := intermediate_value_Icc' haU.le hc
      (show s ∈ Icc (g U).re (g a).re from ⟨by linarith [hs.1, h1'.2], by linarith [hs.2]⟩)
    exact ⟨u, hu, hus⟩
  · right
    intro s hs
    obtain ⟨u, hu, hus⟩ := intermediate_value_Icc haU.le hc
      (show s ∈ Icc (g a).re (g U).re from ⟨by linarith [hs.1], by linarith [hs.2, h1'.1]⟩)
    exact ⟨u, hu, hus⟩

end IGBlueprint.Lib.N18_1Fin
