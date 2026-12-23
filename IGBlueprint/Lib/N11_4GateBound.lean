import IGBlueprint.Lib.N11_4RectChart
import IGBlueprint.Lib.N11_4MiddleRoot

/-!
# Node 11.4: the derivative of a conformal rectangle at its centre from its rails

If `P` maps the rectangle `(-M, M) × (0, 1)` conformally and its two long sides are at distance at
least `l` from each other, then `‖P'(I/2)‖` is at least a constant which depends only on `l` and on a
lower bound of `M`.  No information on the boundary of the image is used.

The proof is the length--area argument.  By the growth theorem the short segment through the centre is
mapped into a disc about `P(I/2)` of radius a multiple of `‖P'(I/2)‖`, while one of the two long sides
stays at distance `l/2` from `P(I/2)`.  So the images of the vertical segments cross an annulus of
large modulus, and the area formula bounds the modulus.

With `N11_4RectChart.exists_rectChart` this gives the uniform bounds of `GateBounds`: they follow
from a ball containing the quadrilaterals and a positive distance between their rails.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

open Set Metric Complex Filter MeasureTheory
open scoped Topology ENNReal

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib.N11_4RectChart
open QuantumZipper.CA.Koebe

/-- The integral of the inverse square of the distance over an annulus. -/
theorem lintegral_annulus_le (z : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ∫⁻ ξ, {ξ : ℂ | ‖ξ - z‖ ∈ Icc r R}.indicator
        (fun ξ => ENNReal.ofReal (‖ξ - z‖⁻¹ ^ 2)) ξ ≤
      ENNReal.ofReal (2 * Real.pi * Real.log (R / r)) := by
  set f : ℂ → ℝ≥0∞ := {ξ : ℂ | ‖ξ‖ ∈ Icc r R}.indicator
    (fun ξ => ENNReal.ofReal (‖ξ‖⁻¹ ^ 2)) with hf
  have h0 : (∫⁻ ξ, {ξ : ℂ | ‖ξ - z‖ ∈ Icc r R}.indicator
      (fun ξ => ENNReal.ofReal (‖ξ - z‖⁻¹ ^ 2)) ξ) = ∫⁻ ξ, f ξ := by
    have h := lintegral_sub_right_eq_self (μ := (volume : Measure ℂ)) f z
    rw [← h]
    rfl
  rw [h0, ← Complex.lintegral_comp_polarCoord_symm f]
  set g : ℝ → ℝ≥0∞ := (Icc r R).indicator fun t => ENNReal.ofReal t⁻¹ with hg
  have he : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • f (Complex.polarCoord.symm p) = g p.1 := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
    by_cases h : p.1 ∈ Icc r R
    · have h' : Complex.polarCoord.symm p ∈ {ξ : ℂ | ‖ξ‖ ∈ Icc r R} := by
        show ‖Complex.polarCoord.symm p‖ ∈ Icc r R
        rw [hn]
        exact h
      rw [hf, hg, indicator_of_mem h', indicator_of_mem h, hn, smul_eq_mul,
        ← ENNReal.ofReal_mul hp1.le]
      congr 1
      field_simp
    · have h' : Complex.polarCoord.symm p ∉ {ξ : ℂ | ‖ξ‖ ∈ Icc r R} := by
        show ‖Complex.polarCoord.symm p‖ ∉ Icc r R
        rw [hn]
        exact h
      rw [hf, hg, indicator_of_notMem h', indicator_of_notMem h, smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet he, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hgm : Measurable g := (measurable_inv.ennreal_ofReal).indicator measurableSet_Icc
  rw [lintegral_prod (fun x : ℝ × ℝ => g x.1) (hgm.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  rw [lintegral_mul_const _ hgm]
  have h1 : (∫⁻ t in Ioi (0 : ℝ), g t) ≤ ENNReal.ofReal (Real.log (R / r)) := by
    refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
    have hR : 0 < R := hr.trans_le hrR
    have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Icc r R) :=
      (continuousOn_inv₀.mono fun t ht => (hr.trans_le ht.1).ne').integrableOn_Icc
    rw [hg, lintegral_indicator measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal hi (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact (inv_pos.2 (hr.trans_le ht.1)).le),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hrR,
      integral_inv_of_pos hr hR]
  refine (mul_le_mul_left h1 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.log_nonneg ((one_le_div hr).2 hrR))]
  congr 1
  ring

/-- Along a vertical segment from a point near `z` to a point far from `z` the integral of
`‖P'‖ / ‖P - z‖` over the annulus part is at least the logarithm of the ratio of the radii. -/
theorem log_le_lintegral_segment {P : ℂ → ℂ} {M x σ r l : ℝ} {z : ℂ}
    (hd : DifferentiableOn ℂ P (openRect M)) (hc : ContinuousOn P (closedRect M))
    (hx : |x| < M) (hσ : |σ| = 1) (hr : 0 < r) (hrl : r < l)
    (h0 : ‖P (x + (1/2 : ℝ) * I) - z‖ ≤ r)
    (h1 : l < ‖P (x + (1/2 + σ * (1/2) : ℝ) * I) - z‖)
    {w : ℂ → ℝ≥0∞} (hw : ∀ ζ ∈ openRect M, ‖P ζ - z‖ ∈ Icc r l →
      w ζ = ENNReal.ofReal (‖deriv P ζ‖ / ‖P ζ - z‖))
    {e : ℝ → ℝ} (he : MeasurePreserving e volume volume) (hem : MeasurableEmbedding e)
    (hev : ∀ t, e t = 1/2 + σ * t) :
    ENNReal.ofReal (Real.log (l / r)) ≤ ∫⁻ y in Ioo (0 : ℝ) 1, w (x + y * I) := by
  set q : ℝ → ℂ := fun t => (x : ℂ) + ((1/2 + σ * t : ℝ) : ℂ) * I with hq
  have hqc : Continuous q := by
    rw [hq]
    fun_prop
  have hy : ∀ t ∈ Icc (0 : ℝ) (1/2), 1/2 + σ * t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    have h : |σ * t| ≤ 1/2 := by
      rw [abs_mul, hσ, one_mul, abs_of_nonneg ht.1]
      exact ht.2
    have := abs_le.1 h
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hyo : ∀ t ∈ Ico (0 : ℝ) (1/2), 1/2 + σ * t ∈ Ioo (0 : ℝ) 1 := by
    intro t ht
    have h : |σ * t| < 1/2 := by
      rw [abs_mul, hσ, one_mul, abs_of_nonneg ht.1]
      exact ht.2
    have := abs_lt.1 h
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hqcl : ∀ t ∈ Icc (0 : ℝ) (1/2), q t ∈ closedRect M := by
    intro t ht
    refine ⟨?_, ?_⟩
    · simpa [hq] using hx.le
    · simpa [hq] using hy t ht
  have hqo : ∀ t ∈ Ico (0 : ℝ) (1/2), q t ∈ openRect M := by
    intro t ht
    refine ⟨?_, ?_⟩
    · simpa [hq] using hx
    · simpa [hq] using hyo t ht
  set h : ℝ → ℝ := fun t => ‖P (q t) - z‖ with hh
  have hhc : ContinuousOn h (Icc 0 (1/2)) :=
    ((hc.comp hqc.continuousOn hqcl).sub continuousOn_const).norm
  have hh0 : h 0 ≤ r := by
    have e0 : q 0 = (x : ℂ) + (1/2 : ℝ) * I := by simp [hq]
    show ‖P (q 0) - z‖ ≤ r
    rw [e0]
    exact h0
  have hh1 : l < h (1/2) := h1
  -- the first time at which the distance `l` is reached
  obtain ⟨t1, ht1, ht1l, ht1f⟩ : ∃ t1 ∈ Icc (0 : ℝ) (1/2), h t1 = l ∧
      ∀ t ∈ Icc (0 : ℝ) t1, h t ≤ l := by
    set S : Set ℝ := Icc (0 : ℝ) (1/2) ∩ h ⁻¹' Ici l with hS
    have hSc : IsClosed S := hhc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hSne : S.Nonempty := ⟨1/2, ⟨by norm_num, le_rfl⟩, hh1.le⟩
    have hSb : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    have hm : sInf S ∈ S := hSc.csInf_mem hSne hSb
    set t1 := sInf S with ht1
    have hbelow : ∀ t ∈ Ico (0 : ℝ) t1, h t < l := by
      intro t ht
      by_contra hcon
      exact absurd (csInf_le hSb ⟨⟨ht.1, ht.2.le.trans hm.1.2⟩, not_lt.1 hcon⟩)
        (not_le.2 ht.2)
    have ht10 : 0 < t1 := by
      rcases hm.1.1.lt_or_eq with h' | h'
      · exact h'
      · have : l ≤ h 0 := by
          rw [h']
          exact hm.2
        linarith
    have hcl : h t1 ≤ l := by
      have hsub : Icc (0 : ℝ) t1 ⊆ Icc 0 (1/2) := Icc_subset_Icc_right hm.1.2
      have hIco : Ico (0 : ℝ) t1 ⊆ Icc 0 t1 ∩ h ⁻¹' Iic l := fun t ht =>
        ⟨Ico_subset_Icc_self ht, (hbelow t ht).le⟩
      have hC : IsClosed (Icc (0 : ℝ) t1 ∩ h ⁻¹' Iic l) :=
        (hhc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have := closure_minimal hIco hC
      rw [closure_Ico ht10.ne] at this
      exact (this ⟨ht10.le, le_rfl⟩).2
    refine ⟨t1, hm.1, le_antisymm hcl hm.2, fun t ht => ?_⟩
    rcases ht.2.lt_or_eq with h' | h'
    · exact (hbelow t ⟨ht.1, h'⟩).le
    · rw [h']
      exact hcl
  -- the last time before it at which the distance is `r`
  obtain ⟨t0, ht0, ht0r, ht0f⟩ : ∃ t0 ∈ Icc (0 : ℝ) t1, h t0 = r ∧
      ∀ t ∈ Icc t0 t1, r ≤ h t := by
    have hsub : Icc (0 : ℝ) t1 ⊆ Icc 0 (1/2) := Icc_subset_Icc_right ht1.2
    set S : Set ℝ := Icc (0 : ℝ) t1 ∩ h ⁻¹' Iic r with hS
    have hSc : IsClosed S := (hhc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hSne : S.Nonempty := ⟨0, ⟨le_rfl, ht1.1⟩, hh0⟩
    have hSb : BddAbove S := ⟨t1, fun t ht => ht.1.2⟩
    have hm : sSup S ∈ S := hSc.csSup_mem hSne hSb
    set t0 := sSup S with ht0
    have habove : ∀ t ∈ Ioc t0 t1, r < h t := by
      intro t ht
      by_contra hcon
      exact absurd (le_csSup hSb ⟨⟨hm.1.1.trans ht.1.le, ht.2⟩, not_lt.1 hcon⟩)
        (not_le.2 ht.1)
    have ht01 : t0 < t1 := by
      rcases hm.1.2.lt_or_eq with h' | h'
      · exact h'
      · have : h t1 ≤ r := by
          rw [← h']
          exact hm.2
        linarith
    have hcl : r ≤ h t0 := by
      have hsub' : Icc t0 t1 ⊆ Icc (0 : ℝ) (1/2) := (Icc_subset_Icc_left hm.1.1).trans hsub
      have hIoc : Ioc t0 t1 ⊆ Icc t0 t1 ∩ h ⁻¹' Ici r := fun t ht =>
        ⟨Ioc_subset_Icc_self ht, (habove t ht).le⟩
      have hC : IsClosed (Icc t0 t1 ∩ h ⁻¹' Ici r) :=
        (hhc.mono hsub').preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have := closure_minimal hIoc hC
      rw [closure_Ioc ht01.ne] at this
      exact (this ⟨le_rfl, ht01.le⟩).2
    refine ⟨t0, hm.1, le_antisymm hm.2 hcl, fun t ht => ?_⟩
    rcases ht.1.lt_or_eq with h' | h'
    · exact (habove t ⟨h', ht.2⟩).le
    · rw [← h']
      exact hcl
  have h01 : t0 ≤ t1 := ht0.2
  have ht1' : t1 < 1/2 := by
    rcases ht1.2.lt_or_eq with h' | h'
    · exact h'
    · rw [h'] at ht1l
      linarith
  have hI : ∀ t ∈ Icc t0 t1, t ∈ Ico (0 : ℝ) (1/2) := fun t ht =>
    ⟨ht0.1.trans ht.1, ht.2.trans_lt ht1'⟩
  have hIr : ∀ t ∈ Icc t0 t1, h t ∈ Icc r l := fun t ht =>
    ⟨ht0f t ht, ht1f t ⟨(hI t ht).1, ht.2⟩⟩
  -- the fundamental theorem of calculus for the logarithm
  set u : ℝ → ℂ := fun t => P (q t) - z with hu
  set u' : ℝ → ℂ := fun t => deriv P (q t) * ((σ : ℂ) * I) with hu'
  have hud : ∀ t ∈ Icc t0 t1, HasDerivAt u (u' t) t := by
    intro t ht
    have h1 : HasDerivAt P (deriv P (q t)) (q t) :=
      (hd.differentiableAt ((Angles.isOpen_openRect M).mem_nhds (hqo t (hI t ht)))).hasDerivAt
    have h2 : HasDerivAt q ((σ : ℂ) * I) t := by
      have h3 : HasDerivAt (fun t : ℝ => 1/2 + σ * t) σ t := by
        simpa using ((hasDerivAt_id t).const_mul σ).const_add (1/2 : ℝ)
      exact (h3.ofReal_comp.mul_const I).const_add (x : ℂ)
    exact (h1.comp t h2).sub_const z
  have hu0 : ∀ t ∈ Icc t0 t1, 0 < ‖u t‖ := fun t ht => hr.trans_le (hIr t ht).1
  set F : ℝ → ℝ := fun t => Real.log (‖u t‖ ^ 2) with hF
  set F' : ℝ → ℝ := fun t => 2 * @inner ℝ ℂ _ (u t) (u' t) / ‖u t‖ ^ 2 with hF'
  have hFd : ∀ t ∈ Icc t0 t1, HasDerivAt F (F' t) t := fun t ht =>
    ((hud t ht).norm_sq).log (pow_ne_zero 2 (hu0 t ht).ne')
  have huc : ContinuousOn u (Icc t0 t1) := fun t ht => (hud t ht).continuousAt.continuousWithinAt
  have hu'c : ContinuousOn u' (Icc t0 t1) := by
    have h1 : ContinuousOn (deriv P) (openRect M) :=
      (hd.deriv (Angles.isOpen_openRect M)).continuousOn
    exact (h1.comp hqc.continuousOn fun t ht => hqo t (hI t ht)).mul continuousOn_const
  have hF'c : ContinuousOn F' (Icc t0 t1) :=
    (continuousOn_const.mul (huc.inner hu'c)).div (huc.norm.pow 2)
      fun t ht => pow_ne_zero 2 (hu0 t ht).ne'
  have hftc : ∫ t in t0..t1, F' t = F t1 - F t0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_)
      (hF'c.intervalIntegrable_of_Icc h01)
    rw [uIcc_of_le h01] at ht
    exact hFd t ht
  set k : ℝ → ℝ := fun t => ‖deriv P (q t)‖ / ‖u t‖ with hk
  have hkc : ContinuousOn k (Icc t0 t1) := by
    have h1 : ContinuousOn (deriv P) (openRect M) :=
      (hd.deriv (Angles.isOpen_openRect M)).continuousOn
    exact ((h1.comp hqc.continuousOn fun t ht => hqo t (hI t ht)).norm).div huc.norm
      fun t ht => (hu0 t ht).ne'
  have hle : ∀ t ∈ Icc t0 t1, F' t ≤ 2 * k t := by
    intro t ht
    have h1 := real_inner_le_norm (u t) (u' t)
    have h2 : ‖u' t‖ = ‖deriv P (q t)‖ := by
      simp [hu', Real.norm_eq_abs, hσ]
    rw [h2] at h1
    have h3 := hu0 t ht
    show 2 * @inner ℝ ℂ _ (u t) (u' t) / ‖u t‖ ^ 2 ≤ 2 * (‖deriv P (q t)‖ / ‖u t‖)
    rw [div_le_iff₀ (pow_pos h3 2)]
    have h4 : 2 * (‖deriv P (q t)‖ / ‖u t‖) * ‖u t‖ ^ 2 = 2 * (‖u t‖ * ‖deriv P (q t)‖) := by
      field_simp
    rw [h4]
    linarith
  have hmain : Real.log (l / r) ≤ ∫ t in t0..t1, k t := by
    have h1 : ∫ t in t0..t1, F' t ≤ ∫ t in t0..t1, 2 * k t :=
      intervalIntegral.integral_mono_on h01 (hF'c.intervalIntegrable_of_Icc h01)
        ((continuousOn_const.mul hkc).intervalIntegrable_of_Icc h01) hle
    rw [hftc, intervalIntegral.integral_const_mul] at h1
    have e1 : F t1 = 2 * Real.log l := by
      show Real.log (h t1 ^ 2) = _
      rw [ht1l, Real.log_pow]
      norm_num
    have e0 : F t0 = 2 * Real.log r := by
      show Real.log (h t0 ^ 2) = _
      rw [ht0r, Real.log_pow]
      norm_num
    rw [Real.log_div (hr.trans hrl).ne' hr.ne']
    linarith
  -- to the integral over the whole segment
  refine (ENNReal.ofReal_le_ofReal hmain).trans ?_
  have hkint : IntegrableOn k (Ioc t0 t1) :=
    hkc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le h01, ofReal_integral_eq_lintegral_ofReal hkint
    (ae_of_all _ fun t => div_nonneg (norm_nonneg _) (norm_nonneg _))]
  set G : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) 1).indicator fun y => w (x + y * I) with hG
  have hstep : ∀ t ∈ Ioc t0 t1, ENNReal.ofReal (k t) = G (e t) := by
    intro t ht
    have ht' := Ioc_subset_Icc_self ht
    have hm : e t ∈ Ioo (0 : ℝ) 1 := by
      rw [hev]
      exact hyo t (hI t ht')
    have hqe : (x : ℂ) + (e t : ℂ) * I = q t := by rw [hev]
    rw [hG, indicator_of_mem hm]
    show _ = w (x + e t * I)
    rw [hqe, hw _ (hqo t (hI t ht')) (hIr t ht')]
  calc ∫⁻ t in Ioc t0 t1, ENNReal.ofReal (k t)
      = ∫⁻ t in Ioc t0 t1, G (e t) := setLIntegral_congr_fun measurableSet_Ioc hstep
    _ ≤ ∫⁻ t, G (e t) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ y, G y := he.lintegral_comp_emb hem G
    _ = ∫⁻ y in Ioo (0 : ℝ) 1, w (x + y * I) := lintegral_indicator measurableSet_Ioo _

/-- The derivative at the centre of a conformal rectangle is bounded below by the distance between
its long sides, up to a constant which depends only on a lower bound of its length. -/
theorem norm_deriv_center_ge {P : ℂ → ℂ} {M m l : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hm4 : m ≤ 1/4)
    (hl : 0 < l) (hd : DifferentiableOn ℂ P (openRect M)) (hc : ContinuousOn P (closedRect M))
    (hinj : InjOn P (openRect M))
    (hfar : ∀ x1 x2 : ℝ, |x1| ≤ m → |x2| ≤ m → l ≤ dist (P x1) (P (x2 + I))) :
    l * Real.exp (-(2 * Real.pi / m)) / 2 ^ koebeDistExp ≤ ‖deriv P (I / 2)‖ := by
  have hO := Angles.isOpen_openRect M
  set c : ℂ := I / 2 with hc0
  set D : ℝ := ‖deriv P c‖ with hD
  set E : ℝ := (2 : ℝ) ^ koebeDistExp with hE
  have hE1 : 1 ≤ E := Real.one_le_rpow (by norm_num) koebeDistExp_pos.le
  have hE0 : 0 < E := by linarith
  have hcm : c ∈ openRect M := by
    refine ⟨?_, ?_⟩
    · simp [hc0]
      linarith
    · simp [hc0]
      norm_num
  have hD0 : 0 < D :=
    norm_pos_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn hO hd hinj hcm)
  set r : ℝ := m / 2 * D * E with hr
  have hr0 : 0 < r := by positivity
  set k : ℝ := 2 * Real.pi / m with hk
  have hk0 : 0 ≤ k := by positivity
  suffices h : l / 2 ≤ r * Real.exp k by
    rw [div_le_iff₀ hE0, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h2 : r * Real.exp k ≤ D * E * Real.exp k / 2 := by
      have : m * (D * E * Real.exp k) ≤ 1 * (D * E * Real.exp k) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have e : r * Real.exp k = m * (D * E * Real.exp k) / 2 := by
        rw [hr]
        ring
      rw [e]
      linarith
    linarith
  rcases le_or_gt (l / 2) r with h | h
  · exact h.trans (le_mul_of_one_le_right hr0.le (Real.one_le_exp hk0))
  set z : ℂ := P c with hz
  -- the image of the central segment
  have hball : ball c m ⊆ openRect M := by
    intro u hu
    have h1 : ‖u - c‖ < m := by rwa [mem_ball, dist_eq_norm] at hu
    have h2 := (abs_re_le_norm (u - c)).trans_lt h1
    have h3 := (abs_im_le_norm (u - c)).trans_lt h1
    have e2 : (u - c).re = u.re := by simp [hc0]
    have e3 : (u - c).im = u.im - 1/2 := by simp [hc0]
    rw [e2] at h2
    rw [e3, abs_lt] at h3
    exact ⟨h2.trans_le hmM, by linarith [h3.1], by linarith [h3.2]⟩
  have hnear : ∀ x : ℝ, |x| ≤ m / 2 → ‖P (x + (1/2 : ℝ) * I) - z‖ ≤ r := by
    intro x hx
    set u : ℂ := (x : ℂ) + (1/2 : ℝ) * I with hu
    have hdist : dist u c = |x| := by
      have e : u - c = (x : ℂ) := by
        rw [hu, hc0]
        push_cast
        ring
      rw [dist_eq_norm, e, Complex.norm_real, Real.norm_eq_abs]
    have hum : u ∈ ball c m := by
      rw [mem_ball, hdist]
      linarith
    have h1 := norm_sub_le_growth_global (hd.mono hball) (hinj.mono hball) hum
    rw [hdist] at h1
    refine h1.trans ?_
    have hq : (1 - |x| / m) ^ (-koebeDistExp) ≤ E := by
      have h2 : |x| / m ≤ 1/2 := by
        rw [div_le_iff₀ hm]
        linarith
      have h3 : (1 - |x| / m) ^ (-koebeDistExp) ≤ (1/2 : ℝ) ^ (-koebeDistExp) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith)
          (by linarith [koebeDistExp_pos])
      have h4 : (1/2 : ℝ) ^ (-koebeDistExp) = E := by
        rw [hE, one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      exact h3.trans_eq h4
    have h5 : 0 ≤ (1 - |x| / m) ^ (-koebeDistExp) := by
      refine Real.rpow_nonneg ?_ _
      have : |x| / m ≤ 1 := by
        rw [div_le_one hm]
        linarith
      linarith
    calc |x| * (D * (1 - |x| / m) ^ (-koebeDistExp)) ≤ m / 2 * (D * E) :=
          mul_le_mul hx (mul_le_mul_of_nonneg_left hq hD0.le) (mul_nonneg hD0.le h5)
            (by positivity)
      _ = r := by
          rw [hr]
          ring
  -- one of the long sides is far
  have hside : ∃ σ : ℝ, |σ| = 1 ∧ ∀ x : ℝ, |x| ≤ m →
      l / 2 ≤ ‖P (x + (1/2 + σ * (1/2) : ℝ) * I) - z‖ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x2, hx2, h2⟩ := hcon 1 (by norm_num)
    obtain ⟨x1, hx1, h1⟩ := hcon (-1) (by norm_num)
    have e1 : (x1 : ℂ) + ((1/2 + (-1) * (1/2) : ℝ) : ℂ) * I = (x1 : ℂ) := by
      norm_num
    have e2 : (x2 : ℂ) + ((1/2 + 1 * (1/2) : ℝ) : ℂ) * I = (x2 : ℂ) + I := by
      norm_num
    rw [e1] at h1
    rw [e2] at h2
    have h3 := hfar x1 x2 hx1 hx2
    have h4 := dist_triangle_right (P x1) (P (x2 + I)) z
    rw [dist_eq_norm (P x1) z, dist_eq_norm (P (x2 + I)) z] at h4
    linarith
  obtain ⟨σ, hσ, hfars⟩ := hside
  -- the annulus is crossed
  have hcross : ∀ l' ∈ Ioo r (l / 2), Real.log (l' / r) ≤ k := by
    intro l' hl'
    have hrl : r < l' := hl'.1
    set T : ℝ := Real.log (l' / r) with hT
    have hT0 : 0 < T := Real.log_pos ((one_lt_div hr0).2 hrl)
    set Q : ℂ → ℂ := (openRect M).piecewise P fun _ => 0 with hQ
    have hQm : Measurable Q :=
      (hd.continuousOn).measurable_piecewise (g := fun _ => (0 : ℂ)) continuousOn_const
        hO.measurableSet
    have hQP : ∀ ζ ∈ openRect M, Q ζ = P ζ := fun ζ hζ => piecewise_eq_of_mem _ _ _ hζ
    set A : Set ℂ := openRect M ∩ {ζ | ‖Q ζ - z‖ ∈ Icc r l'} with hA
    have hAm : MeasurableSet A :=
      hO.measurableSet.inter ((hQm.sub_const z).norm measurableSet_Icc)
    set w : ℂ → ℝ≥0∞ := A.indicator fun ζ => ENNReal.ofReal (‖deriv P ζ‖ / ‖Q ζ - z‖) with hw
    have hwm : Measurable w :=
      (((measurable_deriv P).norm.div (hQm.sub_const z).norm).ennreal_ofReal).indicator hAm
    have hwv : ∀ ζ ∈ openRect M, ‖P ζ - z‖ ∈ Icc r l' →
        w ζ = ENNReal.ofReal (‖deriv P ζ‖ / ‖P ζ - z‖) := by
      intro ζ hζ h
      have hζA : ζ ∈ A := ⟨hζ, by
        show ‖Q ζ - z‖ ∈ Icc r l'
        rw [hQP ζ hζ]
        exact h⟩
      rw [hw, indicator_of_mem hζA, hQP ζ hζ]
    have hseg : ∀ x ∈ Ioo (-(m/2)) (m/2),
        ENNReal.ofReal T ^ 2 ≤ ∫⁻ y in Ioo (0 : ℝ) 1, w (x + y * I) ^ 2 := by
      intro x hx
      have hxa : |x| ≤ m / 2 := abs_le.2 ⟨hx.1.le, hx.2.le⟩
      have hxM : |x| < M := by linarith
      have hfar' : l' < ‖P (x + (1/2 + σ * (1/2) : ℝ) * I) - z‖ :=
        hl'.2.trans_le (hfars x (by linarith))
      have h1 : ENNReal.ofReal T ≤ ∫⁻ y in Ioo (0 : ℝ) 1, w (x + y * I) := by
        rcases (abs_eq (zero_le_one' ℝ)).1 hσ with hs | hs
        · exact log_le_lintegral_segment hd hc hxM hσ hr0 hrl (hnear x hxa) hfar' hwv
            (e := fun t => 1/2 + t) (measurePreserving_add_left volume (1/2 : ℝ))
            (MeasurableEquiv.addLeft (1/2 : ℝ)).measurableEmbedding
            (fun t => by rw [hs, one_mul])
        · exact log_le_lintegral_segment hd hc hxM hσ hr0 hrl (hnear x hxa) hfar' hwv
            (e := fun t => 1/2 - t) (Measure.measurePreserving_sub_left volume (1/2 : ℝ))
            (MeasurableEquiv.subLeft (1/2 : ℝ)).measurableEmbedding
            (fun t => by rw [hs]; ring)
      have h2 := sq_lintegral_le (φ := fun y : ℝ => w (x + y * I)) (s := Ioo (0 : ℝ) 1)
        (hwm.comp (by fun_prop)).aemeasurable
      rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_mul] at h2
      exact (pow_le_pow_left' h1 2).trans h2
    have hlow : ENNReal.ofReal (m * T ^ 2) ≤ ∫⁻ ζ in openRect M, w ζ ^ 2 := by
      have h1 : ENNReal.ofReal (m * T ^ 2) ≤
          ∫⁻ x in Ioo (-(m/2)) (m/2), ∫⁻ y in Ioo (0 : ℝ) 1, w (x + y * I) ^ 2 := by
        have h2 := setLIntegral_mono' (μ := volume) measurableSet_Ioo hseg
        rw [setLIntegral_const, Real.volume_Ioo] at h2
        have e : ENNReal.ofReal (m * T ^ 2) =
            ENNReal.ofReal T ^ 2 * ENNReal.ofReal (m/2 - -(m/2)) := by
          rw [← ENNReal.ofReal_pow hT0.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
        rw [e]
        exact h2
      have hmp := Complex.volume_preserving_equiv_real_prod.symm
      have hpre : measurableEquivRealProd.symm ⁻¹' openRect (m/2) =
          Ioo (-(m/2)) (m/2) ×ˢ Ioo (0 : ℝ) 1 := by
        ext p
        simp [openRect, measurableEquivRealProd_symm_apply, abs_lt]
      have h3 : (∫⁻ ζ in openRect (m/2), w ζ ^ 2) =
          ∫⁻ x in Ioo (-(m/2)) (m/2), ∫⁻ y in Ioo (0 : ℝ) 1, w (x + y * I) ^ 2 := by
        rw [← hmp.setLIntegral_comp_preimage_emb measurableEquivRealProd.symm.measurableEmbedding,
          hpre, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
        · refine lintegral_congr fun x => lintegral_congr fun y => ?_
          have : measurableEquivRealProd.symm (x, y) = (x : ℂ) + y * I := by
            rw [measurableEquivRealProd_symm_apply]
            exact mk_eq_add_mul_I _ _
          rw [this]
        · exact ((hwm.pow_const 2).comp measurableEquivRealProd.symm.measurable).aemeasurable
      refine h1.trans (h3.symm.le.trans (lintegral_mono_set fun ζ hζ => ?_))
      exact ⟨hζ.1.trans_le (by linarith), hζ.2⟩
    have hup : (∫⁻ ζ in openRect M, w ζ ^ 2) ≤ ENNReal.ofReal (2 * Real.pi * T) := by
      set G : ℂ → ℝ≥0∞ := {ξ : ℂ | ‖ξ - z‖ ∈ Icc r l'}.indicator
        (fun ξ => ENNReal.ofReal (‖ξ - z‖⁻¹ ^ 2)) with hG
      have harea := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume)
        (s := openRect M) (f := P) (f' := fun z => (fderiv ℂ P z).restrictScalars ℝ)
        hO.measurableSet
        (fun z hz => ((hd.differentiableAt (hO.mem_nhds hz)).hasFDerivAt.restrictScalars
          ℝ).hasFDerivWithinAt) hinj G
      have he : ∀ ζ ∈ openRect M, w ζ ^ 2 =
          ENNReal.ofReal |((fderiv ℂ P ζ).restrictScalars ℝ).det| * G (P ζ) := by
        intro ζ hζ
        have hdet : ((fderiv ℂ P ζ).restrictScalars ℝ).det = ‖deriv P ζ‖ ^ 2 := by
          rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
            LinearMap.det_restrictScalars]
          have : (fderiv ℂ P ζ : ℂ →ₗ[ℂ] ℂ) = deriv P ζ • LinearMap.id := by
            refine LinearMap.ext_ring ?_
            simp [fderiv_apply_one_eq_deriv]
          rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_self,
            pow_one, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
        rw [hdet, abs_of_nonneg (by positivity)]
        by_cases h : ‖P ζ - z‖ ∈ Icc r l'
        · have h' : P ζ ∈ {ξ : ℂ | ‖ξ - z‖ ∈ Icc r l'} := h
          rw [hwv ζ hζ h, hG, indicator_of_mem h',
            ← ENNReal.ofReal_pow (div_nonneg (norm_nonneg _) (norm_nonneg _)),
            ← ENNReal.ofReal_mul (by positivity), div_pow, inv_pow, div_eq_mul_inv]
        · have h' : P ζ ∉ {ξ : ℂ | ‖ξ - z‖ ∈ Icc r l'} := h
          have hζA : ζ ∉ A := fun hA' => h (by
            have := hA'.2
            rwa [mem_ofPred_eq, hQP ζ hζ] at this)
          rw [hw, indicator_of_notMem hζA, hG, indicator_of_notMem h', mul_zero,
            zero_pow two_ne_zero]
      rw [setLIntegral_congr_fun hO.measurableSet he, ← harea]
      exact (setLIntegral_le_lintegral _ _).trans (lintegral_annulus_le z hr0 hrl.le)
    have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hlow.trans hup)
    rw [hk, le_div_iff₀ hm]
    have h' : (T * m) * T ≤ (2 * Real.pi) * T := by
      have e : (T * m) * T = m * T ^ 2 := by ring
      rw [e]
      exact h
    exact le_of_mul_le_mul_right h' hT0
  refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
  rcases le_or_gt a r with har | har
  · exact har.trans (le_mul_of_one_le_right hr0.le (Real.one_le_exp hk0))
  · have h1 := hcross a ⟨har, ha⟩
    have ha0 : 0 < a := hr0.trans har
    have h2 := (Real.log_le_iff_le_exp (div_pos ha0 hr0)).1 h1
    rw [div_le_iff₀ hr0] at h2
    linarith

end IGBlueprint.Lib.N11_4
