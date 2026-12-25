import IGBlueprint.Lib.P17ManyCompare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The logarithm of the difference of two images

Two solutions of the centred real Loewner equation, the upper one positive. They stay strictly ordered, and the logarithm of
their difference is an integral of the product of the inverses.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.BoundaryPoint.Many

/-- The logarithm of the difference of the two images, as an integral. -/
theorem manyLog_eq {u z : ℝ → ℝ} {y t d : ℝ} (ht : 0 ≤ t) (hd : 0 < d)
    (hiu : IntervalIntegrable (fun s => (u s)⁻¹) volume 0 t)
    (hiz : IntervalIntegrable (fun s => (z s)⁻¹) volume 0 t)
    (hD : ∀ r ∈ Icc 0 t, z r - u r = y + 2 * (∫ s in (0 : ℝ)..r, (z s)⁻¹) -
      2 * ∫ s in (0 : ℝ)..r, (u s)⁻¹)
    (hDd : ∀ r ∈ Icc 0 t, d ≤ z r - u r) (hy : z 0 - u 0 = y)
    (hne : ∀ᵐ s, s ∈ Ioc 0 t → u s ≠ 0 ∧ z s ≠ 0) :
    Real.log (z t - u t) =
      Real.log y - 2 * ∫ s in (0 : ℝ)..t, (z s)⁻¹ * (u s)⁻¹ := by
  set g : ℝ → ℝ := fun s => 2 * (z s)⁻¹ - 2 * (u s)⁻¹ with hg
  have hig : IntervalIntegrable g volume 0 t := (hiz.const_mul 2).sub (hiu.const_mul 2)
  set D : ℝ → ℝ := fun r => y + ∫ s in (0 : ℝ)..r, g s with hDdef
  have hsub : ∀ r ∈ Icc 0 t, uIcc 0 r ⊆ uIcc 0 t := fun r hr => by
    rw [uIcc_of_le hr.1, uIcc_of_le ht]; exact Icc_subset_Icc_right hr.2
  have hDv : ∀ r ∈ Icc 0 t, D r = z r - u r := fun r hr => by
    rw [hD r hr, hDdef]
    simp only [hg]
    rw [intervalIntegral.integral_sub ((hiz.mono_set (hsub r hr)).const_mul 2)
      ((hiu.mono_set (hsub r hr)).const_mul 2), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  have hDac : AbsolutelyContinuousOnInterval D 0 t := by
    have h1 := hig.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
    have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => y) 0 t :=
      (LipschitzWith.const y).lipschitzOnWith.absolutelyContinuousOnInterval
    exact h2.fun_add h1
  have hlog : LipschitzOnWith (Real.toNNReal d⁻¹) Real.log (Ici d) := by
    refine (convex_Ici d).lipschitzOnWith_of_nnnorm_deriv_le (fun v hv => ?_) fun v hv => ?_
    · exact Real.differentiableAt_log (hd.trans_le hv).ne'
    · rw [Real.deriv_log, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (inv_nonneg.2 hd.le),
        Real.norm_of_nonneg (inv_nonneg.2 (hd.le.trans hv))]
      exact inv_anti₀ hd hv
  have hmaps : MapsTo D (uIcc 0 t) (Ici d) := fun r hr => by
    rw [uIcc_of_le ht] at hr
    rw [mem_Ici, hDv r hr]; exact hDd r hr
  have hac : AbsolutelyContinuousOnInterval (Real.log ∘ D) 0 t :=
    hlog.comp_absolutelyContinuousOnInterval hmaps hDac
  have key := hac.integral_deriv_eq_sub
  have hD0 : D 0 = y := by simp [hDdef]
  have hae : ∀ᵐ s, s ∈ uIoc 0 t → deriv (Real.log ∘ D) s = -2 * ((z s)⁻¹ * (u s)⁻¹) := by
    have hdg := hig.ae_hasDerivAt_integral
    have hnt : ∀ᵐ s : ℝ, s ≠ t := by
      rw [ae_iff]
      simp
    filter_upwards [hdg, hne, hnt] with s hs hns hst hsI
    rw [uIoc_of_le ht] at hsI
    have hsI' : s ∈ Icc 0 t := Ioc_subset_Icc_self hsI
    have hDs : HasDerivAt D (g s) s := by
      have := hs (by rw [uIcc_of_le ht]; exact hsI') 0 left_mem_uIcc
      exact this.const_add y
    have hDpos : 0 < D s := by rw [hDv s hsI']; exact hd.trans_le (hDd s hsI')
    have hd' : HasDerivAt (Real.log ∘ D) (g s / D s) s := hDs.log hDpos.ne'
    rw [hd'.deriv, hDv s hsI']
    obtain ⟨h1, h2⟩ := hns hsI
    have h3 : z s - u s ≠ 0 := (hd.trans_le (hDd s hsI')).ne'
    simp only [hg]
    field_simp
    ring
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul] at key
  simp only [Function.comp_apply, hD0, hDv t ⟨ht, le_rfl⟩] at key
  linarith

/-- Two ordered solutions, the upper one positive, do not meet. -/
theorem manyLog_lt {V f g : ℝ → ℝ} {a b t : ℝ}
    (hfc : ContinuousOn f (Icc 0 t)) (hgc : ContinuousOn g (Icc 0 t))
    (hif : IntervalIntegrable (fun r => (f r)⁻¹) volume 0 t)
    (hig : IntervalIntegrable (fun r => (g r)⁻¹) volume 0 t)
    (hf : ∀ r ∈ Icc 0 t, f r = a - V r + 2 * ∫ s in (0 : ℝ)..r, (f s)⁻¹)
    (hg : ∀ r ∈ Icc 0 t, g r = b - V r + 2 * ∫ s in (0 : ℝ)..r, (g s)⁻¹)
    (hab : a < b) (hg0 : ∀ r ∈ Icc 0 t, 0 < g r) (hle : ∀ r ∈ Icc 0 t, f r ≤ g r) :
    ∀ r ∈ Icc 0 t, f r < g r := by
  intro r1 hr1
  by_contra hc
  push Not at hc
  have ht : 0 ≤ t := hr1.1.trans hr1.2
  have h00 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  set S : Set ℝ := Icc 0 t ∩ (fun r => g r - f r) ⁻¹' Iic 0 with hS
  have hScl : IsClosed S := (hgc.sub hfc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSb : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  have hSne : S.Nonempty := ⟨r1, hr1, sub_nonpos.2 hc⟩
  set r := sInf S with hr
  have hrS : r ∈ S := hScl.csInf_mem hSne hSb
  have hrt : r ∈ Icc 0 t := hrS.1
  have hgf : g r - f r ≤ 0 := hrS.2
  have hbefore : ∀ s ∈ Ico 0 r, 0 < g s - f s := by
    intro s hs
    by_contra h
    exact absurd (csInf_le hSb (show s ∈ S from ⟨⟨hs.1, hs.2.le.trans hrt.2⟩, not_lt.1 h⟩)) (not_le.2 hs.2)
  have hr0 : 0 < r := by
    refine lt_of_le_of_ne hrt.1 fun h => ?_
    rw [← h, hf 0 h00, hg 0 h00] at hgf
    simp only [intervalIntegral.integral_same, mul_zero, add_zero] at hgf
    linarith
  set m := g r with hm
  have hm0 : 0 < m := hg0 r hrt
  have hfm : m / 2 < f r := by linarith
  have hgm : m / 2 < g r := by linarith
  have hev := ((hfc r hrt).eventually (eventually_gt_nhds hfm)).and
    ((hgc r hrt).eventually (eventually_gt_nhds hgm))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set q := max (max 0 (r - δ / 2)) (r - m ^ 2 / 32) with hq
  have hq0 : 0 ≤ q := (le_max_left _ _).trans (le_max_left _ _)
  have hqr : q < r := max_lt (max_lt hr0 (by linarith)) (by linarith [pow_pos hm0 2])
  have hqδ : r - δ / 2 ≤ q := (le_max_right _ _).trans (le_max_left _ _)
  have hqm : r - m ^ 2 / 32 ≤ q := le_max_right _ _
  have hsub : Icc q r ⊆ Icc 0 t := Icc_subset_Icc hq0 hrt.2
  have hnear : ∀ s ∈ Icc q r, m / 2 < f s ∧ m / 2 < g s := by
    intro s hs
    refine hball ⟨?_, hsub hs⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hqr.le) ((hgc.sub hfc).mono hsub)
  have hmax' : ∀ s ∈ Icc q r, g s - f s ≤ g p - f p := fun s hs => hmax hs
  have hGp : 0 < g p - f p := (hbefore q ⟨hq0, hqr⟩).trans_le (hmax' q ⟨le_rfl, hqr.le⟩)
  have hpt : p ∈ Icc 0 t := hsub hp
  have hsubI : ∀ c ∈ Icc 0 t, ∀ d ∈ Icc 0 t, uIcc c d ⊆ uIcc 0 t := fun c hc d hd => by
    rw [uIcc_of_le ht]; exact uIcc_subset_Icc hc hd
  have ef := intervalIntegral.integral_interval_sub_left (hif.mono_set (hsubI 0 h00 r hrt))
    (hif.mono_set (hsubI 0 h00 p hpt))
  have eg := intervalIntegral.integral_interval_sub_left (hig.mono_set (hsubI 0 h00 r hrt))
    (hig.mono_set (hsubI 0 h00 p hpt))
  have hifp := hif.mono_set (hsubI p hpt r hrt)
  have higp := hig.mono_set (hsubI p hpt r hrt)
  have hint : (∫ s in p..r, (f s)⁻¹) - ∫ s in p..r, (g s)⁻¹ ≤ (r - p) * ((g p - f p) * (4 / m ^ 2)) := by
    rw [← intervalIntegral.integral_sub hifp higp, ← smul_eq_mul, ← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_on hp.2 (hifp.sub higp) intervalIntegrable_const fun s hs => ?_
    have hsq : s ∈ Icc q r := ⟨hp.1.trans hs.1, hs.2⟩
    obtain ⟨h1, h2⟩ := hnear s hsq
    have h3 : 0 < f s := (half_pos hm0).trans h1
    have h4 : 0 < g s := (half_pos hm0).trans h2
    have h5 : (f s)⁻¹ - (g s)⁻¹ = (g s - f s) * (f s * g s)⁻¹ := by
      field_simp
    have h6 : (f s * g s)⁻¹ ≤ 4 / m ^ 2 := by
      have e : 4 / m ^ 2 = (m / 2 * (m / 2))⁻¹ := by
        field_simp
        ring
      rw [e]
      exact inv_anti₀ (by positivity) (mul_le_mul h1.le h2.le (by positivity) h3.le)
    rw [h5]
    exact mul_le_mul (hmax' s hsq) h6 (by positivity) hGp.le
  have hsmall : (r - p) * ((g p - f p) * (4 / m ^ 2)) ≤ (g p - f p) / 8 := by
    have h1 : r - p ≤ m ^ 2 / 32 := by linarith [hp.1]
    calc (r - p) * ((g p - f p) * (4 / m ^ 2)) ≤ m ^ 2 / 32 * ((g p - f p) * (4 / m ^ 2)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (g p - f p) / 8 := by
          field_simp
          ring
  have e1 := hf r hrt
  have e2 := hg r hrt
  have e3 := hf p hpt
  have e4 := hg p hpt
  linarith

/-- The logarithm of the difference of two solutions, the upper one positive. -/
theorem manyLog_gap {V f g : ℝ → ℝ} {a b t : ℝ} (ht : 0 ≤ t)
    (hfc : ContinuousOn f (Icc 0 t)) (hgc : ContinuousOn g (Icc 0 t))
    (hif : IntervalIntegrable (fun r => (f r)⁻¹) volume 0 t)
    (hf : ∀ r ∈ Icc 0 t, f r = a - V r + 2 * ∫ s in (0 : ℝ)..r, (f s)⁻¹)
    (hg : ∀ r ∈ Icc 0 t, g r = b - V r + 2 * ∫ s in (0 : ℝ)..r, (g s)⁻¹)
    (hab : a < b) (hg0 : ∀ r ∈ Icc 0 t, 0 < g r) (hne : ∀ᵐ s ∂volume, s ∈ Ioc 0 t → f s ≠ 0) :
    f t < g t ∧ 2 * ∫ s in (0 : ℝ)..t, (g s)⁻¹ * (f s)⁻¹ = Real.log (b - a) - Real.log (g t - f t) := by
  have hig : IntervalIntegrable (fun r => (g r)⁻¹) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact hgc.inv₀ fun r hr => (hg0 r hr).ne'
  have hgne : ∀ s ∈ Ioc 0 t, g s ≠ 0 := fun s hs => (hg0 s (Ioc_subset_Icc_self hs)).ne'
  have hle := loewner_le hfc hgc hif hig hf hg hab.le (fun r hr => (hg0 r hr).le) (ae_of_all _ hgne)
  have hlt := manyLog_lt hfc hgc hif hig hf hg hab hg0 hle
  have h00 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  obtain ⟨p, hp, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ht) (hgc.sub hfc)
  have h1 := manyLog_eq (u := f) (z := g) (y := b - a) ht (sub_pos.2 (hlt p hp)) hif hig
    (fun r hr => by rw [hf r hr, hg r hr]; ring) (fun r hr => hmin hr)
    (by rw [hf 0 h00, hg 0 h00]; simp) (by
      filter_upwards [hne] with s hs hst
      exact ⟨hs hst, hgne s hst⟩)
  exact ⟨hlt t ⟨ht, le_rfl⟩, by linarith⟩

/-- The logarithm of a number between two positive bounds. -/
theorem manyLog_abs {l g u : ℝ} (hl : 0 < l) (h1 : l ≤ g) (h2 : g ≤ u) :
    |Real.log g| ≤ |Real.log l| + |Real.log u| := by
  have h3 := Real.log_le_log hl h1
  have h4 := Real.log_le_log (hl.trans_le h1) h2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log l), abs_nonneg (Real.log u)]
  · linarith [le_abs_self (Real.log u), abs_nonneg (Real.log l)]

end IGBlueprint.Lib.BoundaryPoint.Many
