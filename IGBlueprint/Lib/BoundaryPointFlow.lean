import IGBlueprint.Lib.BoundaryPointStmt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# A fixed boundary point: the deterministic part

For one sample path: `u` and `z` are the distances from the driver to the images of `0⁺` and of the
point `y`. If a point `x ∈ (0, y)` is swallowed while `y` is alive, then at some earlier time `u`
vanishes and `z - u` is at most `(y - x)` times the derivative of the map at `y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open InteractingSLE InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.BoundaryPoint

/-- The logarithm of the difference of the two images, as an integral. -/
theorem log_eq {u z : ℝ → ℝ} {y t d : ℝ} (ht : 0 ≤ t) (hd : 0 < d)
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

/-- The distance to the image of `y` is the positive solution from `y`. -/
theorem pos_of_alive {w z : ℝ → ℝ} {y s : ℝ} (hw : Continuous w) (hs : 0 ≤ s)
    (ha : Alive w y s) (hz : ContinuousOn z (Icc 0 s)) (hz0 : z 0 = y) (hy : 0 < y)
    (heq : ∀ r ∈ Icc 0 s, z r = y - w r + ∫ q in (0 : ℝ)..r, 2 / z q) :
    ∀ r ∈ Icc 0 s, 0 < z r := by
  obtain ⟨X, hX⟩ := ha
  obtain ⟨m, hm, hmX⟩ := hX.exists_pos_le hs
  by_contra hc
  push Not at hc
  obtain ⟨r, hr, hr0⟩ := hc
  set A : Set ℝ := Icc 0 s ∩ z ⁻¹' Iic 0 with hA
  have hAc : IsClosed A := hz.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hAne : A.Nonempty := ⟨r, hr, hr0⟩
  have hAb : BddBelow A := ⟨0, fun a ha => ha.1.1⟩
  set t0 := sInf A with ht0
  have h0 : t0 ∈ A := hAc.csInf_mem hAne hAb
  have ht0pos : 0 < t0 := by
    refine lt_of_le_of_ne h0.1.1 fun h => ?_
    have h1 : z t0 ≤ 0 := h0.2
    rw [← h, hz0] at h1
    exact absurd h1 (not_le.2 hy)
  have hlow : ∀ q ∈ Ico 0 t0, m ≤ z q := by
    intro q hq
    have hqs : q ≤ s := hq.2.le.trans h0.1.2
    have hpos : ∀ p ∈ Icc 0 q, 0 < z p := by
      intro p hp
      by_contra h
      have : p ∈ A := ⟨⟨hp.1, hp.2.trans hqs⟩, not_lt.1 h⟩
      exact absurd (csInf_le hAb this) (not_le.2 (hp.2.trans_lt hq.2))
    have hZ : IsPosSol w y q z :=
      ⟨hz.mono (Icc_subset_Icc_right hqs), fun p hp => ⟨hpos p hp, heq p ⟨hp.1, hp.2.trans hqs⟩⟩⟩
    have := isPosSol_unique hw hZ (hX.mono hqs) hq.1 ⟨hq.1, le_rfl⟩
    rw [this]; exact hmX q ⟨hq.1, hqs⟩
  have hcl : m ≤ z t0 := by
    have hsub : Ico 0 t0 ⊆ Icc 0 s := fun q hq => ⟨hq.1, hq.2.le.trans h0.1.2⟩
    have htc : t0 ∈ closure (Ico 0 t0) := by
      rw [closure_Ico ht0pos.ne]; exact ⟨ht0pos.le, le_rfl⟩
    have : ContinuousWithinAt z (Ico 0 t0) t0 := (hz t0 h0.1).mono hsub
    exact le_of_tendsto_of_tendsto (b := 𝓝[Ico 0 t0] t0) (hb := mem_closure_iff_nhdsWithin_neBot.1 htc)
      tendsto_const_nhds this (eventually_nhdsWithin_of_forall hlow)
  have h1 : z t0 ≤ 0 := h0.2
  linarith

/-- While `x` is alive: `u` is at most the distance `X` of `x`, and `z - X` is at most `y - x` times
the derivative at `y`. -/
theorem compare {w u z X : ℝ → ℝ} {x y t : ℝ} (ht : 0 ≤ t) (hx : 0 < x) (hxy : x < y)
    (hX : IsPosSol w x t X) (huc : ContinuousOn u (Icc 0 t)) (hzc : ContinuousOn z (Icc 0 t))
    (hu0 : ∀ r ∈ Icc 0 t, 0 ≤ u r) (hz0 : ∀ r ∈ Icc 0 t, 0 < z r)
    (hiu : IntervalIntegrable (fun s => (u s)⁻¹) volume 0 t)
    (hue : ∀ r ∈ Icc 0 t, u r = (∫ s in (0 : ℝ)..r, 2 / u s) - w r)
    (hze : ∀ r ∈ Icc 0 t, z r = y - w r + ∫ s in (0 : ℝ)..r, 2 / z s) :
    (∀ r ∈ Icc 0 t, u r ≤ X r) ∧ ∀ r ∈ Icc 0 t, 0 < z r - X r ∧
      z r - X r = (y - x) * Real.exp (-∫ s in (0 : ℝ)..r, 2 / (z s * X s)) ∧
      z r - X r ≤ (y - x) * Real.exp (-∫ s in (0 : ℝ)..r, 2 / z s ^ 2) := by
  have hX0 : ∀ r ∈ Icc 0 t, 0 < X r := fun r hr => (hX.2 r hr).1
  have hsub : ∀ r ∈ Icc 0 t, uIcc 0 r ⊆ Icc 0 t := fun r hr => by
    rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2
  have hcX : ContinuousOn (fun s => 2 / X s) (Icc 0 t) :=
    continuousOn_const.div hX.1 fun r hr => (hX0 r hr).ne'
  have hcz : ContinuousOn (fun s => 2 / z s) (Icc 0 t) :=
    continuousOn_const.div hzc fun r hr => (hz0 r hr).ne'
  have hiX : ∀ r ∈ Icc 0 t, IntervalIntegrable (fun s => 2 / X s) volume 0 r := fun r hr =>
    (hcX.mono (hsub r hr)).intervalIntegrable
  have hiz : ∀ r ∈ Icc 0 t, IntervalIntegrable (fun s => 2 / z s) volume 0 r := fun r hr =>
    (hcz.mono (hsub r hr)).intervalIntegrable
  have hiu' : ∀ r ∈ Icc 0 t, IntervalIntegrable (fun s => 2 / u s) volume 0 r := fun r hr => by
    simp only [div_eq_mul_inv]
    refine (hiu.mono_set ?_).const_mul 2
    rw [uIcc_of_le hr.1, uIcc_of_le ht]; exact Icc_subset_Icc_right hr.2
  -- the image of `0⁺` stays behind
  have huX : ∀ r ∈ Icc 0 t, u r ≤ X r := by
    intro t1 ht1
    by_contra hc
    push Not at hc
    set G : ℝ → ℝ := fun r => X r - u r with hG
    have hGc : ContinuousOn G (Icc 0 t1) :=
      (hX.1.sub huc).mono (Icc_subset_Icc_right ht1.2)
    set A : Set ℝ := Icc 0 t1 ∩ G ⁻¹' Ici 0 with hA
    have hAc : IsClosed A := hGc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have h00 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
    have hG0 : G 0 = x := by
      have a := (hX.2 0 h00).2
      have b := hue 0 h00
      simp only [intervalIntegral.integral_same, add_zero, zero_sub] at a b
      simp only [hG, a, b]; ring
    have hAne : A.Nonempty := ⟨0, ⟨le_rfl, ht1.1⟩, by
      show 0 ≤ G 0
      rw [hG0]; exact hx.le⟩
    have hAb : BddAbove A := ⟨t1, fun a ha => ha.1.2⟩
    set t0 := sSup A with ht0
    have h0 : t0 ∈ A := hAc.csSup_mem hAne hAb
    have h0t : t0 ∈ Icc 0 t := ⟨h0.1.1, h0.1.2.trans ht1.2⟩
    have hdiff : ∀ r ∈ Icc 0 t, G r = x + (∫ s in (0 : ℝ)..r, 2 / X s) -
        ∫ s in (0 : ℝ)..r, 2 / u s := fun r hr => by
      simp only [hG]
      rw [(hX.2 r hr).2, hue r hr]
      ring
    have h1 : G t0 ≤ G t1 := by
      have e1 := intervalIntegral.integral_interval_sub_left (hiX t1 ht1) (hiX t0 h0t)
      have e2 := intervalIntegral.integral_interval_sub_left (hiu' t1 ht1) (hiu' t0 h0t)
      have hi1 : IntervalIntegrable (fun s => 2 / X s) volume t0 t1 :=
        (hiX t0 h0t).symm.trans (hiX t1 ht1)
      have hi2 : IntervalIntegrable (fun s => 2 / u s) volume t0 t1 :=
        (hiu' t0 h0t).symm.trans (hiu' t1 ht1)
      have hle : ∫ s in t0..t1, 2 / u s ≤ ∫ s in t0..t1, 2 / X s := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo h0.1.2 hi2 hi1 fun s hs => ?_
        have hst : s ∈ Icc 0 t := ⟨h0.1.1.trans hs.1.le, hs.2.le.trans ht1.2⟩
        have hsA : s ∉ A := fun h => absurd (le_csSup hAb h) (not_le.2 hs.1)
        have hGs : G s < 0 := lt_of_not_ge fun h => hsA ⟨⟨hst.1, hs.2.le⟩, h⟩
        have : X s ≤ u s := by simp only [hG] at hGs; linarith
        exact div_le_div_of_nonneg_left zero_le_two (hX0 s hst) this
      rw [hdiff t0 h0t, hdiff t1 ht1]
      linarith
    have h2 : 0 ≤ G t0 := h0.2
    have h3 : G t1 < 0 := by simp only [hG]; linarith
    linarith
  refine ⟨huX, ?_⟩
  -- the difference of two solutions solves a linear equation
  set c : ℝ → ℝ := fun s => 2 / (z s * X s) with hcdef
  have hc : ContinuousOn c (Icc 0 t) :=
    continuousOn_const.div (hzc.mul hX.1) fun r hr => (mul_pos (hz0 r hr) (hX0 r hr)).ne'
  have hic : ∀ r ∈ Icc 0 t, IntervalIntegrable c volume 0 r := fun r hr =>
    (hc.mono (hsub r hr)).intervalIntegrable
  set D : ℝ → ℝ := fun r => (y - x) + ∫ s in (0 : ℝ)..r, (2 / z s - 2 / X s) with hDdef
  have hDv : ∀ r ∈ Icc 0 t, D r = z r - X r := fun r hr => by
    simp only [hDdef]
    rw [intervalIntegral.integral_sub (hiz r hr) (hiX r hr), hze r hr, (hX.2 r hr).2]
    ring
  have hDc : ContinuousOn D (Icc 0 t) :=
    (hzc.sub hX.1).congr fun r hr => hDv r hr
  set C : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, c s with hCdef
  have hCc : ContinuousOn C (Icc 0 t) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := c) (a := 0)
      (b := t) (by rw [uIcc_of_le ht]; exact hc.integrableOn_Icc)
    rwa [uIcc_of_le ht] at this
  have hderiv : ∀ (f : ℝ → ℝ), ContinuousOn f (Icc 0 t) → ∀ r ∈ Ico 0 t,
      HasDerivWithinAt (fun r => ∫ s in (0 : ℝ)..r, f s) (f r) (Ici r) r := by
    intro f hf r hr
    have hr' : r ∈ Icc 0 t := Ico_subset_Icc_self hr
    have hmem : Icc 0 t ∈ 𝓝[>] r := by
      refine mem_of_superset (Ioo_mem_nhdsGT hr.2) fun a ha => ?_
      exact ⟨hr.1.trans ha.1.le, ha.2.le⟩
    refine intervalIntegral.integral_hasDerivWithinAt_right
      ((hf.mono (hsub r hr')).intervalIntegrable) ?_ ?_
    · exact ⟨Icc 0 t, hmem, hf.aestronglyMeasurable measurableSet_Icc⟩
    · exact (hf r hr').mono_of_mem_nhdsWithin hmem
  set E : ℝ → ℝ := fun r => D r * Real.exp (C r) with hEdef
  have hEc : ContinuousOn E (Icc 0 t) := hDc.mul (Real.continuous_exp.comp_continuousOn hCc)
  have hEd : ∀ r ∈ Ico 0 t, HasDerivWithinAt E 0 (Ici r) r := by
    intro r hr
    have hr' : r ∈ Icc 0 t := Ico_subset_Icc_self hr
    have h1 : HasDerivWithinAt D (2 / z r - 2 / X r) (Ici r) r :=
      (hderiv _ (hcz.sub hcX) r hr).const_add (y - x)
    have h2 : HasDerivWithinAt C (c r) (Ici r) r := hderiv c hc r hr
    have h3 := h1.mul h2.exp
    have hz' := (hz0 r hr').ne'
    have hX' := (hX0 r hr').ne'
    have h4 : (2 / z r - 2 / X r) * Real.exp (C r) + D r * (Real.exp (C r) * c r) = 0 := by
      rw [hDv r hr']
      simp only [hcdef]
      field_simp
      ring
    rw [h4] at h3
    exact h3
  have hconst := constant_of_has_deriv_right_zero hEc hEd
  intro r hr
  have hE0 : E 0 = y - x := by simp [hEdef, hDdef, hCdef]
  have hDr : D r = (y - x) * Real.exp (-C r) := by
    have := hconst r hr
    rw [hE0] at this
    rw [← this, hEdef]
    simp only
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hpos : 0 < z r - X r := by
    rw [← hDv r hr, hDr]; exact mul_pos (sub_pos.2 hxy) (Real.exp_pos _)
  refine ⟨hpos, by rw [← hDv r hr, hDr], ?_⟩
  rw [← hDv r hr, hDr]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (sub_pos.2 hxy).le
  have hc2 : ContinuousOn (fun s => 2 / z s ^ 2) (Icc 0 t) :=
    continuousOn_const.div (hzc.pow 2) fun r hr => (pow_pos (hz0 r hr) 2).ne'
  refine intervalIntegral.integral_mono_on hr.1 (hc2.mono (hsub r hr)).intervalIntegrable (hic r hr)
    fun s hs => ?_
  have hst : s ∈ Icc 0 t := ⟨hs.1, hs.2.trans hr.2⟩
  have hXz : X s < z s := by
    have h1 : 0 < D s := by
      have := hconst s hst
      rw [hE0] at this
      have h2 : 0 < E s := by rw [this]; exact sub_pos.2 hxy
      exact pos_of_mul_pos_left h2 (Real.exp_pos _).le
    rw [hDv s hst] at h1
    linarith
  have h1 := hz0 s hst
  have h2 := hX0 s hst
  show 2 / z s ^ 2 ≤ 2 / (z s * X s)
  refine div_le_div_of_nonneg_left zero_le_two (mul_pos h1 h2) ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left hXz.le h1.le

end IGBlueprint.Lib.BoundaryPoint
