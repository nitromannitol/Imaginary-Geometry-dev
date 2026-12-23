import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Uniqueness on the periodic strip.

A bounded harmonic function on `0 < re < m` with period `2πi` whose limits along
horizontal segments vanish at both edges, except at countably many heights, is zero.
Each Fourier coefficient in the height solves `c'' = n² c` with zero end values. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex InnerProductSpace
open scoped Real ContDiff

namespace IGBlueprint.Lib.N79_2

/-- A function with `f'' = k f`, `k ≥ 0`, and zero end values is nowhere positive. -/
theorem nonpos_of_ode {m k : ℝ} (hk : 0 ≤ k) {f f' : ℝ → ℝ}
    (h1 : ∀ x ∈ Ioo 0 m, HasDerivAt f (f' x) x)
    (h2 : ∀ x ∈ Ioo 0 m, HasDerivAt f' (k * f x) x)
    (hl : Tendsto f (𝓝[>] 0) (𝓝 0)) (hr : Tendsto f (𝓝[<] m) (𝓝 0)) :
    ∀ x ∈ Ioo 0 m, f x ≤ 0 := by
  intro x hx
  have hm : 0 < m := hx.1.trans hx.2
  have key (ε : ℝ) (hε : 0 < ε) : f x + ε * (x * (x - m)) ≤ 0 := by
    set g : ℝ → ℝ := fun t => f t + ε * (t * (t - m)) with hg
    set G : ℝ → ℝ := fun t => if t ∈ Ioo 0 m then g t else 0 with hG
    have hGg : ∀ t ∈ Ioo 0 m, G t = g t := fun t ht => if_pos ht
    have hq : Continuous fun t : ℝ => ε * (t * (t - m)) := by fun_prop
    have hGc : ContinuousOn G (Icc 0 m) := by
      intro t ht
      rcases ht.1.eq_or_lt with h0 | h0
      · subst h0
        have h00 : G 0 = 0 := if_neg (fun h => lt_irrefl _ h.1)
        have hlim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
          have h := hl.add ((hq.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
          simpa using h
        have hIoi : ContinuousWithinAt G (Ioi 0) 0 := by
          rw [ContinuousWithinAt, h00]
          refine hlim.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hm] with s hs using (hGg s hs).symm
        exact (continuousWithinAt_Ioi_iff_Ici.1 hIoi).mono Icc_subset_Ici_self
      rcases ht.2.eq_or_lt with hme | hme
      · subst hme
        have h00 : G t = 0 := if_neg (fun h => lt_irrefl _ h.2)
        have hlim : Tendsto g (𝓝[<] t) (𝓝 0) := by
          have h := hr.add ((hq.tendsto t).mono_left (nhdsWithin_le_nhds (s := Iio t)))
          simpa using h
        have hIio : ContinuousWithinAt G (Iio t) t := by
          rw [ContinuousWithinAt, h00]
          refine hlim.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT hm] with s hs using (hGg s hs).symm
        exact (continuousWithinAt_Iio_iff_Iic.1 hIio).mono Icc_subset_Iic_self
      · have hgc : ContinuousAt g t := (h1 t ⟨h0, hme⟩).continuousAt.add hq.continuousAt
        refine (hgc.congr ?_).continuousWithinAt
        filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo 0 m from ⟨h0, hme⟩)] with s hs
        exact (hGg s hs).symm
    obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hm.le) hGc
    have hxG : G x ≤ G x₀ := hmax (Ioo_subset_Icc_self hx)
    rw [hGg x hx] at hxG
    refine le_trans hxG (le_of_not_gt fun hpos => ?_)
    have hx₀' : x₀ ∈ Ioo 0 m := by
      by_contra h
      rw [hG] at hpos
      simp only [if_neg h, lt_self_iff_false] at hpos
    rw [hGg x₀ hx₀'] at hpos
    have hfpos : 0 < f x₀ := by
      have : ε * (x₀ * (x₀ - m)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hε.le
          (mul_nonpos_of_nonneg_of_nonpos hx₀'.1.le (sub_nonpos.2 hx₀'.2.le))
      simp only [hg] at hpos
      linarith
    have hd (t : ℝ) (ht : t ∈ Ioo 0 m) : HasDerivAt g (f' t + ε * (2 * t - m)) t := by
      have h := (h1 t ht).add (((hasDerivAt_id t).mul ((hasDerivAt_id t).sub_const m)).const_mul ε)
      refine h.congr_deriv ?_
      simp only [id_eq]; ring
    have hlm : IsLocalMax g x₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds hx₀'] with s hs
      have : G s ≤ G x₀ := hmax (Ioo_subset_Icc_self hs)
      rwa [hGg s hs, hGg x₀ hx₀'] at this
    have h0 : f' x₀ + ε * (2 * x₀ - m) = 0 := hlm.hasDerivAt_eq_zero (hd x₀ hx₀')
    have hdd : HasDerivAt (fun t => f' t + ε * (2 * t - m)) (k * f x₀ + ε * 2) x₀ := by
      have h := (h2 x₀ hx₀').add ((((hasDerivAt_id x₀).const_mul 2).sub_const m).const_mul ε)
      exact h.congr_deriv (by ring)
    have hL : 0 < k * f x₀ + ε * 2 := by
      have := mul_nonneg hk hfpos.le
      linarith
    have hslope := hdd.tendsto_slope_zero_right
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < f' (x₀ + s) + ε * (2 * (x₀ + s) - m) := by
      filter_upwards [hslope.eventually_const_lt hL, self_mem_nhdsWithin] with s hs hs0
      rw [h0, sub_zero, smul_eq_mul] at hs
      exact pos_of_mul_pos_right hs (inv_nonneg.2 (mem_Ioi.1 hs0).le)
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    set η := min δ (m - x₀) / 2 with hη
    have hη0 : 0 < η := by
      rw [hη]; exact div_pos (lt_min hδ (sub_pos.2 hx₀'.2)) two_pos
    have hηδ : η < δ := by
      have := min_le_left δ (m - x₀)
      have : 0 < δ := hδ
      rw [hη]; linarith
    have hηm : x₀ + η < m := by
      have := min_le_right δ (m - x₀)
      have := sub_pos.2 hx₀'.2
      rw [hη]; linarith
    have hIcc : ∀ t ∈ Icc x₀ (x₀ + η), t ∈ Ioo 0 m := fun t ht =>
      ⟨hx₀'.1.trans_le ht.1, ht.2.trans_lt hηm⟩
    have hmono : StrictMonoOn g (Icc x₀ (x₀ + η)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun t ht => (hd t (hIcc t ht)).continuousAt.continuousWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hd t (hIcc t (Ioo_subset_Icc_self ht))).deriv]
      have hs : t - x₀ ∈ Ioo 0 δ := ⟨sub_pos.2 ht.1, by linarith [ht.2]⟩
      have := hsub hs
      simpa using this
    have hlt := hmono (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
      (by linarith : x₀ < x₀ + η)
    have hle : G (x₀ + η) ≤ G x₀ :=
      hmax (Ioo_subset_Icc_self (hIcc _ (right_mem_Icc.2 (by linarith))))
    rw [hGg _ (hIcc _ (right_mem_Icc.2 (by linarith))), hGg x₀ hx₀'] at hle
    exact absurd hlt (not_lt.2 hle)
  by_contra h
  push Not at h
  have hq : 0 < x * (m - x) + 1 := by
    have := mul_pos hx.1 (sub_pos.2 hx.2)
    linarith
  have h1' := key (f x / (x * (m - x) + 1)) (div_pos h hq)
  have h2' : f x / (x * (m - x) + 1) * (x * (m - x)) < f x := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hq]
    nlinarith
  nlinarith [h1', h2']

/-- The same for complex values: `c'' = k c` and zero end values give `c = 0`. -/
theorem eq_zero_of_ode {m k : ℝ} (hk : 0 ≤ k) {c c' : ℝ → ℂ}
    (h1 : ∀ x ∈ Ioo 0 m, HasDerivAt c (c' x) x)
    (h2 : ∀ x ∈ Ioo 0 m, HasDerivAt c' ((k : ℂ) * c x) x)
    (hl : Tendsto c (𝓝[>] 0) (𝓝 0)) (hr : Tendsto c (𝓝[<] m) (𝓝 0)) :
    ∀ x ∈ Ioo 0 m, c x = 0 := by
  have aux (L : ℂ →L[ℝ] ℝ) (hL : ∀ z : ℂ, L ((k : ℂ) * z) = k * L z) :
      ∀ x ∈ Ioo 0 m, L (c x) ≤ 0 := by
    refine nonpos_of_ode hk (f := fun x => L (c x)) (f' := fun x => L (c' x))
      (fun x hx => L.hasFDerivAt.comp_hasDerivAt x (h1 x hx)) (fun x hx => ?_) ?_ ?_
    · have h := L.hasFDerivAt.comp_hasDerivAt x (h2 x hx)
      rw [hL] at h
      exact h
    · have h := (L.continuous.tendsto 0).comp hl
      rwa [map_zero] at h
    · have h := (L.continuous.tendsto 0).comp hr
      rwa [map_zero] at h
  intro x hx
  have a1 := aux reCLM (fun z => by simp) x hx
  have a2 := aux (-reCLM) (fun z => by simp) x hx
  have a3 := aux imCLM (fun z => by simp) x hx
  have a4 := aux (-imCLM) (fun z => by simp) x hx
  simp only [ContinuousLinearMap.neg_apply, reCLM_apply, imCLM_apply] at a1 a2 a3 a4
  exact Complex.ext (by rw [zero_re]; linarith) (by rw [zero_im]; linarith)

theorem eq_zero_of_zero_limits {m : ℝ} (hm : 0 < m) {d : ℂ → ℝ}
    (hd : HarmonicOnNhd d {z : ℂ | z.re ∈ Ioo 0 m})
    (hper : ∀ z : ℂ, z.re ∈ Ioo 0 m → d (z + (2 * π : ℝ) * I) = d z)
    {C : ℝ} (hC : ∀ z : ℂ, z.re ∈ Ioo 0 m → |d z| ≤ C) {E : Set ℝ} (hE : E.Countable)
    (hl : ∀ y ∉ E, Tendsto (fun x : ℝ => d (x + y * I)) (𝓝[>] 0) (𝓝 0))
    (hr : ∀ y ∉ E, Tendsto (fun x : ℝ => d (x + y * I)) (𝓝[<] m) (𝓝 0)) :
    ∀ z : ℂ, z.re ∈ Ioo 0 m → d z = 0 := by
  set U : Set ℂ := {z : ℂ | z.re ∈ Ioo 0 m} with hU
  have hUo : IsOpen U := isOpen_Ioo.preimage continuous_re
  have hC2 : ContDiffOn ℝ 2 d U := fun z hz => (hd z hz).1.contDiffWithinAt
  -- first and second partial derivatives
  have hdir {g : ℂ → ℝ} {n : ℕ} (hg : ContDiffOn ℝ (n + 1 : ℕ) g U) (v : ℂ) :
      ContDiffOn ℝ n (fun z => fderiv ℝ g z v) U :=
    (hg.fderiv_of_isOpen hUo (by norm_cast)).clm_apply contDiffOn_const
  set X : ℂ → ℝ := fun z => fderiv ℝ d z 1 with hX
  set Y : ℂ → ℝ := fun z => fderiv ℝ d z I with hY
  set XX : ℂ → ℝ := fun z => fderiv ℝ X z 1 with hXX
  set YY : ℂ → ℝ := fun z => fderiv ℝ Y z I with hYY
  have hX1 : ContDiffOn ℝ (1 : ℕ) X U := hdir (n := 1) hC2 1
  have hY1 : ContDiffOn ℝ (1 : ℕ) Y U := hdir (n := 1) hC2 I
  have hXXc : ContinuousOn XX U := (hdir (n := 0) hX1 1).continuousOn
  have hYYc : ContinuousOn YY U := (hdir (n := 0) hY1 I).continuousOn
  have hsecond {z : ℂ} (hz : z ∈ U) (v : ℂ) :
      fderiv ℝ (fun w => fderiv ℝ d w v) z v = iteratedFDeriv ℝ 2 d z ![v, v] := by
    have h : DifferentiableAt ℝ (fderiv ℝ d) z :=
      ((hC2.fderiv_of_isOpen hUo (m := 1) (by norm_num)).contDiffAt (hUo.mem_nhds hz)
        ).differentiableAt one_ne_zero
    rw [iteratedFDeriv_two_apply, fderiv_clm_apply h (differentiableAt_const v)]
    simp
  have hlap {z : ℂ} (hz : z ∈ U) : XX z + YY z = 0 := by
    have h := (hd z hz).2.eq_of_nhds
    rw [laplacian_eq_iteratedFDeriv_complexPlane] at h
    simp only [hXX, hYY, hX, hY, hsecond hz]
    exact h
  have hper1 (v : ℂ) (g : ℂ → ℝ) (hg : ∀ z ∈ U, g (z + (2 * π : ℝ) * I) = g z) :
      ∀ z ∈ U, fderiv ℝ g (z + (2 * π : ℝ) * I) v = fderiv ℝ g z v := fun z hz => by
    have h : (fun w => g (w + (2 * π : ℝ) * I)) =ᶠ[𝓝 z] g := by
      filter_upwards [hUo.mem_nhds hz] with w hw using hg w hw
    rw [← fderiv_comp_add_right, h.fderiv_eq]
  have hXp : ∀ z ∈ U, X (z + (2 * π : ℝ) * I) = X z := hper1 1 d hper
  have hYp : ∀ z ∈ U, Y (z + (2 * π : ℝ) * I) = Y z := hper1 I d hper
  have hline {x y : ℝ} (hx : x ∈ Ioo 0 m) : (x : ℂ) + y * I ∈ U := by
    show ((x : ℂ) + y * I).re ∈ Ioo 0 m
    simpa using hx
  have hdx {g : ℂ → ℝ} (hg : ContDiffOn ℝ (1 : ℕ) g U) {x y : ℝ} (hx : x ∈ Ioo 0 m) :
      HasDerivAt (fun x : ℝ => g (x + y * I)) (fderiv ℝ g (x + y * I) 1) x := by
    have h := ((hg.contDiffAt (hUo.mem_nhds (hline (y := y) hx))).differentiableAt
      (by norm_num)).hasFDerivAt
    have hi : HasDerivAt (fun x : ℝ => (x : ℂ) + y * I) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ) * I)
    exact h.comp_hasDerivAt x hi
  have hdy {g : ℂ → ℝ} (hg : ContDiffOn ℝ (1 : ℕ) g U) {x y : ℝ} (hx : x ∈ Ioo 0 m) :
      HasDerivAt (fun y : ℝ => g (x + y * I)) (fderiv ℝ g (x + y * I) I) y := by
    have h := ((hg.contDiffAt (hUo.mem_nhds (hline (y := y) hx))).differentiableAt
      (by norm_num)).hasFDerivAt
    have hi : HasDerivAt (fun y : ℝ => (x : ℂ) + y * I) I y := by
      simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x : ℂ)
    exact h.comp_hasDerivAt y hi
  have hcont {g : ℂ → ℝ} (hg : ContinuousOn g U) {x : ℝ} (hx : x ∈ Ioo 0 m) :
      Continuous fun y : ℝ => g (x + y * I) :=
    hg.comp_continuous (by fun_prop) fun y => hline hx
  -- the Fourier coefficients
  have hco : ∀ n : ℤ, ∀ x ∈ Ioo 0 m,
      ∫ y in (0 : ℝ)..2 * π, exp (-(n * y) * I) * (d (x + y * I) : ℂ) = 0 := by
    intro n
    set e : ℝ → ℂ := fun y => exp (-(n * y) * I) with he
    have hec : Continuous e := by rw [he]; fun_prop
    have hen (y : ℝ) : ‖e y‖ = 1 := by
      have : -((n : ℂ) * y) * I = ((-(n * y) : ℝ) : ℂ) * I := by push_cast; ring
      simp only [he, this, norm_exp_ofReal_mul_I]
    have hed (y : ℝ) : HasDerivAt e (e y * (-n * I)) y := by
      have h : HasDerivAt (fun y : ℝ => -((n : ℂ) * y) * I) (-n * I) y := by
        have h := (((hasDerivAt_id y).ofReal_comp.const_mul (n : ℂ)).neg).mul_const I
        simpa using h
      exact h.cexp
    have hep : e (2 * π) = e 0 := by
      have h : -((n : ℂ) * ((2 * π : ℝ) : ℂ)) * I = ((-n : ℤ) : ℂ) * (2 * π * I) := by
        push_cast; ring
      have h0 : -((n : ℂ) * ((0 : ℝ) : ℂ)) * I = 0 := by simp
      simp only [he, h, h0, exp_int_mul_two_pi_mul_I, exp_zero]
    have hD {g : ℂ → ℝ} (hg : ContDiffOn ℝ (1 : ℕ) g U) (x : ℝ) (hx : x ∈ Ioo 0 m) :
        HasDerivAt (fun x : ℝ => ∫ y in (0 : ℝ)..2 * π, e y * (g (x + y * I) : ℂ))
          (∫ y in (0 : ℝ)..2 * π, e y * (fderiv ℝ g (x + y * I) 1 : ℂ)) x := by
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 isOpen_Ioo x hx
      have hK : closedBall x (δ / 2) ⊆ Ioo 0 m :=
        (closedBall_subset_ball (by linarith)).trans hsub
      have hg' : ContinuousOn (fun z => fderiv ℝ g z 1) U := (hdir (n := 0) hg 1).continuousOn
      have hcpt : IsCompact ((fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I) ''
          (closedBall x (δ / 2) ×ˢ uIcc 0 (2 * π))) :=
        ((isCompact_closedBall _ _).prod isCompact_uIcc).image (by fun_prop)
      obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn (hg'.mono (by
        rintro _ ⟨⟨a, b⟩, ⟨ha, -⟩, rfl⟩
        exact hline (hK ha)))
      have hmeas (h : ℂ → ℝ) (hh : ContinuousOn h U) {t : ℝ} (ht : t ∈ Ioo 0 m) :
          Continuous fun y : ℝ => e y * (h (t + y * I) : ℂ) :=
        hec.mul (continuous_ofReal.comp (hcont hh ht))
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun (t y : ℝ) => e y * (g (t + y * I) : ℂ))
        (F' := fun (t y : ℝ) => e y * (fderiv ℝ g (t + y * I) 1 : ℂ))
        (bound := fun _ => B) (Metric.closedBall_mem_nhds x (half_pos hδ)) ?_
        ((hmeas g hg.continuousOn hx).intervalIntegrable _ _)
        (hmeas _ hg' hx).aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
      · filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
        exact (hmeas g hg.continuousOn ht).aestronglyMeasurable
      · refine ae_of_all _ fun y hy t ht => ?_
        rw [norm_mul, hen, one_mul, norm_real]
        exact hB _ ⟨(t, y), ⟨ht, uIoc_subset_uIcc hy⟩, rfl⟩
      · refine ae_of_all _ fun y _ t ht => ?_
        exact ((hdx hg (hK ht)).ofReal_comp).const_mul (e y)
    have hparts (x : ℝ) (hx : x ∈ Ioo 0 m) {g : ℂ → ℝ} (hg : ContDiffOn ℝ (1 : ℕ) g U)
        (hgp : ∀ z ∈ U, g (z + (2 * π : ℝ) * I) = g z) {w : ℝ → ℂ} (hw : Continuous w)
        (hwd : ∀ y, HasDerivAt w (w y * (-n * I)) y) (hwp : w (2 * π) = w 0) :
        ∫ y in (0 : ℝ)..2 * π, w y * (fderiv ℝ g (x + y * I) I : ℂ) =
          (n * I) * ∫ y in (0 : ℝ)..2 * π, w y * (g (x + y * I) : ℂ) := by
      have hg' : ContinuousOn (fun z => fderiv ℝ g z I) U := (hdir (n := 0) hg I).continuousOn
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * π)
        (u := w) (u' := fun y => w y * (-n * I))
        (v := fun y => (g (x + y * I) : ℂ)) (v' := fun y => (fderiv ℝ g (x + y * I) I : ℂ))
        (fun y _ => hwd y) (fun y _ => (hdy hg hx).ofReal_comp)
        ((hw.mul continuous_const).intervalIntegrable _ _)
        ((continuous_ofReal.comp (hcont hg' hx)).intervalIntegrable _ _)
      have hbd : g ((x : ℂ) + ((2 * π : ℝ) : ℂ) * I) = g ((x : ℂ) + ((0 : ℝ) : ℂ) * I) := by
        have h := hgp _ (hline (y := 0) hx)
        simpa using h
      rw [h, hwp, hbd, sub_self, zero_sub, ← intervalIntegral.integral_neg,
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ => by ring
    set c : ℝ → ℂ := fun x => ∫ y in (0 : ℝ)..2 * π, e y * (d (x + y * I) : ℂ) with hc
    set c' : ℝ → ℂ := fun x => ∫ y in (0 : ℝ)..2 * π, e y * (X (x + y * I) : ℂ) with hc'
    have h1 : ∀ x ∈ Ioo 0 m, HasDerivAt c (c' x) x := fun x hx =>
      hD (hC2.of_le (by norm_num)) x hx
    have h2 : ∀ x ∈ Ioo 0 m, HasDerivAt c' ((((n : ℝ) ^ 2 : ℝ) : ℂ) * c x) x := by
      intro x hx
      refine (hD hX1 x hx).congr_deriv ?_
      have hneg : ∫ y in (0 : ℝ)..2 * π, e y * (XX (x + y * I) : ℂ) =
          -∫ y in (0 : ℝ)..2 * π, e y * (YY (x + y * I) : ℂ) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun y _ => ?_
        have : XX (x + y * I) = -YY (x + y * I) :=
          eq_neg_of_add_eq_zero_left (hlap (hline hx))
        simp only [this, ofReal_neg, mul_neg]
      change ∫ y in (0 : ℝ)..2 * π, e y * (XX (x + y * I) : ℂ) = _
      rw [hneg, hparts x hx hY1 hYp hec hed hep,
        hparts x hx (hC2.of_le (by norm_num)) hper hec hed hep]
      rw [show ((((n : ℝ) ^ 2 : ℝ)) : ℂ) = -((n * I) * (n * I)) by
        push_cast; linear_combination ((n : ℂ) ^ 2) * I_mul_I]
      simp only [hc]; ring
    have hend (l : Filter ℝ) [l.IsCountablyGenerated] (hl' : ∀ᶠ x in l, x ∈ Ioo 0 m)
        (h0 : ∀ y ∉ E, Tendsto (fun x : ℝ => d (x + y * I)) l (𝓝 0)) : Tendsto c l (𝓝 0) := by
      have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (μ := volume) (a := 0) (b := 2 * π) (l := l)
        (F := fun x y => e y * (d (x + y * I) : ℂ)) (f := fun _ => (0 : ℂ)) (fun _ => C)
        (by
          filter_upwards [hl'] with x hx
          exact (hec.mul (continuous_ofReal.comp
            (hcont hC2.continuousOn hx))).aestronglyMeasurable)
        (by
          filter_upwards [hl'] with x hx
          refine ae_of_all _ fun y _ => ?_
          rw [norm_mul, hen, one_mul, norm_real]
          exact hC _ (hline hx))
        intervalIntegrable_const
        (by
          filter_upwards [hE.ae_notMem volume] with y hy _
          have h := ((continuous_ofReal.tendsto 0).comp (h0 y hy)).const_mul (e y)
          simpa [Function.comp_def] using h)
      simpa [hc] using h
    exact fun x hx => eq_zero_of_ode (sq_nonneg _) h1 h2
      (hend _ (Ioo_mem_nhdsGT hm) hl) (hend _ (Ioo_mem_nhdsLT hm) hr) x hx
  -- all coefficients vanish
  intro z hz
  set x := z.re with hx
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hfp : Function.Periodic (fun y : ℝ => (d (x + y * I) : ℂ)) (2 * π) := fun y => by
    show (d (x + ((y + 2 * π : ℝ) : ℂ) * I) : ℂ) = d (x + y * I)
    rw [show (x : ℂ) + ((y + 2 * π : ℝ) : ℂ) * I = x + y * I + (2 * π : ℝ) * I by
      push_cast; ring, hper _ (hline hz)]
  have hfc : Continuous hfp.lift :=
    continuous_coinduced_dom.2 (continuous_ofReal.comp (hcont hC2.continuousOn hz))
  set f : C(AddCircle (2 * π), ℂ) := ⟨hfp.lift, hfc⟩ with hf
  have hcoef : fourierCoeff f = 0 := by
    funext n
    rw [fourierCoeff_eq_intervalIntegral f n 0, zero_add, Pi.zero_apply]
    have h : ∫ y in (0 : ℝ)..2 * π, fourier (-n) (y : AddCircle (2 * π)) • f y = 0 := by
      refine (intervalIntegral.integral_congr fun y _ => ?_).trans (hco n x hz)
      have h1 : fourier (-n) (y : AddCircle (2 * π)) = exp (-(n * y) * I) := by
        rw [fourier_coe_apply]
        congr 1
        have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
        push_cast; field_simp
      have h2 : f (y : AddCircle (2 * π)) = (d (x + y * I) : ℂ) := hfp.lift_coe y
      simp only [h1, h2, smul_eq_mul]
    rw [h, smul_zero]
  have hsum := has_pointwise_sum_fourier_series_of_summable (f := f)
    (by rw [hcoef]; exact summable_zero) (z.im : AddCircle (2 * π))
  rw [hcoef] at hsum
  simp only [Pi.zero_apply, zero_smul] at hsum
  have h0 : f (z.im : AddCircle (2 * π)) = 0 := hsum.unique hasSum_zero
  have h1 : f (z.im : AddCircle (2 * π)) = (d (x + z.im * I) : ℂ) := hfp.lift_coe z.im
  rw [h1, hx, re_add_im] at h0
  exact_mod_cast h0

#print axioms eq_zero_of_zero_limits

end IGBlueprint.Lib.N79_2
