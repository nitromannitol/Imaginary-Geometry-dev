import Mathlib

/-!
# The distance of two solutions of the centred real Loewner equation

While both solutions stay above `ε`, their distance is at least its starting value times `exp (-2 t / ε ^ 2)`.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.BoundaryPoint.Many

open MeasureTheory Set Filter Topology

/-- The distance of two solutions stays positive, with an explicit bound, while both stay above `ε`. -/
theorem gap_ge {f g V : ℝ → ℝ} {a b t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε)
    (hfc : ContinuousOn f (Icc 0 t)) (hgc : ContinuousOn g (Icc 0 t))
    (hf : ∀ r ∈ Icc 0 t, f r = a - V r + 2 * ∫ s in (0 : ℝ)..r, (f s)⁻¹)
    (hg : ∀ r ∈ Icc 0 t, g r = b - V r + 2 * ∫ s in (0 : ℝ)..r, (g s)⁻¹)
    (hεf : ∀ r ∈ Icc 0 t, ε ≤ f r) (hfg : ∀ r ∈ Icc 0 t, f r ≤ g r) :
    (b - a) * Real.exp (-(2 / ε ^ 2) * t) ≤ g t - f t := by
  have hfpos : ∀ r ∈ Icc 0 t, 0 < f r := fun r hr => hε.trans_le (hεf r hr)
  have hgpos : ∀ r ∈ Icc 0 t, 0 < g r := fun r hr => (hfpos r hr).trans_le (hfg r hr)
  have hfi : ContinuousOn (fun s => (f s)⁻¹) (Icc 0 t) := hfc.inv₀ fun s hs => (hfpos s hs).ne'
  have hgi : ContinuousOn (fun s => (g s)⁻¹) (Icc 0 t) := hgc.inv₀ fun s hs => (hgpos s hs).ne'
  set h : ℝ → ℝ := fun s => (g s)⁻¹ - (f s)⁻¹ with hh
  have hhc : ContinuousOn h (Icc 0 t) := hgi.sub hfi
  have hint : ∀ {c : ℝ → ℝ}, ContinuousOn c (Icc 0 t) → ∀ s ∈ Icc 0 t,
      IntervalIntegrable c volume 0 s := fun hc s hs =>
    (hc.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
  have hG : ∀ s ∈ Icc 0 t, g s - f s = (b - a) + 2 * ∫ u in (0 : ℝ)..s, h u := by
    intro s hs
    have hsplit : ∫ u in (0 : ℝ)..s, h u
        = (∫ u in (0 : ℝ)..s, (g u)⁻¹) - ∫ u in (0 : ℝ)..s, (f u)⁻¹ :=
      intervalIntegral.integral_sub (hint hgi s hs) (hint hfi s hs)
    rw [hf s hs, hg s hs, hsplit]
    ring
  set k : ℝ := 2 / ε ^ 2 with hk
  set F : ℝ → ℝ := fun s => (g s - f s) * Real.exp (k * s) with hF
  have hFc : ContinuousOn F (Icc 0 t) :=
    (hgc.sub hfc).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hmono : MonotoneOn F (Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hFc
      (f' := fun s => 2 * h s * Real.exp (k * s) + (g s - f s) * (Real.exp (k * s) * k)) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      have hsI : s ∈ Icc 0 t := Ioo_subset_Icc_self hs
      have hd : HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, h u) (h s) s :=
        intervalIntegral.integral_hasDerivAt_right (hint hhc s hsI)
          ((hhc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
          (hhc.continuousAt (Icc_mem_nhds hs.1 hs.2))
      have he : HasDerivAt (fun x => Real.exp (k * x)) (Real.exp (k * s) * k) s := by
        simpa using ((hasDerivAt_id s).const_mul k).exp
      have hp := ((hd.const_mul 2).const_add (b - a)).mul he
      have hev : F =ᶠ[𝓝 s]
          fun x => ((b - a) + 2 * ∫ u in (0 : ℝ)..x, h u) * Real.exp (k * x) := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
        simp only [hF]
        rw [hG x (Ioo_subset_Icc_self hx)]
      refine (HasDerivAt.congr_of_eventuallyEq ?_ hev).hasDerivWithinAt
      show HasDerivAt _ (2 * h s * Real.exp (k * s) + (g s - f s) * (Real.exp (k * s) * k)) s
      rw [hG s hsI]
      exact hp
    · intro s hs
      rw [interior_Icc] at hs
      have hsI : s ∈ Icc 0 t := Ioo_subset_Icc_self hs
      have h1 := hfpos s hsI
      have h2 := hgpos s hsI
      have h3 : ε ^ 2 ≤ f s * g s := by
        rw [sq]
        exact mul_le_mul (hεf s hsI) ((hεf s hsI).trans (hfg s hsI)) hε.le h1.le
      have h4 : 2 / (f s * g s) ≤ k := by
        rw [hk]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h3
      have h5 : 2 * h s * Real.exp (k * s) + (g s - f s) * (Real.exp (k * s) * k)
          = Real.exp (k * s) * ((g s - f s) * (k - 2 / (f s * g s))) := by
        have e : h s = -((g s - f s) / (f s * g s)) := by
          show (g s)⁻¹ - (f s)⁻¹ = _
          rw [inv_sub_inv h2.ne' h1.ne', ← neg_div, neg_sub, mul_comm (g s)]
        rw [e]; ring
      show 0 ≤ 2 * h s * Real.exp (k * s) + (g s - f s) * (Real.exp (k * s) * k)
      rw [h5]
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (sub_nonneg.2 (hfg s hsI)) (sub_nonneg.2 h4))
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hm := hmono h0 ⟨ht, le_rfl⟩ ht
  have hF0 : F 0 = b - a := by
    simp only [hF, mul_zero, Real.exp_zero, mul_one]
    rw [hG 0 h0]
    simp
  rw [hF0] at hm
  have := mul_le_mul_of_nonneg_right hm (Real.exp_pos (-k * t)).le
  refine this.trans_eq ?_
  simp only [hF]
  rw [mul_assoc, ← Real.exp_add]
  have : k * t + -k * t = 0 := by ring
  rw [this, Real.exp_zero, mul_one]

end IGBlueprint.Lib.BoundaryPoint.Many
