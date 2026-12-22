import IGBlueprint.Lib.N43_2FinDefs
import IGBlueprint.Lib.N27_1FinFlat
import IGBlueprint.Lib.N17_2Rev

/-!
# Node 43.3, first landing: the branch of a chart which is flat at the landing point

`turn_of_flat`: a chart of a part of the half-plane which is real near the pole and sends the pole to a real point has at the pole
an argument of the derivative which is a whole number of turns. `turn_of_aimed`: the charts of the repaired 25.6.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib

theorem exch_pt {w : ℂ} (hw : w ≠ 0) : exchange (pt w) = pt (-w⁻¹) := by
  show dilation (-1) (invert (pt w)) = _
  have h1 : invert (pt w) = pt w⁻¹ := ite_eq_right hw
  rw [h1]
  show pt (((-1 : ℝ) : ℂ) * w⁻¹) = _
  simp

theorem inv_mem_H {w : ℂ} (hw : w ∈ IGBlueprint.H) : -w⁻¹ ∈ IGBlueprint.H := by
  have h1 : 0 < w.im := hw
  have h0 : w ≠ 0 := fun h => by rw [h] at h1; simp at h1
  show 0 < (-w⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos h1 (Complex.normSq_pos.2 h0)

theorem ne_zero_H {w : ℂ} (hw : w ∈ IGBlueprint.H) : w ≠ 0 := fun h => by
  have h1 : 0 < w.im := hw
  rw [h] at h1; simp at h1

/-- The chart near the pole, in the coordinate `-1/z`, extends to a flat map. -/
theorem flat_at_pole {F : SphereMap} {A : Region} {p : Sph} {x : ℝ} (hF : ChordChart F A p (realPt x)) (hA : A ⊆ half)
    (hr : ∀ᶠ u in 𝓝 (0 : ℝ), ∃ v : ℝ, F (exchange (realPt u)) = realPt v) :
    ∃ r > 0, ∃ G : ℂ → ℂ, N27_1Fin.FlatAt G 0 r ∧ ∀ w ∈ IGBlueprint.H ∩ ball (0 : ℂ) r, G w = localCoord F (-w⁻¹) := by
  obtain ⟨⟨⟨-, -, hbij, -, hdiff⟩, hcont⟩, -, -⟩ := hF
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.1 hr
  have hval : ∀ z ∈ IGBlueprint.H, localCoord F z ∈ IGBlueprint.H ∧ F (pt z) = pt (localCoord F z) := fun z hz => by
    obtain ⟨u, hu, he⟩ := hA (hbij.mapsTo ⟨z, hz, rfl⟩)
    have h1 : localCoord F z = u := by show value (F (pt z)) = u; rw [← he]; rfl
    rw [h1]; exact ⟨hu, he.symm⟩
  set φ : ℂ → ℂ := fun w => localCoord F (-w⁻¹) with hφ
  have hd : DifferentiableOn ℂ φ (IGBlueprint.H ∩ ball ((0 : ℝ) : ℂ) r) := fun w hw => by
    have h1 := inv_mem_H hw.1
    have h2 : DifferentiableAt ℂ (localCoord F) (-w⁻¹) := hdiff _ ⟨_, h1, rfl⟩ (by rw [(hval _ h1).2]; exact OnePoint.coe_ne_infty _)
    exact (h2.comp w (differentiableAt_inv (ne_zero_H hw.1)).neg).differentiableWithinAt
  have hi : InjOn φ (IGBlueprint.H ∩ ball ((0 : ℝ) : ℂ) r) := fun w hw w' hw' he => by
    have h1 := inv_mem_H hw.1
    have h2 := inv_mem_H hw'.1
    have h3 : F (pt (-w⁻¹)) = F (pt (-w'⁻¹)) := by rw [(hval _ h1).2, (hval _ h2).2]; exact congrArg pt he
    have h4 := OnePoint.coe_injective (hbij.injOn ⟨_, h1, rfl⟩ ⟨_, h2, rfl⟩ h3)
    exact inv_injective (neg_injective h4)
  have hm : MapsTo φ (IGBlueprint.H ∩ ball ((0 : ℝ) : ℂ) r) IGBlueprint.H := fun w hw => (hval _ (inv_mem_H hw.1)).1
  have him : ∀ t : ℝ, (t : ℂ) ∈ ball ((0 : ℝ) : ℂ) r →
      Tendsto (fun z => (φ z).im) (𝓝[ball ((0 : ℝ) : ℂ) r ∩ IGBlueprint.H] (t : ℂ)) (𝓝 0) := fun t ht => by
    have h0 : dist t 0 < r := by
      rw [mem_ball, Complex.dist_of_im_eq (by simp)] at ht; simpa using ht
    obtain ⟨v, hv⟩ := hr h0
    have h1 : ContinuousWithinAt F (closure half) (exchange (realPt t)) := by
      refine hcont _ ?_
      exact N17_2Raw.mapsTo_exchange (frontier_subset_closure (N17_2Far.pt_real_mem t))
    have h2 : Tendsto (fun z : ℂ => exchange (pt z)) (𝓝[ball ((0 : ℝ) : ℂ) r ∩ IGBlueprint.H] (t : ℂ))
        (𝓝[closure half] (exchange (realPt t))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((N17_2Rev.continuous_exchange.comp OnePoint.continuous_coe).tendsto (t : ℂ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        rw [exch_pt (ne_zero_H hz.2)]
        exact subset_closure ⟨_, inv_mem_H hz.2, rfl⟩
    have h3 := h1.tendsto.comp h2
    rw [hv] at h3
    have h4 : Tendsto (fun z => pt (φ z)) (𝓝[ball ((0 : ℝ) : ℂ) r ∩ IGBlueprint.H] (t : ℂ)) (𝓝 (pt (v : ℂ))) := by
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      show F (exchange (pt z)) = _
      rw [exch_pt (ne_zero_H hz.2), (hval _ (inv_mem_H hz.2)).2]
    have h5 : Tendsto φ (𝓝[ball ((0 : ℝ) : ℂ) r ∩ IGBlueprint.H] (t : ℂ)) (𝓝 (v : ℂ)) :=
      (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.tendsto_nhds_iff.2 h4
    have h6 := (Complex.continuous_im.tendsto _).comp h5
    rw [Complex.ofReal_im] at h6
    exact h6
  obtain ⟨G, hG, he⟩ := N27_1Fin.exists_flat_ext hr0 hd hi hm him
  rw [Complex.ofReal_zero] at he
  exact ⟨r, hr0, G, hG, he⟩

/-- **The branch at the pole.** -/
theorem turn_of_flat {F : SphereMap} {A : Region} {p : Sph} {x : ℝ} (hF : ChordChart F A p (realPt x)) (hA : A ⊆ half)
    (hr : ∀ᶠ u in 𝓝 (0 : ℝ), ∃ v : ℝ, F (exchange (realPt u)) = realPt v) {α : ℂ → ℝ} (hα : Lift IGBlueprint.H (localCoord F) α)
    {a : ℝ} (ha : Tendsto (fun t : ℝ => α (t + Complex.I)) atTop (𝓝 a)) : ∃ n : ℤ, a = n * fullTurn := by
  obtain ⟨r, hr0, G, hG, he⟩ := flat_at_pole hF hA hr
  have hz : ∀ t : ℝ, (t : ℂ) + Complex.I ∈ IGBlueprint.H := fun t => by
    show 0 < ((t : ℂ) + Complex.I).im
    simp
  -- the coordinate tends to zero
  have hw : Tendsto (fun t : ℝ => -((t : ℂ) + Complex.I)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (t : ℂ) + Complex.I) atTop (Bornology.cobounded ℂ) := by
      refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono (fun t => ?_) tendsto_id)
      have := Complex.abs_re_le_norm ((t : ℂ) + Complex.I)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero] at this
      exact (le_abs_self t).trans this
    have := (tendsto_inv₀_cobounded.comp h1).neg
    rwa [neg_zero] at this
  have hball : ball (((0 : ℝ) : ℂ)) r = ball (0 : ℂ) r := by rw [Complex.ofReal_zero]
  have h00 : (0 : ℂ) ∈ ball (((0 : ℝ) : ℂ)) r := by rw [hball]; exact mem_ball_self hr0
  have hG' : Tendsto (fun t : ℝ => deriv G (-((t : ℂ) + Complex.I)⁻¹)) atTop (𝓝 (deriv G 0)) :=
    ((hG.diff.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds h00)).tendsto.comp hw
  have hpos := hG.pos 0 (by simpa using hr0)
  rw [Complex.ofReal_zero] at hpos
  have hG0 : deriv G 0 = ((deriv G 0).re : ℂ) := Complex.ext rfl (by simpa using hpos.1)
  -- the derivative of the chart
  have hder : ∀ᶠ t : ℝ in atTop, deriv (localCoord F) ((t : ℂ) + Complex.I) =
      deriv G (-((t : ℂ) + Complex.I)⁻¹) * (((t : ℂ) + Complex.I) ^ 2)⁻¹ := by
    filter_upwards [hw.eventually (ball_mem_nhds (0 : ℂ) hr0)] with t ht
    set z := (t : ℂ) + Complex.I with hzd
    have hz0 : z ≠ 0 := ne_zero_H (hz t)
    have hwH : -z⁻¹ ∈ IGBlueprint.H := inv_mem_H (hz t)
    have h1 : localCoord F =ᶠ[𝓝 z] fun v => G (-v⁻¹) := by
      have h2 : ContinuousAt (fun v : ℂ => -v⁻¹) z := (continuousAt_inv₀ hz0).neg
      have h3 : IGBlueprint.H ∩ ball (0 : ℂ) r ∈ 𝓝 (-z⁻¹) :=
        (QuantumZipper.isOpen_H.inter isOpen_ball).mem_nhds ⟨hwH, ht⟩
      filter_upwards [h2.eventually h3] with v hv
      rw [he _ hv, inv_neg, neg_neg, inv_inv]
    rw [h1.deriv_eq]
    have h4 : HasDerivAt (fun v : ℂ => -v⁻¹) ((z ^ 2)⁻¹) z := by
      have := (hasDerivAt_inv hz0).neg
      rwa [neg_neg] at this
    have h5 : DifferentiableAt ℂ G (-z⁻¹) := hG.diff.differentiableAt (isOpen_ball.mem_nhds (by rw [hball]; exact ht))
    exact (h5.hasDerivAt.comp z h4).deriv
  -- its direction tends to `1`
  have hcis : ∀ t : ℝ, cis (α (t + Complex.I)) = deriv (localCoord F) ((t : ℂ) + Complex.I) / ‖deriv (localCoord F) ((t : ℂ) + Complex.I)‖ :=
    fun t => by
      obtain ⟨h1, h2⟩ := hα.2 _ (hz t)
      rw [eq_div_iff (by exact_mod_cast norm_ne_zero_iff.2 h1), mul_comm]
      exact h2.symm
  have hsq : Tendsto (fun t : ℝ => (((t : ℂ) + Complex.I) ^ 2)⁻¹ / ‖(((t : ℂ) + Complex.I) ^ 2)⁻¹‖) atTop (𝓝 1) := by
    have h1 : ∀ᶠ t : ℝ in atTop, (((1 : ℂ) + (t : ℂ)⁻¹ * Complex.I) ^ 2)⁻¹ / ‖(((1 : ℂ) + (t : ℂ)⁻¹ * Complex.I) ^ 2)⁻¹‖ =
        (((t : ℂ) + Complex.I) ^ 2)⁻¹ / ‖(((t : ℂ) + Complex.I) ^ 2)⁻¹‖ := by
      filter_upwards [eventually_gt_atTop 0] with t ht
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      have e : (t : ℂ) + Complex.I = t * ((1 : ℂ) + (t : ℂ)⁻¹ * Complex.I) := by field_simp
      have h0 : ((‖((t : ℂ) ^ 2)⁻¹‖ : ℝ) : ℂ) = ((t : ℂ) ^ 2)⁻¹ := by
        rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]; push_cast; rfl
      rw [e, mul_pow, mul_inv, norm_mul, Complex.ofReal_mul, h0]
      rw [mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero 2 ht'))]
    refine Tendsto.congr' h1 ?_
    have h2 : Tendsto (fun t : ℝ => (1 : ℂ) + (t : ℂ)⁻¹ * Complex.I) atTop (𝓝 1) := by
      have h3 : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
        have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
        simpa using this.mul_const Complex.I
      simpa using h3.const_add 1
    have h4 : ContinuousAt (fun u : ℂ => (u ^ 2)⁻¹ / ‖(u ^ 2)⁻¹‖) 1 := by
      refine ContinuousAt.div ((continuousAt_id.pow 2).inv₀ (by simp)) ?_ (by simp)
      exact Complex.continuous_ofReal.continuousAt.comp ((continuousAt_id.pow 2).inv₀ (by simp)).norm
    have h5 := h4.tendsto.comp h2
    simp only [one_pow, inv_one, norm_one, Complex.ofReal_one, div_one] at h5
    exact h5
  have hGn : Tendsto (fun t : ℝ => deriv G (-((t : ℂ) + Complex.I)⁻¹) / ‖deriv G (-((t : ℂ) + Complex.I)⁻¹)‖) atTop (𝓝 1) := by
    have hne : (‖deriv G 0‖ : ℂ) ≠ 0 := by
      have : deriv G 0 ≠ 0 := fun h => by rw [h] at hpos; simp at hpos
      exact_mod_cast norm_ne_zero_iff.2 this
    have h1 := hG'.div ((Complex.continuous_ofReal.tendsto _).comp hG'.norm) hne
    have h2 : deriv G 0 / ‖deriv G 0‖ = 1 := by
      rw [div_eq_one_iff_eq hne]
      conv_rhs => rw [hG0, Complex.norm_real, Real.norm_of_nonneg hpos.2.le]
      exact hG0
    rw [h2] at h1
    exact h1
  have hlim : Tendsto (fun t : ℝ => cis (α (t + Complex.I))) atTop (𝓝 1) := by
    have h1 := hGn.mul hsq
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hder] with t ht
    rw [hcis, ht, norm_mul, Complex.ofReal_mul, div_mul_div_comm]
  have hcont : Continuous cis := by unfold cis; fun_prop
  have h1 : cis a = 1 := tendsto_nhds_unique ((hcont.tendsto a).comp ha) hlim
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  refine ⟨n, ?_⟩
  have h2 : ((a : ℂ)) = n * (2 * π) := by
    refine mul_right_cancel₀ Complex.I_ne_zero ?_
    rw [hn]; ring
  show a = n * (2 * π)
  exact_mod_cast h2

/-- **The branch of the charts of 25.6** is a whole number of turns. -/
theorem turn_of_aimed {k : ℝ} {z : ℂ} {γ : Ray} {x s : ℝ} {F : SphereMap} {α : ℂ → ℝ} (h : IGBlueprint.Aimed k z γ x s F α)
    {a : ℝ} (ha : Tendsto (fun t : ℝ => α (t + Complex.I)) atTop (𝓝 a)) : ∃ n : ℤ, a = n * fullTurn := by
  obtain ⟨-, hA, -, hr, hF, hα, -⟩ := h
  exact turn_of_flat hF (hA.trans sdiff_subset) hr hα ha

end IGBlueprint.Lib.N43_3Fin
