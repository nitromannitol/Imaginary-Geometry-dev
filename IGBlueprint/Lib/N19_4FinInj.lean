import IGBlueprint.Lib.N19_4FinCore

/-!
# Node 19.4: the chordal law determines two weights which are not negative

`orth`: along a run of the word `(l, r)` the process `mart l r` has centred increments against bounded functions of
the past gaps. `adj_inj`: equal laws `adjLaw K l r = adjLaw K l' r'` with weights `≥ 0` have equal weights, since the
difference of the two martingales has finite variation, hence vanishes, and a relation between the two gaps would
give the noise a sign.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_4Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE

variable {K l r l' r' α β : ℝ}

/-- The increment of `mart` against the test function. -/
def inc (α β l r : ℝ) (s t : ℝ≥0) (c : Curve) : ℝ := tst α β c s * (mart l r c t - mart l r c s)

theorem inc_meas (s t : ℝ≥0) : Measurable (inc α β l r s t) :=
  (tst_meas _).mul ((mart_meas l r t).sub (mart_meas l r s))

/-- **Centred increments.** -/
theorem orth (hK : 0 < K) (hl : 0 ≤ l) (hr : 0 ≤ r) (α β : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    Integrable (inc α β l r s t) (adjLaw K l r) ∧ ∫ c, inc α β l r s t c ∂adjLaw K l r = 0 := by
  obtain ⟨e, U, F, B, hB, hP, hU, hlaw, hok, had⟩ := exists_ok hK hl hr
  obtain ⟨⟨Z, hZ, hZe⟩, V, hV, hVe⟩ := had s
  have hm : AEStronglyMeasurable (inc α β l r s t) (e.law.map U) := (inc_meas s t).aestronglyMeasurable
  have h1 : (fun ω => inc α β l r s t (U ω)) =ᵐ[e.law] fun ω =>
      sg (α * V ω - β * Z ω) * (√K * (B t ω - B s ω)) := by
    filter_upwards [hok, hZe, hVe] with ω ho hz hv
    show tst α β (U ω) s * _ = _
    rw [ho.eq t, ho.eq s, tst, hz, hv]; ring
  have hg : Measurable[F s] fun ω => sg (α * V ω - β * Z ω) :=
    sg_cont.measurable.comp ((hV.const_mul α).sub (hZ.const_mul β))
  have hi : Integrable (fun ω => inc α β l r s t (U ω)) e.law := by
    refine ((hB.integrable_incr hst).const_mul √K).mono (hm.comp_aemeasurable hU) ?_
    filter_upwards [h1] with ω h
    show ‖inc α β l r s t (U ω)‖ ≤ _
    rw [h, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact sg_le _)
  rw [← hlaw]
  refine ⟨(integrable_map_measure hm hU).2 hi, ?_⟩
  rw [integral_map hU hm, integral_congr_ae h1,
    hB.integral_mul_incr hst hg (φ := fun x => √K * x) (measurable_const.mul measurable_id),
    integral_const_mul, hB.integral_incr hst, mul_zero, mul_zero]

/-- The noise takes both signs. -/
theorem no_sign {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {b : Ω → ℝ} (hb : HasLaw b (gaussianReal 0 1) P)
    (h : (∀ᵐ ω ∂P, 0 ≤ b ω) ∨ ∀ᵐ ω ∂P, b ω ≤ 0) : False := by
  have hv : volume ≪ gaussianReal 0 1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  rcases h with h | h
  · have h1 : ∀ᵐ x ∂gaussianReal 0 1, 0 ≤ x := by
      rw [← hb.map_eq]; exact (ae_map_iff hb.aemeasurable measurableSet_Ici).2 h
    have h2 := hv (ae_iff.1 h1)
    simp only [not_le] at h2
    have h3 : volume (Iio (0 : ℝ)) = 0 := h2
    rw [Real.volume_Iio] at h3
    exact ENNReal.top_ne_zero h3
  · have h1 : ∀ᵐ x ∂gaussianReal 0 1, x ≤ 0 := by
      rw [← hb.map_eq]; exact (ae_map_iff hb.aemeasurable measurableSet_Iic).2 h
    have h2 := hv (ae_iff.1 h1)
    simp only [not_le] at h2
    have h3 : volume (Ioi (0 : ℝ)) = 0 := h2
    rw [Real.volume_Ioi] at h3
    exact ENNReal.top_ne_zero h3

/-- At some time in `(0,1]` both gaps are open. -/
theorem Ok.open_at {c : Curve} {b : ℝ≥0 → ℝ} (h : Ok K l r c b) :
    ∃ s ∈ Ioc (0 : ℝ) 1, 0 < gL c s ∧ 0 < gR c s := by
  have h1 : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), s ∈ Ioc (0 : ℝ) 1 ∧ 0 < gL c s ∧ 0 < gR c s := by
    filter_upwards [ae_restrict_of_ae h.nzL, ae_restrict_of_ae h.nzR, ae_restrict_mem measurableSet_Ioc]
      with s h1 h2 h3
    exact ⟨h3, lt_of_le_of_ne (gL_nonneg c s) (h1 h3.1.le).symm, lt_of_le_of_ne (gR_nonneg c s) (h2 h3.1.le).symm⟩
  have : NeZero (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioc]; simp⟩
  exact h1.exists

/-- **The law determines the weights.** -/
theorem adj_inj (hK : 0 < K) (hl : 0 ≤ l) (hr : 0 ≤ r) (hl' : 0 ≤ l') (hr' : 0 ≤ r')
    (h : adjLaw K l r = adjLaw K l' r') : l = l' ∧ r = r' := by
  obtain ⟨e, U, F, B, hB, hP, hU, hlaw, hok, -⟩ := exists_ok hK hl hr
  obtain ⟨i1, i2⟩ := gap_int hB hU hok hl hr
  set α := l' - l with hα
  set β := r' - r with hβ
  have key : ∀ᵐ ω ∂e.law, ∀ s ∈ Ioc (0 : ℝ) 1, α * gR (U ω) s = β * gL (U ω) s := by
    refine core hU hok i1 i2 fun s t hst _ => ?_
    obtain ⟨a1, a2⟩ := orth hK hl hr α β hst
    obtain ⟨b1, b2⟩ := orth hK hl' hr' α β hst
    rw [← h] at b1 b2
    have h1 : ∫ c, (inc α β l r s t c - inc α β l' r' s t c) ∂adjLaw K l r = 0 := by
      rw [integral_sub a1 b1, a2, b2, sub_zero]
    have hm : Measurable fun c => inc α β l r s t c - inc α β l' r' s t c := (inc_meas s t).sub (inc_meas s t)
    rw [← hlaw, integral_map hU hm.aestronglyMeasurable] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show _ = inc α β l r s t (U ω) - inc α β l' r' s t (U ω)
    simp only [inc, mart, hα, hβ]; ring
  have hB1 : HasLaw (B 1) (gaussianReal 0 1) e.law := hB.1.toIsPreBrownianReal.hasLaw_eval 1
  have hq : 0 < √K := Real.sqrt_pos.2 hK
  by_cases ha : α = 0
  · -- the right weights agree too
    refine ⟨by linarith, ?_⟩
    obtain ⟨ω, ho, hk⟩ := (hok.and key).exists
    obtain ⟨s, hs, h1, h2⟩ := ho.open_at
    have h3 := hk s hs
    rw [ha, zero_mul] at h3
    have h4 := (mul_eq_zero.1 h3.symm).resolve_right h1.ne'
    linarith
  exfalso
  set q := β / α with hq'
  have hqR : ∀ᵐ ω ∂e.law, ∀ s ∈ Ioc (0 : ℝ) 1, gR (U ω) s = q * gL (U ω) s := key.mono fun ω hk s hs => by
    rw [hq', div_mul_eq_mul_div, eq_div_iff ha, ← hk s hs, mul_comm]
  have hq0 : 0 < q := by
    obtain ⟨ω, ho, hk⟩ := (hok.and hqR).exists
    obtain ⟨s, hs, h1, h2⟩ := ho.open_at
    rw [hk s hs] at h2
    exact pos_of_mul_pos_left h2 h1.le
  -- the noise at time `1` is a multiple of the first integral
  set m := 2 * q⁻¹ - l - 2 + r * q⁻¹ with hm
  have hN : ∀ᵐ ω ∂e.law, √K * B 1 ω = m * iL (U ω) 1 ∧ 0 ≤ iL (U ω) 1 := by
    filter_upwards [hok, hqR] with ω ho hk
    have h1 : iR (U ω) 1 = q⁻¹ * iL (U ω) 1 := by
      unfold iR iL
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
      rw [uIoc_of_le zero_le_one] at hs
      rw [hk s hs, mul_inv]
    have h2 := ho.gL_eq 1
    have h3 := ho.gR_eq 1
    have h4 := hk 1 ⟨one_pos, le_rfl⟩
    simp only [NNReal.coe_one] at h2 h3
    rw [h1] at h2 h3
    refine ⟨?_, intervalIntegral.integral_nonneg zero_le_one fun u _ => inv_nonneg.2 (gL_nonneg _ u)⟩
    have h5 : q * gL (U ω) 1 + gL (U ω) 1 = 2 * (1 + q⁻¹) * iL (U ω) 1 := by linarith
    have h6 : gL (U ω) 1 = 2 * q⁻¹ * iL (U ω) 1 := by
      have h7 : (q + 1) * gL (U ω) 1 = (q + 1) * (2 * q⁻¹ * iL (U ω) 1) := by
        rw [show (q + 1) * gL (U ω) 1 = q * gL (U ω) 1 + gL (U ω) 1 by ring, h5]
        field_simp
      exact mul_left_cancel₀ (by positivity) h7
    rw [hm]
    linarith
  refine no_sign hB1 ?_
  rcases le_total 0 m with hm0 | hm0
  · exact Or.inl (hN.mono fun ω h => by
      have : 0 ≤ √K * B 1 ω := by rw [h.1]; exact mul_nonneg hm0 h.2
      exact nonneg_of_mul_nonneg_right this hq)
  · exact Or.inr (hN.mono fun ω h => by
      have : √K * B 1 ω ≤ 0 := by rw [h.1]; exact mul_nonpos_of_nonpos_of_nonneg hm0 h.2
      exact nonpos_of_mul_nonpos_right this hq)

end IGBlueprint.Lib.N19_4Fin
