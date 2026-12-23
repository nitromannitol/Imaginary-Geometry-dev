import IGBlueprint.Lib.N35_3FinDefs

/-!
# Node 35.3: cuts of one radial branch lie on a curve in the order of their times
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib

/-- An initial part of an initial part of a curve is an initial part of the curve, and every
parameter of the shorter curve occurs. -/
theorem part_part35 (c : Curve) {s : ℝ} (hs : s ∈ unitInterval) (a : unitInterval) :
    ∃ s0 ∈ Icc 0 s, c.part 0 s0 = (c.part 0 s).part 0 a := by
  have hG : ContinuousOn (fun y : ℝ => c.run (0 + (s - 0) * y)) unitInterval :=
    (N5_2Fin.continuousOn_run c).comp
      (by fun_prop : Continuous fun y : ℝ => 0 + (s - 0) * y).continuousOn fun y hy =>
      ⟨by rw [zero_add, sub_zero]; exact mul_nonneg hs.1 hy.1,
        by rw [zero_add, sub_zero]; exact mul_le_one₀ hs.2 hy.1 hy.2⟩
  obtain ⟨φ, hm, hsur, hφ⟩ := N5_2Fin.exists_clock hG
  obtain ⟨x, rfl⟩ := hsur a
  refine ⟨s * x, ⟨mul_nonneg hs.1 x.2.1, mul_le_of_le_one_right hs.1 x.2.2⟩, ?_⟩
  refine Eq.trans ?_ (part_zero_ofFun35 hG hm hsur hφ x).symm
  refine N5_2.ofFun_congr fun y _ => ?_
  show c.run (0 + (s * x - 0) * y) = c.run (0 + (s - 0) * ((x:ℝ) * y))
  congr 1
  ring

theorem continuous_tip35 {r : Radial} (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0)) :
    Continuous r.tip := by
  have h := hr.2.1.1
  have e : {t : ℝ≥0 | (t:ℝ≥0∞) < r.life} = univ := by
    ext t
    simp [hr.1]
  rw [e] at h
  exact continuousOn_univ.1 h

/-- A shorter cut is an initial part of a longer one. -/
theorem radialCut_part35 {r : Radial} (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0))
    {v : ℂ} (hv : v ∈ H) {p τ : ℝ≥0} (hp : p ≤ τ) :
    ∃ a : unitInterval, (radialCut35 r v τ).part 0 a = radialCut35 r v p := by
  have hF : ContinuousOn (fun s : ℝ => diskToHalf v (pt (r.tip ((τ:ℝ)*s).toNNReal)))
      unitInterval :=
    ((N59_2.diskToHalf_continuous hv).comp (OnePoint.continuous_coe.comp
      ((continuous_tip35 hr).comp (continuous_real_toNNReal.comp
        (continuous_const.mul continuous_id))))).continuousOn
  obtain ⟨φ, hm, hsur, hφ⟩ := N5_2Fin.exists_clock hF
  have hpτ : (p:ℝ) ≤ τ := NNReal.coe_le_coe.2 hp
  let x : unitInterval := ⟨(p:ℝ)/τ, div_nonneg p.coe_nonneg τ.coe_nonneg,
    div_le_one_of_le₀ hpτ τ.coe_nonneg⟩
  refine ⟨φ x, ?_⟩
  rw [(radialCut_eq35 r hr v hv τ).1, (radialCut_eq35 r hr v hv p).1]
  refine (part_zero_ofFun35 hF hm hsur hφ x).trans (N5_2.ofFun_congr fun s _ => ?_)
  have e : (τ:ℝ) * ((x:ℝ) * s) = p * s := by
    show (τ:ℝ) * ((p:ℝ)/τ * s) = p * s
    rcases eq_or_ne (τ:ℝ) 0 with h | h
    · have : (p:ℝ) = 0 := le_antisymm (h ▸ hpτ) p.coe_nonneg
      rw [h, this, zero_mul, zero_mul]
    · rw [← mul_assoc, mul_div_cancel₀ _ h]
  rw [e]

/-- The trace of a cut is the image of the tips up to its time. -/
theorem trace_radialCut35 {r : Radial}
    (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0)) {v : ℂ} (hv : v ∈ H) (σ : ℝ≥0) :
    (radialCut35 r v σ).trace = (fun z => diskToHalf v (pt z)) '' (r.tip '' Icc 0 σ) := by
  have hc : Continuous fun s => diskToHalf v (pt (r.tip ((σ:ℝ)*s).toNNReal)) :=
    (N59_2.diskToHalf_continuous hv).comp (OnePoint.continuous_coe.comp ((continuous_tip35 hr).comp
      (continuous_real_toNNReal.comp (continuous_const.mul continuous_id))))
  rw [(radialCut_eq35 r hr v hv σ).1]
  refine (N5_2.trace_ofFun hc.continuousOn).trans ?_
  rw [image_image]
  have e : (fun s : ℝ => ((σ:ℝ)*s).toNNReal) '' unitInterval = Icc 0 σ := by
    ext s
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 ?_⟩
      exact mul_le_of_le_one_right σ.coe_nonneg ha.2
    · intro hs
      have hsσ : (s:ℝ) ≤ σ := NNReal.coe_le_coe.2 hs.2
      refine ⟨(s:ℝ)/σ, ⟨div_nonneg s.coe_nonneg σ.coe_nonneg,
        div_le_one_of_le₀ hsσ σ.coe_nonneg⟩, ?_⟩
      rcases eq_or_ne (σ:ℝ) 0 with h | h
      · have : (s:ℝ) = 0 := le_antisymm (h ▸ hsσ) s.coe_nonneg
        simp only [this, zero_div, mul_zero, Real.toNNReal_zero]
        exact (NNReal.coe_eq_zero.1 this).symm
      · simp only [mul_div_cancel₀ _ h, Real.toNNReal_coe]
  rw [← e, image_image]

/-- The traces of the cuts of one branch grow strictly. -/
theorem trace_cut_grows35 {r : Radial}
    (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0)) {v : ℂ} (hv : v ∈ H) {τ τ' : ℝ≥0}
    (hτ : τ < τ') : ¬ (radialCut35 r v τ').trace ⊆ (radialCut35 r v τ).trace := by
  intro h
  have hgen : ∀ σ : ℝ≥0, diskGenerated r.W σ := fun σ =>
    hr.2.1.2 σ (by rw [hr.1]; exact ENNReal.coe_lt_top)
  rw [trace_radialCut35 hr hv, trace_radialCut35 hr hv] at h
  have hinj : Function.Injective (fun z => diskToHalf v (pt z)) :=
    (N59_2.diskToHalf_injective hv).comp OnePoint.coe_injective
  exact tip_trace_grows35 (hgen τ) (hgen τ') hτ ((image_subset_image_iff hinj).1 h)

theorem cutOrder35 : CutOrder35 := by
  intro r hr v hv c τ s hs he
  refine ⟨fun p hp => ?_, fun τ' s1 hτ hs1 h1 => ?_⟩
  · obtain ⟨a, ha⟩ := radialCut_part35 hr hv hp
    obtain ⟨s0, hs0, h0⟩ := part_part35 c hs a
    exact ⟨s0, hs0, by rw [h0, he, ha]⟩
  · rcases le_or_gt s s1 with h | h
    · exact ⟨s1, ⟨h, hs1.2⟩, h1⟩
    rcases eq_or_lt_of_le hτ with e | hlt
    · exact ⟨s, ⟨le_rfl, hs.2⟩, by rw [he, e]⟩
    exfalso
    -- the longer cut would have the smaller trace
    have hsub : (radialCut35 r v τ').trace ⊆ (radialCut35 r v τ).trace := by
      rw [← h1, ← he, N15_1.trace_part _ le_rfl hs1.1 hs1.2, N15_1.trace_part _ le_rfl hs.1 hs.2]
      exact image_mono (Icc_subset_Icc le_rfl h.le)
    exact trace_cut_grows35 hr hv hlt hsub

end IGBlueprint.Lib.N35_3
