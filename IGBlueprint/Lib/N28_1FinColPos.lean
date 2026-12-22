import IGBlueprint.Lib.N28_1FinCol

/-! Positive probability, uniform in the starting driver, that the first
collision hides a fixed ball around the force point. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1Fin
open N20_1Z N20_1ForceEvent N20_1 OneLaw OneUnique OneRad N20_2

/-- Two starting angles are coupled with the same gap path. -/
theorem measure_le_of_turn {q ρ μ w x : ℝ} (hρ : -2 < ρ)
    (hx : x ∈ Icc (0 : ℝ) (2*π)) {G : Radial → Prop} (hgood : ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w x, G r)
    {E F : Set Radial} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hrot : ∀ r s : Radial, G r → G s → s.W = (fun t => w+r.W t) → s.oneGap = r.oneGap → r ∈ E → s ∈ F) :
    OneRadial q ρ μ 0 x E ≤ OneRadial q ρ μ w x F := by
  obtain ⟨Ω,mΩ,P,hP,B,hB,hBm,hBc,hB0⟩ := exists_goodBM
  let R := radProc q ρ μ 0 x B
  let S := radProc q ρ μ w x B
  have hRm : Measurable R := measurable_radProc hBm hBc hρ
  have hSm : Measurable S := measurable_radProc hBm hBc hρ
  have hmapR : OneRadial q ρ μ 0 x = P.map R := radial_eq_map hρ hx hB hBm hBc hB0
  have hmapS : OneRadial q ρ μ w x = P.map S := radial_eq_map hρ hx hB hBm hBc hB0
  have hgoodR := hgood 0
  have hgoodS := hgood w
  rw [hmapR] at hgoodR
  rw [hmapS] at hgoodS
  rw [hmapR,hmapS,Measure.map_apply hRm hE,Measure.map_apply hSm hF]
  apply measure_mono_ae
  filter_upwards [ae_of_ae_map hRm.aemeasurable hgoodR,ae_of_ae_map hSm.aemeasurable hgoodS,
     ae_fin_eq (q := q) (μ := μ) hB hBm hBc hρ hx] with ω hr hs hf he
  refine hrot _ _ hr hs ?_ ?_ he
  · funext t
    unfold S R radProc
    rw [ite_eq_left hf.1,ite_eq_left hf.1]
    simp only [build,zero_add]
    ring
  · funext t
    unfold S R radProc
    rw [ite_eq_left hf.1,ite_eq_left hf.1]
    simp only [build,zero_add,Radial.oneGap,ite_true]
    ring

theorem pi_mem : π ∈ Icc (0 : ℝ) (2*π) := ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩

/-- At the first collision the force point is outside of the domain. -/
theorem first_hit_disjoint {r : Radial} {w E : ℝ} (hD : GapData r w E) (hE0 : 0 < E)
    (hE1 : E < 1) {τ : ℝ≥0} (hτ : Hit r τ) (hf : ∀ u < τ, ¬ Hit r u) :
    ∃ d > 0, Disjoint (ball (cis (r.V 0 0)) d) (closure (r.dom τ)) := by
  obtain ⟨c,hc0,hc⟩ := hD.hcol
  have hk : 0 < (1-E)/8*c := by
    have : 0 < 1-E := by linarith
    positivity
  have hlow : ∀ u < τ, r.oneGap u ∈ Ioo 0 (2*π) := by
    intro u hu
    have h1 := hD.hGI u
    have h2 := hf u hu
    unfold Hit at h2
    push Not at h2
    exact ⟨lt_of_le_of_ne h1.1 (Ne.symm h2.1),lt_of_le_of_ne h1.2 h2.2⟩
  have hpi := Real.pi_pos
  have hτ0 : 0 < (τ : ℝ) := by
    rcases eq_or_lt_of_le τ.coe_nonneg with h | h
    · have h0 : τ = 0 := by exact_mod_cast h.symm
      rw [h0] at hτ
      have h1 := hD.hG0
      rcases hτ with h2 | h2 <;> rw [h2] at h1
      · exact absurd h1.1 (lt_irrefl _)
      · exact absurd h1.2 (lt_irrefl _)
    · exact h
  have hin : ∀ s ∈ Ico 0 (τ : ℝ), ∀ u ∈ Icc 0 s, r.oneGap u.toNNReal ∈ Ioo 0 (2*π) := by
    intro s hs u hu
    apply hlow
    rw [←NNReal.coe_lt_coe,Real.coe_toNNReal u hu.1]
    exact lt_of_le_of_lt hu.2 hs.2
  have hsτ : sg r.W (fp r) τ = 0 := by
    rw [hD.sg_eq,Real.toNNReal_coe]
    rcases hτ with h | h
    · rw [h,zero_div,Real.sin_zero]
    · rw [h,show 2*π/2 = π by ring,Real.sin_pi]
  have hsc : Continuous (sg r.W (fp r)) := by
    have : sg r.W (fp r) = fun u => Real.sin (r.oneGap u.toNNReal/2) := rfl
    rw [this]
    exact Real.continuous_sin.comp ((hD.continuous_oneGap.comp continuous_real_toNNReal).div_const 2)
  have hdis := disjoint_closure hτ0 (fun s hs => hD.colHyp hs.1 (hin s hs)) hE0 hE1
    (GapData.atr_zero _) (fun s hs u hu => hD.hasDerivWithinAt_atr hs.1 (hin s hs) hu)
    (fun u hu => hD.clock hc hu.1 fun u' hu' => hlow u' (lt_of_le_of_lt hu' (by
      rw [←NNReal.coe_lt_coe,Real.coe_toNNReal u hu.1]; exact hu.2)))
    ((hD.hV.comp continuous_real_toNNReal).continuousAt) hsc.continuousAt hsτ
  refine ⟨_,hk,?_⟩
  have h0 : fp r 0 = r.V 0 0 := by simp only [fp,Real.toNNReal_zero]
  rwa [h0] at hdis

theorem exists_pos_of_ae_iUnion' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : Set Ω} (hG : 0 < P G)
    {E : ℕ → Set Ω} (ha : ∀ᵐ ω ∂P, ω ∈ G → ω ∈ ⋃ n, E n) : ∃ n, 0 < P (E n) := by
  by_contra! h
  have hnull : P (⋃ n, E n) = 0 := measure_iUnion_null_iff.2 fun n => le_antisymm (h n) bot_le
  have hz : P G = 0 := measure_eq_zero_iff_ae_notMem.2 (by
    filter_upwards [ha,measure_eq_zero_iff_ae_notMem.1 hnull] with r hr hn h
    exact hn (hr h))
  exact hG.ne' hz

theorem exists_colAvoid {q ρ μ : ℝ} (hq : flowing q) (hρ : -2 < ρ) (hc : ρ < avoid q) :
    ∃ n : ℕ, ∃ p : ℝ≥0∞, 0 < p ∧ ∀ w : ℝ, p ≤ OneRadial q ρ μ w π (colAvoid (1/((n : ℝ)+1))) := by
  have hcrit : crit q < ρ := by
    unfold crit
    linarith [hq.2]
  have : IsProbabilityMeasure (OneRadial q ρ μ 0 π) := N20_1G.prob hρ pi_mem
  obtain ⟨n,hn⟩ := exists_pos_of_ae_iUnion' (P := OneRadial q ρ μ 0 π) (G := univ)
      (E := fun n : ℕ => colAvoid (1/((n : ℝ)+1))) (by rw [measure_univ]; exact one_pos) (by
    filter_upwards [ae_allGen (μ := μ) (w := 0) hq.1 hρ pi_mem,ae_gapData (μ := μ) (w := 0) hq.1 hρ hcrit] with r hA hD _
    obtain ⟨hD,-,hcoll⟩ := hD
    have hG := hD.continuous_oneGap
    obtain ⟨τ,hτ,hf⟩ := exists_first_hit hG (by
      obtain ⟨t,ht⟩ := hcoll hc
      refine ⟨t,?_⟩
      by_contra hn
      have h1 := hD.hGI t
      unfold Hit at hn
      push Not at hn
      exact ht ⟨lt_of_le_of_ne h1.1 (Ne.symm hn.1),lt_of_le_of_ne h1.2 hn.2⟩)
    obtain ⟨d,hd,hdis⟩ := first_hit_disjoint hD (Ef_pos q ρ) (Ef_lt_one hcrit) hτ hf
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
    refine mem_iUnion.2 ⟨n,(mem_colAvoid hA.cont hG _).2 ⟨⟨τ,hτ⟩,?_⟩⟩
    rintro s hs ⟨t,ht,hh⟩
    have hts : τ ≤ (s : ℝ).toNNReal := by
      by_contra! hlt
      exact hf t (ht.trans_lt hlt) hh
    exact (hdis.mono_left (ball_subset_ball hn.le)).mono_right ((radialDomain_anti hts).trans subset_closure))
  refine ⟨n,_,hn,fun w => measure_le_of_turn hρ pi_mem
    (G := fun r => AllGen r.W ∧ Continuous r.oneGap)
    (fun w => (ae_allGen hq.1 hρ pi_mem).and ((ae_force_regularity hq.1 hρ pi_mem).mono fun _ hr => hr.2.1))
    (measurableSet_colAvoid _) (measurableSet_colAvoid _) ?_⟩
  rintro r s ⟨hr,hGr⟩ ⟨hs,hGs⟩ hW hG hmem
  obtain ⟨h1,h2⟩ := (mem_colAvoid hr.cont hGr _).1 hmem
  have hh (t : ℝ≥0) : Hit s t ↔ Hit r t := by unfold Hit; rw [hG]
  refine (mem_colAvoid hs.cont hGs _).2 ⟨by simpa only [hh] using h1,fun u hu hu2 => ?_⟩
  have h3 := h2 u hu (by simpa only [hh] using hu2)
  have hV : s.V 0 0 = w+r.V 0 0 := by
    have h4 := congrFun hG 0
    have h5 := congrFun hW 0
    simp only [Radial.oneGap] at h4 h5
    linarith
  rw [hV,hW,radialDomain_rotate]
  refine Set.disjoint_left.2 ?_
  rintro _ hz ⟨z,hzd,rfl⟩
  refine Set.disjoint_left.1 h3 ?_ hzd
  simpa only [Metric.mem_ball,dist_eq_norm,←cis_mul_cis,←mul_sub,norm_mul,norm_cis,one_mul] using hz

end IGBlueprint.Lib.N28_1Fin
