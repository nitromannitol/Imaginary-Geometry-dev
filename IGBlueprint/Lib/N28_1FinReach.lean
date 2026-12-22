import IGBlueprint.Lib.N28_1FinPos

/-! From every starting gap a loop closes before a collision, within one
deterministic time and with one positive probability. The same event read on
the plane ray. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1Fin
open N20_1Z N20_1ForceEvent N20_1

/-- A loop closes before a collision, from some rational time on. -/
def loopEv (L : ℝ) : Set Radial := {r | ∃ u : {u : ℚ // 0 ≤ u}, rtrj r ∈ sucTest (u : ℚ) L}

theorem measurableSet_loopEv (L : ℝ) : MeasurableSet (loopEv L) := by
  have he : loopEv L = ⋃ u : {u : ℚ // 0 ≤ u}, rtrj ⁻¹' sucTest (u : ℚ) L := by
    ext r
    simp only [loopEv,mem_ofPred_eq,mem_iUnion,mem_preimage]
  rw [he]
  exact MeasurableSet.iUnion fun _ => measurable_rtrj (measurableSet_sucTest _ _)

/-- A little before a time without collision there is a rational time. -/
theorem exists_rat_before {r : Radial} (hG : Continuous r.oneGap) {τ : ℝ≥0} (hτ : ¬ Hit r τ) :
    ∃ u : ℚ, 0 ≤ u ∧ (u : ℝ) ≤ τ ∧ ∀ v : ℝ≥0, (u : ℝ) ≤ v → v ≤ τ → ¬ Hit r v := by
  rcases eq_or_ne τ 0 with h0 | h0
  · refine ⟨0,le_rfl,by simp,fun v _ hv => ?_⟩
    rwa [show v = τ from le_antisymm hv (by rw [h0]; exact bot_le)]
  have hO : IsOpen {t | ¬ Hit r t} :=
    ((isClosed_eq hG continuous_const).union (isClosed_eq hG continuous_const)).isOpen_compl
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.1 hO τ hτ
  have hτ0 : (0 : ℝ) < τ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0)
  obtain ⟨u,h1,h2⟩ := exists_rat_btwn (max_lt hτ0 (show (τ : ℝ)-ε < τ by linarith))
  refine ⟨u,by exact_mod_cast ((le_max_left _ _).trans h1.le),h2.le,fun v hv hvτ => hb ?_⟩
  rw [mem_ball,NNReal.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hvτ))]
  linarith [(le_max_right _ _).trans_lt h1]

theorem loop_of_rest {r : Radial} (hr : RadGood r) {τ : ℝ≥0} (hτ : ¬ Hit r τ) {N : ℝ} (hN : 0 ≤ N)
    (h : rtrj (r.rest τ) ∈ sucTest 0 N) {L : ℝ} (hL : τ+N ≤ L) : r ∈ loopEv L := by
  have hA := hr.all
  have hG := hr.force.cont
  have hGr : Continuous (r.rest τ).oneGap := hG.comp (continuous_const.add continuous_id)
  obtain ⟨T,hT,⟨a,ha,hae⟩,hno⟩ :=
    (rtrj_mem_sucTest' (r := r.rest τ) (allGen_shift hA τ) hGr (injective_shift hA hr.inj τ) le_rfl hN).1 h
  obtain ⟨u,hu0,huτ,hu⟩ := exists_rat_before hG hτ
  have hu0' : (0 : ℝ) ≤ u := by exact_mod_cast hu0
  have htip (v : ℝ) (hv : 0 ≤ v) : radialTip r.W (τ+v).toNNReal = radialInv r.W τ (radialTip (r.rest τ).W v.toNNReal) := by
    rw [Real.toNNReal_add τ.coe_nonneg hv,Real.toNNReal_coe]
    exact RadSew.radialTip_add hA.cont (hA.gen0 τ).1 (hA.gen τ _).1
  refine ⟨⟨u,hu0⟩,(rtrj_mem_sucTest hr hu0' ((huτ.trans (by linarith)).trans hL)).2
    ⟨τ+T,⟨by linarith [hT.1],by linarith [hT.2]⟩,⟨τ+a,⟨by linarith [ha.1],by linarith [ha.2]⟩,?_⟩,fun v hv => ?_⟩⟩
  · have hae' : radialTip (r.rest τ).W a.toNNReal = radialTip (r.rest τ).W T.toNNReal := hae
    simp only [htip a ha.1,htip T hT.1.le,hae']
  · have hv0 : 0 ≤ v := hu0'.trans hv.1
    rcases le_or_gt v τ with h1 | h1
    · exact hu v.toNNReal (by rw [Real.coe_toNNReal _ hv0]; exact hv.1) (Real.toNNReal_le_iff_le_coe.2 h1)
    · have h2 := hno (v-τ) ⟨by linarith,by linarith [hv.2]⟩
      have h3 : (r.rest τ).oneGap (v-τ).toNNReal = r.oneGap v.toNNReal := by
        simp only [Radial.oneGap,Radial.rest]
        rw [show τ+(v-τ).toNNReal = v.toNNReal from NNReal.coe_injective (by
          rw [NNReal.coe_add,Real.coe_toNNReal _ (by linarith),Real.coe_toNNReal _ hv0]; ring)]
      simpa only [h3] using h2

theorem exists_loop {q ρ μ : ℝ} (hq : flowing q) (hρ : -2 < ρ) (hc : ρ < avoid q) :
    ∃ L : ℕ, ∃ p : ℝ≥0∞, 0 < p ∧ ∀ w x, x ∈ Icc (0 : ℝ) (2*π) → p ≤ OneRadial q ρ μ w x (loopEv L) := by
  have hpi := Real.pi_pos
  obtain ⟨N,p,hp,hN⟩ := exists_loop_pi (μ := μ) hq hρ hc
  obtain ⟨T,hT⟩ := exists_time_level_visit (μ := μ) hq.1 hρ (b := π) ⟨hpi,by linarith⟩ (δ := 1/2) (by norm_num)
  refine ⟨⌈T⌉₊+N,p*ENNReal.ofReal (1/2),ENNReal.mul_pos hp.ne' (ENNReal.ofReal_pos.2 (by norm_num)).ne',fun w x hx => ?_⟩
  let P := OneRadial q ρ μ w x
  have : IsProbabilityMeasure P := N20_1G.prob hρ hx
  have hrad := ae_radGood (μ := μ) (w := w) hq hρ hx
  have hcont : ∀ᵐ r ∂P, Continuous r.oneGap := hrad.mono fun _ hr => hr.force.cont
  have hM : MeasurableSet {r | rtrj r ∈ sucTest 0 N} := measurable_rtrj (measurableSet_sucTest _ _)
  have h1 := measure_rest_of_levelStop hq.1 hρ hx (s := 0) (T := T) bot_le hcont hM hN
  have h2 : ENNReal.ofReal (1/2) ≤ P {r | levelStop π 0 T r < T} := by
    have h3 := hT w x hx
    have h4 : ENNReal.ofReal (1/2) ≤ P {r | ∃ t : ℝ≥0, t < T ∧ r.oneGap t = π} := by
      rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
      exact (by norm_num : (1/2 : ℝ) ≤ 1-1/2).trans h3
    refine h4.trans (measure_mono_ae ?_)
    filter_upwards [hcont] with r hG hr
    obtain ⟨t,ht,hr⟩ := hr
    exact ((levelStop_le_iff hG ht).2 ⟨t,⟨bot_le,le_rfl⟩,hr⟩).trans_lt ht
  refine (mul_le_mul_right h2 p).trans (h1.trans (measure_mono_ae ?_))
  filter_upwards [hrad] with r hr hmem
  have hgap := gap_eq_at_levelStop hr.force.cont hmem.1
  refine loop_of_rest hr (fun h => ?_) N.cast_nonneg hmem.2 ?_
  · rcases h with h | h <;> rw [hgap] at h <;> linarith
  · push_cast
    have h5 := NNReal.coe_le_coe.2 (hmem.1.le.trans (Nat.le_ceil T))
    push_cast at h5
    linarith

end IGBlueprint.Lib.N28_1Fin
