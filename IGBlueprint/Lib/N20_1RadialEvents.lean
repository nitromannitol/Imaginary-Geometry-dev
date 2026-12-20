import IGBlueprint.Lib.N20_1CompactEvent

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_1

open N20_1Z

/-- The tail bound together with the existence of the radial limits it tests. -/
def tipBoundEvent (b : ℝ) : Set Radial := Ev b ∩
  {r | ∀ j a c : ℕ, ∃ z : ℂ,
    Tendsto (fun m : ℕ => N20_1T.psi (grid j a c) (N20_1T.rho m) (N20_1T.toC r.W)) atTop (𝓝 z)}

theorem measurableSet_tipBoundEvent (b : ℝ) : MeasurableSet (tipBoundEvent b) := by
  have hf : (⨆ n, filt n) ≤ (inferInstance : MeasurableSpace Radial) := iSup_le filt.le
  have hb : MeasurableSet (Ev b) := hf _ (measurableSet_Ev b)
  refine hb.inter ?_
  have he : {r : Radial | ∀ j a c : ℕ, ∃ z : ℂ,
      Tendsto (fun m : ℕ => N20_1T.psi (grid j a c) (N20_1T.rho m) (N20_1T.toC r.W)) atTop (𝓝 z)} =
      ⋂ j : ℕ, ⋂ a : ℕ, ⋂ c : ℕ, {r | ∃ z : ℂ,
        Tendsto (fun m : ℕ => N20_1T.psi (grid j a c) (N20_1T.rho m) (N20_1T.toC r.W))
          atTop (𝓝 z)} := by ext r; simp
  rw [he]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun a => MeasurableSet.iInter fun c =>
    measurableSet_exists_tendsto fun m =>
      (N20_1T.measurable_psi _ (N20_1T.rho_nonneg m) (N20_1T.rho_lt_one m)).comp
        (N20_1T.measurable_toC.comp N20_1T.measurable_W)

theorem tipSmall_of_tipBoundEvent {r : Radial} {b : ℝ} (hr : r ∈ tipBoundEvent b)
    (hc : Continuous r.W) : TipSmall b r := by
  obtain ⟨⟨N, hN⟩, hlim⟩ := hr
  refine ⟨N, fun j hj a c => ?_⟩
  obtain ⟨z, hz⟩ := hlim j a c
  have he : N20_1T.tipM (grid j a c) r.W = z := hz.limUnder_eq
  refine ⟨z, he ▸ hN j hj a c, ?_⟩
  simpa only [N20_1T.toC_of_continuous hc, ContinuousMap.coe_mk, TipLim, N20_1T.psi] using hz

theorem tipBoundEvent_of_eventually {r : Radial} (hW : Continuous r.W)
    (hg : ∀ t, diskGenerated r.W t) {b : ℝ} (hb : ∀ᶠ t in atTop, ‖r.tip t‖ ≤ b) :
    r ∈ tipBoundEvent b := by
  obtain ⟨S, hS⟩ := eventually_atTop.1 hb
  obtain ⟨N, hN⟩ := exists_nat_ge S
  refine ⟨⟨N, ?_⟩, fun j a c => ⟨r.tip (grid j a c), ?_⟩⟩
  · intro j hj a c
    rw [N20_1T.tipM_eq hW (hg _)]
    exact hS _ (hN.trans ((Nat.cast_le.2 hj).trans le_self_add))
  · simpa only [N20_1T.toC_of_continuous hW, N20_1T.psi, ContinuousMap.coe_mk, Radial.tip] using
      N20_1T.tendsto_radialInv_tip (hg (grid j a c))

theorem measurableSet_Cc_full : MeasurableSet Cc := by
  have hf : (⨆ n, filt n) ≤ (inferInstance : MeasurableSpace Radial) := iSup_le filt.le
  exact hf _ measurableSet_Cc

theorem mem_Cc_of_compact_at_real {r : Radial} (hW : Continuous r.W)
    (h : ∃ t : ℝ≥0, closure (r.dom t) ⊆ D) : r ∈ Cc := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact Cc_of_closure hW ((closure_mono (N20_2.radialDomain_anti hn)).trans ht)

/-- At the antipodal start, a deterministic subdisc carries the eventual tip on
a measurable event of positive probability. -/
theorem pos_tipBound_antipodal {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ 0 < OneRadial q ρ μ 0 π (tipBoundEvent b) := by
  let P := OneRadial q ρ μ 0 π
  have hπ : π ∈ Icc 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hpos := pos_compactOutcome (μ := μ) (w := 0) hq hρ hπ
  let b (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)
  have hblt (n : ℕ) : b n < 1 := sub_lt_self _ (by positivity)
  have hbn (n : ℕ) : 0 ≤ b n := by
    dsimp [b]
    have hn : (0 : ℝ) ≤ n := by positivity
    exact sub_nonneg.2 ((div_le_iff₀ (by positivity : 0 < (n : ℝ) + 2)).2 (by linarith))
  have hdom : P (CompactOutcome (ρ < avoid q)) ≤ P (⋃ n, tipBoundEvent (b n)) := by
    refine measure_mono_ae ?_
    filter_upwards [N20_1G.good hq (μ := μ) (w := 0) hρ hπ] with r hr hm
    obtain ⟨z, hz₀, hz, htail⟩ := hm.1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
    have hn' : 1 / ((n : ℝ) + 2) < 1 - z :=
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)).trans_lt hn
    have hb : z ≤ b n := by dsimp [b]; linarith
    exact mem_iUnion.2 ⟨n, tipBoundEvent_of_eventually hr.2.2.1
      (fun t => hr.2.1.2 t (by rw [hr.1]; exact ENNReal.coe_lt_top)) (htail.mono fun _ h => h.trans hb)⟩
  obtain ⟨n, hn⟩ : ∃ n, 0 < P (tipBoundEvent (b n)) := by
    by_contra! h
    have hzero : P (⋃ n, tipBoundEvent (b n)) = 0 :=
      measure_iUnion_null_iff.2 fun n => le_antisymm (h n) bot_le
    exact (ne_of_gt (hpos.trans_le hdom)) hzero
  exact ⟨b n, hbn n, hblt n, hn⟩

theorem pos_Cc_antipodal {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hρa : ρ < avoid q) :
    0 < OneRadial q ρ μ 0 π Cc := by
  have hπ : π ∈ Icc 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  refine (pos_compactOutcome (μ := μ) (w := 0) hq hρ hπ).trans_le (measure_mono_ae ?_)
  filter_upwards [N20_1G.good hq (μ := μ) (w := 0) hρ hπ] with r hr hm
  exact mem_Cc_of_compact_at_real hr.2.2.1 (hm.2 hρa)

end IGBlueprint.Lib.N20_1
