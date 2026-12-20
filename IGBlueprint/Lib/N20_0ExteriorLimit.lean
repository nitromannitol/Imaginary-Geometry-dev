import IGBlueprint.Lib.N20_0ExteriorPullback
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_0

/-- The deterministic finite-chart input needed for the exterior pullback. -/
def exteriorGenerated (U : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, Continuous (radialTip (exteriorDriver U s)) ∧
    ∀ u : ℝ≥0, diskGenerated (exteriorDriver U s) u

def finiteExteriorTip (U : ℝ → ℝ) (s t : ℝ) : ℂ :=
  finiteExterior U s t (cis (-U t))

/-- The finite exterior tip is continuous from its initialization time. -/
theorem continuousOn_finiteExteriorTip {U : ℝ → ℝ} (hU : Continuous U)
    (hg : exteriorGenerated U) (s : ℝ) : ContinuousOn (finiteExteriorTip U s) (Ici s) := by
  let f (t : ℝ) := radialTip (exteriorDriver U s) (t - s).toNNReal
  have hf : Continuous f := (hg s).1.comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))
  have he (t : ℝ) (hst : s ≤ t) : f t = radialInv (exteriorDriver U s) (t - s).toNNReal (cis (-U t)) := by
    have ht : s + (↑(t - s).toNNReal : ℝ) = t := by
      rw [Real.coe_toNNReal _ (sub_nonneg.2 hst)]
      ring
    show radialInv (exteriorDriver U s) (t - s).toNNReal (cis (-U (s + (↑(t - s).toNNReal : ℝ)))) = _
    rw [ht]
  have hne (t : ℝ) (ht : t ∈ Ici s) : f t ≠ 0 := by
    rw [he t ht]
    exact radialInv_nonzero_on_closure (continuous_exteriorDriver hU s) ((hg s).2 _)
      (RadSew.mem_closure_D_cis _) (norm_pos_iff.1 (by rw [norm_cis]; exact zero_lt_one))
  have hcont : ContinuousOn (fun t => (Real.exp s : ℂ) * (f t)⁻¹) (Ici s) :=
    continuousOn_const.mul (hf.continuousOn.inv₀ hne)
  refine hcont.congr fun t ht => ?_
  change (Real.exp s : ℂ) * (radialInv (exteriorDriver U s) (t - s).toNNReal (cis (-U t)))⁻¹ =
    (Real.exp s : ℂ) * (f t)⁻¹
  rw [he t ht]

/-- Exterior charts converge uniformly even on the circle away from the pole in
the chart coordinate. -/
theorem exterior_charts_cauchy {U : ℝ → ℝ} (hU : Continuous U) (hg : exteriorGenerated U)
    (a : ℝ) : UniformCauchySeqOn (fun n : ℕ => fun p : ℝ × ℂ => finiteExterior U (-(n : ℝ)) p.1 p.2)
      atTop (Ici a ×ˢ (closure D \ {0})) := by
  refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
  have hl : Tendsto (fun s : ℝ => 10 * Real.exp s) atBot (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_atBot.const_mul (10 : ℝ)
  obtain ⟨v, hv⟩ := eventually_atBot.1 (hl.eventually (Iio_mem_nhds hε))
  obtain ⟨N, hN⟩ := exists_nat_ge (max (-v) (-a))
  refine ⟨N, fun m hm n hn p hp => ?_⟩
  have hvN : -(N : ℝ) ≤ v := by linarith [(le_max_left (-v) (-a)).trans hN]
  have haN : -(N : ℝ) ≤ a := by linarith [(le_max_right (-v) (-a)).trans hN]
  have hm' : -(m : ℝ) ≤ -(N : ℝ) := by linarith [show (N : ℝ) ≤ m from Nat.cast_le.2 hm]
  have hn' : -(n : ℝ) ≤ -(N : ℝ) := by linarith [show (N : ℝ) ≤ n from Nat.cast_le.2 hn]
  have ht : -(N : ℝ) ≤ p.1 := haN.trans hp.1
  rw [dist_eq_norm]
  exact (finiteExterior_compare hU hm' hn' ht ((hg _).2 _) ((hg _).2 _) ((hg _).2 _)
    hp.2.1 (by simpa using hp.2.2)).trans_lt (hv _ hvN)

/-- The uniform limit of the exterior charts satisfies the same composition
law, evaluated at the actual closed-disk radial transition. -/
theorem exists_exterior_limit {U : ℝ → ℝ} (hU : Continuous U) (hg : exteriorGenerated U) :
    ∃ F : ℝ → ℂ → ℂ,
      (∀ a : ℝ, TendstoUniformlyOn
        (fun n : ℕ => fun p : ℝ × ℂ => finiteExterior U (-(n : ℝ)) p.1 p.2)
        (fun p => F p.1 p.2) atTop (Ici a ×ˢ (closure D \ {0}))) ∧
      (∀ t : ℝ, ∀ z ∈ closure D, z ≠ 0 → ‖F t z - (Real.exp t : ℂ) / z‖ ≤ 5 * Real.exp t) ∧
      ∀ {s t : ℝ}, s ≤ t → ∀ z ∈ closure D, z ≠ 0 →
        F t z = F s (radialInv (exteriorDriver U s) (t - s).toNNReal z) := by
  let F (t : ℝ) (z : ℂ) := limUnder atTop fun n : ℕ => finiteExterior U (-(n : ℝ)) t z
  have hpt (t : ℝ) (z : ℂ) (hz : z ∈ closure D) (hz₀ : z ≠ 0) :
      Tendsto (fun n : ℕ => finiteExterior U (-(n : ℝ)) t z) atTop (𝓝 (F t z)) := by
    have hC : CauchySeq (fun n : ℕ => finiteExterior U (-(n : ℝ)) t z) := by
      refine Metric.cauchySeq_iff.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 (exterior_charts_cauchy hU hg t) ε hε
      exact ⟨N, fun m hm n hn => hN m hm n hn (t, z) ⟨mem_Ici.2 le_rfl, hz, hz₀⟩⟩
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hC
    have he : F t z = l := hl.limUnder_eq
    rwa [he]
  refine ⟨F, fun a => (exterior_charts_cauchy hU hg a).tendstoUniformlyOn_of_tendsto
    fun p hp => hpt p.1 p.2 hp.2.1 hp.2.2, ?_, ?_⟩
  · intro t z hz hz₀
    obtain ⟨N, hN⟩ := exists_nat_ge (-t)
    exact le_of_tendsto ((hpt t z hz hz₀).sub tendsto_const_nhds).norm
      (eventually_atTop.2 ⟨N, fun n hn => finiteExterior_difference hU
        (by linarith [show (N : ℝ) ≤ n from Nat.cast_le.2 hn]) ((hg _).2 _) hz hz₀⟩)
  · intro s t hst z hz hz₀
    let w := radialInv (exteriorDriver U s) (t - s).toNNReal z
    have hw : w ∈ closure D := RadSew.radialInv_mem_closure (continuous_exteriorDriver hU s) ((hg s).2 _).1 hz
    have hw₀ : w ≠ 0 := radialInv_nonzero_on_closure (continuous_exteriorDriver hU s) ((hg s).2 _) hz hz₀
    obtain ⟨N, hN⟩ := exists_nat_ge (-s)
    have he : (fun n : ℕ => finiteExterior U (-(n : ℝ)) t z) =ᶠ[atTop]
        (fun n : ℕ => finiteExterior U (-(n : ℝ)) s w) := by
      refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
      exact finiteExterior_comp hU (by linarith [show (N : ℝ) ≤ n from Nat.cast_le.2 hn]) hst
        ((hg _).2 _) ((hg _).2 _) hz
    exact tendsto_nhds_unique (hpt t z hz hz₀) ((hpt s w hw hw₀).congr' he.symm)

end IGBlueprint.Lib.N20_0
