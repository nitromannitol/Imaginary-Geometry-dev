import IGBlueprint.Lib.N20_0ExteriorLimit
import IGBlueprint.Lib.N20_1T

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_0

/-- A generated family of finite radial windows has one continuous exterior
trace limit. The bound at the entrance is in the original real capacity clock. -/
theorem exists_exterior_tip_limit {U : ℝ → ℝ} (hU : Continuous U) (hg : exteriorGenerated U) :
    ∃ F : ℝ → ℂ → ℂ, ∃ η : ℝ → ℂ, Continuous η ∧ Tendsto η atBot (𝓝 0) ∧
      (∀ t : ℝ, η t = F t (cis (-U t))) ∧
      (∀ a : ℝ, TendstoUniformlyOn (fun n : ℕ => finiteExteriorTip U (-(n : ℝ))) η atTop (Ici a)) ∧
      ∀ {s t : ℝ}, s ≤ t → ∀ z ∈ closure D, z ≠ 0 →
        F t z = F s (radialInv (exteriorDriver U s) (t - s).toNNReal z) := by
  obtain ⟨F, hF, hbound, hcomp⟩ := exists_exterior_limit hU hg
  let η (t : ℝ) := F t (cis (-U t))
  have hc (u : ℝ) : cis (-U u) ∈ closure D \ {0} :=
    ⟨RadSew.mem_closure_D_cis _, by rw [mem_singleton_iff]; exact norm_pos_iff.1 (by rw [norm_cis]; norm_num)⟩
  have htip (a : ℝ) : TendstoUniformlyOn (fun n : ℕ => finiteExteriorTip U (-(n : ℝ))) η atTop (Ici a) := by
    intro v hv
    filter_upwards [hF a v hv] with n hn t ht
    exact hn (t, cis (-U t)) ⟨ht, hc t⟩
  have hlim (t : ℝ) : ‖η t‖ ≤ 6 * Real.exp t := by
    let k := ((Real.exp t : ℝ) : ℂ) / cis (-U t)
    have hη := hbound t (cis (-U t)) (hc t).1 (hc t).2
    have hk : ‖k‖ = Real.exp t := by
      dsimp [k]
      rw [norm_div, norm_cis, div_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      ‖η t‖ = ‖(η t - k) + k‖ := by rw [sub_add_cancel]
      _ ≤ ‖η t - k‖ + ‖k‖ := norm_add_le _ _
      _ ≤ 6 * Real.exp t := by dsimp [η, k] at *; linarith
  refine ⟨F, η, ?_, ?_, fun _ => rfl, htip, hcomp⟩
  · refine continuous_iff_continuousAt.2 fun t => ?_
    let a := t - 1
    have ha : a < t := by dsimp [a]; linarith
    obtain ⟨N, hN⟩ := exists_nat_ge (-a)
    have hOn : ContinuousOn η (Ici a) := (htip a).continuousOn
      (eventually_atTop.2 ⟨N, fun n hn => (continuousOn_finiteExteriorTip hU hg (-(n : ℝ))).mono
        (Ici_subset_Ici.2 (by linarith [show (N : ℝ) ≤ n from Nat.cast_le.2 hn]))⟩).frequently
    exact (hOn t (mem_Ici.2 ha.le)).continuousAt (Ici_mem_nhds ha)
  · apply tendsto_zero_iff_norm_tendsto_zero.2
    have he : Tendsto (fun t : ℝ => 6 * Real.exp t) atBot (𝓝 0) := by
      simpa only [mul_zero] using Real.tendsto_exp_atBot.const_mul (6 : ℝ)
    exact squeeze_zero (fun _ => norm_nonneg _) hlim he

/-- A measurable physical tip candidate for a driven exterior chart. On samples
having the generated finite windows, it is the tip limit constructed above. -/
def exteriorTipM (U : ℝ → ℝ) (t : ℝ) : ℂ :=
  limUnder atTop fun n : ℕ => (Real.exp (-(n : ℝ)) : ℂ) *
    (N20_1T.tipM (t + (n : ℝ)).toNNReal (exteriorDriver U (-(n : ℝ))))⁻¹

theorem measurable_exteriorTipM (t : ℝ) : Measurable (fun U : ℝ → ℝ => exteriorTipM U t) := by
  refine (StronglyMeasurable.limUnder (l := atTop) (fun n => ?_)).measurable
  have hm : Measurable (fun U : ℝ → ℝ => exteriorDriver U (-(n : ℝ))) :=
    Measurable.of_eval fun u => (measurable_pi_apply (-(n : ℝ) + (u : ℝ))).neg
  exact (measurable_const.mul (((N20_1T.measurable_tipM _).comp hm).inv)).stronglyMeasurable

theorem exteriorTipM_eq {U : ℝ → ℝ} (hU : Continuous U) (hg : exteriorGenerated U)
    {η : ℝ → ℂ} (hη : ∀ a : ℝ, TendstoUniformlyOn (fun n : ℕ => finiteExteriorTip U (-(n : ℝ))) η atTop (Ici a)) :
    exteriorTipM U = η := by
  funext t
  have hl := (hη t).tendsto_at (mem_Ici.2 le_rfl)
  obtain ⟨N, hN⟩ := exists_nat_ge (-t)
  have he : (fun n : ℕ => finiteExteriorTip U (-(n : ℝ)) t) =ᶠ[atTop]
      (fun n : ℕ => (Real.exp (-(n : ℝ)) : ℂ) *
        (N20_1T.tipM (t + (n : ℝ)).toNNReal (exteriorDriver U (-(n : ℝ))))⁻¹) := by
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have ht : -(n : ℝ) ≤ t := by linarith [show (N : ℝ) ≤ n from Nat.cast_le.2 hn]
    have hu : -(n : ℝ) + (↑(t + (n : ℝ)).toNNReal : ℝ) = t := by
      rw [Real.coe_toNNReal _ (by linarith)]
      ring
    change finiteExteriorTip U (-(n : ℝ)) t = (Real.exp (-(n : ℝ)) : ℂ) *
      (N20_1T.tipM (t + (n : ℝ)).toNNReal (exteriorDriver U (-(n : ℝ))))⁻¹
    rw [N20_1T.tipM_eq (continuous_exteriorDriver hU _) ((hg _).2 _)]
    simp only [finiteExteriorTip, finiteExterior, radialTip, exteriorDriver, sub_neg_eq_add, hu]
  exact (hl.congr' he).limUnder_eq

end IGBlueprint.Lib.N20_0
