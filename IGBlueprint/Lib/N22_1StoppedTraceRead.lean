import IGBlueprint.Lib.N20_0ExteriorTip
import IGBlueprint.Lib.N20_0Driver
import IGBlueprint.Lib.N20_0TraceUnique

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N22_1
open N20_0

open SphereRiemann

/-- The finite-radius trace approximation differs from the actual generated
whole-plane trace by at most the reciprocal chart error at its start. -/
theorem trace_finiteExteriorTip_distance_to {a : PlaneRay} {T : ℝ} (ha : a.geometricTo T) {s t : ℝ} (ht : t≤T)
    (hst : s ≤ t) : ‖a.η t - finiteExteriorTip a.U s t‖ ≤ 5 * Real.exp s := by
  let u := (t - s).toNNReal
  have hu : (u : ℝ) = t - s := Real.coe_toNNReal _ (sub_nonneg.2 hst)
  have he : s + (u : ℝ) = t := by rw [hu]; ring
  have hstep := (ha.2.2.2 s (hst.trans ht)).2.2.2 u (he.le.trans ht)
  let z := (a.inward s).tip u
  have hsub : radialDomain (a.inward s).W u ⊆ D := N20_1.radialDomain_subset
  have hz : z ∈ closure D := closure_mono hsub (N20_2.radialTip_mem_closure hstep.1)
  have hAz : a.inv s (pt z) = pt (a.η t) := by simpa only [he] using hstep.2.1
  have hz₀ : z ≠ 0 := by
    intro h
    have hA₀ : a.inv s (pt 0) = pole := ((ha.2.2.2 s (hst.trans ht)).2.1.1).2.1
    rw [h, hA₀] at hAz
    exact pt_ne_pole _ hAz.symm
  have htip := (radial_geometry_of_cis (inward_cis_exteriorDriver a s)).2.2.2
  have hz' : z = radialInv (exteriorDriver a.U s) u (cis (-a.U t)) := by
    show radialTip (a.inward s).W u = _
    rw [htip]
    simp only [radialTip, exteriorDriver, he]
  have hF : finiteExteriorTip a.U s t = (Real.exp s : ℂ) / z := by
    unfold finiteExteriorTip finiteExterior
    rw [hz', div_eq_mul_inv]
  rw [hF]
  simpa only [hAz, value_pt] using (KoebeAreaBound.exterior_estimates (ha.2.2.2 s (hst.trans ht)).2.1.1 (mem_insert _ _)).2 z hz hz₀

/-- The track of a generated ray is the measurable limit read from its driver. -/
theorem exteriorTipM_eq_geometricTo {a : PlaneRay} {T : ℝ} (ha : a.geometricTo T)
    (hU : Continuous a.U) {t : ℝ} (ht : t≤T) : exteriorTipM a.U t = a.η t := by
  have he : (fun n : ℕ => finiteExteriorTip a.U (-(n : ℝ)) t) =ᶠ[atTop]
      (fun n => (Real.exp (-(n : ℝ)) : ℂ) *
        (N20_1T.tipM (t + (n : ℝ)).toNNReal (exteriorDriver a.U (-(n : ℝ))))⁻¹) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (-t)
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    let s : ℝ := -(n : ℝ)
    let u := (t + (n : ℝ)).toNNReal
    have hst : s ≤ t := by dsimp [s]; linarith [show (N : ℝ) ≤ n from Nat.cast_le.2 hn]
    have hu : (u : ℝ) = t + n := Real.coe_toNNReal _ (by dsimp [s] at hst; linarith)
    have hsu : s + (u : ℝ) = t := by dsimp [s]; rw [hu]; ring
    have hg := (ha.2.2.2 s (hst.trans ht)).2.2.2 u (hsu.le.trans ht)
    have hg' := (diskGenerated_of_cis (inward_cis_exteriorDriver a s) u).1 hg.1
    have htt : radialTip (exteriorDriver a.U s) u =
        radialInv (exteriorDriver a.U s) u (cis (-a.U t)) := by
      simp only [radialTip, exteriorDriver, hsu]
    change finiteExteriorTip a.U s t = (Real.exp s : ℂ) * (N20_1T.tipM u (exteriorDriver a.U s))⁻¹
    rw [N20_1T.tipM_eq (continuous_exteriorDriver hU s) hg', htt]
    simp only [finiteExteriorTip, finiteExterior, s, u, sub_neg_eq_add]
  have hl : Tendsto (fun n : ℕ => finiteExteriorTip a.U (-(n : ℝ)) t) atTop (𝓝 (a.η t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hexp : Tendsto (fun n : ℕ => 5 * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).const_mul 5
      simpa only [Function.comp_def, mul_zero] using h
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hexp.eventually (Iio_mem_nhds hε))
    obtain ⟨N, hN⟩ := exists_nat_ge (-t)
    refine ⟨max M N, fun n hn => ?_⟩
    have hnN : (N : ℝ) ≤ n := Nat.cast_le.2 ((le_max_right _ _).trans hn)
    have hst : -(n : ℝ) ≤ t := by linarith
    rw [dist_eq_norm, norm_sub_rev]
    exact (trace_finiteExteriorTip_distance_to ha ht hst).trans_lt (hM _ ((le_max_left _ _).trans hn))
  exact (hl.congr' he).limUnder_eq

end IGBlueprint.Lib.N22_1
