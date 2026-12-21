import IGBlueprint.Lib.N4_1ActualDriverClock
import IGBlueprint.Lib.N4_1PassiveConjugation

/-! Actual driver correspondence and actual capacity speed, with the
canonical full chart on the whole stopped capacity interval. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 400000 in
theorem actual_composite_driver_data {W V U : ℝ → ℝ} {a : ℝ} {vk : ℝ≥0 → ℝ} {T S : ℝ≥0}
    (hTS : T < S) (hP : PullData (fun t => W t) vk a (S : ℝ≥0∞))
    (hVeq : ∀ t ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), V t = newDrv a (fun t => W t) vk t.toNNReal)
    (hhullT : fwdHull V (clk (rate a (fun t => W t) vk) T) = Sec7.targetChange a '' fwdHull W T)
    {K : Set ℂ} (hE : ∀ t ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), IsHPHull (obstacle V K t))
    {δ : ℝ} (hδ : 0 < δ) (hd : ∀ t ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), Disjoint (ball (V t : ℂ) δ) (obstacle V K t))
    {s : ℝ → ℝ} (hlim : ∀ t ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), Tendsto (mapOut (obstacle V K t))
      (𝓝[H] (V t : ℂ)) (𝓝 (U (s t) : ℂ)))
    (hrate : ∀ t ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), ∀ ρ > 0, ∀ Rext : ℂ → ℂ,
      DifferentiableOn ℂ Rext (ball (V t : ℂ) ρ) → EqOn Rext (mapOut (obstacle V K t)) (ball (V t : ℂ) ρ ∩ H) →
      HasDerivWithinAt s ((deriv Rext (V t)).re^2) (Icc 0 (clk (rate a (fun t => W t) vk) T)) t) :
    let C := clk (rate a (fun t => W t) vk)
    let F := fun t => reflectMapOut (mapOut (obstacle V K (C t))) ∘ mobC a (fun t => W t) vk t
    (∀ t ∈ Icc 0 (T : ℝ), F t (W t : ℂ) = (U (s (C t)) : ℂ) ∧
      0 < (deriv (F t) (W t)).re ∧ deriv (F t) (W t) = ((deriv (F t) (W t)).re : ℂ)) ∧
    ∀ t ∈ Ioo 0 (T : ℝ), HasDerivAt (s ∘ C) ((deriv (F t) (W t)).re^2) t := by
  intro C F
  have hTS' : (T : ℝ≥0∞) < (S : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hTS
  have hsep := hP.sep.isSep_of_lt hTS'
  have hR := hsep.isRate hP.pos
  have hCT : MapsTo C (Icc 0 (T : ℝ)) (Icc 0 (C T)) := fun t ht =>
    ⟨hR.clk_nonneg ht,(hR.clk_le_clk ht ⟨T.coe_nonneg,le_rfl⟩).2 ht.2⟩
  have hmap : ∀ t ∈ Icc 0 (T : ℝ), mobC a (fun t => W t) vk t (W t : ℂ) = (V (C t) : ℂ) := by
    intro t ht
    have h := (actual_passive_conjugation hTS hP hVeq hhullT (t := t.toNNReal) (Real.toNNReal_le_iff_le_coe.2 ht.2)).2.1
    simpa only [Real.coe_toNNReal _ ht.1] using h
  constructor
  · intro t ht
    have h := composite_driver_derivative hP.pos hsep ht (hE _ (hCT ht)) (isMapOut_mapOut (hE _ (hCT ht))) hδ
      (hd _ (hCT ht)) (by simpa only [Real.coe_toNNReal _ ht.1] using hmap t ht) (hlim _ (hCT ht))
    simpa only [Real.coe_toNNReal _ ht.1] using h
  · intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have hCt : C t ∈ Ioo 0 (C T) := by
      refine ⟨?_,hR.strictMonoOn_clk ht' ⟨T.coe_nonneg,le_rfl⟩ ht.2⟩
      have h := hR.strictMonoOn_clk ⟨le_rfl,T.coe_nonneg⟩ ht' ht.1
      simpa only [clk_zero] using h
    let R := mapOut (obstacle V K (C t))
    have hE' := hE _ (hCT ht')
    have hR' : IsMapOut (obstacle V K (C t)) R := isMapOut_mapOut hE'
    have hRp := reflectMapOut_protected hE' hR' hδ (hd _ (hCT ht'))
    have hReq : EqOn (reflectMapOut R) R (ball (V (C t) : ℂ) (δ/2) ∩ H) := fun z hz => reflectMapOut_of_pos R hz.2
    have hclock := (hrate _ (hCT ht') (δ/2) (by positivity) (reflectMapOut R) hRp.1 hReq).hasDerivAt
      (mem_of_superset (Ioo_mem_nhds hCt.1 hCt.2) Ioo_subset_Icc_self)
    have h := composite_driver_clock hP.pos hsep ht hE' hR' hδ (hd _ (hCT ht'))
      (by simpa only [Real.coe_toNNReal _ ht.1.le] using hmap t ht') hclock
    simpa only [Real.coe_toNNReal _ ht.1.le] using h

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.actual_composite_driver_data
