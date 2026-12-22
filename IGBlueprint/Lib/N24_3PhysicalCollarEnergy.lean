import IGBlueprint.Lib.N24_3EnergyApprox
import IGBlueprint.Lib.N24_3CollarLocalEnergy
import IGBlueprint.Lib.N24_3GroundedTransfer

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace IGBlueprint.Lib.N24_3
open scoped Classical
open IGBlueprint SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
open N30_2EnergyTesting N30_2MultiplierRiesz

/-- A target plateau pulls back to an actual smooth compact source
plateau. The source and target cutoffs agree at every physical
corresponding point, including all bounded pockets. -/
theorem pull_plateau_through_chart {c : InteriorChart} (hc : c.good)
    {K L : Set ℂ} (hKU : K⊆points c.U) (hKL : c.f '' K=L)
    {ψ' : ℂ→ℝ} (hψ' : plateau L c.V ψ' 1) :
    ∃ ψ : ℂ→ℝ,plateau K c.U ψ 1 ∧
      ∀ z∈points c.V,ψ (c.g z)=ψ' z := by
  obtain ⟨hf,hg⟩ := chart_bijections hc
  let f : zsSub c.V := ⟨ψ',hψ'.1,hψ'.2.1,hψ'.2.2.1⟩
  let φ := energyPullTest hf f
  let ψ := φ.1
  have hψ (z : ℂ) (hz : z∈points c.U) : ψ z=ψ' (c.f z) := by
    change (if z∈points c.U then ψ' (c.f z) else 0)=_
    rw [if_pos hz]
  obtain ⟨O,hO,hLO,hOne⟩ := hψ'.2.2.2
  let O' := points c.U∩c.f⁻¹' O
  have hO' := hf.1.continuousOn.isOpen_inter_preimage c.U.isOpen hO
  have hKO : K⊆O' := fun z hz=>⟨hKU hz,hLO (hKL ▸ mem_image_of_mem c.f hz)⟩
  refine ⟨ψ,⟨φ.2.1,φ.2.2.1,φ.2.2.2,O',hO',hKO,fun z hz=>?_⟩,?_⟩
  · rw [hψ z hz.1]
    exact hOne hz.2
  · intro z hz
    rw [hψ (c.g z) (hg.2.mapsTo hz),hc.2.2.2.2.2.1.2 hz]

/-- Pulling smooth zero-circle energy approximants to the actual
physical exterior and extending them by zero to the whole survival
window preserves their representative on ambient tests crossing
the exterior's boundary. The proof uses the explicit bounded
height cutoffs, including on the discarded pockets. -/
theorem physical_collar_energyRep {D₀ E W : Window} (hED : E≤D₀)
    (hD : ZBAdmissible D₀) (hDne : (points D₀).Nonempty)
    {J : ℂ→ℂ} (hJ : IsConformalBijection J (points E) (points W))
    {G : ℂ→ℝ} (hG : SmoothCut W diskHeight G)
    (hWD : points W⊆D)
    {M : ℝ} (hM : 0≤M) (hBound : ∀ z∈points W,|G z|≤M)
    {δ : ℂ→ℝ} (hδ : ∀ z∈points E,δ z=G (J z))
    (hδzero : ∀ z∈points D₀\points E,δ z=0) :
    ∃ v : gradClosure D₀ (zeroSpace D₀),EnergyRep v δ := by
  obtain ⟨v,hv⟩ := exists_tendsto_gradFeat_heightCut hG
  let f : ℕ→ zsSub W := fun n=>⟨heightCut diskHeight G n,heightCut_zeroSpace hG n⟩
  have hvm : v∈gradClosure W (zeroSpace W) :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hv
      (Eventually.of_forall fun n=>(gradLin W (f n)).2)
  let v' : gradClosure W (zeroSpace W) := ⟨v,hvm⟩
  have hv' : Tendsto (fun n=>gradLin W (f n)) atTop (𝓝 v') := tendsto_subtype_rng.2 hv
  let g : ℕ→ zsSub E := fun n=>energyPullTest hJ (f n)
  let w := pullEnergy hJ v'
  have hw : Tendsto (fun n=>gradLin E (g n)) atTop (𝓝 w) := by
    have he := (pullEnergy hJ).continuous.continuousAt.tendsto.comp hv'
    simpa only [g,Function.comp_def,pullEnergy_gradLin] using he
  refine ⟨N30_2EnergyDistribution.inclEnergy hED w,ambient_energyRep_of_approx hED hD hDne g w hw δ ?_⟩
  intro φ
  have hgf (n : ℕ) (z : ℂ) : (g n).1 z=if z∈points E then heightCut diskHeight G n (J z) else 0 := rfl
  apply tendsto_integral_of_dominated_convergence (fun z=>M*‖φ z‖)
  · intro n
    exact ((g n).2.1.continuous.mul φ.continuous).aestronglyMeasurable
  · exact ((φ.continuous.norm).integrable_of_hasCompactSupport φ.hasCompactSupport.norm).const_mul _
  · refine fun n=>Eventually.of_forall fun z=>?_
    rw [hgf n z]
    split_ifs with hz
    · rw [norm_mul,Real.norm_eq_abs,heightCut,abs_mul]
      have h := mul_le_mul (hBound _ (hJ.2.mapsTo hz)) (heightLift_abs_le diskHeight n (J z))
        (abs_nonneg _) hM
      simpa only [mul_one] using mul_le_mul_of_nonneg_right h (norm_nonneg (φ z))
    · simp [hM,norm_nonneg]
      exact mul_nonneg hM (abs_nonneg _)
  · refine Eventually.of_forall fun z=>?_
    by_cases hz : z∈points E
    · have hpos := (positive_diskHeight (J z)).2 (hWD (hJ.2.mapsTo hz))
      obtain ⟨N,hN⟩ := heightCut_eventually_eq diskHeight G hG.heightSmooth.continuous hpos
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      simp only [hgf n z,if_pos hz,(hN n hn).eq_of_nhds,hδ z hz]
    · have hzero : δ z*φ z=0 := by
        by_cases hz' : z∈points D₀
        · rw [hδzero z ⟨hz',hz⟩,zero_mul]
        · rw [image_eq_zero_of_notMem_tsupport (fun hh=>hz' (φ.tsupport_subset hh)),mul_zero]
      rw [hzero]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun n=>by simp only [hgf n z,if_neg hz,zero_mul])

end IGBlueprint.Lib.N24_3
