import IGBlueprint.Lib.N4_1BVTails

/-! Pointwise exponential moments and boundary vanishing for a harmonic process whose
pairing moments are dominated by the half-plane Markov projection. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal

namespace IGBlueprint.Lib.N4_1BVPoint

open IGBlueprint IGBlueprint.Lib.N4_1 InteractingSLE.GFF InnerProductSpace
open QuantumZipper (zeroGFFTestCov)
open QuantumZipper.CA.Koebe (koebeCovConst koebeDistExp koebeCovConst_pos koebeDistExp_pos)
open IGBlueprint.Lib.N4_1BVTails

/-- The pairing moment bound yields the standard pointwise bound for a normalized
radial bump in the half-plane. -/
theorem exists_point_bump_bound {U : Window} (hUH : U ≤ hWin) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Fld U}
    (hmgf : ∀ (ρ : Test U) (lam : ℝ),
      ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * Y ω ρ)) ∂P ≤
        ENNReal.ofReal (Real.exp (lam^2 * (zeroGFFTestCov H ρ ρ - zeroGFFTestCov (points U) ρ ρ)/2)))
    {x : ℂ} (hx : x ∈ H) {R : ℝ} (hR : 0 < R) (hRU : ∀ y ∈ H, dist y x < R → y ∈ points U)
    (ht : koebeScale H x R ≤ 1/4) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (hB : closedBall x δ ⊆ (U : Set ℂ)), ∀ lam : ℝ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (Y ω (bumpTest x hδ hB) / (δ^2*bumpMass)))) ∂P ≤
        ENNReal.ofReal (Real.exp (2*lam^2*koebeScale H x R)) := by
  let d := infDist x Hᶜ
  let τ := koebeScale H x R
  have hd0 : 0 < d :=
    (IsClosed.notMem_iff_infDist_pos QuantumZipper.isOpen_H.isClosed_compl ⟨0,by simp [H,QuantumZipper.H]⟩).1
      (fun h => h hx)
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos (by have := koebeCovConst_pos; positivity) _
  have hdR : d < R := infDist_lt_of_koebeScale_le hR ht
  let δ := τ*d/2
  have hδ : 0 < δ := by positivity
  have hδd : δ < d := by
    change τ*d/2 < d
    change τ ≤ 1/4 at ht
    nlinarith
  have hB : closedBall x δ ⊆ (U : Set ℂ) := by
    intro y hy
    have hyx := (mem_closedBall.1 hy).trans_lt hδd
    have hyH : y ∈ H := by
      by_contra h
      have := infDist_le_dist_of_mem (x := x) (show y ∈ Hᶜ from h)
      rw [dist_comm] at this
      exact (not_lt_of_ge this) hyx
    exact hRU y hyH (hyx.trans hdR)
  refine ⟨δ,hδ,hB,?_⟩
  intro lam
  let ρ := bumpTest x hδ hB
  let ρH : Test hWin := bumpTest x hδ (hB.trans hUH)
  have hρH : ⇑ρH = ⇑ρ := rfl
  have hmass : ∫ y, ρ y = δ^2*bumpMass := by rw [show (ρ : ℂ → ℝ) = bumpFun x δ from rfl]; exact integral_bumpFun hδ
  have hm0 : 0 < δ^2*bumpMass := by have := bumpMass_pos; positivity
  have hHne : H ≠ univ := by
    intro h
    have hz : (0 : ℂ) ∈ H := h.symm ▸ mem_univ _
    simp [H,QuantumZipper.H] at hz
  have hvar := zeroGFFTestCov_sub_le_of_dist hUH isConnected_H InteractingSLE.isSimplyConnected_H hHne
    hx hR hRU ht ρH ρ hρH.symm (fun y => bumpFun_nonneg x δ y) (fun y hy => by
      by_contra hge
      push Not at hge
      change τ*d ≤ dist y x at hge
      have hδle : δ ≤ τ*d := by dsimp [δ]; nlinarith [mul_pos hτ0 hd0]
      exact hy (bumpFun_eq_zero hδ (hδle.trans hge)))
  rw [hρH,hmass] at hvar
  have he (ω : Ω) : lam * (Y ω ρ / (δ^2*bumpMass)) = (lam/(δ^2*bumpMass)) * Y ω ρ := by ring
  change (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (Y ω ρ / (δ^2*bumpMass)))) ∂P) ≤ _
  simp_rw [he]
  refine (hmgf ρ (lam/(δ^2*bumpMass))).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  calc (lam/(δ^2*bumpMass))^2 * (zeroGFFTestCov H ρ ρ - zeroGFFTestCov (points U) ρ ρ)/2
      ≤ (lam/(δ^2*bumpMass))^2 * (4*τ*(δ^2*bumpMass)^2)/2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvar (sq_nonneg _)) (by norm_num)
    _ = 2*lam^2*τ := by
      field_simp [ne_of_gt hδ,ne_of_gt bumpMass_pos]
      <;> ring

/-- The dominated harmonic process vanishes at all contacts in a smaller normalized
half-plane patch. The statement holds for every harmonic representative. -/
theorem ae_tendsto_of_pulled_mgf {U : Window} (hUH : U ≤ hWin) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Fld U} (hYm : Measurable Y)
    (hYrep : ∀ᵐ ω ∂P, ∃ g, IsHarmRep U (restrictDist U (Y ω)) g)
    (hmgf : ∀ (ρ : Test U) (lam : ℝ),
      ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * Y ω ρ)) ∂P ≤
        ENNReal.ofReal (Real.exp (lam^2 * (zeroGFFTestCov H ρ ρ - zeroGFFTestCov (points U) ρ ρ)/2)))
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hcR : ∀ y ∈ H, dist y c < 4*R → y ∈ points U) :
    ∀ᵐ ω ∂P, ∀ g, IsHarmRep U (restrictDist U (Y ω)) g →
      ∀ z₀ ∈ frontier H, dist z₀ c < R → Tendsto g (𝓝[points U] z₀) (𝓝 0) := by
  obtain ⟨S,G,hSm,hPS,hGm,hSrep,hG⟩ := exists_measurable_harmonic_version (U := U) (D := U)
    le_rfl hYm hYrep
  have hSae : S ∈ ae P := mem_ae_iff.2 hPS
  have hGharm : ∀ᵐ ω ∂P, InnerProductSpace.HarmonicOnNhd (fun z => G (ω,z)) U := by
    filter_upwards [hSae] with ω hω
    obtain ⟨g,hg⟩ := hSrep ω hω
    intro z hz
    apply (harmonicAt_congr_nhds ?_).mpr (hg.1 z hz)
    filter_upwards [U.isOpen.mem_nhds hz] with y hy
    exact hG ω hω g hg y hy
  have hMom (y : ℂ) (hy : y ∈ H) (hyc : dist y c < 3*R) (ht : koebeScale H y R ≤ 1/4) (lam : ℝ) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (lam*G (ω,y))) ∂P ≤
        ENNReal.ofReal (Real.exp (2*lam^2*koebeScale H y R)) := by
    have hRU (z : ℂ) (hz : z ∈ H) (hzy : dist z y < R) : z ∈ points U :=
      hcR z hz (by have := dist_triangle z y c; linarith)
    obtain ⟨δ,hδ,hB,hbound⟩ := exists_point_bump_bound hUH hmgf hy hR hRU ht
    have hyU : y ∈ points U := hB (mem_closedBall_self hδ.le)
    refine le_of_eq_of_le (lintegral_congr_ae ?_) (hbound lam)
    filter_upwards [hSae] with ω hω
    obtain ⟨g,hg⟩ := hSrep ω hω
    have hpoint := apply_bumpTest_of_isHarmRep (U := U) (D := U) le_rfl hg hδ hB
    rw [hG ω hω g hg y hyU,hpoint,mul_div_cancel_right₀ _ (by have := bumpMass_pos; positivity)]
  have hbound := ae_tendsto_patch_of_mgf (U := U) (D := hWin) hGm hGharm hUH hR hcR hMom
  filter_upwards [hbound,hSae] with ω hω hSω g hg z₀ hz₀ hz₀c
  refine (hω z₀ hz₀ hz₀c).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact hG ω hSω g hg z hz

end IGBlueprint.Lib.N4_1BVPoint
