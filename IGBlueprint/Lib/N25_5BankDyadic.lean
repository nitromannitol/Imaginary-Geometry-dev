import IGBlueprint.Lib.N25_5BankMoments
import IGBlueprint.Lib.N25_5BankTests
import IGBlueprint.Lib.N25_5BankProbeRead

/-! The original dyadic bank tests converge to zero almost surely for
each fixed transverse reading. Countable intersections will be taken
only over the full-disk determining tests used in weak harmonicity. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal
open IGBlueprint LQGMetric QuantumZipper

namespace IGBlueprint.Lib.N25_5BankDyadic

open N25_5BankMoments N25_5BankTests N25_5BankProbeRead N26_6

/-- An eventual geometric bound on square moments gives almost-sure
convergence along the whole dyadic sequence. -/
theorem ae_tendsto_zero_of_geometric_sq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY : ∀ n, AEMeasurable (Y n) P) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ᶠ n : ℕ in atTop, (∫⁻ ω, ENNReal.ofReal ((Y n ω)^2) ∂P) ≤ C*((2:ℝ≥0∞)⁻¹)^n) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let F (n : ℕ) (ω : Ω) := ENNReal.ofReal ((Y (n+N) ω)^2)
  have hF (n : ℕ) : AEMeasurable (F n) P := ENNReal.measurable_ofReal.comp_aemeasurable ((hY _).pow_const 2)
  have hsum : (∫⁻ ω, ∑' n, F n ω ∂P) ≠ ⊤ := by
    rw [lintegral_tsum hF]
    refine ne_top_of_le_ne_top (b := C*∑' n : ℕ, ((2:ℝ≥0∞)⁻¹)^n) ?_ ?_
    · rw [ENNReal.tsum_geometric]
      exact ENNReal.mul_ne_top hC (by norm_num)
    · rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun n => (hN (n+N) (Nat.le_add_left _ _)).trans ?_
      rw [pow_add]
      have hN1 : ((2:ℝ≥0∞)⁻¹)^N ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      calc
        _ ≤ C*(((2:ℝ≥0∞)⁻¹)^n*1) := by gcongr
        _ = _ := by rw [mul_one]
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hF) hsum] with ω hω
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have hsq : Tendsto (fun n => (Y (n+N) ω)^2) atTop (𝓝 0) := by
    change Tendsto (fun n => (ENNReal.ofReal ((Y (n+N) ω)^2)).toReal) atTop (𝓝 (0:ℝ≥0∞).toReal) at hreal
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_zero] using hreal
  have habs := (Real.continuous_sqrt.tendsto 0).comp hsq
  apply (tendsto_add_atTop_iff_nat N).1
  apply tendsto_zero_iff_norm_tendsto_zero.2
  change Tendsto (fun n => Real.sqrt ((Y (n+N) ω)^2)) atTop (𝓝 (Real.sqrt 0)) at habs
  simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.norm_eq_abs] using habs

/-- Exact dyadic bank probe moments are summable, using the actual collar
bound and the ordinary squared norm of the transverse product. -/
theorem ae_bankTest_tendsto_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hρr : ρ < r)
    {D : Ω → Fld (hCap r)} (hD : AEMeasurable D P) (hMom : CollarMoment P D C)
    {ψ : ℝ → ℝ} (hψ : smoothReal ψ) (hψS : tsupport ψ ⊆ Ioo (-ρ) ρ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => D ω (bankTest (hCap r) ψ n)) atTop (𝓝 0) := by
  obtain ⟨ρ',hρρ',hρ'r⟩ := exists_between hρr
  obtain ⟨s,hρ's,hsr⟩ := exists_between hρ'r
  let K := 4*C*(∫ x in -ρ..ρ, (ψ x)^2)*(∫ y in (0:ℝ)..1, (bb y)^2)
  have hK : 0 ≤ K := by
    dsimp only [K]
    have h1 : 0 ≤ ∫ x in -ρ..ρ, (ψ x)^2 := intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
    have h2 : 0 ≤ ∫ y in (0:ℝ)..1, (bb y)^2 := intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
    positivity
  apply ae_tendsto_zero_of_geometric_sq (fun n => (measurable_distOn_apply (bankTest (hCap r) ψ n)).comp_aemeasurable hD)
      (C := ENNReal.ofReal K) ENNReal.ofReal_ne_top
  have hlim := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num))
  have hlim' : Tendsto (fun n : ℕ => 2*((2:ℝ)^n)⁻¹) atTop (𝓝 0) := by simpa using hlim.const_mul 2
  filter_upwards [hlim'.eventually (gt_mem_nhds (sub_pos.2 hρ's))] with n hn
  let d : ℝ := 2^n
  have hd : 0 < d := by dsimp [d]; positivity
  have hn' : ρ'+2*d⁻¹ < s := by dsimp [d] at *; linarith
  have hnr : ρ+d⁻¹ < r := by linarith [inv_pos.2 hd]
  let O : Set ℂ := {z | |z.re| < ρ' ∧ 0 < z.im ∧ z.im < 2*d⁻¹}
  have hO : IsOpen O := (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
  have hρ'0 : 0 ≤ ρ' := hρ.trans hρρ'.le
  have hRect' := bankRect_subset_ball hρ'0 (show (0:ℝ) ≤ 2*d⁻¹ by positivity) hn'
  have hOR : O ⊆ N25_5BankRectangle.bankRect (-ρ') ρ' (2*d⁻¹) := fun z hz =>
    ⟨⟨(abs_lt.1 hz.1).1,(abs_lt.1 hz.1).2.le⟩,⟨hz.2.1,hz.2.2.le⟩⟩
  have hOV : O ⊆ points (hCap r) := by
    intro z hz
    change z ∈ interior (halfDisk r)
    have hD : IsOpen (halfDisk r) := isOpen_H.inter isOpen_ball
    rw [hD.interior_eq]
    exact ⟨hz.2.1,ball_subset_ball hsr.le (hRect' (hOR hz))⟩
  have hφ := bankTest_exact hρ hψ hψS (n := n) hnr
  have hS : tsupport (bankTest (hCap r) ψ n) ⊆ O := by
    rw [hφ]
    intro z hz
    obtain ⟨hx,hy⟩ := transverse_support hd hψS hz
    exact ⟨(abs_lt.2 (hψS hx)).trans hρρ',(by positivity : 0 < 1/(2*d)).trans_le hy.1,
      hy.2.trans_lt (by linarith [inv_pos.2 hd])⟩
  have hbound := hMom (a := -ρ') (b := ρ') (e := 2*d⁻¹) (s := s) (by linarith)
    (by positivity) hsr hRect' hO hOV hOR (bankTest (hCap r) ψ n) hS
  refine hbound.trans ?_
  rw [hφ,transverse_integral_sq hρ hd hψ.continuous hψS]
  have heq : C*(2*d⁻¹)^2*(d*(∫ x in -ρ..ρ, (ψ x)^2)*(∫ y in (0:ℝ)..1, (bb y)^2)) = K*d⁻¹ := by
    dsimp only [K]
    field_simp [hd.ne']
    <;> ring
  rw [heq,ENNReal.ofReal_mul hK,ENNReal.ofReal_inv_of_pos hd]
  dsimp [d]
  rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,ENNReal.inv_pow]

end IGBlueprint.Lib.N25_5BankDyadic
