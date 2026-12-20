import IGBlueprint.Lib.N21_1
import IGBlueprint.Lib.N21_2EarlyMean
import IGBlueprint.Lib.N21_2EarlyCov

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3

theorem jCoord_eq_cInv {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {z : ℂ} (hz : z∈e.exterior s) :
    e.jCoord s z=cInv e s z⁻¹ := by
  have hw := jCoord_mem hf hz
  have h := cInv_spec hf (e.jCoord s z) hw.1
  rw [recipChart_eq hf hw,chart_jCoord hf hz] at h
  exact h.symm

/-- Every compact physical set away from zero is eventually in the
exterior, uniformly deep inside its normalized reciprocal disk. -/
theorem early_jCoord_uniform {e : PlaneRay} (he : e.generated)
    {K : Set ℂ} (hK : IsCompact K) (h0 : 0∉K) (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ s : ℝ in atBot,∀ z∈K,z∈e.exterior s ∧ ‖e.jCoord s z‖<δ := by
  have hInvC : ContinuousOn (fun z : ℂ=>‖z⁻¹‖) K :=
    (continuousOn_inv₀.mono fun z hz=>mem_compl_singleton_iff.2 (fun h=>h0 (h ▸ hz))).norm
  obtain ⟨M,hM⟩ := (hK.image_of_continuousOn hInvC).bddAbove
  let N := max M 1
  have hN : 0<N := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hN' (z : ℂ) (hz : z∈K) : ‖z⁻¹‖≤N := (hM (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  have hR : ∀ᶠ s : ℝ in atBot,N≤Real.exp (-s)/16 :=
    ((Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).atTop_div_const (by norm_num : (0:ℝ)<16)).eventually_ge_atTop N
  let C := N+8*N4_5U.kC*N^2
  have hC : 0<C := by dsimp [C];have := N4_5U.kC_pos;positivity
  have hE : ∀ᶠ s : ℝ in atBot,Real.exp s < min 1 (δ/C) :=
    Real.tendsto_exp_atBot.eventually (gt_mem_nhds (lt_min zero_lt_one (div_pos hδ hC)))
  filter_upwards [hR,hE] with s hs hs'
  intro z hz
  have hz0 : z≠0 := fun h=>h0 (h ▸ hz)
  have hb : ‖z⁻¹‖≤Real.exp (-s)/16 := (hN' _ hz).trans hs
  have hExt : z∈e.exterior s := by
    by_contra h
    have hk := (KoebeAreaBound.generated_exterior_estimates he s).1 z h
    rw [norm_inv] at hb
    have hh := mul_le_mul_of_nonneg_left hb (norm_nonneg z)
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 hz0)] at hh
    have hmul := mul_le_mul_of_nonneg_right hk (show 0≤Real.exp (-s)/16 by positivity)
    have hEq : 4*Real.exp s*(Real.exp (-s)/16)=1/4 := by
      rw [show 4*Real.exp s*(Real.exp (-s)/16)=4*(Real.exp s*Real.exp (-s))/16 by ring,← Real.exp_add,add_neg_cancel,Real.exp_zero]
      norm_num
    rw [hEq] at hmul
    linarith
  refine ⟨hExt,?_⟩
  have hf := ((he s).2.2.2 s le_rfl).2.1.1
  rw [jCoord_eq_cInv hf hExt]
  have hscale := earlyScale_value_bound he s hb
  have hnorm : ‖earlyScale e s z⁻¹‖≤C := by
    have htri := norm_add_le (earlyScale e s z⁻¹-z⁻¹) z⁻¹
    rw [sub_add_cancel] at htri
    refine htri.trans ((add_le_add hscale (hN' _ hz)).trans ?_)
    dsimp [C]
    have hk := N4_5U.kC_pos
    have hPow := pow_le_pow_left₀ (norm_nonneg (z⁻¹)) (hN' _ hz) 2
    have hh := mul_le_mul_of_nonneg_left hPow (show 0≤8*N4_5U.kC*Real.exp s by positivity)
    have he1 := mul_le_mul_of_nonneg_left (hs'.trans_le (min_le_left _ _)).le (show 0≤8*N4_5U.kC by positivity)
    nlinarith [mul_le_mul_of_nonneg_right he1 (sq_nonneg N)]
  unfold earlyScale at hnorm
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hnorm
  have hc := mul_le_mul_of_nonneg_left hnorm (Real.exp_pos s).le
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at hc
  exact hc.trans_lt ((lt_div_iff₀ hC).1 (hs'.trans_le (min_le_right _ _)))

/-- At early times the regular physical mean, after removal of its
one constant mode, vanishes on every compactly supported exterior test. -/
theorem earlyPhysical_mean {e : PlaneRay} (he : e.generated) (p : Seed) {W : Window} (φ : Test W)
    (h0 : (0:ℂ)∉tsupport φ) :
    Tendsto (fun s : ℝ=>
      (∫ z,((e.initial p.ρ s).harmonic p.q p.C (e.jCoord s z)+e.chartTerm p s z)*φ z)-
        ((e.initial p.ρ s).harmonic p.q p.C 0+p.b*s-π*p.σ)*mass φ) atBot (𝓝 0) := by
  let C := (∫ z,|φ z|)+1
  have hφ : Integrable (fun z : ℂ=>φ z) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hC : 0<C := by dsimp [C];have := integral_nonneg (μ:=volume) (f:=fun z : ℂ=>|φ z|) (fun z=>abs_nonneg (φ z));linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hδ1,hmean⟩ := earlyMean_oscillation p (ε/C) (div_pos hε hC)
  filter_upwards [early_jCoord_uniform he φ.hasCompactSupport.isCompact h0 δ hδ] with s hs
  let m (z : ℂ) := (e.initial p.ρ s).harmonic p.q p.C (e.jCoord s z)+e.chartTerm p s z
  let b := (e.initial p.ρ s).harmonic p.q p.C 0+p.b*s-π*p.σ
  have hf := ((he s).2.2.2 s le_rfl).2.1.1
  have hK : tsupport φ⊆e.exterior s := fun z hz=>(hs z hz).1
  have hb (z : ℂ) (hz : z∈tsupport φ) : |m z-b|<ε/C := by
    have hw := jCoord_mem hf (hK hz)
    have hh := hmean hf (e.jCoord s z) hw (hs z hz).2
    rw [chart_jCoord hf (hK hz)] at hh
    exact hh
  have hQ := (extLog_Q_spec hf).1.continuousOn.mono hK
  have hL := (extLog_L_spec hf).1.continuousOn.mono hK
  have hj := (differentiableOn_jCoord hf).continuousOn.mono hK
  have hH := (IGBlueprint.Lib.N21_1.harmonic_harmonic (e.initial p.ρ s) p.q p.C).continuousOn.comp hj
    (fun z hz=>(jCoord_mem hf (hK hz)).1)
  have hTerm : ContinuousOn (e.chartTerm p s) (tsupport φ) := by
    unfold PlaneRay.chartTerm
    exact ((((Complex.continuous_im.comp_continuousOn hQ).const_mul p.a).sub ((Complex.continuous_im.comp_continuousOn hL).const_mul p.σ)).add
      ((Complex.continuous_re.comp_continuousOn hQ).const_mul p.b)).add_const _ |>.sub continuousOn_const
  have hm : ContinuousOn m (tsupport φ) := hH.add hTerm
  have hI : Integrable (fun z=>m z*φ z) := by
    have hc : IntegrableOn (fun z=>m z*φ z) (tsupport φ) volume := (hm.mul φ.continuous.continuousOn).integrableOn_compact φ.hasCompactSupport.isCompact
    exact hc.integrable_of_forall_notMem_eq_zero (fun z hz=>by rw [image_eq_zero_of_notMem_tsupport hz,mul_zero])
  have hBound : ∀ᵐ z∂(volume:Measure ℂ),‖m z*φ z-b*φ z‖≤ε/C*|φ z| := ae_of_all _ fun z=>by
    by_cases hz : z∈tsupport φ
    · rw [← sub_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb z hz).le (abs_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hnorm := norm_integral_le_of_norm_le (hφ.abs.const_mul (ε/C)) hBound
  rw [integral_sub hI (hφ.const_mul b),integral_const_mul,integral_const_mul] at hnorm
  change dist ((∫ z,m z*φ z)-b*mass φ) 0<ε
  rw [dist_zero_right]
  unfold mass
  exact hnorm.trans_lt (by
    calc ε/C*(∫ z,|φ z|) = (ε*(∫ z,|φ z|))/C := by ring
      _ < ε := (div_lt_iff₀ hC).2 (by dsimp [C];nlinarith))

end IGBlueprint.Lib.N21_2
