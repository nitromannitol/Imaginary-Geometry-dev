import IGBlueprint.Lib.N29_4MixedChainAE
import IGBlueprint.Lib.N29_4PlaneCoordinates
import IGBlueprint.Lib.N29_4PlaneBounds
import IGBlueprint.Lib.N29_4PlaneCoefficient
import IGBlueprint.Lib.N29_4ForceCoordinates
import IGBlueprint.Lib.N29_4GreenVariation
import IGBlueprint.Lib.N29_4MixedCoefficient
import IGBlueprint.Lib.N29_4MomentContinuity
import IGBlueprint.Lib.N29_4FirstMomentBound

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- Actual mixed bracket on a common bounded stopped geometric window. -/
theorem actual_mixed_bracket_at {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} {q : ℝ} (hq : 0 < q)
    {w : Word} (hw : w.legal) (b : ℝ) {W : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} {R E : ℝ} {z : ℂ} (hR : 0 < R) (hE : 0 ≤ E)
    (hr : 64*R+8*wordRadius w R+2 < z.im)
    (hgeom : ∀ᵐ x ∂μ, (X x).valid ∧ Continuous (W x) ∧ |e x| ≤ E ∧
      ∃ T : ℝ≥0, τ x = T ∧ (X x).track T ⊆ closedBall 0 R ∧
        fillH ((X x).track T) ⊆ closedBall 0 R ∧
        ∀ t ≤ T, W x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t))
    {U Y NU NY NC θ : ℝ≥0 → Ω → ℝ}
    (hU : Martingale U (usualAugmentation F μ) μ) (hY : Martingale Y (usualAugmentation F μ) μ)
    (hNU : Martingale NU (usualAugmentation F μ) μ) (hNY : Martingale NY (usualAugmentation F μ) μ)
    (hNC : Martingale NC (usualAugmentation F μ) μ)
    (hθ : StronglyAdapted (usualAugmentation F μ) θ)
    (heq : ∀ᵐ x ∂μ, ∀ t,
      U t x = -(Real.sqrt q)⁻¹*(2*readA (X x) w (cutAt τ t x) (W x (cutAt τ t x)) (e x)) ∧
      Y t x = (X x).forceMean q w b (cutAt τ t x) (W x (cutAt τ t x)) (e x) z ∧
      NU t x = U t x^2-4*((X x).cap (cutAt τ t x) : ℝ) ∧
      NY t x = Y t x^2-actualGreenDiff (X x) (cutAt τ t x) z z ∧
      NC t x = U t x*Y t x-2*(z.im-((X x).g (cutAt τ t x) z).im) ∧
      θ t x = mixedCoefficient (X x) (W x) (cutAt τ t x) z)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ x ∂μ, 2*(((X x).g (cutAt τ s x) z).im-
      ((X x).g (cutAt τ t x) z).im) =
      ∫ v in Ioc s t, θ v x ∂(continuousClock (fun u x => 4*((X x).cap (cutAt τ u x) : ℝ)) x).measure := by
  let A := fun u x => 4*((X x).cap (cutAt τ u x) : ℝ)
  let D := fun u x => actualGreenDiff (X x) (cutAt τ u x) z z
  let C := fun u x => 2*(z.im-((X x).g (cutAt τ u x) z).im)
  let P := fun u x => forcePosition (X x) w (e x) (cutAt τ u x) z
  let B := fun u x => forceBase (X x) q w b (e x) (cutAt τ u x) z
  let K := |(Real.sqrt q)⁻¹| *(2+absTotal w .left+absTotal w .right+2*E)*(8*R^2+2*wordRadius w R)+
      |chi q| *(32*R^2)
  let CP := R/2+((absTotal w .left+absTotal w .right)*wordRadius w R)+E*(12*R)
  let CB := |(Real.sqrt q)⁻¹| *(absTotal w .left+absTotal w .right+2*E)*
        ((4/z.im)*(R/2+2*wordRadius w R))+|chi q| *(4*(R/z.im))
  have hwr : 6*R ≤ wordRadius w R := wordRadius_ge w R
  have hr0 : 0 < z.im := by linarith
  have hr' : 8*R+4*wordRadius w R+2 < z.im := by linarith
  have hwr0 : 0 ≤ wordRadius w R := by linarith
  have hleft := absTotal_nonneg w .left
  have hright := absTotal_nonneg w .right
  have hCP : 0 ≤ CP := by dsimp [CP]; positivity
  have hCB : 0 ≤ CB := by dsimp [CB]; positivity
  have hg : ∀ᵐ x ∂μ, Continuous (U · x) ∧ Continuous (Y · x) ∧ Continuous (A · x) ∧
      Continuous (D · x) ∧ Continuous (C · x) ∧ Continuous (θ · x) ∧ Monotone (A · x) ∧
      PartitionVariationBound (D · x) t (max (3*R/z.im) 0) ∧ PartitionVariationBound (C · x) t (max R 0) ∧
      ∀ v, |U v x| ≤ K ∧ |Y v x| ≤ forceMeanBound q w b E ∧ |A v x| ≤ 2*R^2 ∧
        |D v x| ≤ 6*R/z.im ∧ |C v x| ≤ 2*R ∧ |θ v x| ≤ 2/z.im ∧
        NU v x = U v x^2-A v x ∧ NY v x = Y v x^2-D v x ∧ NC v x = U v x*Y v x-C v x := by
    filter_upwards [hgeom,heq] with x hx he
    obtain ⟨ha,hW,heE,T,hT,htrack,hK,hdriver⟩ := hx
    have hcut (u : ℝ≥0) : cutAt τ u x = min u T := by
      unfold cutAt; rw [hT,←WithTop.coe_min]; rfl
    have hcutc : Continuous (fun u => cutAt τ u x) := by
      simp_rw [hcut]; exact continuous_id.min continuous_const
    have hcutm : Monotone (fun u => cutAt τ u x) := by
      simp_rw [hcut]; exact fun i j hij => min_le_min_right T hij
    have hcutle (u : ℝ≥0) : cutAt τ u x ≤ T := by rw [hcut]; exact min_le_right _ _
    have hk (u : ℝ≥0) : fillH ((X x).track (cutAt τ u x)) ⊆ closedBall 0 R :=
      (fillH_mono (image_mono (Icc_subset_Icc_right (hcutle u)))).trans hK
    have ht (u : ℝ≥0) : (X x).track (cutAt τ u x) ⊆ closedBall 0 R :=
      (image_mono (Icc_subset_Icc_right (hcutle u))).trans htrack
    have hgc := ((high_read_continuous_at ha hR hK (show 8*R < z.im by linarith)).1).comp_continuous hcutc hcutle
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,fun v => ?_⟩
    · exact (continuous_const.mul (continuous_const.mul ((readA_continuous ha hw hW (e x)).comp hcutc))).congr
        fun v => (he v).1.symm
    · exact ((high_force_time_continuous_at ha q hw b (e x) hW hR hK (show 8*R < z.im by linarith)).comp_continuous
        hcutc hcutle).congr fun v => (he v).2.1.symm
    · exact continuous_const.mul (NNReal.continuous_coe.comp ((n29_3 (X x) ha).2.2.1.comp hcutc))
    · exact (highGreenDiff_continuous_at ha hR hK (show 8*R+2 < z.im by linarith)
        (show 8*R+2 < z.im by linarith)).comp_continuous hcutc hcutle
    · exact continuous_const.mul (continuous_const.sub (continuous_im.comp hgc))
    · exact ((mixedCoefficient_high_continuous_at ha hW hR hK (show 8*R+2 < z.im by linarith)).comp_continuous
        hcutc hcutle).congr fun v => (he v).2.2.2.2.2.symm
    · exact fun i j hij => mul_le_mul_of_nonneg_left
        (by exact_mod_cast (n29_3 (X x) ha).2.2.2.1 (hcutm hij)) (by norm_num)
    · exact ((high_green_diagonal_variation_at ha hR hK (show 64*R+2 < z.im by linarith)).comp_monotone hcutm (hcutle t)).mono (le_max_left _ _)
    · exact ((high_heightloss_variation_at ha hR hK (show 64*R < z.im by linarith)).comp_monotone hcutm (hcutle t)).mono (le_max_left _ _)
    · refine ⟨?_,?_,?_,?_,?_,?_,(he v).2.2.1,(he v).2.2.2.1,(he v).2.2.2.2.1⟩
      · rw [(he v).1]
        exact first_moment_bound ha _ q hw b _ _ hR (hk v) (ht v) (hdriver _ (hcutle v)) heE
      · rw [(he v).2.1]
        exact high_mean_bound_at ha q w b (cutAt τ v x) (W x (cutAt τ v x)) (e x) hR (hk v) (by linarith) heE
      · dsimp [A]; rw [abs_of_nonneg (by positivity)]; linarith [cap_le_half_radius_sq ha _ (hk v)]
      · exact high_diagonal_bound_at ha (cutAt τ v x) hR (hk v) (by linarith)
      · have hi := (abs_im_le_norm ((X x).g (cutAt τ v x) z-z)).trans
          (high_map_move_at ha (cutAt τ v x) hR (hk v) (by linarith : 8*R < z.im))
        rw [sub_im] at hi
        dsimp [C]; rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),abs_sub_comm]; linarith
      · rw [(he v).2.2.2.2.2]; exact mixedCoefficient_high_bound_at ha (W x) _ hR (hk v) (by linarith)
  have hp : ∀ᵐ x ∂μ, Continuous (P · x) ∧ PartitionVariationBound (P · x) t CP ∧
      PartitionVariationBound (B · x) t CB ∧
      ∀ u ≤ t, z.im/2 ≤ ‖P u x+((Real.sqrt q/2)*U u x : ℝ)‖ ∧
        0 < (P u x+((Real.sqrt q/2)*U u x : ℝ)).im ∧
        Y u x = B u x-(2*(Real.sqrt q)⁻¹)*(P u x+((Real.sqrt q/2)*U u x : ℝ)).arg ∧
        θ u x = -((P u x+((Real.sqrt q/2)*U u x : ℝ))⁻¹).im := by
    filter_upwards [hgeom,heq] with x hx he
    obtain ⟨ha,hW,heE,T,hT,htrack,hK,hdriver⟩ := hx
    have hcut (u : ℝ≥0) : cutAt τ u x = min u T := by
      unfold cutAt; rw [hT,←WithTop.coe_min]; rfl
    have hc : Continuous (fun u => cutAt τ u x) := by
      simp_rw [hcut]; exact continuous_id.min continuous_const
    have hm : Monotone (fun u => cutAt τ u x) := by
      simp_rw [hcut]; exact fun i j hij => min_le_min_right T hij
    have hl (u : ℝ≥0) : cutAt τ u x ≤ T := by rw [hcut]; exact min_le_right _ _
    have hk (u : ℝ≥0) : fillH ((X x).track (cutAt τ u x)) ⊆ closedBall 0 R :=
      (fillH_mono (image_mono (Icc_subset_Icc_right (hl u)))).trans hK
    refine ⟨?_,?_,?_,fun u hu => ?_⟩
    · unfold P forcePosition
      exact (((high_read_continuous_at ha hR hK (show 8*R < z.im by linarith)).1).comp_continuous hc hl).add
        (continuous_ofReal.comp (((((moment_continuous ha hw .left).add (moment_continuous ha hw .right)).div_const (2:ℝ)).add
          ((continuous_const.mul ((edge_continuous ha .right).sub (edge_continuous ha .left))).div_const (2:ℝ))).comp hc))
    · exact ((forcePosition_variation_at ha hw (e x) hR hK htrack (show 64*R < z.im by linarith)).comp_monotone hm (hl t)).mono
        (by dsimp [CP]; gcongr)
    · exact ((forceBase_variation_at ha q hw b (e x) hR hK htrack hr).comp_monotone hm (hl t)).mono
        (by dsimp [CB]; gcongr)
    · have hpos : P u x+((Real.sqrt q/2)*U u x : ℝ) = (X x).g (cutAt τ u x) z-(W x (cutAt τ u x) : ℂ) := by
        rw [(he u).1]; exact forcePosition_add_first hq w _ _ _ _
      have hi := high_map_im_at ha (cutAt τ u x) hR (hk u) (by linarith : 8*R < z.im)
      have hz := high_survives_at ha hR (hk u) (show 8*R+2 < z.im by linarith) le_rfl (mem_closedBall_self zero_le_one)
      refine ⟨?_,?_,?_,?_⟩
      · rw [hpos]; have hn := abs_im_le_norm ((X x).g (cutAt τ u x) z-(W x (cutAt τ u x) : ℂ))
        rw [sub_im,ofReal_im,sub_zero] at hn
        linarith [le_abs_self (((X x).g (cutAt τ u x) z).im)]
      · rw [hpos,sub_im,ofReal_im,sub_zero]; linarith
      · rw [(he u).2.1,(he u).1]; exact forceMean_eq_forceCoordinates hq w b _ _ _ _
      · rw [hpos,(he u).2.2.2.2.2,mixedCoefficient,if_pos hz]
  have hcd : (2*(Real.sqrt q)⁻¹)*(Real.sqrt q/2) = 1 := by field_simp [(Real.sqrt_pos.2 hq).ne']
  have hh := mixed_chain_bracket_ae hU hY hNU hNY hNC hθ hst hg hcd (show 0 < z.im/2 by positivity) hCP hCB hp
  filter_upwards [hh] with x hx
  convert hx using 1
  dsimp [C]; ring

end IGBlueprint.Lib.N29_4
