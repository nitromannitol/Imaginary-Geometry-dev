import IGBlueprint.Lib.N29_4MixedChainAE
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
theorem actual_mixed_bracket {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} {q : ℝ} (hq : 0 < q)
    {w : Word} (hw : w.legal) (b : ℝ) {W : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} {R E r : ℝ} (hR : 0 < R) (hE : 0 ≤ E)
    (hr : 64*R+8*wordRadius w R+2 < r)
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
      Y t x = (X x).forceMean q w b (cutAt τ t x) (W x (cutAt τ t x)) (e x) (r*I) ∧
      NU t x = U t x^2-4*((X x).cap (cutAt τ t x) : ℝ) ∧
      NY t x = Y t x^2-actualGreenDiff (X x) (cutAt τ t x) (r*I) (r*I) ∧
      NC t x = U t x*Y t x-2*(r-((X x).g (cutAt τ t x) (r*I)).im) ∧
      θ t x = mixedCoefficient (X x) (W x) (cutAt τ t x) (r*I))
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ x ∂μ, 2*(((X x).g (cutAt τ s x) (r*I)).im-
      ((X x).g (cutAt τ t x) (r*I)).im) =
      ∫ v in Ioc s t, θ v x ∂(continuousClock (fun u x => 4*((X x).cap (cutAt τ u x) : ℝ)) x).measure := by
  let A := fun u x => 4*((X x).cap (cutAt τ u x) : ℝ)
  let D := fun u x => actualGreenDiff (X x) (cutAt τ u x) (r*I) (r*I)
  let C := fun u x => 2*(r-((X x).g (cutAt τ u x) (r*I)).im)
  let P := fun u x => forcePosition (X x) w (e x) (cutAt τ u x) (r*I)
  let B := fun u x => forceBase (X x) q w b (e x) (cutAt τ u x) (r*I)
  let K := |(Real.sqrt q)⁻¹| *(2+absTotal w .left+absTotal w .right+2*E)*(8*R^2+2*wordRadius w R)+
      |chi q| *(32*R^2)
  let H₀ := b-(Real.sqrt q)⁻¹*(2+tot w .left+tot w .right)*(π/2)
  let CP := R/2+((absTotal w .left+absTotal w .right)*wordRadius w R)+E*(12*R)
  let CB := |(Real.sqrt q)⁻¹| *(absTotal w .left+absTotal w .right+2*E)*
        ((4/r)*(R/2+2*wordRadius w R))+|chi q| *(4*(R/r))
  have hwr : 6*R ≤ wordRadius w R := wordRadius_ge w R
  have hr0 : 0 < r := by linarith
  have hr' : 8*R+4*wordRadius w R+2 < r := by linarith
  have hwr0 : 0 ≤ wordRadius w R := by linarith
  have hleft := absTotal_nonneg w .left
  have hright := absTotal_nonneg w .right
  have hCP : 0 ≤ CP := by dsimp [CP]; positivity
  have hCB : 0 ≤ CB := by dsimp [CB]; positivity
  have hg : ∀ᵐ x ∂μ, Continuous (U · x) ∧ Continuous (Y · x) ∧ Continuous (A · x) ∧
      Continuous (D · x) ∧ Continuous (C · x) ∧ Continuous (θ · x) ∧ Monotone (A · x) ∧
      PartitionVariationBound (D · x) t (max (3*R/r) 0) ∧ PartitionVariationBound (C · x) t (max R 0) ∧
      ∀ v, |U v x| ≤ K ∧ |Y v x| ≤ K/r+|H₀| ∧ |A v x| ≤ 2*R^2 ∧
        |D v x| ≤ 40*R^2/r^2 ∧ |C v x| ≤ 2*R ∧ |θ v x| ≤ 2/r ∧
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
    have hgc := ((high_read_continuous ha hR hK (show 8*R < r by linarith)).1).comp_continuous hcutc hcutle
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,fun v => ?_⟩
    · exact (continuous_const.mul (continuous_const.mul ((readA_continuous ha hw hW (e x)).comp hcutc))).congr
        fun v => (he v).1.symm
    · exact ((high_force_time_continuous ha q hw b (e x) hW hR hK (show 8*R < r by linarith)).comp_continuous
        hcutc hcutle).congr fun v => (he v).2.1.symm
    · exact continuous_const.mul (NNReal.continuous_coe.comp ((n29_3 (X x) ha).2.2.1.comp hcutc))
    · exact (highGreenDiff_continuous ha hR hK (show 8*R+2 < r by linarith)
        (show 8*R+2 < r by linarith)).comp_continuous hcutc hcutle
    · exact continuous_const.mul (continuous_const.sub (continuous_im.comp hgc))
    · exact ((mixedCoefficient_high_continuous ha hW hR hK (show 8*R+2 < r by linarith)).comp_continuous
        hcutc hcutle).congr fun v => (he v).2.2.2.2.2.symm
    · exact fun i j hij => mul_le_mul_of_nonneg_left
        (by exact_mod_cast (n29_3 (X x) ha).2.2.2.1 (hcutm hij)) (by norm_num)
    · exact ((high_green_diagonal_variation ha hR hK (show 64*R+2 < r by linarith)).comp_monotone hcutm (hcutle t)).mono (le_max_left _ _)
    · exact ((high_heightloss_variation ha hR hK (show 64*R < r by linarith)).comp_monotone hcutm (hcutle t)).mono (le_max_left _ _)
    · refine ⟨?_,?_,?_,?_,?_,?_,(he v).2.2.1,(he v).2.2.2.1,(he v).2.2.2.2.1⟩
      · rw [(he v).1]
        exact first_moment_bound ha _ q hw b _ _ hR (hk v) (ht v) (hdriver _ (hcutle v)) heE
      · rw [(he v).2.1]
        have h := uniform_force_mean ha (cutAt τ v x) q w b (W x (cutAt τ v x)) (e x) hR (hk v)
          (wordRadius_driver ha _ w hR (hk v) (ht v) (hdriver _ (hcutle v)))
          ((edge_bound ha _ hR (hk v) (ht v) .left).trans hwr)
          ((edge_bound ha _ hR (hk v) (ht v) .right).trans hwr)
          (fun side i => wordRadius_mark ha _ hw hR (hk v) (ht v) side i) heE hr'
        rw [abs_mul,abs_of_pos hr0] at h
        have hh : |(X x).forceMean q w b (cutAt τ v x) (W x (cutAt τ v x)) (e x) (r*I)-H₀| ≤ K/r :=
          (le_div_iff₀ hr0).2 (by simpa [K,H₀,mul_comm] using h)
        exact (abs_sub_abs_le_abs_sub _ _).trans hh |> fun h' => by linarith
      · dsimp [A]; rw [abs_of_nonneg (by positivity)]; linarith [cap_le_half_radius_sq ha _ (hk v)]
      · have h := uniform_green_diagonal ha (cutAt τ v x) hR (hk v) (show 8*R+2 < r by linarith)
        rw [abs_mul,abs_of_nonneg (sq_nonneg r)] at h
        exact (le_div_iff₀ (sq_pos_of_pos hr0)).2 (by simpa [D,mul_comm] using h)
      · have h := (actual_mapOut ha (cutAt τ v x)).norm_sub_le_of_four_mul_le
          (prefix_hull ha _) (x := 0) hR (by simpa using hk v)
          (show (r : ℂ)*I ∈ H by change 0 < ((r : ℂ)*I).im; simpa [mul_im] using hr0)
          (by simp [abs_of_pos hr0]; linarith)
        have hi := (abs_im_le_norm ((X x).g (cutAt τ v x) (r*I)-(r : ℂ)*I)).trans h
        simp only [sub_im,mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,zero_mul,add_zero] at hi
        dsimp [C]; rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),abs_sub_comm]; linarith
      · rw [(he v).2.2.2.2.2]; exact mixedCoefficient_high_bound ha (W x) _ hR (hk v) (by linarith)
  have hp : ∀ᵐ x ∂μ, Continuous (P · x) ∧ PartitionVariationBound (P · x) t CP ∧
      PartitionVariationBound (B · x) t CB ∧
      ∀ u ≤ t, r/2 ≤ ‖P u x+((Real.sqrt q/2)*U u x : ℝ)‖ ∧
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
      exact (((high_read_continuous ha hR hK (show 8*R < r by linarith)).1).comp_continuous hc hl).add
        (continuous_ofReal.comp (((((moment_continuous ha hw .left).add (moment_continuous ha hw .right)).div_const (2:ℝ)).add
          ((continuous_const.mul ((edge_continuous ha .right).sub (edge_continuous ha .left))).div_const (2:ℝ))).comp hc))
    · exact ((forcePosition_variation ha hw (e x) hR hK htrack (show 64*R < r by linarith)).comp_monotone hm (hl t)).mono
        (by dsimp [CP]; gcongr)
    · exact ((forceBase_variation ha q hw b (e x) hR hK htrack hr).comp_monotone hm (hl t)).mono
        (by dsimp [CB]; gcongr)
    · have hpos : P u x+((Real.sqrt q/2)*U u x : ℝ) = (X x).g (cutAt τ u x) (r*I)-(W x (cutAt τ u x) : ℂ) := by
        rw [(he u).1]; exact forcePosition_add_first hq w _ _ _ _
      have h := (actual_mapOut ha (cutAt τ u x)).norm_sub_le_of_four_mul_le (prefix_hull ha _) (x := 0) hR
        (by simpa using hk u) (show (r : ℂ)*I ∈ H by change 0 < ((r : ℂ)*I).im; simpa [mul_im] using hr0)
        (by simp [abs_of_pos hr0]; linarith)
      have hi := (abs_im_le_norm ((X x).g (cutAt τ u x) (r*I)-(r : ℂ)*I)).trans h
      simp only [sub_im,mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,zero_mul,add_zero] at hi
      have hz := highBump_survives ha hR (hk u) (show 8*R+2 < r by linarith) le_rfl (mem_closedBall_self zero_le_one)
      refine ⟨?_,?_,?_,?_⟩
      · rw [hpos]; have hn := abs_im_le_norm ((X x).g (cutAt τ u x) (r*I)-(W x (cutAt τ u x) : ℂ))
        rw [sub_im,ofReal_im,sub_zero] at hn
        linarith [(abs_le.1 hi).1,le_abs_self (((X x).g (cutAt τ u x) (r*I)).im)]
      · rw [hpos,sub_im,ofReal_im,sub_zero]; linarith [(abs_le.1 hi).1]
      · rw [(he u).2.1,(he u).1]; exact forceMean_eq_forceCoordinates hq w b _ _ _ _
      · rw [hpos,(he u).2.2.2.2.2,mixedCoefficient,if_pos hz]
  have hcd : (2*(Real.sqrt q)⁻¹)*(Real.sqrt q/2) = 1 := by field_simp [(Real.sqrt_pos.2 hq).ne']
  have hh := mixed_chain_bracket_ae hU hY hNU hNY hNC hθ hst hg hcd (show 0 < r/2 by positivity) hCP hCB hp
  filter_upwards [hh] with x hx
  convert hx using 1
  dsimp [C]; ring

end IGBlueprint.Lib.N29_4
