import IGBlueprint.Lib.N21_2LogIntegrable
import LQGMetric.Field.CircleAvgRate

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3

theorem norm_inv_sub_inv_eq {u v : ℂ} (hu : u≠0) (hv : v≠0) :
    ‖u⁻¹-v⁻¹‖=‖u-v‖/(‖u‖*‖v‖) := by
  rw [show u⁻¹-v⁻¹=(v-u)/(u*v) by field_simp [hu,hv],norm_div,norm_mul,norm_sub_rev]

/-- The exterior covariance in physical test coordinates, with its
diverging constant mode retained explicitly. -/
theorem earlyCov_error_integrable {e : PlaneRay} (he : e.generated) {W : Window} (φ : Test W)
    (h0 : (0:ℂ)∉tsupport φ) :
    Tendsto (fun s : ℝ=>
      (∫ p : ℂ × ℂ,φ p.1*φ p.2*green2 (cInv e s p.1⁻¹) (cInv e s p.2⁻¹)
          ∂((volume:Measure ℂ).prod volume)) -
      (-(s:ℝ)*(mass φ)^2+planeCov (asTest ⊤ φ) (asTest ⊤ φ)+
        2*mass φ*(∫ z,φ z*Real.log ‖z‖))) atBot (𝓝 0) ∧
      (∀ᶠ s : ℝ in atBot, Integrable (fun p : ℂ × ℂ=>φ p.1*φ p.2*green2 (cInv e s p.1⁻¹) (cInv e s p.2⁻¹)) ((volume:Measure ℂ).prod volume)) := by
  let μ := (volume : Measure ℂ).prod (volume : Measure ℂ)
  have hφ : Integrable (fun z : ℂ=>φ z) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have has (z : ℂ) : asTest ⊤ φ z=φ z := by simp [N2_3R.asTest_eq le_top,N2_3R.incl,TestFunction.monoCLM_apply]
  have hφlog : Integrable (fun z : ℂ=>φ z*Real.log ‖z‖) := by
    apply Continuous.integrable_of_hasCompactSupport
    · apply continuous_iff_continuousAt.2
      intro z
      by_cases hz : z=0
      · subst z
        have hn : ∀ᶠ w in 𝓝 (0:ℂ),w∉tsupport φ := isClosed_closure.isOpen_compl.mem_nhds h0
        exact (continuousAt_const (y:=(0:ℝ))).congr (hn.mono fun w hw=>by simp [image_eq_zero_of_notMem_tsupport hw])
      · exact φ.continuous.continuousAt.mul (Real.continuousAt_log (norm_ne_zero_iff.2 hz) |>.comp continuous_norm.continuousAt)
    · exact φ.hasCompactSupport.mul_right (f':=fun z=>Real.log ‖z‖)
  have hφprod : Integrable (fun p : ℂ × ℂ=>φ p.1*φ p.2) μ := hφ.mul_prod hφ
  have hlog := integrable_test_log_prod φ
  have hlogleft : Integrable (fun p : ℂ × ℂ=>(φ p.1*Real.log ‖p.1‖)*φ p.2) μ := hφlog.mul_prod hφ
  have hlogright : Integrable (fun p : ℂ × ℂ=>φ p.1*(φ p.2*Real.log ‖p.2‖)) μ := hφ.mul_prod hφlog
  let ref (s : ℝ) (p : ℂ × ℂ) := φ p.1*φ p.2*(-s-Real.log ‖p.1-p.2‖+Real.log ‖p.1‖+Real.log ‖p.2‖)
  have hrefEq (s : ℝ) : ref s=fun p=>
      ((-s)*(φ p.1*φ p.2)-φ p.1*φ p.2*Real.log ‖p.1-p.2‖)+
        (φ p.1*Real.log ‖p.1‖)*φ p.2+φ p.1*(φ p.2*Real.log ‖p.2‖) := by funext p;dsimp [ref];ring
  have hrefI (s : ℝ) : Integrable (ref s) μ := by
    rw [hrefEq]
    exact (((hφprod.const_mul _).sub hlog).add hlogleft).add hlogright
  have hrefInt (s : ℝ) : (∫ p,ref s p∂μ)=(-s)*(mass φ)^2+planeCov (asTest ⊤ φ) (asTest ⊤ φ)+2*mass φ*(∫ z,φ z*Real.log ‖z‖) := by
    let f : ℂ × ℂ→ℝ := fun x=>-s*(φ x.1*φ x.2)
    let g : ℂ × ℂ→ℝ := fun x=>φ x.1*φ x.2*Real.log ‖x.1-x.2‖
    let l : ℂ × ℂ→ℝ := fun x=>(φ x.1*Real.log ‖x.1‖)*φ x.2
    let r : ℂ × ℂ→ℝ := fun x=>φ x.1*(φ x.2*Real.log ‖x.2‖)
    have hf : Integrable f μ := hφprod.const_mul (-s)
    have hg : Integrable g μ := hlog
    have hl : Integrable l μ := hlogleft
    have hr : Integrable r μ := hlogright
    have he : ref s=(f-g)+l+r := by rw [hrefEq];rfl
    rw [he]
    have h1 := integral_add ((hf.sub hg).add hl) hr
    have h2 := integral_add (hf.sub hg) hl
    have h3 := integral_sub hf hg
    change (∫ p,((f-g)+l+r) p∂μ)=_
    rw [show (∫ p,((f-g)+l+r) p∂μ)=(∫ p,((f-g)+l) p∂μ)+(∫ p,r p∂μ) from h1,
      show (∫ p,((f-g)+l) p∂μ)=(∫ p,(f-g) p∂μ)+(∫ p,l p∂μ) from h2,
      show (∫ p,(f-g) p∂μ)=(∫ p,f p∂μ)-(∫ p,g p∂μ) from h3]
    dsimp [f,g,l,r,μ]
    rw [integral_const_mul,
      integral_prod_mul (μ:=volume) (ν:=volume) (fun z : ℂ=>φ z) (fun z : ℂ=>φ z),
      integral_prod_mul (μ:=volume) (ν:=volume) (fun z : ℂ=>φ z*Real.log ‖z‖) (fun z : ℂ=>φ z),
      integral_prod_mul (μ:=volume) (ν:=volume) (fun z : ℂ=>φ z) (fun z : ℂ=>φ z*Real.log ‖z‖)]
    have hpc : planeCov (asTest ⊤ φ) (asTest ⊤ φ)=-(∫ p : ℂ × ℂ,φ p.1*φ p.2*Real.log ‖p.1-p.2‖∂μ) := by
      rw [← integral_neg]
      change _=∫ p,(- (fun p : ℂ × ℂ=>φ p.1*φ p.2*Real.log ‖p.1-p.2‖)) p ∂((volume:Measure ℂ).prod volume)
      rw [integral_prod _ hlog.neg]
      unfold planeCov
      simp only [has]
      apply integral_congr_ae
      exact ae_of_all _ fun z=>integral_congr_ae (ae_of_all _ fun w=>by simp only [Pi.neg_apply];ring)
    rw [hpc]
    unfold mass
    ring
  have hInvC : ContinuousOn (fun z : ℂ=>‖z⁻¹‖) (tsupport φ) :=
    (continuousOn_inv₀.mono fun z hz=>mem_compl_singleton_iff.2 (fun h=>h0 (h ▸ hz))).norm
  have hBound : IsCompact ((fun z : ℂ=>‖z⁻¹‖) '' tsupport φ) := φ.hasCompactSupport.isCompact.image_of_continuousOn hInvC
  obtain ⟨M,hM⟩ := hBound.bddAbove
  let N := max M 0
  have hN : 0≤N := le_max_right _ _
  have hN' (z : ℂ) (hz : z∈tsupport φ) : ‖z⁻¹‖≤N := (hM (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  have hae : ∀ᵐ p∂μ,p.1≠p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).2
    exact ae_of_all _ fun x=>by
      rw [ae_iff]
      convert (measure_singleton x : volume {x}=0) using 2
      ext y
      simp [eq_comm]
  let C := (∫ z,|φ z|)^2+1
  have hC : 0<C := by dsimp [C];positivity
  have hAll (ε : ℝ) (hε : 0<ε) : ∀ᶠ s : ℝ in atBot,
      Integrable (fun p : ℂ × ℂ=>φ p.1*φ p.2*green2 (cInv e s p.1⁻¹) (cInv e s p.2⁻¹)) μ ∧
      dist ((∫ p : ℂ × ℂ,φ p.1*φ p.2*green2 (cInv e s p.1⁻¹) (cInv e s p.2⁻¹)∂μ)-
        (-s*(mass φ)^2+planeCov (asTest ⊤ φ) (asTest ⊤ φ)+2*mass φ*(∫ z,φ z*Real.log ‖z‖))) 0<ε := by
    have hδ : 0<ε/C := div_pos hε hC
    have hR : ∀ᶠ s : ℝ in atBot,N≤Real.exp (-s)/16 :=
      ((Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).atTop_div_const (by norm_num : (0:ℝ)<16)).eventually_ge_atTop N
    filter_upwards [earlyGreen_uniform he N hN (ε/C) hδ,hR] with s hs hsR
    let K (p : ℂ × ℂ) := φ p.1*φ p.2*green2 (cInv e s p.1⁻¹) (cInv e s p.2⁻¹)
    have hKbound : ∀ᵐ p∂μ,‖K p-ref s p‖≤(ε/C)*(|φ p.1| * |φ p.2|) := by
      filter_upwards [hae] with p hp
      by_cases hx : p.1∈tsupport φ
      · by_cases hy : p.2∈tsupport φ
        · have hx0 : p.1≠0 := fun h=>h0 (h ▸ hx)
          have hy0 : p.2≠0 := fun h=>h0 (h ▸ hy)
          have hxy : p.1⁻¹≠p.2⁻¹ := fun h=>hp (inv_injective h)
          have hb := hs _ _ (hN' _ hx) (hN' _ hy) hxy
          rw [norm_inv_sub_inv_eq hx0 hy0,Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.mpr hp))
            (mul_ne_zero (norm_ne_zero_iff.2 hx0) (norm_ne_zero_iff.2 hy0)),
            Real.log_mul (norm_ne_zero_iff.2 hx0) (norm_ne_zero_iff.2 hy0)] at hb
          have heq : K p-ref s p=φ p.1*φ p.2*(green2 (cInv e s p.1⁻¹) (cInv e s p.2⁻¹)+s+
              (Real.log ‖p.1-p.2‖-(Real.log ‖p.1‖+Real.log ‖p.2‖))) := by dsimp [K,ref];ring
          rw [heq,norm_mul,norm_mul]
          exact (mul_le_mul_of_nonneg_left hb.le (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)
        · simp [K,ref,image_eq_zero_of_notMem_tsupport hy]
      · simp [K,ref,image_eq_zero_of_notMem_tsupport hx]
    have hf := ((he s).2.2.2 s le_rfl).2.1.1
    have hsub : ball (0:ℂ) (Real.exp (-s)/8)⊆recipChart (e.inv s) '' ball 0 1 :=
      ball_subset_closedBall.trans (closedBall_subset_recipImage hf (KoebeAreaBound.generated_exterior_estimates he s).1
        (by linarith [Real.exp_pos (-s)]))
    let G (z : ℂ) := if z∈ball (0:ℂ) (Real.exp (-s)/8) then cInv e s z else 0
    have hG : Measurable G := ContinuousOn.measurable_piecewise
      ((isConformalBijection_cInv hf).1.continuousOn.mono hsub) continuousOn_const isOpen_ball.measurableSet
    have hKg : K=fun p=>φ p.1*φ p.2*green2 (G p.1⁻¹) (G p.2⁻¹) := by
      funext p
      by_cases hx : p.1∈tsupport φ
      · by_cases hy : p.2∈tsupport φ
        · have h1 : p.1⁻¹∈ball (0:ℂ) (Real.exp (-s)/8) := mem_ball_zero_iff.2 (by linarith [hN' p.1 hx,hsR,Real.exp_pos (-s)])
          have h2 : p.2⁻¹∈ball (0:ℂ) (Real.exp (-s)/8) := mem_ball_zero_iff.2 (by linarith [hN' p.2 hy,hsR,Real.exp_pos (-s)])
          simp only [K,G,if_pos h1,if_pos h2]
        · simp [K,image_eq_zero_of_notMem_tsupport hy]
      · simp [K,image_eq_zero_of_notMem_tsupport hx]
    have hKmeas : Measurable K := by
      rw [hKg]
      unfold green2
      fun_prop
    have hI : Integrable (K-ref s) μ := by
      refine ((hφ.abs.mul_prod hφ.abs).const_mul (ε/C)).mono' (hKmeas.sub (by
        rw [hrefEq];fun_prop)).aestronglyMeasurable hKbound
    have hKI : Integrable K μ := by
      have hh := hI.add (hrefI s)
      exact hh.congr (ae_of_all _ fun p=>by simp)
    have hnorm := norm_integral_le_of_norm_le ((hφ.abs.mul_prod hφ.abs).const_mul (ε/C)) hKbound
    rw [integral_sub hKI (hrefI s),integral_const_mul] at hnorm
    change _ ≤ ε / C * (∫ p : ℂ × ℂ, (fun x : ℂ=>|φ x|) p.1 * (fun x : ℂ=>|φ x|) p.2 ∂((volume:Measure ℂ).prod volume)) at hnorm
    rw [integral_prod_mul (μ:=volume) (ν:=volume) (fun z : ℂ=>|φ z|) (fun z : ℂ=>|φ z|)] at hnorm
    refine ⟨hKI,?_⟩
    change dist ((∫ p,K p∂μ)-(-(s:ℝ)*(mass φ)^2+planeCov (asTest ⊤ φ) (asTest ⊤ φ)+
          2*mass φ*(∫ z,φ z*Real.log ‖z‖))) 0<ε
    rw [dist_zero_right,← hrefInt s]
    exact hnorm.trans_lt (by
      have hCeq : C=(∫ z,|φ z|)^2+1 := rfl
      calc ε / C * ((∫ z, |φ z|) * (∫ z, |φ z|))
        = (ε * (∫ z, |φ z|)^2) / C := by ring
        _ < ε := (div_lt_iff₀ hC).2 (by rw [hCeq];nlinarith))
  refine ⟨Metric.tendsto_nhds.2 (fun ε hε=>(hAll ε hε).mono fun _ h=>h.2),(hAll 1 one_pos).mono fun _ h=>h.1⟩

theorem earlyCov_error {e : PlaneRay} (he : e.generated) {W : Window} (φ : Test W)
    (h0 : (0:ℂ)∉tsupport φ) :
    Tendsto (fun s : ℝ=>
      (∫ p : ℂ × ℂ,φ p.1*φ p.2*green2 (cInv e s p.1⁻¹) (cInv e s p.2⁻¹)
          ∂((volume:Measure ℂ).prod volume)) -
      (-(s:ℝ)*(mass φ)^2+planeCov (asTest ⊤ φ) (asTest ⊤ φ)+
        2*mass φ*(∫ z,φ z*Real.log ‖z‖))) atBot (𝓝 0) := by
  exact (earlyCov_error_integrable he φ h0).1

end IGBlueprint.Lib.N21_2
