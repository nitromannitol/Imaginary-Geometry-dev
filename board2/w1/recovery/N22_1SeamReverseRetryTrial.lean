import IGBlueprint.Lib.N21_3Bil
import IGBlueprint.Lib.N21_3FirstMode
import IGBlueprint.Lib.N21_3HadPlane
import IGBlueprint.Lib.N21_3JointItoStop
import IGBlueprint.Lib.N22_1CapacityUpper
import IGBlueprint.Lib.N22_1CenterObservation
import IGBlueprint.Lib.N22_1GaussianResidual
import IGBlueprint.Lib.N22_1GivenIntensity
import IGBlueprint.Lib.N22_1GivenWeight
import IGBlueprint.Lib.N22_1MixedMoments
import IGBlueprint.Lib.N22_1PinnedPlaneSplit
import IGBlueprint.Lib.N22_1PlaneCollarApprox
import IGBlueprint.Lib.N22_1SeamDensity
import IGBlueprint.Lib.N22_1SeamWeight
import IGBlueprint.Lib.N22_1TiltMarginal
import IGBlueprint.Lib.N22_1UnpinnedLaw

/- Trial section PlaneReaderData -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped RealInnerProductSpace ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss LQGMetric.MarkovGermVer
namespace IGBlueprint.Lib.N22_1
open IGBlueprint InteractingSLE.GFF

/-- A pinned whole-plane Gaussian regression with mean-zero collar tests
has the actual independent residual and predictor on the pinned field. -/
theorem plane_reader_data {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P) {Y : Window}
    (α : PlaneTest) (hα : mass α=1) (hαY : tsupport α⊆points Y)
    {H : Ω→Fld Y}
    (hH : ∀ ω φ,H ω φ=pairProc h (pinZeroTest α hα (testIncl Y ⊤ φ)) ω)
    (φ : PlaneTest) (χ : ℕ→Test Y) (w : Lp ℝ 2 P)
    (hw : w∈gaussSpace (pairProc h) (memLp_pair hh))
    (hwY : w∈(germSpan hh (points Y))ᗮ)
    (hLim : Tendsto (fun n=>(memLp_pair hh (pinZeroTest α hα (testIncl Y ⊤ (χ n)))).toLp
        (pairProc h (pinZeroTest α hα (testIncl Y ⊤ (χ n))))) atTop
      (𝓝 ((memLp_pair hh (pinZeroTest α hα φ)).toLp (pairProc h (pinZeroTest α hα φ))-w))) :
    ∃ X E : Ω→ℝ,Measurable E ∧ IndepFun H E P ∧ P.map E=gaussianReal 0 (‖w‖^2).toNNReal ∧
      TendstoInMeasure P (fun n ω=>H ω (χ n)) atTop X ∧
      pairProc h (pinZeroTest α hα φ)=ᵐ[P] fun ω=>X ω+E ω := by
  let j (ψ : Test Y) := pinZeroTest α hα (testIncl Y ⊤ ψ)
  have hJ (ψ : Test Y) : tsupport ((j ψ).1:ℂ→ℝ)⊆points Y := by
    change tsupport (fun z=>testIncl Y ⊤ ψ z-mass (testIncl Y ⊤ ψ)*α z)⊆points Y
    apply (tsupport_sub _ _).trans
    apply union_subset
    · rwa [coe_testIncl le_top]
    · exact (tsupport_smul_subset_right (fun _ : ℂ=>mass (testIncl Y ⊤ ψ)) (⇑α)).trans hαY
  have ho (ψ : Test Y) : ⟪w,(memLp_pair hh (j ψ)).toLp (pairProc h (j ψ))⟫=0 :=
    real_inner_comm _ _ |>.trans ((Submodule.mem_orthogonal _ _).1 hwY _ (toLp_mem_germSpan hh _ (hJ ψ)))
  obtain ⟨E,hE,hEU,hEI,hEL⟩ := gaussian_residual_indep_field hh.gaussian hh.centered
    (memLp_pair hh) j (fun _=>0) (fun ω ψ=>by rw [add_zero];exact hH ω ψ) hw ho
  let X := (memLp_pair hh (pinZeroTest α hα φ)).toLp (pairProc h (pinZeroTest α hα φ))-w
  letI : Fact (1≤(2:ℝ≥0∞)) := ⟨by norm_num⟩
  have hm := tendstoInMeasure_of_tendsto_Lp hLim
  have hAE (n : ℕ) : (fun ω=>H ω (χ n))=ᵐ[P]
      fun ω=>(memLp_pair hh (j (χ n))).toLp (pairProc h (j (χ n))) ω := by
    filter_upwards [(memLp_pair hh (j (χ n))).coeFn_toLp] with ω hω
    rw [hω]
    exact hH ω (χ n)
  refine ⟨fun ω=>X ω,E,hE,hEI,hEL,hm.congr_left (fun n=>(hAE n).symm),?_⟩
  have hx : X+w=(memLp_pair hh (pinZeroTest α hα φ)).toLp (pairProc h (pinZeroTest α hα φ)) := sub_add_cancel _ _
  have hEval := (memLp_pair hh (pinZeroTest α hα φ)).coeFn_toLp
  rw [←hx] at hEval
  filter_upwards [hEval,hEU,Lp.coeFn_add X w] with ω hω he ha
  rw [he]
  exact hω.symm.trans ha

end IGBlueprint.Lib.N22_1

/- Trial section PinnedIntensity -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_2 N25_2 LQGMetric

/-- Pinning by an arbitrary actual unit test preserves the whole-plane
mean-zero field law, and taking all independent real translates
restores the same absolute intensity. -/
theorem pinned_intensity_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P) (α : PlaneTest) (hα : mass α=1) :
    let g := fun ω=>shift (h ω) (-h ω α)
    (∀ ω,g ω α=0) ∧ IsWholePlaneGFF g P ∧
      (P.prod volume).map (fun x=>shift (g x.1) x.2)=(P.prod volume).map (model 1 h) := by
  intro g
  have hg : Measurable g := by
    apply measurable_distOn_iff.2
    intro φ
    change Measurable (fun ω=>shift (h ω) (-h ω α) φ)
    simp_rw [shift_apply_window]
    exact ((measurable_distOn_apply φ).comp hh.measurable).add
      (((measurable_distOn_apply α).comp hh.measurable).neg.mul_const _)
  have hg0 (φ : TestC0) (ω : Ω) : g ω φ.1=h ω φ.1 := by
    change shift (h ω) (-h ω α) φ.1=_
    rw [shift_apply_window,show mass φ.1=0 from φ.2,mul_zero,add_zero]
  have hgG : IsWholePlaneGFF g P := by
    refine ⟨hg,?_,?_,?_⟩
    · rw [show (fun (φ : TestC0) ω=>g ω φ.1)=(fun φ ω=>h ω φ.1) from funext fun φ=>funext fun ω=>hg0 φ ω]
      exact hh.gaussian
    · intro φ
      simp_rw [hg0];exact hh.centered φ
    · intro φ ψ
      simp_rw [hg0];exact hh.covariance_eq φ ψ
  refine ⟨fun ω=>?_,hgG,?_⟩
  · change shift (h ω) (-h ω α) α=0
    rw [shift_apply_window,hα,mul_one,add_neg_cancel]
  · have he : (fun x : Ω×ℝ=>shift (g x.1) x.2)=model 1 g := by
      funext x
      apply field_ext
      intro φ
      simp only [shift_apply_window,model,GFFInv.addConst_apply,one_mul]
      ring
    rw [he,←unpinned_eq_model hgG one_pos hα,←unpinned_eq_model hh one_pos hα]

end IGBlueprint.Lib.N22_1

/- Trial section SigmaKernelUnique -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_2

/-- Conditional Markov kernels with a sigma-finite observation marginal
are unique on that observation marginal. -/
theorem given_sigmaFinite_kernel_unique {Ω H Y : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω}
    {A : Ω→H} {F : Ω→Y} (hA : Measurable A) (hF : Measurable F)
    [SigmaFinite (P.map A)] (K L : Kernel H Y) [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : Given P A F K) (hL : Given P A F L) : K=ᵐ[P.map A] L := by
  let μ := P.map A
  have h (n : ℕ) : K=ᵐ[μ.restrict (spanningSets μ n)] L := by
    let B := spanningSets μ n
    have hB := measurableSet_spanningSets μ n
    let d : H→ℝ≥0∞ := B.indicator 1
    have hd : Measurable d := measurable_const.indicator hB
    let Q := P.withDensity (d∘A)
    have hQmap : Q.map A=μ.restrict B := by
      rw [map_withDensity_read hA hd,withDensity_indicator_one hB]
    haveI : IsFiniteMeasure (Q.map A) := by
      rw [hQmap]
      exact ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact measure_spanningSets_lt_top μ n⟩
    have hK' := given_weight_observation hA hF K hK hd
    have hL' := given_weight_observation hA hF L hL hd
    have he : Q.map A ⊗ₘ K=Q.map A ⊗ₘ L :=
      (given_sigmaFinite_pair hA hF hK').symm.trans (given_sigmaFinite_pair hA hF hL')
    exact hQmap ▸ Kernel.ae_eq_of_compProd_eq he
  have hAE := ae_all_iff.2 fun n=>(ae_restrict_iff' (measurableSet_spanningSets μ n)).1 (h n)
  filter_upwards [hAE] with x hx
  have hmem : x∈⋃ n,spanningSets μ n := by rw [iUnion_spanningSets];trivial
  obtain ⟨n,hn⟩ := mem_iUnion.1 hmem
  exact hx n hn

end IGBlueprint.Lib.N22_1

/- Trial section StoppedModeCov -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal Classical
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3

/-- The full covariance drop of the constant and two first modes holds
on any locally generated segment before a compact exit, with no global
continuation hypothesis and arbitrary initial capacity. -/
theorem stopped_mode_covariance {e : PlaneRay} {s T R δ : ℝ} {t : ℝ≥0}
    (he : e.geometricTo T) (hst : s+(t:ℝ)≤T)
    (hR : 0<R) (hTrace : e.trace (s+t)⊆closedBall (0:ℂ) R)
    (hδ0 : 0≤δ) (hδ : δ<R⁻¹)
    {b : ℂ→ℝ} (hbc : Continuous b) (hbs : ∀ x,δ<‖x‖→b x=0)
    (hbr : ∀ (c : Circle) (x : ℂ),b (c*x)=b x)
    (a f g : TestOn puncPlane) (ha : ∫ z,a z=1)
    (has : ∀ x,δ<‖x‖→a x=0) (har : ∀ (c : Circle) (x : ℂ),a (c*x)=a x)
    (hfr : ∀ z,f z=b z*z.re) (hgi : ∀ z,g z=b z*z.im) :
    let tests : Fin 3→TestOn puncPlane := ![a,f,g]
    let C := ∫ z,b z*‖z‖^2
    let d (u : ℝ) : Fin 3→ℝ := ![1,Real.exp (s+u)*Real.cos ((e.inward s).W u.toNNReal)*C,
      Real.exp (s+u)*Real.sin ((e.inward s).W u.toNNReal)*C]
    ∀ i j,planeCross e s (tests i) (tests j)-planeCross e (s+t) (tests i) (tests j)=
      ∫ u in (0:ℝ)..t,d u i*d u j := by
  intro tests C d
  obtain ⟨hs,hgen,hW⟩ := flow_of_geometricTo he hst
  have hst' : s≤T := by linarith [t.coe_nonneg]
  have hKs := isClosed_trace e s he.1 (he.2.2.1.mono (Iic_subset_Iic.2 hst'))
  have hKt := isClosed_trace e (s+t) he.1 (he.2.2.1.mono (Iic_subset_Iic.2 hst))
  have hB : closedBall 0 δ⊆recipChart (e.inv (s+t)) '' ball 0 1 :=
    (closedBall_subset_ball hδ).trans (recipBall_of_trace_subset hR hTrace (hgen t le_rfl).1.1)
  have hA : ∀ i,tsupport (tests i)⊆recipChart (e.inv (s+t)) '' ball 0 1 := by
    intro i
    fin_cases i
    · exact (tsupport_subset_closedBall (z:=0) fun x hx=>has x (by simpa using hx)).trans hB
    · change tsupport f⊆_
      rw [show (f:ℂ→ℝ)=fun x=>b x*x.re from funext hfr]
      exact tsupport_mode_subset hbs hB _
    · change tsupport g⊆_
      rw [show (g:ℂ→ℝ)=fun x=>b x*x.im from funext hgi]
      exact tsupport_mode_subset hbs hB _
  have hD (i : Fin 3) (u : ℝ) (hu : u∈Icc 0 (t:ℝ)) :
      (∫ z,tests i z*hadK (e.inward s).W u
        (radialMap (e.inward s).W u.toNNReal (cInv e s z)))=d u i := by
    fin_cases i
    · obtain ⟨hVo,hg',hgD,hg0,-⟩ := kernel_chart_recip hs hgen hδ0 hB hu
      change (∫ z,a z*hadK (e.inward s).W u
        (radialMap (e.inward s).W u.toNNReal (cInv e s z)))=1
      have hh := integral_radial_mul_kernel hVo hg' hgD hg0 hδ0 hB _ u a.continuous has har
      rw [ha] at hh
      simpa only [Function.comp_apply,mul_one] using hh
    · change (∫ z,f z*hadK (e.inward s).W u
        (radialMap (e.inward s).W u.toNNReal (cInv e s z)))=_
      simp_rw [hfr]
      exact (kernel_modes_recip hs hgen hδ0 hB hbc hbs hbr hu).1
    · change (∫ z,g z*hadK (e.inward s).W u
        (radialMap (e.inward s).W u.toNNReal (cInv e s z)))=_
      simp_rw [hgi]
      exact (kernel_modes_recip hs hgen hδ0 hB hbc hbs hbr hu).2
  have hDc (i : Fin 3) : ContinuousOn (fun u=>d u i) (Icc 0 (t:ℝ)) := by
    fin_cases i
    · exact continuousOn_const
    · exact ((Real.continuous_exp.comp (continuous_const.add continuous_id)).continuousOn.mul
        (Real.continuous_cos.comp_continuousOn hW)).mul continuousOn_const
    · exact ((Real.continuous_exp.comp (continuous_const.add continuous_id)).continuousOn.mul
        (Real.continuous_sin.comp_continuousOn hW)).mul continuousOn_const
  intro i j
  exact planeCross_sub hs hgen hW hKs hKt hδ0 hB (tests i) (tests j) (hA i) (hA j)
    (hD i) (hD j) (hDc i) (hDc j)

end IGBlueprint.Lib.N22_1

/- Trial section StoppedModeMean -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory Complex
open scoped Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3

/-- The same three real modes are read from an absolute stopped mean;
no normalization at time zero or global path extension is needed. -/
theorem stopped_mode_mean {e : PlaneRay} {s R δ : ℝ} (p : Seed)
    (hR : 0<R) (hδ0 : 0≤δ) (hδ : δ<R⁻¹)
    (hK : e.trace s⊆closedBall (0:ℂ) R)
    (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {b : ℂ→ℝ} (hbc : Continuous b) (hbs : ∀ x,δ<‖x‖→b x=0)
    (hbr : ∀ (c : Circle) (x : ℂ),b (c*x)=b x)
    (a f g : TestOn puncPlane) (ha : ∫ z,a z=1)
    (has : ∀ x,δ<‖x‖→a x=0) (har : ∀ (c : Circle) (x : ℂ),a (c*x)=a x)
    (hfr : ∀ z,f z=b z*z.re) (hgi : ∀ z,g z=b z*z.im)
    {M : PlaneField} (hM : Represents M (e.outside s) (e.mean p s)) :
    let C := ∫ z,b z*‖z‖^2
    let Z := deriv (firstH e p s) 0 * deriv (cInv e s) 0
    (M (planeTest a)=centerValue e p s) ∧
    (M (planeTest f)=Z.re/2*C) ∧ (M (planeTest g)= -Z.im/2*C) := by
  intro C Z
  have hB := (closedBall_subset_ball hδ).trans (recipBall_of_trace_subset hR hK hf)
  have hM' : Represents M (e.outside s) (fun z=>e.mean p s z+(0:ℤ)*p.r) := by simpa using hM
  refine ⟨center_mean_absolute p hR hδ hK hf a ha has har hM,?_,?_⟩
  · exact apply_fixed_re hf p hδ0 hB hbc hbs hbr f hfr hM'
  · have h := apply_fixed_im hf p hδ0 hB hbc hbs hbr g hgi hM'
    dsimp only [C,Z] at *
    linarith

end IGBlueprint.Lib.N22_1

/- Trial section StoppedItoMoments -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open Semimart

/-- Conditional Gaussian first and mixed second moments identify all
bracket martingales up to the actual stopped clock. The covariance at
the initial observation may itself be random. -/
theorem stopped_mode_martingales {Ω ι : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    (Y : ι→Ω→ℝ) (hY : ∀ i,MemLp (Y i) 2 P)
    (M : ι→ℝ≥0→Ω→ℝ) (C : ι→ι→ℝ≥0→Ω→ℝ)
    (a : ι→ι→ℝ→Ω→ℝ)
    (hM : ∀ i,StronglyAdapted F (M i))
    (hMc : ∀ i j,StronglyAdapted F (fun t x=>M i t x*M j t x+C i j t x))
    (hC0 : ∀ i j,StronglyMeasurable[F 0] (C i j 0))
    (hC0i : ∀ i j,Integrable (C i j 0) P)
    (hMean : ∀ i t,P[Y i|F t]=ᵐ[P] M i t)
    (hSq : ∀ i t,P[fun x=>Y i x^2|F t]=ᵐ[P] fun x=>M i t x^2+C i i t x)
    (hSum : ∀ i j t,P[fun x=>(Y i x+Y j x)^2|F t]=ᵐ[P]
        fun x=>(M i t x+M j t x)^2+C i i t x+C j j t x+2*C i j t x)
    (hDrop : ∀ i j t x,C i j 0 x-C i j t x=Semimart.Ab a i j t x) :
    (∀ i,Martingale (M i) F P) ∧
    ∀ i j,Martingale (fun t x=>M i t x*M j t x-Semimart.Ab a i j t x) F P := by
  refine ⟨fun i=>(martingale_condExp (Y i) F P).congr (hM i) (hMean i),?_⟩
  intro i j
  have h := mixed_moment_martingale (hY i) (hY j) (M i) (M j) (C i i) (C j j) (C i j)
    (hMc i j) (hSq i) (hSq j) (hSum i j)
  have h0 := martingale_const_fun F P (hC0 i j) (hC0i i j)
  have he : (fun t x=>M i t x*M j t x-Semimart.Ab a i j t x)=
      (fun t x=>M i t x*M j t x+C i j t x-C i j 0 x) := by
    funext t x
    rw [←hDrop]
    ring
  rw [he]
  exact h.sub h0

end IGBlueprint.Lib.N22_1

/- Trial section SeamConditional -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Equivalent sigma-finite observation laws admit a strictly positive
finite real version of their Radon-Nikodym density. -/
theorem rnDeriv_real_version {X : Type} [MeasurableSpace X] {μ ν : Measure X}
    [SigmaFinite μ] [SigmaFinite ν] (h : Equivalent μ ν) :
    let d := fun x=>(μ.rnDeriv ν x).toReal
    Measurable d ∧ (∀ᵐ x∂ν,0<d x) ∧ (∀ᵐ x∂ν,ENNReal.ofReal (d x)=μ.rnDeriv ν x) := by
  intro d
  have hpos := h.2.ae_le (Measure.rnDeriv_pos h.1)
  have hfin := Measure.rnDeriv_lt_top μ ν
  refine ⟨(Measure.measurable_rnDeriv μ ν).ennreal_toReal,?_,?_⟩
  · filter_upwards [hpos,hfin] with x hx hy
    exact ENNReal.toReal_pos (ne_of_gt hx) hy.ne
  · filter_upwards [hfin] with x hx
    exact ENNReal.ofReal_toReal hx.ne

/-- Shared conditional kernels over the four collar marginals imply
the scalar seam reweighting identity. The scalar is automatically
strictly positive and finite under the common product equivalences. -/
theorem seam_weight_of_conditionals {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W P WK PK : Measure (X×Y)} [SigmaFinite W]
    (hW : Equivalent W (μ.prod ν)) (hP : Equivalent P (μ.prod ν))
    (hWK : Equivalent WK (μ.prod ν)) (hPK : Equivalent PK (μ.prod ν))
    [SigmaFinite (W.map Prod.fst)] [SigmaFinite (P.map Prod.fst)]
    [SigmaFinite (W.map Prod.snd)] [SigmaFinite (P.map Prod.snd)]
    [SigmaFinite (WK.map Prod.fst)] [SigmaFinite (PK.map Prod.fst)]
    [SigmaFinite (WK.map Prod.snd)] [SigmaFinite (PK.map Prod.snd)]
    (K₁ K₂ : Kernel Y (X×Y)) [IsMarkovKernel K₁] [IsMarkovKernel K₂]
    (L₁ L₂ : Kernel X (X×Y)) [IsMarkovKernel L₁] [IsMarkovKernel L₂]
    (hWY : Given W Prod.snd id K₁) (hPY : Given P Prod.snd id K₁)
    (hWKY : Given WK Prod.snd id K₂) (hPKY : Given PK Prod.snd id K₂)
    (hWX : Given W Prod.fst id L₁) (hWKX : Given WK Prod.fst id L₁)
    (hPX : Given P Prod.fst id L₂) (hPKX : Given PK Prod.fst id L₂) :
    let Δ := (P.map Prod.snd).rnDeriv (W.map Prod.snd)
    ∃ c : ℝ,0<c ∧ WK.withDensity (Δ∘Prod.snd)=ENNReal.ofReal c • PK := by
  intro Δ
  have hEqP : Equivalent (P.map Prod.snd) (W.map Prod.snd) :=
    ⟨(hP.1.trans hW.2).map measurable_snd,(hW.1.trans hP.2).map measurable_snd⟩
  have hEqK : Equivalent (PK.map Prod.snd) (WK.map Prod.snd) :=
    ⟨(hPK.1.trans hWK.2).map measurable_snd,(hWK.1.trans hPK.2).map measurable_snd⟩
  have hEqX : Equivalent (WK.map Prod.fst) (W.map Prod.fst) :=
    ⟨(hWK.1.trans hW.2).map measurable_fst,(hW.1.trans hWK.2).map measurable_fst⟩
  have hEqPX : Equivalent (PK.map Prod.fst) (P.map Prod.fst) :=
    ⟨(hPK.1.trans hP.2).map measurable_fst,(hP.1.trans hPK.2).map measurable_fst⟩
  obtain ⟨hd,hdpos,hdEq⟩ := rnDeriv_real_version hEqP
  obtain ⟨hdk,hdkpos,hdkEq⟩ := rnDeriv_real_version hEqK
  obtain ⟨ha,hapos,haEq⟩ := rnDeriv_real_version hEqX
  obtain ⟨hb,hbpos,hbEq⟩ := rnDeriv_real_version hEqPX
  let δ y := (Δ y).toReal
  let δk y := ((PK.map Prod.snd).rnDeriv (WK.map Prod.snd) y).toReal
  let α x := ((WK.map Prod.fst).rnDeriv (W.map Prod.fst) x).toReal
  let β x := ((PK.map Prod.fst).rnDeriv (P.map Prod.fst) x).toReal
  have hPD := density_of_shared_collar measurable_snd K₁ hWY hPY hEqP.1
  have hWKD := density_of_shared_collar measurable_fst L₁ hWX hWKX hEqX.1
  have hPKD := density_of_shared_collar measurable_snd K₂ hWKY hPKY hEqK.1
  have hPKD' := density_of_shared_collar measurable_fst L₂ hPX hPKX hEqPX.1
  have hPD' : P=W.withDensity (fun z=>ENNReal.ofReal (δ z.2)) :=
    hPD.trans (withDensity_congr_ae (EventuallyEq.symm (ae_of_ae_map measurable_snd.aemeasurable hdEq)))
  have hWKD' : WK=W.withDensity (fun z=>ENNReal.ofReal (α z.1)) :=
    hWKD.trans (withDensity_congr_ae (EventuallyEq.symm (ae_of_ae_map measurable_fst.aemeasurable haEq)))
  have hPKD₂ : PK=WK.withDensity (fun z=>ENNReal.ofReal (δk z.2)) :=
    hPKD.trans (withDensity_congr_ae (EventuallyEq.symm (ae_of_ae_map measurable_snd.aemeasurable hdkEq)))
  have hPKD₃ : PK=P.withDensity (fun z=>ENNReal.ofReal (β z.1)) :=
    hPKD'.trans (withDensity_congr_ae (EventuallyEq.symm (ae_of_ae_map measurable_fst.aemeasurable hbEq)))
  have hpos : ∀ᵐ z∂μ.prod ν,0<δ z.2 ∧ 0<δk z.2 ∧ 0<α z.1 ∧ 0<β z.1 := by
    filter_upwards [hW.2.ae_le (ae_of_ae_map measurable_snd.aemeasurable hdpos),
      hWK.2.ae_le (ae_of_ae_map measurable_snd.aemeasurable hdkpos),
      hW.2.ae_le (ae_of_ae_map measurable_fst.aemeasurable hapos),
      hP.2.ae_le (ae_of_ae_map measurable_fst.aemeasurable hbpos)] with z h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨c,hc,hce⟩ := seam_weight_eq hW δ δk α β hd hdk ha hb hpos hPD' hWKD' hPKD₂ hPKD₃
  refine ⟨c,hc,?_⟩
  refine (withDensity_congr_ae (EventuallyEq.symm ((hWK.1.trans hW.2).ae_le (ae_of_ae_map measurable_snd.aemeasurable hdEq)))).trans hce

end IGBlueprint.Lib.N22_1

/- Trial section SeamRetained -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Equality of tilted observation marginals lifts to the complete
retained field whenever its conditional kernel is shared. This permits
the seam ratio to be verified only on the two collars. -/
theorem seam_retained_weight {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {W P : Measure X} {H : X→Y} (hH : Measurable H)
    (K : Kernel Y X) [IsMarkovKernel K] (hW : Given W H id K) (hP : Given P H id K)
    {d : Y→ℝ≥0∞} (hd : Measurable d) (c : ℝ≥0∞)
    (hObs : (W.map H).withDensity d=c • P.map H) :
    W.withDensity (d∘H)=c • P := by
  let Q := W.withDensity (d∘H)
  have hQ := given_weight_observation hH measurable_id K hW hd
  have hQmap : Q.map H=(c • P).map H := by
    rw [map_withDensity_read hH hd,hObs,Measure.map_smul _ hH.aemeasurable]
  have hP' := N21_1Pair.given_smul hP c
  ext B hB
  have h₁ := hQ.2.2.2.2 univ B MeasurableSet.univ hB
  have h₂ := hP'.2.2.2.2 univ B MeasurableSet.univ hB
  simp only [mem_univ,true_and,id_eq,preimage_univ,Measure.restrict_univ] at h₁ h₂
  change Q B=∫⁻ x,K (H x) B∂Q at h₁
  change (c • P) B=∫⁻ x,K (H x) B∂(c • P) at h₂
  change Q B=(c • P) B
  rw [h₁,h₂,←lintegral_map (K.measurable_coe hB) hH,
    ←lintegral_map (K.measurable_coe hB) hH,hQmap]

end IGBlueprint.Lib.N22_1
