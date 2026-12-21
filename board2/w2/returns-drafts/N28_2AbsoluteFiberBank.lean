import IGBlueprint.Lib.N28_2AbsoluteBankChart
import IGBlueprint.Lib.N28_2LocalGaussianTests
import IGBlueprint.Lib.N28_3BankMean
import IGBlueprint.Lib.N28_3BankAlmostSure
import IGBlueprint.Lib.N25_5BankTests

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric Complex
open scoped N25Bank Real NNReal ENNReal
open LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint PlaneTurn N21_3 N28_3 N25_5BankPairing N25_5BankTests

/-- In a fixed original marked-history fiber the true conditional
Gaussian field has the calibrated real opening read. The proof uses
only local pushed tests on the surviving region and the actual
full-domain Dirichlet covariance bound at that bank. -/
theorem absolute_fiber_bank_read {p : Seed} (hp : p.good) {e : PlaneRay} {s : ℝ}
    (htrace : IsCompact (e.trace s)) (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (hgap : e.X s∈Icc 0 fullTurn) {V : Window} (hV : points V=e.outside s)
    (hAdm : ZBAdmissible V) (ν : Measure PlaneField) [IsProbabilityMeasure ν]
    (M : PlaneField) (hM : Represents M (e.outside s) (e.mean p s))
    (hG : ∀ φ : PlaneTest,tsupport φ⊆points V →
      ν.map (fun h=>h φ)=gaussianReal (M φ) (greenCov (points V) φ φ).toNNReal)
    (z : ℂ) (R x : ℝ)
    (hv : (before (-e.U s) (-e.V s) p.ρ z R x).valid)
    (hu : (before (-e.U s) (-e.V s) p.ρ z R x).unforced) :
    let o := before (-e.U s) (-e.V s) p.ρ z R x
    ∀ᵐ H∂ν,o.reads p.q (recordCapRead p e s o H) := by
  intro o
  let A := hCap (2*R)
  let f := localCoord (e.inv s) ∘ o.f
  let b := fun u=>o.correction p.q p.b u-e.chartTerm p s (f u)
  let φ := fun n=>bankTest A (bumpIn o.interval) n
  have hR : 0<R := hv.2.1
  have hz : 8*R<z.im := hv.2.2.1
  have hBank : BankChartHyp[points V,2*R,f] := hV.symm ▸ reciprocal_opening_bank_chart htrace hf hR hz
  have hF := bankBijection hBank
  have hCap : points A=halfDisk (2*R) := (N26_2.isOpen_halfDisk _).interior_eq
  have hExt := isConformalBijection_chart hf
  obtain ⟨hod,hoi,hom⟩ := opening_chart (-e.U s) (-e.V s) p.ρ z R x hR hz
  have hOut : MapsTo f (points A) (e.exterior s) := by
    have he : MapsTo (localCoord (e.inv s)) (points punctured) (e.exterior s) := by
      rw [points_punctured,←exterior_eq hf];exact fun u hu=>⟨u,hu,rfl⟩
    exact he.comp hom
  have hb : ContinuousOn b (points A) :=
    ((continuousOn_correction (-e.U s) (-e.V s) p.ρ z R x hR hz p.q p.b).mono
      (fun u hu=>mem_ball_zero_iff.2 ((mem_of_points_hCap hu).2.trans (by linarith)))).sub
      ((continuousOn_chartTerm hf p).comp hF.1.continuousOn hOut)
  obtain ⟨P,hP,hRead,hInt,hJ⟩ := N4_6FieldCompose.pullAdd_rule (U:=⊤) hF.1 hF.2.injOn
    (fun _ _=>trivial) hb
  let W := bankImage hBank
  let χ := fun n=>(TestFunction.monoCLM ℝ (n₁:=⊤) (n₂:=⊤) (Ω₁:=W) (Ω₂:=⊤)) (confPushTest hF (φ n))
  have hχ (n : ℕ) : (χ n:ℂ→ℝ)=confPushTest hF (φ n) := by simp [χ,TestFunction.monoCLM_apply,le_top]
  have hχS (n : ℕ) : tsupport (χ n)⊆f '' points A := by
    rw [hχ];change tsupport (confPushTest hF (φ n))⊆f '' points A
    rw [hF.2.image_eq];exact (confPushTest hF (φ n)).tsupport_subset
  have hPV (n : ℕ) : tsupport (P (φ n))⊆points V := (hP (φ n)).trans
    (image_subset_iff.2 (by rw [hCap];exact hBank.2.2.2.1))
  -- Identify the test itself by its nonvanishing exact Jacobian.
  have hEq (n : ℕ) : P (φ n)=χ n := by
    ext y
    by_cases hy : y∈f '' points A
    · obtain ⟨u,hu,rfl⟩ := hy
      have hd0 := SmallGammaGeodesics.CC.hasDerivAt_leftInv A.isOpen hF.1 hF.2.injOn
        (fun w hw=>hF.2.injOn.leftInvOn_invFunOn hw) (show f u∈f '' points A from ⟨u,hu,rfl⟩)
      have hn : ‖deriv f u‖≠0 := norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn A.isOpen hF.1 hF.2.injOn hu)
      apply mul_right_cancel₀ (pow_ne_zero 2 hn)
      rw [hJ (φ n) u hu]
      change φ n u=χ n (f u)*‖deriv f u‖^2
      rw [show χ n (f u)=confPushTest hF (φ n) (f u) from congrFun (hχ n) (f u)]
      change φ n u=(W:Set ℂ).indicator (fun y=>‖deriv (Function.invFunOn f (points A)) y‖^2*
        φ n (Function.invFunOn f (points A) y)) (f u)*‖deriv f u‖^2
      rw [indicator_of_mem (hF.2.mapsTo hu),hd0.deriv,hF.2.injOn.leftInvOn_invFunOn hu,norm_inv]
      field_simp [hn]
    · rw [image_eq_zero_of_notMem_tsupport (fun h=>hy (hP (φ n) h)),image_eq_zero_of_notMem_tsupport (fun h=>hy (hχS n h))]
  -- Geometric variance of the original dyadic profile.
  obtain ⟨-,_,hψ,hψc,hψS,_,_⟩ := BankTest.bump_spec hv
  have hStrip : tsupport (bumpIn o.interval)⊆Ioo (-(2*R)) (2*R) := by
    intro u hu
    exact abs_lt.1 (N29_1.anchor_interval_sign hv (hψS hu)).1.2
  obtain ⟨a,ha,haR,hSupport⟩ : ∃ a : ℝ,0≤a ∧ a<2*R ∧ tsupport (bumpIn o.interval)⊆Ioo (-a) a := by
    by_cases hn : (tsupport (bumpIn o.interval)).Nonempty
    · obtain ⟨t,ht,hmax⟩ := hψc.isCompact.exists_isMaxOn hn continuous_abs.continuousOn
      obtain ⟨a,ha,haR⟩ := exists_between (abs_lt.2 (hStrip ht))
      exact ⟨a,(abs_nonneg t).trans ha.le,haR,fun u hu=>abs_lt.1 ((hmax hu).trans_lt ha)⟩
    · have he : tsupport (bumpIn o.interval)=∅ := not_nonempty_iff_eq_empty.1 hn
      exact ⟨R,hR.le,by linarith,by rw [he];exact empty_subset _⟩
  obtain ⟨d,had,hdR⟩ := exists_between haR
  let C := (2*π)*(∫ u in -a..a,(bumpIn o.interval u)^2)*(∫ u in (0:ℝ)..1,(N26_6.bb u)^2)
  have hC : 0≤C := by
    have h1 := intervalIntegral.integral_nonneg (show -a≤a by linarith) (fun u _=>sq_nonneg (bumpIn o.interval u))
    have h2 := intervalIntegral.integral_nonneg zero_le_one (fun u _=>sq_nonneg (N26_6.bb u))
    positivity
  have hVar (n : ℕ) : 0≤greenCov (points V) (P (φ n)) (P (φ n)) :=
    zeroGFFTestCov_self_nonneg hAdm (onV _ (hPV n))
  have hDecay : ∀ᶠ n : ℕ in atTop,greenCov (points V) (P (φ n)) (P (φ n))≤C*((1/2:ℝ)^n) := by
    have hlim := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num))
    filter_upwards [hlim.eventually (gt_mem_nhds (sub_pos.2 had))] with n hn
    have h := (bankTest_cov_decay hBank (le_rfl : V≤V) ha hψ hSupport (show a+((2:ℝ)^n)⁻¹<d by linarith) hdR).2
    rw [hEq n]
    simp only [greenCov,hχ]
    rw [←inv_pow,show (1/2:ℝ)=2⁻¹ by norm_num]
    exact h
  let Y := fun n (H : PlaneField)=>H (P (φ n))-M (P (φ n))
  have hY (n : ℕ) : Measurable (Y n) := (measurable_distOn_apply _).sub_const _
  have hLaw (n : ℕ) : ν.map (Y n)=gaussianReal 0 (greenCov (points V) (P (φ n)) (P (φ n))).toNNReal := by
    unfold Y
    rw [show (fun H : PlaneField=>H (P (φ n))-M (P (φ n)))=(fun t : ℝ=>t-M (P (φ n)))∘(fun H=>H (P (φ n))) from rfl,
      ←Measure.map_map (measurable_id.sub_const _) (measurable_distOn_apply _),hG _ (hPV n),gaussianReal_map_sub_const,sub_self]
  have hSq (n : ℕ) : Integrable (fun H=>Y n H^2) ν ∧
      (∫ H,Y n H^2∂ν)=greenCov (points V) (P (φ n)) (P (φ n)) := by
    have hI : Integrable (fun y : ℝ=>y^2) (ν.map (Y n)) := by rw [hLaw];exact (memLp_id_gaussianReal 2).integrable_sq
    refine ⟨(integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun y : ℝ=>y^2) _) (hY n).aemeasurable).1 hI,?_⟩
    rw [←integral_map (hY n).aemeasurable (by fun_prop : AEStronglyMeasurable (fun y : ℝ=>y^2) _),hLaw]
    have h := variance_of_integral_eq_zero (μ:=gaussianReal 0 (greenCov (points V) (P (φ n)) (P (φ n))).toNNReal)
      (X:=fun y : ℝ=>y) measurable_id.aemeasurable integral_id_gaussianReal
    rw [variance_fun_id_gaussianReal,Real.coe_toNNReal _ (hVar n)] at h
    exact h.symm
  have hNoise : ∀ᵐ H∂ν,Tendsto (fun n=>Y n H) atTop (𝓝 0) := by
    apply ae_zero_of_summable_second_moments Y hY (fun n=>(hSq n).1)
    refine ((summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)).mul_left C).of_norm_bounded_eventually_nat ?_
    filter_upwards [hDecay] with n hn
    rw [(hSq n).2,Real.norm_eq_abs,abs_of_nonneg (hVar n)]
    exact hn
  -- The exact deterministic disk mean is recovered by the same push.
  have hmean : ∀ u∈points A,e.mean p s (f u)+b u=o.a.harmonic p.q p.C (o.f u)+o.correction p.q p.b u := by
    intro u hu
    have huE := hOut hu
    have huD := hom hu
    rw [points_punctured] at huD
    have hcoord : e.jCoord s (f u)=o.f u := jCoord_chart hf huD
    unfold PlaneRay.mean PlaneRay.extMean
    rw [if_pos huE,hcoord]
    change _+e.chartTerm p s (f u)+(o.correction p.q p.b u-e.chartTerm p s (f u))=_
    ring
  have hBias := arbitrary_opening_bank_mean hp (e.U s) (e.X s) hgap z R x hv hu
  have hMeanEval (n : ℕ) : M (P (φ n))+(∫ u,b u*φ n u)=
      ∫ u,(o.a.harmonic p.q p.C (o.f u)+o.correction p.q p.b u)*φ n u := by
    rw [hM _ (hV ▸ hPV n),hInt (e.mean p s) (φ n)]
    have hmc : ContinuousOn (e.mean p s ∘ f) (points A) := by
      have h := (harmonicOnNhd_harmonic (e.lifted p.ρ s) p.q p.C).continuousOn
      have h' := (h.comp hod.continuousOn (by rw [points_punctured] at hom;exact hom.mono_right diff_subset)).add
        ((continuousOn_chartTerm hf p).comp hF.1.continuousOn hOut)
      apply h'.congr
      intro u hu
      rw [show (e.mean p s∘f) u=e.extMean p s (f u) by unfold Function.comp_def PlaneRay.mean;rw [if_pos (hOut hu)]]
      unfold PlaneRay.extMean
      rw [show e.jCoord s (f u)=o.f u from jCoord_chart hf (points_punctured ▸ hom hu)]
      rfl
    rw [←integral_add (N4_6FieldCompose.integrable_mul_test hmc (φ n)) (N4_6FieldCompose.integrable_mul_test hb (φ n))]
    apply integral_congr_ae
    exact ae_of_all _ fun u=>by
      rw [←add_mul]
      by_cases h' : u∈points A
      · rw [hmean u h']
      · rw [(φ n).zero_on_compl h',mul_zero,mul_zero]
  filter_upwards [hNoise] with H hH
  have hL := hH.add hBias
  rw [zero_add] at hL
  have hL' := hL.add_const (o.word.heights p.q o.x)
  rw [zero_add] at hL'
  refine hL'.congr' ?_
  filter_upwards [BankTest.eventually_mass_bankTest hv] with n hn
  change Y n H+(∫ u,(o.a.harmonic p.q p.C (o.f u)+o.correction p.q p.b u-o.word.heights p.q o.x)*φ n u)+o.word.heights p.q o.x=
    recordCapRead p e s o H (φ n)
  unfold Y recordCapRead
  rw [hRead H (φ n)]
  -- Integrability is supplied by the continuous harmonic mean and
  -- correction on the cap; the eventual bank mass is exactly one.
  have hmc : ContinuousOn (fun u=>o.a.harmonic p.q p.C (o.f u)+o.correction p.q p.b u) (points A) :=
    ((harmonicOnNhd_harmonic o.a p.q p.C).continuousOn.comp hod.continuousOn
      (by rw [points_punctured] at hom;exact hom.mono_right diff_subset)).add
      ((continuousOn_correction (-e.U s) (-e.V s) p.ρ z R x hR hz p.q p.b).mono
        (fun u hu=>mem_ball_zero_iff.2 ((mem_of_points_hCap hu).2.trans (by linarith))))
  have hInt' : (∫ u,(o.a.harmonic p.q p.C (o.f u)+o.correction p.q p.b u-o.word.heights p.q o.x)*φ n u)=
      (∫ u,(o.a.harmonic p.q p.C (o.f u)+o.correction p.q p.b u)*φ n u)-o.word.heights p.q o.x := by
    simp_rw [sub_mul]
    rw [integral_sub (N4_6FieldCompose.integrable_mul_test hmc _) (N4_6FieldCompose.integrable_mul_test continuousOn_const _),
      integral_const_mul,show (∫ u,φ n u)=1 from hn,mul_one]
  rw [hInt',←hMeanEval]
  ring

end IGBlueprint.Lib.N28_2
