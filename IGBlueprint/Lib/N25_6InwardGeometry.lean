import IGBlueprint.Lib.N24_5J
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N25_6AbsoluteMarkedRead
import IGBlueprint.Lib.N20_2Acc
import IGBlueprint.Lib.KoebeAreaBound
import IGBlueprint.Lib.N15_3Restart
import IGBlueprint.S20
import IGBlueprint.Lib.N22_1AeMapContinuousSigma

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1

/-- On every actual generated whole-plane cut the restarted radial tip
is continuous, lies in the closed disk, and starts at the actual
absolute driver point modulo its integer turn. -/
theorem inward_tip_geometry {e : PlaneRay} (he : e.generated) (s : ℝ) :
    Continuous (e.inward s).tip ∧ (∀ t,(e.inward s).tip t∈closure D) ∧
      (e.inward s).tip 0=cis (-e.U s) := by
  have hGen (t : ℝ≥0) : diskGenerated (e.inward s).W t :=
    (((he (s+t)).2.2.2 s (by linarith [t.2])).2.2.2 t le_rfl).1
  have hcont : Continuous (e.inward s).tip := by
    apply continuous_iff_continuousAt.2
    intro t
    have ht := ((he (s+t+1)).2.2.2 s (by linarith [t.2])).2.2.1
    apply ht.continuousAt
    have hm : ∀ᶠ u : ℝ≥0 in 𝓝 t,s+(u:ℝ)≤ s+(t:ℝ)+1 := by
      have hc : ContinuousAt (fun u : ℝ≥0=>s+(u:ℝ)) t := by fun_prop
      exact (hc.eventually (gt_mem_nhds (by linarith : s+(t:ℝ)<s+t+1))).mono fun _ h=>h.le
    exact hm
  have hD (t : ℝ≥0) : (e.inward s).tip t∈closure D :=
    closure_mono N20_1.radialDomain_subset (N20_2.radialTip_mem_closure (hGen t))
  refine ⟨hcont,hD,?_⟩
  change radialTip (e.inward s).W 0=cis (-e.U s)
  rw [N20_2.radialTip_time_zero (hGen 0),N24_5.inward_W_zero]
  unfold PlaneRay.w
  rw [SW.cis_neg,N24_5Scale.cis_fracTurn,←SW.cis_neg]

/-- If the full whole-plane ray tends to the pole, its inward tip
from every real cut tends to zero. The precise exterior radius
estimate excludes the rest of the closed disk uniformly. -/
theorem inward_tip_tendsto_of_pole {e : PlaneRay} (he : e.generated)
    (hEnd : Tendsto (pt∘e.η) atTop (𝓝 pole)) (s : ℝ) :
    Tendsto (e.inward s).tip atTop (𝓝 0) := by
  have hD := (inward_tip_geometry he s).2.1
  have hBound := (KoebeAreaBound.generated_exterior_estimates he s).2
  have hP : Tendsto (fun t : ℝ≥0=>pt (e.η (s+t))) atTop (𝓝 pole) :=
    hEnd.comp (tendsto_atTop_add_const_left _ _ (NNReal.tendsto_coe_atTop.2 tendsto_id))
  have hn := N15_3.norm_of_pole hP
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hn.eventually_gt_atTop (Real.exp s/ε+5*Real.exp s))
  refine ⟨T,fun t ht=>?_⟩
  let v := (e.inward s).tip t
  change dist v 0<ε
  rw [dist_zero_right]
  by_contra! hlarge
  have hv0 : v≠0 := fun he=>(not_le_of_gt hε) (by simpa [he] using hlarge)
  have hc := hBound v (hD t) hv0
  have heq := (((he (s+t)).2.2.2 s (by linarith [t.2])).2.2.2 t le_rfl).2.1
  change e.inv s (pt v)=pt (e.η (s+t)) at heq
  rw [heq,N4_1.value_pt] at hc
  have hdiv : ‖(Real.exp s:ℂ)/v‖≤Real.exp s/ε := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos s)]
    exact div_le_div_of_nonneg_left (Real.exp_pos s).le hε hlarge
  have hle : ‖e.η (s+t)‖≤Real.exp s/ε+5*Real.exp s := by
    calc ‖e.η (s+t)‖=‖(e.η (s+t)-(Real.exp s:ℂ)/v)+(Real.exp s:ℂ)/v‖ := by rw [sub_add_cancel]
      _≤‖e.η (s+t)-(Real.exp s:ℂ)/v‖+‖(Real.exp s:ℂ)/v‖ := norm_add_le _ _
      _≤Real.exp s/ε+5*Real.exp s := by linarith
  exact (not_le_of_gt (hT t ht)) hle

/-- The actual countable absolute intensity inherits whole-plane
convergence from the strict stationary ray law. Every integer lift
has the same physical trace, so the full intensity has one common
conull event for convergence after all real cuts. -/
theorem absolute_sampler_ae_pole (p : Seed) (hp : p.good)
    {Q : Measure N21_2.EntranceSample} [IsProbabilityMeasure Q]
    {F : N21_2.EntranceSample→PlaneField} (hF : Measurable F)
    (hQ : Q.map (fun x=>(entranceJoin p x).1)=p.rayLaw) :
    ∀ᵐ x∂(ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)),
      Tendsto (pt∘x.1.η) atTop (𝓝 pole) := by
  have he := measurable_fst.comp (measurable_entranceJoin p)
  have hEnd : ∀ᵐ x∂Q,Tendsto (pt∘(entranceJoin p x).1.η) atTop (𝓝 pole) :=
    ae_of_ae_map he.aemeasurable (show ∀ᵐ y ∂Q.map (fun x=>(entranceJoin p x).1),
        Tendsto (pt∘y.η) atTop (𝓝 pole) by
      rw [hQ];exact (n20_1 p.q p.ρ p.μ hp.1 hp.2).2)
  letI : StandardBorelSpace (PlaneCode×DiskField) := StandardBorelSpace.prod
  letI : ∀ n : ℕ,MeasurableSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : ∀ n : ℕ,StandardBorelSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : StandardBorelSpace EntranceSequence := @StandardBorelSpace.pi_countable ℕ inferInstance
    (fun _=>PlaneCode×DiskField) (fun _=>inferInstance) (fun _=>StandardBorelSpace.prod)
  letI : Nonempty EntranceSequence := ⟨fun _=>(default,0)⟩
  letI : StandardBorelSpace N21_2.EntranceSample := StandardBorelSpace.prod
  have hi (i : ℤ) : ∀ᵐ z∂Q.map (fun x=>absoluteSampler p F (x,i)),Tendsto (pt∘z.1.η) atTop (𝓝 pole) := by
    let R := fun x : N21_2.EntranceSample=>absoluteSampler p F (x,i)
    have hR := (measurable_absoluteSampler p hF).comp (measurable_prodMk_right (y:=i))
    letI : IsProbabilityMeasure (Q.map R) := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
    apply ae_map_continuous_pair_sigmaFinite hR.aemeasurable
    · exact ae_of_all _ fun x=>liftRay_cont (decodePlane_cont (x.1 0).1) i
    · exact hEnd
  have hSum : (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)=
      Measure.sum (fun i : ℤ=>Q.map (fun x=>absoluteSampler p F (x,i))) := by
    rw [show (Measure.count : Measure ℤ)=Measure.sum Measure.dirac from rfl,Measure.prod_sum_right,
      Measure.map_sum (measurable_absoluteSampler p hF).aemeasurable]
    simp_rw [Measure.prod_dirac,Measure.map_map (measurable_absoluteSampler p hF) measurable_prodMk_right]
    rfl
  apply Measure.smul_absolutelyContinuous.ae_le
  rw [hSum]
  exact Measure.ae_sum_iff.2 hi

end IGBlueprint.Lib.N25_6
