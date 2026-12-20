import IGBlueprint.Lib.N21_1DiskGaussGiven

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE Complex Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open LQGMetric
open IGBlueprint.Lib.N2_2Noise (gam noise)
open IGBlueprint.Lib.N2_2Mix (zfield)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)

/-- The auxiliary independent Gaussian sequence is symmetric under
simultaneous reversal of all its coordinates. -/
theorem disk_gam_map_neg : gam.map (fun ξ : ℕ → ℝ => -ξ)=gam := by
  trans gam.map id
  · apply IGBlueprint.Lib.N2_2Law.map_eq_of_cf (measurable_neg : Measurable fun ξ : ℕ → ℝ => -ξ) measurable_id
    intro S c
    have he (ξ : ℕ → ℝ) : ∑ i∈S,c i*(-ξ) i=∑ i∈S,(-c i)*ξ i := by
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply,mul_neg,neg_mul]
    change (∫ ξ : ℕ → ℝ,cexp (I*((∑ i∈S,c i*(-ξ) i:ℝ):ℂ)) ∂gam)=
      ∫ ξ : ℕ → ℝ,cexp (I*((∑ i∈S,c i*ξ i:ℝ):ℂ)) ∂gam
    simp_rw [he]
    rw [IGBlueprint.Lib.N2_2Noise.integral_cexp_sum (fun i => -c i) S,IGBlueprint.Lib.N2_2Noise.integral_cexp_sum c S]
    simp only [neg_sq]
  · exact Measure.map_id

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q μ : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- Reversal of the Gaussian noise changes its sign exactly. -/
theorem disk_zfield_neg (Q : Ω → ℕ → ℕ → ℝ) (p : Ω × (ℕ → ℝ)) (n : ℕ) :
    zfield Q (p.1,-p.2) n=-zfield Q p n := by
  simp [zfield,noise,mul_neg,Finset.sum_neg_distrib]

/-- The distribution version of the centered stochastic mean, defined
by its countable generating-test readings. -/
def diskMeanFromTests (J : DiskTest → Ω → ℝ) (ω : Ω) : DiskField :=
  pairJInv dWin (diskGenLift fun n => -J (diskGen n) ω)

theorem measurable_diskMeanFromTests {J : DiskTest → Ω → ℝ} (hJm : ∀ φ,Measurable (J φ)) :
    Measurable (diskMeanFromTests J) := (measurable_pairJInv dWin).comp
      (measurable_diskGenLift.comp (Measurable.of_eval fun n => (hJm (diskGen n)).neg))

/-- Symmetrizing the genuine reconstructed field with respect to its
independent Gaussian remainder produces a genuine distribution for the
stochastic mean. This proves simultaneous generating-test readings for
the mean without conditioning on events of measure zero. -/
theorem ae_diskMeanFromTests_gen [IsProbabilityMeasure P] {τ : Ω → ℝ≥0∞} (N : ℕ)
    {J : DiskTest → Ω → ℝ} (hJm : ∀ φ,Measurable (J φ))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField N X τ J p (diskGen n)=diskGaussValues N X τ J p n) :
    ∀ᵐ ω ∂P,∀ n,diskMeanFromTests J ω (diskGen n)=-J (diskGen n) ω := by
  let R (p : Ω × (ℕ → ℝ)) := (p.1,-p.2)
  have hRm : Measurable R := measurable_fst.prodMk measurable_snd.neg
  have hR : (P.prod gam).map R=P.prod gam := by
    change (P.prod gam).map (Prod.map id (fun ξ : ℕ → ℝ => -ξ))=_
    rw [← Measure.map_prod_map P gam measurable_id measurable_neg,Measure.map_id,disk_gam_map_neg]
  have hEval' := ae_of_ae_map hRm.aemeasurable (hR.symm ▸ hEval)
  have hp : ∀ᵐ p ∂(P.prod gam),∀ n,diskMeanFromTests J p.1 (diskGen n)=-J (diskGen n) p.1 := by
    filter_upwards [hEval,hEval'] with p h1 h2
    let H : DiskField := (1/2:ℝ) • (diskGaussField N X τ J p+diskGaussField N X τ J (R p))
    have he (n : ℕ) : H (diskGen n)=-J (diskGen n) p.1 := by
      change (1/2:ℝ) * (diskGaussField N X τ J p (diskGen n)+diskGaussField N X τ J (R p) (diskGen n))=_
      rw [h1 n,h2 n]
      unfold diskGaussValues R
      rw [disk_zfield_neg]
      ring
    have hH : diskGenValues H=(fun n => -J (diskGen n) p.1) := funext he
    have hM : diskMeanFromTests J p.1=H := by
      unfold diskMeanFromTests
      rw [← hH,diskGenLift_eval,pairJInv_pairJ]
    exact fun n => by rw [hM,he]
  have hm : MeasurableSet {ω | ∀ n,diskMeanFromTests J ω (diskGen n)=-J (diskGen n) ω} :=
    measurableSet_setOfPred.2 (Measurable.forall fun n => measurableSet_setOfPred.1 (measurableSet_eq_fun
      ((measurable_distOn_apply (diskGen n)).comp (measurable_diskMeanFromTests hJm)) (hJm (diskGen n)).neg))
  have hp' := (ae_map_iff measurable_fst.aemeasurable hm).2 hp
  rwa [Measure.map_fst_prod,measure_univ,one_smul] at hp'

/-- At an arbitrary stopping time the centered stochastic mean has its
actual distribution version, with the correct evaluation on every test. -/
theorem ae_diskMeanFromTests (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q μ a P F X B) (hLaw : P.map X=radial q μ a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω)) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (filt F P) τ)
    {J : DiskTest → Ω → ℝ} (hJm : ∀ φ,Measurable (J φ))
    (hJ : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B τ) (diskIntegrand a.data.length X φ)) atTop (J φ))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X τ J p (diskGen n)=diskGaussValues a.data.length X τ J p n)
    (φ : DiskTest) : (fun ω => diskMeanFromTests J ω φ)=ᵐ[P] -J φ := by
  letI : IsProbabilityMeasure P := hs.1
  have hInt (ω : Ω) (ψ : DiskTest) := (isIntegrand_radial hq ha hs hLaw hc ψ).memLp ω
  obtain ⟨c,hcφ⟩ := exists_disk_comb_tendsto φ
  let ψ (k : ℕ) := comb dWin (c k)
  have hE (k : ℕ) : (fun ω => diskMeanFromTests J ω (ψ k))=ᵐ[P] -J (ψ k) := by
    obtain ⟨S,d,he⟩ := exists_disk_comb_gen (c k)
    change ψ k=∑ i∈S,d i • diskGen i at he
    rw [he]
    filter_upwards [ae_diskMeanFromTests_gen a.data.length hJm hEval,ae_diskIlim_sum hc hInt hJ S d diskGen] with ω hω hj
    simp only [map_sum,map_smul,smul_eq_mul,Pi.neg_apply,hω,hj,mul_neg,Finset.sum_neg_distrib]
  have hlim : TendstoInMeasure P (fun k ω => diskMeanFromTests J ω (ψ k)) atTop (fun ω => diskMeanFromTests J ω φ) := by
    refine tendstoInMeasure_of_tendsto_ae (fun k => ((measurable_distOn_apply _).comp (measurable_diskMeanFromTests hJm)).aestronglyMeasurable) ?_
    exact ae_of_all _ fun ω => ((diskMeanFromTests J ω).continuous.tendsto φ).comp hcφ
  have hd : Tendsto (fun k => greenCov D (ψ k-φ : DiskTest) (ψ k-φ : DiskTest)) atTop (𝓝 0) := by
    have h0 : greenCov D (0:DiskTest) (0:DiskTest)=0 := by
      simpa using disk_greenCov_smul_left RadGen.isOpen_D subset_rfl 0 (0:DiskTest) (0:DiskTest)
    have ht := hcφ.sub_const φ
    rw [sub_self] at ht
    simpa only [h0] using tendsto_disk_greenCov ht
  have hL : Tendsto (fun k => eLpNorm (-J (ψ k)-(-J φ)) 2 P) atTop (𝓝 0) := by
    have hb (k : ℕ) : eLpNorm (-J (ψ k)-(-J φ)) 2 P≤ENNReal.ofReal (Real.sqrt (greenCov D (ψ k-φ : DiskTest) (ψ k-φ : DiskTest))) := by
      have hh := ae_diskIlim_add hc hInt hJ (ψ k-φ) φ
      rw [sub_add_cancel] at hh
      have he : -J (ψ k)-(-J φ)=ᵐ[P] -J (ψ k-φ) := by
        filter_upwards [hh] with ω hω
        simp only [Pi.sub_apply,Pi.neg_apply,hω,Pi.add_apply]
        ring
      rw [eLpNorm_congr_ae he,eLpNorm_neg]
      exact diskIlim_eLpNorm_le hq ha hs hLaw hc hBc hτ _ (hJ _)
    have ht := (ENNReal.continuous_ofReal.tendsto _).comp (hd.sqrt)
    rw [Real.sqrt_zero,ENNReal.ofReal_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) hb
  have hM : TendstoInMeasure P (fun k => -J (ψ k)) atTop (-J φ) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun k => (hJm (ψ k)).neg.aestronglyMeasurable) (hJm φ).neg.aestronglyMeasurable hL
  exact tendstoInMeasure_ae_unique hlim (hM.congr_left fun k => (hE k).symm)

end IGBlueprint.Lib.N21_1Pair
