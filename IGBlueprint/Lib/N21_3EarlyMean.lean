import IGBlueprint.Lib.N21_3MeanDifference
import IGBlueprint.Lib.N21_3VisibleMean
import IGBlueprint.Lib.N21_3ReferenceRecord
import IGBlueprint.Lib.N21_3VarFix

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N21_2 QuantumZipper.CA.Koebe

theorem support_uniform_early (f : PlaneTest) (hf : 0∉tsupport f) (t : ℝ) :
    ∃ s ≤ t, ∀ e : PlaneRay,e.admissible→tsupport f⊆e.outside s := by
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 (isClosed_tsupport (f:=f)).isOpen_compl 0 hf
  have hl : Tendsto (fun s : ℝ=>koebeCovConst*Real.exp (-s)) atBot atTop := by
    have h : Tendsto (fun s : ℝ=>Real.exp (-s)) atBot atTop := Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
    exact h.const_mul_atTop koebeCovConst_pos
  obtain ⟨a,ha⟩ := eventually_atBot.1 (hl.eventually (eventually_gt_atTop δ⁻¹))
  let s := min a t
  refine ⟨s,min_le_right _ _,fun e he z hz=>?_⟩
  have hz0 : z≠0 := fun h=>hf (h ▸ hz)
  have hzδ : δ ≤ ‖z‖ := by
    by_contra! h
    exact hball (by simpa [Metric.mem_ball,dist_zero_right] using h) hz
  have hδs : δ⁻¹<koebeCovConst*Real.exp (-s) := ha s (min_le_left _ _)
  have hzB : z⁻¹∈Metric.closedBall (0:ℂ) δ⁻¹ := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_inv]
    exact inv_le_inv₀ (lt_of_lt_of_le hδ hzδ) hδ |>.2 hzδ
  have hR := closedBall_subset_of_le he hδs (le_refl s)
  have hI : z∈(fun z : ℂ=>z⁻¹) '' (recipChart (e.inv s) '' Metric.ball 0 1 \ {0}) :=
    ⟨z⁻¹,⟨hR hzB,by simpa using hz0⟩,inv_inv z⟩
  rw [image_inv_recip (reciprocalDisk_inv he s)] at hI
  exact planePart_subset_compl _ hI

theorem reference_condExp_full_visible {p : Seed} (hp : p.good) {K : Measure (PlanePair p)}
    (hK : PlanePrescription p K) (hKray : K.map Prod.fst=p.rayLaw)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : PlanePair p→E} (hX : Integrable X K) (t : ℝ) :
    K[X|visibleFilt p K t]=ᵐ[K] K[X|recFilt K p.ρ t] := by
  haveI := hK.1
  obtain ⟨c,hcm,hc⟩ := exists_record_condExp ((measurable_fixed_record p t).comp measurable_fst) hX
  let Y := c ∘ fullRecordRead p t ∘ VisibleRecord p t
  have hY : StronglyMeasurable[visibleFilt p K t] Y :=
    (measurable_readSigma K (hcm.comp (measurable_fullRecordRead p t))
      ((hcm.comp (measurable_fullRecordRead p t)).comp (measurable_visibleRecord p t)) (fun _=>rfl)).stronglyMeasurable
  have he : K[X|recFilt K p.ρ t]=ᵐ[K] Y := by
    filter_upwards [hc,ae_fullRecordRead hp hKray t] with x hx hy
    change _=c (fullRecordRead p t (VisibleRecord p t x))
    rw [← show x.1.record p.ρ t=fullRecordRead p t (VisibleRecord p t x) from hy]
    exact hx
  have hi : Integrable Y K := integrable_condExp.congr he
  have hEq : K[Y|visibleFilt p K t]=ᵐ[K] Y := ae_of_all _ fun x=>congrFun (condExp_of_stronglyMeasurable ((visibleFilt p K).le t) hY hi) x
  exact (condExp_condExp_of_le (visibleRecord_filtration_le p K t) ((recFilt K p.ρ).le t)).symm.trans
    ((condExp_congr_ae (m:=visibleFilt p K t) he).trans
      (hEq.trans he.symm))

theorem meanDifference_early {p : Seed} (hp : p.good) {J K : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hK : PlanePrescription p K)
    (hKray : K.map Prod.fst=p.rayLaw)
    (f : PlaneTest) (hf : mass f=0) {m n : ℝ→CenterRec→ℝ}
    (hn : ∀ t,Measurable (n t))
    (hmE : ∀ t,J[fun x=>x.2.rep f|visibleFilt p J t]=ᵐ[J] m t ∘ VisibleRecord p t)
    (hnE : ∀ t,K[fun x=>x.2.rep f|visibleFilt p K t]=ᵐ[K] n t ∘ VisibleRecord p t)
    (s : ℝ) (hsupp : ∀ e : PlaneRay,e.admissible→tsupport f⊆e.outside s) :
    meanDifference p m n s=ᵐ[J] 0 := by
  haveI := hJ.1
  haveI := hK.1
  obtain ⟨M,hM,_⟩ := exists_charMart K hK
  have hX := integrable_tested_field_zeroMass hp hK f hf
  have hKfull := reference_condExp_full_visible hp hK hKray hX s
  have hKmean := plane_test_mean hp hK s (hM s).2 f hf
  have hKn : ∀ᵐ x∂K,n s ((visibleRay p x.1).record p.ρ s)=∫ z,(visibleRay p x.1).mean p s z*f z := by
    filter_upwards [hnE s,hKfull,hKmean,(hM s).1,hK.2.2.1] with x hx hy hz hr ha
    obtain ⟨l,hl⟩ := hr.2
    exact (hx.symm.trans (hy.trans hz)).trans (test_mean_repr_zero ha hr.1 hl f hf (hsupp _ ha))
  have hJn := ae_visible_transfer hp hJ hK (P:=fun e=>n s (e.record p.ρ s)=∫ z,e.mean p s z*f z) hKn
  obtain ⟨L,hL,_⟩ := exists_charMart J hJ
  have hJmean := plane_test_mean hp hJ s (hL s).2 f hf
  have he : J[fun x=>x.2.rep f|recFilt J p.ρ s]=ᵐ[J] n s ∘ VisibleRecord p s := by
    filter_upwards [hJmean,hJn,(hL s).1,hJ.2.2.1] with x hx hy hr ha
    obtain ⟨l,hl⟩ := hr.2
    exact hx.trans ((test_mean_repr_zero ha hr.1 hl f hf (hsupp _ ha)).trans hy.symm)
  have hNm : StronglyMeasurable[visibleFilt p J s] (n s ∘ VisibleRecord p s) :=
    (measurable_readSigma J (hn s) ((hn s).comp (measurable_visibleRecord p s)) (fun _=>rfl)).stronglyMeasurable
  have hNi : Integrable (n s ∘ VisibleRecord p s) J := integrable_condExp.congr he
  have hJproj : J[fun x=>x.2.rep f|visibleFilt p J s]=ᵐ[J] n s ∘ VisibleRecord p s :=
    (condExp_condExp_of_le (visibleRecord_filtration_le p J s) ((recFilt J p.ρ).le s)).symm.trans
      ((condExp_congr_ae (m:=visibleFilt p J s) he).trans
        (ae_of_all _ fun x=>congrFun (condExp_of_stronglyMeasurable ((visibleFilt p J).le s) hNm hNi) x))
  filter_upwards [hmE s,hJproj] with x hx hy
  change m s (VisibleRecord p s x)-n s (VisibleRecord p s x)=0
  exact sub_eq_zero.2 (hx.symm.trans hy)

end IGBlueprint.Lib.N21_3
