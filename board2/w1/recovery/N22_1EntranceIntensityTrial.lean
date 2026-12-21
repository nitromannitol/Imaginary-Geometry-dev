import IGBlueprint.Lib.N22_1EntranceAbsolute
import IGBlueprint.S21Entrance
import IGBlueprint.Lib.N22_1EntranceSampler
import IGBlueprint.Lib.N22_1ExitRead
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import IGBlueprint.Lib.N21_3ConditionalVariance
import IGBlueprint.Lib.N21_2GivenCondDistrib
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import IGBlueprint.Lib.N22_1IntensityConvolution
import IGBlueprint.Laws
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 N21_1Pair N20_0 LQGMetric

/-- The quotient of the very entrance sample used for absolute lifting
is the frozen entrance law. This identifies the graph hypothesis on
that same sample rather than using a separately chosen coupling. -/
theorem absolute_entrance_join_eq (p : Seed) (hp : p.good) {Q : Measure N21_2.EntranceSample}
    [IsProbabilityMeasure Q] {F : N21_2.EntranceSample→PlaneField}
    (hQ : Q.map (fun x=>(entranceJoin p x).1)=p.rayLaw)
    (hQs : Q.map Prod.snd=(wpField p.r).map (anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor))
    (hRed : ∀ᵐ x∂Q,reduceField p.r (F x)=reduceField p.r x.2)
    (hBank : ∀ᵐ x∂Q,∀ t,(entranceJoin p x).1.hasBanks p t)
    (hData : ∀ (τ : PlaneRay→ℝ),RecordStop p.rayLaw PlaneRay.past τ →
      let e := fun x : N21_2.EntranceSample=>(entranceJoin p x).1
      let t := τ ∘ e
      let H := fun x=> (e x).record p.ρ (t x)
      let G := fun x=>shift (F x) (-((e x).index (t x):ℝ)*p.r)
      ∃ K : Kernel CutRec PlaneField,∃ _ : IsMarkovKernel K,
        Given Q H G K ∧
        (∀ φ : PlaneTest,∀ᵐ x∂Q,(K (H x)).map (fun g=>g φ)=gaussianReal (kernelMean ⊤ K (H x) φ)
          (greenCov ((e x).outside (t x)) φ φ).toNNReal) ∧
        (∀ᵐ x∂Q,Represents (kernelMean ⊤ K (H x)) ((e x).outside (t x))
          (fun z=>(e x).mean p (t x) z+(-((e x).index (t x)):ℤ)*p.r))) :
    Q.map (entranceJoin p)=entrance p := by
  let J := Q.map (entranceJoin p)
  have hI := measurable_entranceJoin p
  have hJ : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  letI := hJ
  have hJf : J.map Prod.fst=p.rayLaw := by
    rw [show J=Q.map (entranceJoin p) from rfl,Measure.map_map measurable_fst hI]
    exact hQ
  have hQ0 : (Q.map (sequenceCut 0 ∘ Prod.fst)).map Prod.fst=p.rayLaw := by
    rw [Measure.map_map measurable_fst ((measurable_sequenceCut 0).comp measurable_fst)]
    exact hQ
  have hJs : J.map Prod.snd=wpField p.r := by
    rw [show J=Q.map (entranceJoin p) from rfl,Measure.map_map measurable_snd hI]
    change Q.map (reduceField p.r ∘ Prod.snd)=_
    rw [←Measure.map_map (measurable_reduce _) measurable_snd,hQs,
      Measure.map_map (measurable_reduce _) (measurable_anchorLift _ _),
      show reduceField p.r ∘ anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor=id from funext fun g=>reduce_anchorLift _ _ g,Measure.map_id]
  have hCan : ∀ᵐ x∂J,x.1.canonical :=
    ae_of_ae_map measurable_fst.aemeasurable (hJf.symm ▸ rayLaw_canonical p hp)
  have hAdm := hCan.mono fun x hx=>show x.1.admissible from ⟨hx.1,fun T=>⟨(hx.2 T).1,(hx.2 T).2.1⟩⟩
  have hGenJ : ∀ᵐ x∂J,x.1.generated := ae_of_ae_map measurable_fst.aemeasurable
    (hJf.symm ▸ (rayLaw_planeLaw p hp).2.1.mono fun _ h=>h.1)
  have hGen : ∀ᵐ x∂Q,(entranceJoin p x).1.generated := ae_of_ae_map hI.aemeasurable hGenJ
  have hP : PlanePrescription p J := by
    refine ⟨hJ,hJs.symm ▸ wpField_isWP p hp,hAdm,?_⟩
    intro τ hτ H
    have hτ' : RecordStop p.rayLaw PlaneRay.past τ := hJf ▸ hτ
    obtain ⟨K,hK,hGiven,hGaussian,hMean⟩ := hData τ hτ'
    letI := hK
    have hCont : ∀ᵐ e∂p.rayLaw,e∈planeCont :=
      (rayLaw_planeLaw p hp).2.1.mono fun e h=>⟨continuous_of_generated h.1,h.2.1⟩
    have hF : AEMeasurable (fun e : PlaneRay=>e.record p.ρ (τ e)) (J.map Prod.fst) :=
      hJf.symm ▸ aemeasurable_plane_record hCont hτ'.1 p.ρ
    have hHJ : AEMeasurable H J := hF.comp_measurable measurable_fst
    have hR : ∀ᵐ x∂Q,reduceField p.r
        (shift (F x) (-((entranceJoin p x).1.index (τ (entranceJoin p x).1):ℝ)*p.r))=reduceField p.r x.2 := by
      filter_upwards [hRed] with x hx
      let i := (entranceJoin p x).1.index (τ (entranceJoin p x).1)
      change reduceField p.r (shift (F x) (-((i:ℤ):ℝ)*p.r))=reduceField p.r x.2
      rw [show -((i:ℤ):ℝ)=((-i:ℤ):ℝ) by push_cast <;> rfl,←hx]
      exact (Quot.sound ⟨-i,rfl⟩).symm
    let M := kernelMean ⊤ K ∘ hHJ.mk H
    have hRep : ∀ᵐ x∂J,∃ j : ℤ,Represents (kernelMean ⊤ K (H x))
        (x.1.outside (τ x.1)) (fun z=>x.1.mean p (τ x.1) z+j*p.r) := by
      apply ae_entranceJoin p hp hQ0
      filter_upwards [hMean] with x hx
      exact ⟨-((entranceJoin p x).1.index (τ (entranceJoin p x).1)),hx⟩
    have hb : ∀ᵐ x∂J,x.1.hasBanks p (τ x.1) :=
      ae_entranceJoin p hp hQ0 (hBank.mono fun x hx=>hx (τ (entranceJoin p x).1))
    refine ⟨M,?_,stopped_plane_modGiven p hp hQ0 hGiven hR hHJ hGen hGaussian⟩
    filter_upwards [hRep,hb,hHJ.ae_eq_mk] with x hx hb' he
    exact ⟨hb',by simpa [M,←he] using hx⟩
  exact (n21_3 p hp J hP).2.1 (Or.inr hCan)

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 LQGMetric

/-- The reference ray for the proper compact-exit transfer is the
normalized entrance sample. Integer lifts preserve the exit geometry,
and an absolutely continuous finite weight followed by any Markov
exterior resampling preserves the domination of the reference ray. -/
theorem exit_witness_of_resample (p : Seed) {U V : Window}
    {Q : Measure EntranceSample} [IsProbabilityMeasure Q]
    (hQ : Q.map (fun x=>(entranceJoin p x).1)=p.rayLaw)
    {P : Measure (EntranceSample×ℤ)} [IsProbabilityMeasure P]
    (hP : P≪Q.prod (Measure.count : Measure ℤ))
    (κ : Kernel (EntranceSample×ℤ) (Fld U)) [IsMarkovKernel κ] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nonempty Ω)
      (R : Measure Ω) (_ : IsProbabilityMeasure R) (Φ : Ω→ExitPair U) (g : Ω→PlaneRay),
      AEMeasurable Φ R ∧ AEMeasurable g R ∧
      ((P ⊗ₘ κ).map (fun x=>((liftRay (entranceJoin p x.1.1).1 x.1.2).exitRay V,x.2))) ≪ R.map Φ ∧
      R.map g≪p.rayLaw ∧
      ∀ᵐ ω∂R,(Φ ω).1∈N20_0.planeCont ∧ (Φ ω).1.η=((g ω).exitRay V).η := by
  letI : StandardBorelSpace (PlaneCode×DiskField) := StandardBorelSpace.prod
  letI : ∀ n : ℕ,MeasurableSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : ∀ n : ℕ,StandardBorelSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : StandardBorelSpace EntranceSequence := @StandardBorelSpace.pi_countable ℕ inferInstance (fun _=>PlaneCode×DiskField) (fun _=>inferInstance) (fun _=>StandardBorelSpace.prod)
  letI : Nonempty EntranceSequence := ⟨fun _=>(default,0)⟩
  letI : StandardBorelSpace EntranceSample := StandardBorelSpace.prod
  let Ω := (EntranceSample×ℤ)×Fld U
  letI : StandardBorelSpace (EntranceSample×ℤ) := StandardBorelSpace.prod
  letI : StandardBorelSpace Ω := StandardBorelSpace.prod
  let R := P ⊗ₘ κ
  let g (x : Ω) := (entranceJoin p x.1.1).1
  let e (x : Ω) := liftRay (g x) x.1.2
  let Φ (x : Ω) : ExitPair U := ((e x).exitRay V,x.2)
  have hg : Measurable g := measurable_fst.comp ((measurable_entranceJoin p).comp measurable_fst.fst)
  have hc (x : Ω) : g x∈N20_0.planeCont := decodePlane_cont (x.1.1.1 0).1
  have he : Measurable e := measurable_liftRay hg hc measurable_fst.snd
  have hec (x : Ω) : e x∈N20_0.planeCont := liftRay_cont (hc x) x.1.2
  have hΦ : AEMeasurable Φ R := (aemeasurable_exitRay he (ae_of_all R hec) V).prodMk measurable_snd.aemeasurable
  have hR : IsProbabilityMeasure R := inferInstance
  refine ⟨Ω,inferInstance,inferInstance,inferInstance,R,hR,Φ,g,hΦ,hg.aemeasurable,Measure.AbsolutelyContinuous.rfl,?_,?_⟩
  · have h : R.map Prod.fst=P := Measure.fst_compProd P κ
    have h2 : (P.map (Prod.fst : EntranceSample×ℤ→EntranceSample))≪Q := by
      have hh := hP.map measurable_fst
      rw [Measure.map_fst_prod] at hh
      exact hh.trans (Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _)
    have hG : Measurable (fun x : EntranceSample=>(entranceJoin p x).1) := measurable_fst.comp (measurable_entranceJoin p)
    change R.map ((fun x : EntranceSample=>(entranceJoin p x).1) ∘ (Prod.fst : EntranceSample×ℤ→EntranceSample) ∘ (Prod.fst : Ω→EntranceSample×ℤ))≪p.rayLaw
    change R.map ((fun x : EntranceSample=>(entranceJoin p x).1) ∘ Prod.fst ∘ (Prod.fst : Ω→EntranceSample×ℤ))≪p.rayLaw
    change R.map (((fun x : EntranceSample=>(entranceJoin p x).1) ∘ (Prod.fst : EntranceSample×ℤ→EntranceSample)) ∘ (Prod.fst : Ω→EntranceSample×ℤ))≪p.rayLaw
    rw [←Measure.map_map (hG.comp measurable_fst) measurable_fst,h,←Measure.map_map hG measurable_fst,←hQ]
    exact h2.map hG
  · refine ae_of_all _ fun x=>?_
    constructor
    · change (e x).absolute ((e x).exitTime V)∈N20_0.planeCont
      exact ⟨⟨(hec x).1.1.comp (continuous_const.min continuous_id),(hec x).1.2.comp (continuous_const.min continuous_id)⟩,(hec x).2.comp (continuous_const.min continuous_id)⟩
    · rfl

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3

/-- On a finite early-center restriction, bounded conditional centers
and variances imply the required square integrability of the actual
field evaluation. -/
theorem memLp_of_bounded_gaussian_given {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω→X} (hH : Measurable H)
    {Y : Ω→ℝ} (K : Kernel X ℝ) [IsMarkovKernel K] (h : Given P H Y K)
    {N : Ω→ℝ} {v : Ω→ℝ≥0} {C D : ℝ} (hC : 0≤C) (hD : 0≤D)
    (hG : ∀ᵐ x∂P,K (H x)=gaussianReal (N x) (v x))
    (hB : ∀ᵐ x∂P,|N x|≤C ∧ (v x:ℝ)≤D) :
    MemLp Y 2 P := by
  let μ := P.map H
  let f (y : ℝ) := y^2
  have hf : StronglyMeasurable f := (continuous_id.pow 2).stronglyMeasurable
  have hKInt : ∀ᵐ z∂μ,Integrable f (K z) := by
    apply (ae_map_iff hH.aemeasurable (ProbabilityTheory.measurableSet_integrable (κ:=K) hf)).2
    filter_upwards [hG] with x hx
    change Integrable f (K (H x))
    rw [hx]
    exact (memLp_id_gaussianReal (μ:=N x) (v:=v x) 2).integrable_sq
  let M (z : X) := ∫ y,‖f y‖∂K z
  have hm : Measurable M := hf.norm.integral_kernel.measurable
  have hMb : ∀ᵐ z∂μ,‖M z‖≤C^2+D := by
    apply (ae_map_iff hH.aemeasurable (measurableSet_le hm.norm measurable_const)).2
    filter_upwards [hG,hB] with x hx hb
    change ‖∫ y,‖y^2‖∂K (H x)‖≤C^2+D
    rw [hx]
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    rw [gaussian_second_moment,Real.norm_of_nonneg (by positivity)]
    exact add_le_add (by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hb.1 2) hb.2
  have hMi : Integrable M μ := Integrable.of_bound hm.aestronglyMeasurable _ hMb
  have hi : Integrable (f∘(Prod.snd : X×ℝ→ℝ)) (μ ⊗ₘ K) :=
    (Measure.integrable_compProd_iff (hf.comp_measurable measurable_snd).aestronglyMeasurable).2 ⟨hKInt,hMi⟩
  have hpair : P.map (fun x=>(H x,Y x))=μ ⊗ₘ K := by
    apply Measure.ext_prod
    intro A B hA hB
    rw [Measure.map_apply_of_aemeasurable (hH.aemeasurable.prodMk h.2.1) (hA.prod hB),
      Measure.compProd_apply_prod hA hB,setLIntegral_map hA (K.measurable_coe hB) hH]
    exact h.2.2.2.2 A B hA hB
  rw [←hpair] at hi
  apply (memLp_two_iff_integrable_sq h.2.1.aestronglyMeasurable).2
  exact (integrable_map_measure (hf.comp_measurable measurable_snd).aestronglyMeasurable
    (hH.aemeasurable.prodMk h.2.1)).1 hi

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- A Gaussian with positive fixed variance has uniformly positive mass
on a fixed interval when its mean ranges over any compact interval. -/
theorem gaussian_interval_lower {v : ℝ≥0} (hv : v≠0) (R : ℝ) (hR : 0≤R) :
    ∃ c : ℝ≥0∞,0<c ∧ ∀ x∈Icc (-R) R,c≤gaussianReal x v (Icc (0:ℝ) 1) := by
  let f (z : ℝ×ℝ) := gaussianPDFReal z.1 v z.2
  have hf : Continuous f := by
    unfold f gaussianPDFReal
    fun_prop
  have hK : IsCompact (Icc (-R) R ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (-R) R ×ˢ Icc (0:ℝ) 1).Nonempty := ⟨(0,0),⟨by linarith, hR⟩,by norm_num⟩
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
  let c := ENNReal.ofReal (f z)
  have hc : 0<c := ENNReal.ofReal_pos.2 (gaussianPDFReal_pos _ _ _ hv)
  refine ⟨c,hc,?_⟩
  intro x hx
  rw [gaussianReal_of_var_ne_zero _ hv,withDensity_apply _ measurableSet_Icc]
  have he : ∫⁻ y in Icc (0:ℝ) 1,c∂volume=c := by
    rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc]
    simp
  rw [←he]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact ENNReal.ofReal_le_ofReal (hmin (show (x,y)∈Icc (-R) R ×ˢ Icc (0:ℝ) 1 from ⟨hx,hy⟩))

/-- A real Gaussian conditional reading with Lebesgue marginal forces
Lebesgue intensity of its conditional center. Sigma-finiteness of the
center law follows from the conditional Gaussian reading itself. -/
theorem center_intensity_of_gaussian {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {N F : Ω→ℝ} (hN : Measurable N) (hF : Measurable F) {v : ℝ≥0} (hv : v≠0)
    (hGiven : Given P N F (fun n=>gaussianReal n v)) (hLaw : P.map F=volume) : P.map N=volume := by
  let ν := P.map N
  have hfinite (n : ℕ) : ν (Icc (-(n:ℝ)) n)<⊤ := by
    obtain ⟨c,hc,hcB⟩ := gaussian_interval_lower hv (n:ℝ) (Nat.cast_nonneg n)
    let A := Icc (-(n:ℝ)) n
    let B := Icc (0:ℝ) 1
    have hA : MeasurableSet A := measurableSet_Icc
    have hB : MeasurableSet B := measurableSet_Icc
    have he : c*ν A≤P {ω|N ω∈A ∧ F ω∈B} := by
      rw [hGiven.2.2.2.2 A B hA hB,Measure.map_apply hN hA]
      rw [←show (∫⁻ _ in N ⁻¹' A,c∂P)=c*P (N ⁻¹' A) by rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hN hA)] with x hx
      exact hcB (N x) hx
    have hb : P {ω|N ω∈A ∧ F ω∈B}≤volume B := by
      rw [←hLaw,Measure.map_apply hF hB]
      exact measure_mono fun x hx=>hx.2
    by_contra! hn
    rw [top_le_iff.mp hn,ENNReal.mul_top (ne_of_gt hc)] at he
    have hBfin : volume B<⊤ := by dsimp [B];rw [Real.volume_Icc];exact ENNReal.ofReal_lt_top
    exact (not_le_of_gt hBfin) (he.trans hb)
  haveI : SigmaFinite ν := Measure.sigmaFinite_of_countable (countable_range (fun n : ℕ=>Icc (-(n:ℝ)) n))
    (by rintro _ ⟨n,rfl⟩;exact hfinite n) (by
      rw [sUnion_range]
      ext x
      simp only [mem_iUnion,mem_Icc,mem_univ,iff_true]
      obtain ⟨n,hn⟩ := exists_nat_gt |x|
      exact ⟨n,by linarith [neg_abs_le x],by linarith [le_abs_self x]⟩)
  apply intensity_eq_volume_of_gaussian_convolution hv
  ext B hB
  rw [Measure.map_apply measurable_add hB,Measure.prod_apply (measurable_add hB)]
  have he (n : ℝ) : gaussianReal 0 v (Prod.mk n ⁻¹' ((fun z : ℝ×ℝ=>z.1+z.2) ⁻¹' B))=gaussianReal n v B := by
    have h := congrArg (fun μ : Measure ℝ=>μ B) (gaussianReal_map_const_add (μ:=0) (v:=v) n)
    have hm : Measurable (fun y : ℝ=>n+y) := measurable_const.add measurable_id
    rw [Measure.map_apply hm hB,zero_add] at h
    exact h
  simp_rw [he]
  have hm : Measurable (fun n : ℝ=>gaussianReal n v B) := by
    simp_rw [gaussianReal_of_var_ne_zero _ hv,withDensity_apply _ hB]
    exact (measurable_uncurry_gaussianPDF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).lintegral_prod_right'
  rw [lintegral_map hm hN]
  have hh := hGiven.2.2.2.2 univ B MeasurableSet.univ hB
  simp only [mem_univ,true_and,preimage_univ,Measure.restrict_univ] at hh
  rw [←hh,←hLaw,Measure.map_apply hF hB]
  rfl

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1

/-- If a real center of Lebesgue intensity admits arbitrarily close
couplings of its gap with an independent stationary gap, then the joint
intensity is exactly Lebesgue times stationary law. This is the limiting
step of the backwards contraction argument. -/
theorem intensity_eq_product_of_close {ν : Measure (ℝ×ℝ)} {π : Measure ℝ} [IsProbabilityMeasure π]
    (hν : ν.map Prod.fst=volume) (Q : ℕ→Measure (ℝ×ℝ×ℝ))
    (hQ : ∀ n : ℕ,(Q n).map (fun z=>(z.1,z.2.1))=ν)
    (hπ : ∀ n : ℕ,(Q n).map (fun z=>(z.1,z.2.2))=volume.prod π)
    (hclose : ∀ n : ℕ,∀ᵐ z∂Q n,|z.2.1-z.2.2|≤(1:ℝ)/((n:ℝ)+1)) : ν=volume.prod π := by
  let μ : Measure (ℝ×ℝ) := volume.prod π
  have hm : μ.map Prod.fst=volume := by simp [μ]
  have hRect (A : Set ℝ) (hA : MeasurableSet A) (hAf : volume A≠⊤) (b : ℝ) : ν (A×ˢ Iic b)=μ (A×ˢ Iic b) := by
    let E (n : ℕ) := A×ˢ Iic (b+(1:ℝ)/((n:ℝ)+1))
    have hEm (n : ℕ) : MeasurableSet (E n) := hA.prod measurableSet_Iic
    have hAnti : Antitone E := by
      intro n m hnm
      apply Set.prod_mono Subset.rfl (Iic_subset_Iic.2 _)
      have hnm' : (n:ℝ) ≤ (m:ℝ) := Nat.cast_le.2 hnm
      exact add_le_add_left (one_div_le_one_div_of_le (by positivity) (by linarith)) _
    have hI : ⋂ n,E n=A×ˢ Iic b := by
      ext z
      simp only [mem_iInter,mem_prod,mem_Iic,E]
      constructor
      · intro hz
        refine ⟨(hz 0).1,?_⟩
        have hlim : Tendsto (fun n : ℕ=>b+(1:ℝ)/((n:ℝ)+1)) atTop (𝓝 b) := by
          simpa only [add_zero] using (tendsto_const_nhds (x:=b)).add tendsto_one_div_add_atTop_nhds_zero_nat
        exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun n=>(hz n).2)
      · rintro ⟨hz,hz'⟩ n
        exact ⟨hz,hz'.trans (le_add_of_nonneg_right (by positivity))⟩
    have hbound (ξ : Measure (ℝ×ℝ)) (hξ : ξ.map Prod.fst=volume) (n : ℕ) : ξ (E n)≠⊤ := by
      apply ne_top_of_le_ne_top hAf
      rw [←hξ,Measure.map_apply measurable_fst hA]
      exact measure_mono fun z hz=>hz.1
    have hμlim := tendsto_measure_iInter_atTop (μ:=μ) (fun n=>(hEm n).nullMeasurableSet) hAnti ⟨0,hbound μ hm 0⟩
    have hνlim := tendsto_measure_iInter_atTop (μ:=ν) (fun n=>(hEm n).nullMeasurableSet) hAnti ⟨0,hbound ν hν 0⟩
    rw [hI] at hμlim hνlim
    have hl (n : ℕ) : ν (A×ˢ Iic b)≤μ (E n) := by
      change ν (A×ˢ Iic b)≤(volume.prod π) (E n)
      rw [←hQ n,←hπ n,Measure.map_apply (measurable_fst.prodMk measurable_snd.fst) (hA.prod measurableSet_Iic),
        Measure.map_apply (measurable_fst.prodMk measurable_snd.snd) (hEm n)]
      apply measure_mono_ae
      filter_upwards [hclose n] with z hz hz'
      refine ⟨hz'.1,?_⟩
      have h := (abs_le.1 hz).1
      linarith [hz'.2]
    have hr (n : ℕ) : μ (A×ˢ Iic b)≤ν (E n) := by
      change (volume.prod π) (A×ˢ Iic b)≤ν (E n)
      rw [←hπ n,←hQ n,Measure.map_apply (measurable_fst.prodMk measurable_snd.snd) (hA.prod measurableSet_Iic),
        Measure.map_apply (measurable_fst.prodMk measurable_snd.fst) (hEm n)]
      apply measure_mono_ae
      filter_upwards [hclose n] with z hz hz'
      refine ⟨hz'.1,?_⟩
      have h := (abs_le.1 hz).2
      linarith [hz'.2]
    exact le_antisymm (ge_of_tendsto hμlim (Eventually.of_forall hl)) (ge_of_tendsto hνlim (Eventually.of_forall hr))
  have hRect' (A B : Set ℝ) (hA : MeasurableSet A) (hAf : volume A≠⊤) (hB : MeasurableSet B) : ν (A×ˢ B)=μ (A×ˢ B) := by
    let C := A×ˢ (univ : Set ℝ)
    let ν' := (ν.restrict C).map Prod.snd
    let μ' := (μ.restrict C).map Prod.snd
    haveI : IsFiniteMeasure (ν.restrict C) := by
      constructor
      rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
      rw [show C=Prod.fst ⁻¹' A from Set.ext fun z=>by simp [C]]
      rw [←Measure.map_apply measurable_fst hA,hν]
      exact hAf.lt_top
    haveI : IsFiniteMeasure ν' := inferInstance
    have he (ξ : Measure (ℝ×ℝ)) (D : Set ℝ) (hD : MeasurableSet D) :
        (ξ.restrict C).map Prod.snd D=ξ (A×ˢ D) := by
      rw [Measure.map_apply measurable_snd hD,Measure.restrict_apply (measurable_snd hD)]
      congr 1
      ext z;simp [C,and_comm]
    have hEq : ν'=μ' := Measure.ext_of_Iic ν' μ' fun b=>by rw [he ν _ measurableSet_Iic,he μ _ measurableSet_Iic,hRect A hA hAf b]
    rw [←he ν B hB,←he μ B hB]
    exact congrArg (fun ξ : Measure ℝ=>ξ B) hEq
  symm
  apply Measure.prod_eq
  intro A B hA hB
  let D (n : ℕ) := A∩spanningSets (volume : Measure ℝ) n
  have hD (n : ℕ) : MeasurableSet (D n) := hA.inter (measurableSet_spanningSets _ _)
  have hDu : ⋃ n,D n=A := by simp only [D,←inter_iUnion,iUnion_spanningSets,inter_univ]
  have hU : ⋃ n,D n×ˢ B=A×ˢ B := by rw [←iUnion_prod_const,hDu]
  have hMono : Monotone (fun n=>D n×ˢ B) := fun n m hnm=>Set.prod_mono (inter_subset_inter_right _ (monotone_spanningSets _ hnm)) Subset.rfl
  rw [←Measure.prod_prod,←hU,hMono.measure_iUnion,hMono.measure_iUnion]
  apply iSup_congr
  intro n
  exact hRect' (D n) B (hD n) ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top _ n)).ne hB

end IGBlueprint.Lib.N22_1
end
