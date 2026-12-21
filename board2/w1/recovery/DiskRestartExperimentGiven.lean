import IGBlueprint.Lib.N21_1DiskRestartRechartBorel
import IGBlueprint.Lib.N21_1DiskRestartFieldFiber
import IGBlueprint.Lib.N21_1DiskRestartParamFiber
import IGBlueprint.Lib.N21_1DiskRestartParamEval
import IGBlueprint.Lib.N21_1DiskRestartParamConv
import IGBlueprint.Lib.N21_1RestartGivenFiber
import IGBlueprint.Lib.N21_1PairMarkovGiven

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.RMk (Rec given_congr)
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open LQGMetric

/-- Deterministic half-line square integrability of a tested Poisson read. -/
theorem diskIntegrand_memLp_path {r : Radial} (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i)) (N : ℕ) (φ : DiskTest) :
    MemLp (diskIntegrand N id φ r) 2 (volume.restrict (Ioi 0)) := by
  have hm := measurable_diskIntegrand_section N id φ r
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ⟨(hm.pow_const 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => sq_nonneg _)]
  have h := diskIntegrand_bound N (fun _ : Unit => r) (fun _ => hc) φ ()
  exact h.trans_lt ENNReal.ofReal_lt_top

/-- Read the two reconstructed Gaussian fields and sew the independent
remainder under the actual radial conditional continuation law. -/
theorem diskRestart_experiment_given {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Radial} {T : Ω → ℝ≥0} {q b C : ℝ} (hq : 0<q) {a : CircleWord}
    (hX : Measurable X) (hT : Measurable T) (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    {J : DiskTest → Ω → ℝ} (hJm : ∀ φ,Measurable (J φ))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (Radial.life ∘ X) J p (diskGen n)=diskGaussValues a.data.length X (Radial.life ∘ X) J p n)
    (hCert : ∀ᵐ ω ∂P,radialValidityEvent a.data.length (X ω))
    {A : Ω → DiskField} (hAm : Measurable A) {ψ : ℕ → Ω → DiskTest} (hψ : ∀ n z,Measurable (fun ω => ψ n ω z))
    {K : DiskTest → ParamWord a.data.length×Radial → ℝ} (hKm : ∀ φ,Measurable (K φ))
    (hK : ∀ u : ParamWord a.data.length,(paramWord a.data.length u).ordered → ∀ φ : DiskTest,
      TendstoInMeasure (radial q (b/Real.sqrt q) (paramWord a.data.length u))
        (fun n r => diskPredRead (paramWord a.data.length u) q b Radial.life φ n (encodeRadial r)) atTop (fun r => K φ (u,r)))
    {L : CircleWord → Measure DiskPair} (hL : Measurable L) (hLp : ∀ c : CircleWord,c.ordered → IsProbabilityMeasure (L c))
    (hMix : ∀ c : CircleWord,c.ordered → ∀ hlen : c.data.length=a.data.length,
      L c=diskGaussJoint c q C (radial q (b/Real.sqrt q) c) id Radial.life (fun φ r => K φ (readParamWord a.data.length c,r)))
    (hH : Measurable fun ω => (X ω).record a (T ω))
    (hR : Measurable fun ω => (X ω).rest (T ω))
    (hGiven : Given (P.restrict {ω | (T ω:ℝ≥0∞)<(X ω).life}) (fun ω => (X ω).record a (T ω))
      (fun ω => (X ω).rest (T ω)) (fun x => radial q (b/Real.sqrt q) x.2.2))
    (hWord : ∀ᵐ x ∂(P.restrict {ω | (T ω:ℝ≥0∞)<(X ω).life}).map (fun ω => (X ω).record a (T ω)),x.2.2.ordered ∧ x.2.2.data.length=a.data.length)
    (hMean : ∀ᵐ ω ∂P.restrict {ω | (T ω:ℝ≥0∞)<(X ω).life},∀ n,
        (∀ h : DiskField,(X ω).rechart (a.strength q) (chi q) b (T ω) h (diskGen n)=h (ψ n ω)+
          (regular dWin (((X ω).atCut a (T ω)).harmonic q C)) (diskGen n)-A ω (ψ n ω)) ∧
        (X ω).rechart (a.strength q) (chi q) b (T ω) (diskMeanFromTests J ω+regular dWin (a.harmonic q C)) (diskGen n)=
          -K (diskGen n) (readParamWord a.data.length ((X ω).atCut a (T ω)),(X ω).rest (T ω))+
            (regular dWin (((X ω).atCut a (T ω)).harmonic q C)) (diskGen n)) :
    let ν := P.restrict {ω | (T ω:ℝ≥0∞)<(X ω).life}
    Given (ν.prod gam) (fun p => (X p.1).record a (T p.1))
      (fun p => ((X p.1).rest (T p.1),(X p.1).rechart (a.strength q) (chi q) b (T p.1)
        (diskGaussField a.data.length X (Radial.life ∘ X) J p+regular dWin (a.harmonic q C)))) (fun z => L z.2.2) := by
  let N := a.data.length
  let E : Set Ω := {ω | (T ω:ℝ≥0∞)<(X ω).life}
  let ν := P.restrict E
  let H (ω : Ω) := (X ω).record a (T ω)
  let R (ω : Ω) := (X ω).rest (T ω)
  let U (x : Rec) := readParamWord N x.2.2
  have hE : MeasurableSet E := measurableSet_lt (measurable_coe_nnreal_ennreal.comp hT) (IGBlueprint.Lib.OneUnique.measurable_life.comp hX)
  have hUm : Measurable U := (measurable_readParamWord N).comp measurable_snd.snd
  obtain ⟨V,hVm,hV⟩ := exists_diskRestart_rechartVersion (P := ν) (X := X) (T := T) (a := a) (q := q) (b := b) (C := C)
    hAm hH.snd.snd hψ (hMean.mono fun ω h n => (h n).1)
  let F₀ := diskGaussField N X (Radial.life ∘ X) J
  have hF₀ : Measurable F₀ := measurable_diskGaussField hX (IGBlueprint.Lib.OneUnique.measurable_life.comp hX) N hJm
  let F (p : Ω×(ℕ→ℝ)) := V (p.1,F₀ p+regular dWin (a.harmonic q C))
  have hF : Measurable F := hVm.comp (measurable_fst.prodMk ((IGBlueprint.Lib.N25_2.measurable_add_fld _).comp hF₀))
  let f₀ (p : Rec×Radial×(ℕ→ℝ)) := diskGaussField N Prod.snd (Radial.life ∘ Prod.snd) K ((U p.1,p.2.1),p.2.2)
  let f (p : Rec×Radial×(ℕ→ℝ)) := f₀ p+regular dWin (p.1.2.2.harmonic q C)
  have hf₀ : Measurable f₀ := (measurable_diskGaussField measurable_snd (IGBlueprint.Lib.OneUnique.measurable_life.comp measurable_snd) N hKm).comp
    (((hUm.comp measurable_fst).prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  have hf : Measurable f := by
    apply measurable_distOn_iff.2
    intro φ
    exact ((measurable_distOn_apply φ).comp hf₀).add ((measurable_distOn_apply φ).comp ((measurable_diskInitialMean q C).comp measurable_fst.snd.snd))
  have hMix' : ∀ᵐ x ∂ν.map H,L x.2.2=((radial q (b/Real.sqrt q) x.2.2).prod gam).map (fun p => (p.1,f (x,p.1,p.2))) := by
    filter_upwards [hWord] with x hx
    rw [hMix _ hx.1 hx.2]
    unfold diskGaussJoint
    rw [hx.2]
    rfl
  have hL' : ∀ᵐ x ∂ν.map H,IsProbabilityMeasure (L x.2.2) := hWord.mono fun x hx => hLp _ hx.1
  have hEvalK (u : ParamWord N) (hu : (paramWord N u).ordered) :
      ∀ᵐ p ∂((radial q (b/Real.sqrt q) (paramWord N u)).prod gam),∀ n,
      diskGaussField N id Radial.life (fun φ r => K φ (u,r)) p (diskGen n)=diskGaussValues N id Radial.life (fun φ r => K φ (u,r)) p n := by
    have h := ae_diskParam_eval hq hu (fun φ => (hKm φ).comp (measurable_const.prodMk measurable_id)) (hK u hu)
    simpa only [show (paramWord N u).data.length=N by simp [paramWord],Function.comp_def,id_eq] using h
  have hKfiber := ae_diskRestart_paramFiber hq hGiven hWord hKm hEvalK
  have hRestValid := ae_restart_validity hq hGiven hWord
  have hInt (ω : Ω) (φ : DiskTest) : MemLp (diskIntegrand N X φ ω) 2 (volume.restrict (Ioi 0)) := diskIntegrand_memLp_path (hc ω) N φ
  have hChar := ae_diskGauss_fiberChar hX (IGBlueprint.Lib.OneUnique.measurable_life.comp hX) N hc hInt hJm hEval
  have hFiber : ∀ᵐ ω ∂ν,gam.map (fun ξ => F (ω,ξ))=gam.map (fun ξ => f (H ω,R ω,ξ)) := by
    filter_upwards [hV,hMean,hKfiber,hRestValid,ae_restrict_of_ae hCert,ae_restrict_of_ae hChar,ae_restrict_mem hE] with ω hv hm hk hr hg hcφ hlive
    have hRc : Continuous (R ω).W ∧ ∀ i,Continuous ((R ω).V i) :=
      ⟨(hc ω).1.comp (continuous_const.add continuous_id),fun i => ((hc ω).2 i).comp (continuous_const.add continuous_id)⟩
    have hChar' := diskGauss_fiberChar_of_gen (X := Prod.snd) (τ := Radial.life ∘ Prod.snd) measurable_snd
      (IGBlueprint.Lib.OneUnique.measurable_life.comp measurable_snd) N (ω := (U (H ω),R ω)) hRc (fun φ => diskIntegrand_memLp_path hRc N φ) hKm hk.1 hk.2
    have hMean' (n : ℕ) : (X ω).rechart (a.strength q) (chi q) b (T ω) (diskMeanFromTests J ω+regular dWin (a.harmonic q C)) (diskGen n)=
        (diskMeanFromTests K (U (H ω),R ω)+regular dWin (((X ω).atCut a (T ω)).harmonic q C)) (diskGen n) := by
      rw [ContinuousLinearMap.add_apply,hk.1 n];exact (hm n).2
    have he : (fun ξ => F (ω,ξ))=fun ξ => (X ω).rechart (a.strength q) (chi q) b (T ω) (F₀ (ω,ξ)+regular dWin (a.harmonic q C)) := funext fun ξ => hv _
    rw [he]
    exact diskRestart_fiberLaw (hc ω) a q b C (T ω) hg hlive hr (hInt ω)
      (hF₀.comp measurable_prodMk_left) (hf₀.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) hcφ hChar' hMean'
  have hG := given_of_fiberLaw hGiven hH hR hF hf (hL.comp measurable_snd.snd) hL' hMix' hFiber
  have hfst : (ν.prod gam).map Prod.fst=ν := by rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hAE := ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ hV)
  apply given_congr hG (EventuallyEq.refl _ _)
  filter_upwards [hAE] with p hp
  exact Prod.ext rfl (hp _)

end IGBlueprint.Lib.N21_1Pair
