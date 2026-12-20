import IGBlueprint.Lib.N22_1CenterMoments
import InteractingSLE.Spec.Coupling.WholeField5Ext
import InteractingSLE.Spec.Coupling.WholeField5Germ
import Mathlib.Probability.Distributions.Gaussian.Real

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_2 N21_3 InteractingSLE InteractingSLE.WholeField

/-- The real Gaussian conditional law at the stopped clock gives an
exponential martingale at all real frequencies, with its actual
stopped variance. -/
theorem center_exp_martingale {Ω H : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (A : ℝ≥0→Ω→H) (hA : ∀ u,Measurable (A u))
    (hℱ : ∀ u,ℱ u=readSigma P (A u))
    {Y : Ω→ℝ} (hY : Measurable Y)
    (hi : ∀ a : ℝ,Integrable (fun ω=>Real.exp (a*Y ω)) P)
    (N : ℝ≥0→Ω→ℝ) (hN : StronglyAdapted ℱ N)
    (ℓ : ℝ≥0→Ω→ℝ≥0) (hℓ : ∀ u,Measurable[ℱ u] (ℓ u))
    (C : ℝ) (hV : ∀ u,∀ᵐ ω∂P,0≤C-ℓ u ω)
    (hG : ∀ u,∃ K : Kernel H ℝ,∃ _ : IsMarkovKernel K,Given P (A u) Y K ∧
      ∀ᵐ ω∂P,K (A u ω)=gaussianReal (N u ω) (C-ℓ u ω).toNNReal) :
    ∀ a : ℝ,Martingale (fun u ω=>Real.exp (a*N u ω-a^2*(ℓ u ω:ℝ)/2)) ℱ P := by
  intro a
  have hCE (u : ℝ≥0) :
      P[fun ω=>Real.exp (a*Y ω)|ℱ u]=ᵐ[P]
        fun ω=>Real.exp (a*N u ω+a^2*(C-(ℓ u ω:ℝ))/2) := by
    obtain ⟨K,hKm,hGiven,hGauss⟩ := hG u
    letI := hKm
    have hK := given_kernel_unique (given_condDistrib hGiven.1 hGiven.2.1) hGiven
    have hcond : ∀ᵐ x∂P,condDistrib Y (A u) P (A u x)=gaussianReal (N u x) (C-ℓ u x).toNNReal := by
      filter_upwards [hK,hGauss] with x hx hy
      exact hx.trans hy
    rw [hℱ u]
    refine (condExp_read_eq_observed (hA u) (hi a)).trans
      ((condExp_ae_eq_integral_condDistrib (hA u) hY.aemeasurable
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).stronglyMeasurable (hi a)).trans ?_)
    filter_upwards [hcond,hV u] with x hx hv
    rw [hx]
    change mgf id (gaussianReal (N u x) (C-ℓ u x).toNNReal) a=_
    rw [mgf_id_gaussianReal,Real.coe_toNNReal _ hv]
    congr 1
    ring
  let c := Real.exp (-(a^2*C/2))
  have hmart := Martingale.smul c (martingale_condExp (fun ω=>Real.exp (a*Y ω)) ℱ P)
  have had : StronglyAdapted ℱ (fun u ω=>Real.exp (a*N u ω-a^2*(ℓ u ω:ℝ)/2)) := by
    intro u
    exact (Real.measurable_exp.comp (((hN u).measurable.const_mul a).sub
      (((NNReal.continuous_coe.measurable.comp (hℓ u)).const_mul (a^2)).div_const 2))).stronglyMeasurable
  apply hmart.congr had
  intro u
  filter_upwards [hCE u] with x hx
  change c*P[fun ω=>Real.exp (a*Y ω)|ℱ u] x=_
  rw [hx,show c=Real.exp (-(a^2*C/2)) from rfl,←Real.exp_add]
  congr 1
  ring

/-- The initial center is observed at time zero. Its exponential is
a bounded inverse factor on each normalized finite center slab. -/
theorem center_exp_normalize {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {N : ℝ≥0→Ω→ℝ} {ℓ : ℝ≥0→Ω→ℝ≥0}
    (hN : StronglyAdapted ℱ N) (hℓ : ∀ u,Measurable[ℱ u] (ℓ u))
    {K : ℝ} (hB : ∀ᵐ x∂P,|N 0 x|≤K) (a : ℝ)
    (hM : Martingale (fun t x=>Real.exp (a*N t x-a^2*(ℓ t x:ℝ)/2)) ℱ P) :
    Martingale (fun t x=>Real.exp (a*(N t x-N 0 x)-a^2*(ℓ t x:ℝ)/2)) ℱ P := by
  let f (t : ℝ≥0) (x : Ω) := Real.exp (a*N t x-a^2*(ℓ t x:ℝ)/2)
  let w (x : Ω) := Real.exp (-a*N 0 x)
  have hw (t : ℝ≥0) : StronglyMeasurable[ℱ t] w :=
    (Real.measurable_exp.comp (((hN 0).measurable.const_mul (-a)).mono (ℱ.mono bot_le) le_rfl)).stronglyMeasurable
  have hwb : ∀ᵐ x∂P,‖w x‖≤Real.exp (|a| * K) := by
    filter_upwards [hB] with x hx
    change |Real.exp (-a*N 0 x)|≤_
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    calc -a*N 0 x≤|-a*N 0 x| := le_abs_self _
         _=|a| * |N 0 x| := by rw [abs_mul,abs_neg]
         _≤_ := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  let g (t : ℝ≥0) (x : Ω) := w x*f t x
  have hm : Martingale g ℱ P := by
    refine ⟨fun t=>(hw t).mul (hM.stronglyAdapted t),?_⟩
    intro s t hst
    have hi : Integrable (g t) P :=
      (hM.integrable t).bdd_mul ((hw t).mono (ℱ.le t)).aestronglyMeasurable hwb
    have hh := condExp_mul_of_aestronglyMeasurable_left (m:=ℱ s)
      (hw s).aestronglyMeasurable hi (hM.integrable t)
    filter_upwards [hh,hM.2 s t hst] with x hx hy
    change P[w * f t | ℱ s] x=w x*f s x
    change P[f t | ℱ s] x=f s x at hy
    rw [hx]
    change w x*P[f t | ℱ s] x=w x*f s x
    rw [hy]
  convert hm using 1
  funext t x
  unfold g f w
  rw [←Real.exp_add]
  congr 1
  ring

/-- The explicit independent completion of the stopped center is
available from its real exponential martingales. -/
theorem stopped_center_exp_completion {Ω Ξ : Type} [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 mΩ} {𝒲 : Filtration ℝ≥0 mΞ}
    {N : ℝ≥0→Ω→ℝ} {T : Ω→ℝ≥0} {B : ℝ≥0→Ξ→ℝ}
    (hNc : ∀ x,Continuous (N · x)) (hN0 : ∀ x,N 0 x=0)
    (hstop : ∀ t x,N (min t (T x)) x=N t x)
    (hTm : ∀ t,Measurable[ℱ t] (fun x=>min t (T x)))
    (hM : ∀ a : ℝ,Martingale (fun t x=>Real.exp (a*N t x-a^2*((min t (T x)):ℝ)/2)) ℱ P)
    (hB : IsFilteredPreBrownian B 𝒲 Q)
    (hBc : ∀ x,Continuous (B · x)) (hB0 : ∀ x,B 0 x=0) :
    IsFilteredBrownianReal (InteractingSLE.WholeField.prodFiltration ℱ 𝒲)
      (InteractingSLE.WholeField.complNoise N (fun t x=>min t (T x)) B) (P.prod Q) := by
  have hTC := isTCExpMartingale_annClock (𝒢:=fun _ : ℕ=>ℱ) (S:=fun _=>T)
    (fun _=>monotone_const) (fun _=>monotone_const) (fun _=>hTm) hNc hN0
    (fun _ a=>by simpa only [hstop,NNReal.coe_min] using hM a)
  have hClock : InteractingSLE.WholeField.annClock (fun _ : ℕ=>T)=fun t x=>min t (T x) := by
    funext t x
    simp [InteractingSLE.WholeField.annClock]
  have hFil : InteractingSLE.WholeField.iSupFiltration (fun _ : ℕ=>ℱ)=ℱ := by
    ext u A
    rw [InteractingSLE.WholeField.iSupFiltration_apply,iSup_const]
  rw [hFil,hClock] at hTC
  simp_rw [hstop] at hTC
  exact (InteractingSLE.WholeField.IsTCExpMartingale.isFilteredBrownianReal_complNoise hTC hB hBc hB0).1

end IGBlueprint.Lib.N22_1
