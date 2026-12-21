import InteractingSLE.Spec.Ito.Bracket
import IGBlueprint.Lib.N2_2Act3

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Ito

/-- A smooth local observable with vanishing generator has the stopped
martingale, quadratic variation and Brownian cross-variation identities. -/
theorem localObservable_brackets {Ω E : Type} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω,Continuous (B · ω))
    {U : Set (E × ℝ)} (hU : IsOpen U) {Φ : E × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ U)
    {K : Set (E × ℝ)} (hK : IsCompact K) (hKU : K⊆U)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime F fun ω => (σ ω:WithTop ℝ≥0))
    {Λ : ℝ≥0 → Ω → E} {lam : ℝ → Ω → E}
    (hΛm : ∀ t,Measurable[F t] fun ω => Λ (min t (σ ω)) ω)
    (hlam : ∀ ω,IntervalIntegrable (lam · ω) volume 0 (σ ω))
    (hΛ : ∀ ω (t : ℝ≥0),t≤σ ω → Λ t ω=Λ 0 ω+∫ s in (0:ℝ)..t,lam s ω)
    {Kb : ℝ} (hKb : ∀ ω,∫ s in (0:ℝ)..(σ ω),‖lam s ω‖≤Kb)
    (hState : ∀ ω (t : ℝ≥0),t≤σ ω → (Λ t ω,B t ω)∈K)
    (hGen : ∀ ω,∀ᵐ u ∂volume.restrict (Icc 0 (σ ω:ℝ)),itoGen Φ (Λ u.toNNReal ω,B u.toNNReal ω) (lam u ω)=0) :
    let M (t : ℝ≥0) (ω : Ω) := Φ (Λ (min t (σ ω)) ω,B (min t (σ ω)) ω)
    let Y (t : ℝ≥0) (ω : Ω) := B (min t (σ ω)) ω
    let p (u : ℝ) (ω : Ω) := partialSnd Φ (Λ u.toNNReal ω,B u.toNNReal ω)
    Martingale M F P ∧
      Martingale (fun t ω => M t ω^2-∫ u in (0:ℝ)..(min t (σ ω):ℝ≥0),p u ω^2) F P ∧
      Martingale (fun t ω => M t ω*Y t ω-∫ u in (0:ℝ)..(min t (σ ω):ℝ≥0),p u ω) F P := by
  let M (t : ℝ≥0) (ω : Ω) := Φ (Λ (min t (σ ω)) ω,B (min t (σ ω)) ω)
  let Y (t : ℝ≥0) (ω : Ω) := B (min t (σ ω)) ω
  let p (u : ℝ) (ω : Ω) := partialSnd Φ (Λ u.toNNReal ω,B u.toNNReal ω)
  have h0 := martingale_itoLocalized hB hBc hU hΦ hK hKU hσ hΛm hlam hΛ hKb hState
  have h2 := martingale_itoLocalized hB hBc hU (hΦ.mul hΦ) hK hKU hσ hΛm hlam hΛ hKb hState
  have hC := martingale_itoLocalized hB hBc hU (hΦ.mul contDiff_obsX.contDiffOn) hK hKU hσ hΛm hlam hΛ hKb hState
  have hgen (ω : Ω) (t : ℝ≥0) : ∀ᵐ u ∂volume.restrict (Ioc 0 (min t (σ ω):ℝ)),
      itoGen Φ (Λ u.toNNReal ω,B u.toNNReal ω) (lam u ω)=0 := by
    have hsub : Ioc (0:ℝ) (min t (σ ω):ℝ)⊆Icc 0 (σ ω:ℝ) := fun u hu => ⟨hu.1.le,hu.2.trans (by exact_mod_cast min_le_right t (σ ω))⟩
    exact ae_mono (Measure.restrict_mono hsub le_rfl) (hGen ω)
  have hzero (ω : Ω) (t : ℝ≥0) : (∫ u in (0:ℝ)..(min t (σ ω):ℝ≥0),itoGen Φ (Λ u.toNNReal ω,B u.toNNReal ω) (lam u ω))=0 := by
    rw [intervalIntegral.integral_of_le (min t (σ ω)).coe_nonneg]
    exact integral_eq_zero_of_ae (hgen ω t)
  have hsq (ω : Ω) (t : ℝ≥0) : (∫ u in (0:ℝ)..(min t (σ ω):ℝ≥0),itoGen (fun q => Φ q*Φ q) (Λ u.toNNReal ω,B u.toNNReal ω) (lam u ω))=
      ∫ u in (0:ℝ)..(min t (σ ω):ℝ≥0),p u ω^2 := by
    rw [intervalIntegral.integral_of_le (min t (σ ω)).coe_nonneg,intervalIntegral.integral_of_le (min t (σ ω)).coe_nonneg]
    apply integral_congr_ae
    filter_upwards [hgen ω t,ae_restrict_mem measurableSet_Ioc] with u hu hI
    have hst : u.toNNReal≤σ ω := Real.toNNReal_le_iff_le_coe.2 (hI.2.trans (by exact_mod_cast min_le_right t (σ ω)))
    have hc := (hΦ.contDiffAt (hU.mem_nhds (hKU (hState ω _ hst)))).of_le (show (2:WithTop ℕ∞)≤3 by norm_num)
    simp only [itoGen_mul hc hc,hu,mul_zero,add_zero,zero_add,pow_two,p]
  have hcross (ω : Ω) (t : ℝ≥0) : (∫ u in (0:ℝ)..(min t (σ ω):ℝ≥0),itoGen (fun q => Φ q*obsX q) (Λ u.toNNReal ω,B u.toNNReal ω) (lam u ω))=
      ∫ u in (0:ℝ)..(min t (σ ω):ℝ≥0),p u ω := by
    rw [intervalIntegral.integral_of_le (min t (σ ω)).coe_nonneg,intervalIntegral.integral_of_le (min t (σ ω)).coe_nonneg]
    apply integral_congr_ae
    filter_upwards [hgen ω t,ae_restrict_mem measurableSet_Ioc] with u hu hI
    have hst : u.toNNReal≤σ ω := Real.toNNReal_le_iff_le_coe.2 (hI.2.trans (by exact_mod_cast min_le_right t (σ ω)))
    have hc := (hΦ.contDiffAt (hU.mem_nhds (hKU (hState ω _ hst)))).of_le (show (2:WithTop ℕ∞)≤3 by norm_num)
    rw [itoGen_mul hc contDiff_obsX.contDiffAt,itoGen_obsX,partialSnd_obsX,hu,mul_zero,mul_zero,add_zero,zero_add,mul_one]
  refine ⟨?_,?_,?_⟩
  · simpa only [hzero,sub_zero,M] using h0
  · simpa only [hsq,pow_two,M] using h2
  · simp only [hcross] at hC
    exact hC

end IGBlueprint.Lib.N21_1Pair

#print axioms IGBlueprint.Lib.N21_1Pair.localObservable_brackets
