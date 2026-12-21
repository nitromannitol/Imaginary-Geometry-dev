import IGBlueprint.Lib.N4_1ItoStoppedChart
import IGBlueprint.Lib.N4_1PathwiseMartingale

/-! The image martingale and its bracket require only local Taylor
bounds with finite sample-dependent constants on the stopped chart. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open Semimart
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B G D H I : ℝ≥0 → Ω → ℝ} {K : ℝ} {σ : Ω → ℝ≥0}

set_option maxHeartbeats 500000 in
theorem stopped_local_chart_pair (hB : IsFilteredBrownianReal 𝓕 B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hk : 1 ≤ K) (hσK : ∀ ω, (σ ω : ℝ) ≤ K)
    (hb : ∀ t ω, |B (min t (σ ω)) ω| ≤ K)
    (hd : StronglyAdapted 𝓕 D) (hh : StronglyAdapted 𝓕 H)
    (hg : StronglyAdapted 𝓕 G) (hi : StronglyAdapted 𝓕 I)
    (hdK : ∀ t ω, |D t ω| ≤ K) (hhK : ∀ t ω, |H t ω| ≤ K)
    (hgK : ∀ t ω, |G t ω| ≤ K) (hiK : ∀ t ω, |I t ω| ≤ K)
    (hgc : ∀ ω, Continuous (G · ω)) (hdc : ∀ ω, Continuous (D · ω))
    (hgσ : ∀ t ω, G (min t (σ ω)) ω = G t ω)
    (hdσ : ∀ t ω, D (min t (σ ω)) ω = D t ω)
    (hiσ : ∀ t ω, I (min t (σ ω)) ω = I t ω)
    (hI : ∀ ω, ∀ t ≤ σ ω, I t ω = ∫ u in (0 : ℝ)..t, D u.toNNReal ω ^ 2)
    (hp : ∀ᵐ ω ∂P, ∃ C J, 0 ≤ C ∧ 0 ≤ J ∧
      ControlledTrades (fun t ω => B (min t (σ ω)) ω)
        (fun t ω => B (min t (σ ω)) ω ^ 2 - ↑(min t (σ ω)))
        (fun t ω => D t ω - 2*H t ω*B (min t (σ ω)) ω) H G C J ω) :
    Martingale G 𝓕 P ∧ Martingale (fun t ω => G t ω ^ 2 - I t ω) 𝓕 P := by
  haveI := hB.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let M := fun t ω => B (min t (σ ω)) ω
  let Q := fun t ω => M t ω ^ 2 - ↑(min t (σ ω))
  let α := fun u ω => cut (σ ω) (fun _ => 1) u
  let F := fun t ω => D t ω - 2*H t ω*M t ω
  have hm : Martingale M 𝓕 P := (stopped_driver_pair hB hBc hσ).1
  have hq : Martingale Q 𝓕 P := (stopped_driver_pair hB hBc hσ).2
  have hmc : ∀ ω, Continuous (M · ω) := fun ω =>
    (hBc ω).comp (continuous_id.min continuous_const)
  have he : Q = fun t ω => M t ω ^ 2 - ∫ u in (0 : ℝ)..t, α u ω := by
    funext t ω
    simp only [Q, α, integral_stopped_unit]
  have hα0 : ∀ u ω, 0 ≤ α u ω := by
    intro u ω
    unfold α cut
    split <;> norm_num
  have hαK : ∀ u ω, α u ω ≤ K := by
    intro u ω
    unfold α cut
    split
    · exact hk
    · exact zero_le_one.trans hk
  have hαm : ∀ ω, Measurable (α · ω) := fun ω => measurable_cut measurable_const
  have hK := zero_le_one.trans hk
  have hqK (t ω) : |Q t ω| ≤ K^2+K := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb t ω) _
    · rw [abs_of_nonneg (NNReal.coe_nonneg _)]
      exact (NNReal.coe_le_coe.2 (min_le_right _ _)).trans (hσK ω)
  have hf : StronglyAdapted 𝓕 F := fun t =>
    (hd t).sub ((stronglyMeasurable_const.mul (hh t)).mul (hm.stronglyAdapted t))
  have hfK (t ω) : |F t ω| ≤ K+2*K*K := by
    refine (abs_sub _ _).trans (add_le_add (hdK t ω) ?_)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hhK t ω) (by norm_num)) (hb t ω)
      (abs_nonneg _) (by positivity)
  obtain ⟨ha₁,ha₂,ha₃⟩ := square_adapted hm.stronglyAdapted hd hg hh hi
  obtain ⟨b₁,b₂,b₃⟩ := square_bounds hK hb hdK hgK hhK hiK
  let L := K+(K^2+K)+(K+2*K*K)+(2*K*(K+2*K*K)+2*K*K^2)+(2*K*K+K^2)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hKL : K ≤ L := by dsimp [L]; nlinarith
  have hqL : K^2+K ≤ L := by dsimp [L]; nlinarith
  have hfL : K+2*K*K ≤ L := by dsimp [L]; nlinarith
  have hb₁ : 2*K*(K+2*K*K)+2*K*K^2 ≤ L := by dsimp [L]; nlinarith
  have hb₂ : 2*K*K+K^2 ≤ L := by dsimp [L]; nlinarith
  refine ⟨martingale_of_pathwise_trades hL hm (fun t ω => (hb t ω).trans hKL) hmc
    he hq (fun t ω => (hqK t ω).trans hqL) hα0 (fun u ω => (hαK u ω).trans hKL)
    hαm hf hh (fun t ω => (hfK t ω).trans hfL) (fun t ω => (hhK t ω).trans hKL)
    hg (fun t ω => (hgK t ω).trans hKL) hp,?_⟩
  refine martingale_of_pathwise_trades hL hm (fun t ω => (hb t ω).trans hKL) hmc
    he hq (fun t ω => (hqK t ω).trans hqL) hα0 (fun u ω => (hαK u ω).trans hKL)
    hαm ha₁ ha₂ (fun t ω => (b₁ t ω).trans hb₁) (fun t ω => (b₂ t ω).trans hb₂)
    ha₃ (fun t ω => (b₃ t ω).trans hqL) ?_
  filter_upwards [hp] with ω hω
  obtain ⟨C,J,hC,hJ,htr⟩ := hω
  have hM := uniform_of_frozen (r := σ ω) (hmc ω) (fun t => by simp [M,min_assoc])
  have hG := uniform_of_frozen (hgc ω) (hgσ · ω)
  have hD := uniform_of_frozen ((hdc ω).pow 2) (fun t => congrArg (fun x : ℝ => x^2) (hdσ t ω))
  have hI' := square_clock_stopped (hσK ω) (hdc ω) (hdK · ω) (hiσ · ω) (hI ω)
  let E := 2*K*C+K+J
  exact ⟨2*K*C+E*(2*K+2*K*E),squareCost K E (J+2*K+2*K^2),
    by dsimp [E]; positivity,by unfold squareCost E; positivity,
    square_trades hK hC hJ (hb · ω) (hgK · ω) (hdK · ω) (hhK · ω)
      hM hG hD (fun t => congrFun (congrFun he t) ω) hI' htr⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.stopped_local_chart_pair
