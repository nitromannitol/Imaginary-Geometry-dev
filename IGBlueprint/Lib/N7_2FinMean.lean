import IGBlueprint.Lib.N7_2FinItoB
import InteractingSLE.Spec.Sec7.LocalExtAStoch
import InteractingSLE.Spec.Sec6.Prop65Point

/-!
# Node 7.2: a random variable of exponential mean one and mean zero; the mean of a stochastic integral
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE.Girsanov
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_2Fin

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- `E f = 0` and `E e^f = 1` force `f = 0`. -/
theorem ae_eq_zero_of_exp [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P)
    (h0 : ∫ ω, f ω ∂P = 0) (he : Integrable (fun ω => Real.exp (f ω)) P)
    (h1 : ∫ ω, Real.exp (f ω) ∂P = 1) : ∀ᵐ ω ∂P, f ω = 0 := by
  have hf1 : Integrable (fun ω => f ω + 1) P := hf.add (integrable_const 1)
  have hg : Integrable (fun ω => Real.exp (f ω) - (f ω + 1)) P := he.sub hf1
  have hg0 : ∫ ω, (Real.exp (f ω) - (f ω + 1)) ∂P = 0 := by
    rw [integral_sub he hf1, integral_add hf (integrable_const 1), h0, h1]
    simp
  have h := (integral_eq_zero_iff_of_nonneg
    (fun ω => sub_nonneg.2 (Real.add_one_le_exp (f ω))) hg).1 hg0
  filter_upwards [h] with ω hω
  by_contra hne
  exact (sub_pos.2 (Real.add_one_lt_exp hne)).ne' hω

variable {𝓕 : Filtration ℝ≥0 mΩ} {B θ : ℝ≥0 → Ω → ℝ}

theorem integral_riemannSum [IsProbabilityMeasure P] (hB : IsFilteredPreBrownian B 𝓕 P)
    (hθm : StronglyAdapted 𝓕 θ) {C : ℝ} (hθb : ∀ t ω, |θ t ω| ≤ C) (n : ℕ) (t : ℝ≥0) :
    ∫ ω, riemannSum B θ n t ω ∂P = 0 := by
  have hM : Martingale B 𝓕 P := IsPreBrownianReal.isMartingale (hX := hB)
  have hi : ∀ j s, Integrable (fun ω => θ (grid n j) ω * B s ω) P := fun j s =>
    (hM.integrable s).bdd_mul (c := C) ((hθm _).mono (𝓕.le _)).aestronglyMeasurable
      (ae_of_all _ fun ω => hθb _ ω)
  have ht : ∀ j, Integrable (fun ω => θ (grid n j) ω *
      (B (min (grid n (j + 1)) t) ω - B (min (grid n j) t) ω)) P := fun j => by
    refine ((hi j (min (grid n (j + 1)) t)).sub (hi j (min (grid n j) t))).congr
      (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply]; ring
  unfold riemannSum
  rw [integral_finsetSum _ fun j _ => ht j]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hjt : grid n j ≤ t
  · have hle : grid n j ≤ min (grid n (j + 1)) t := le_min (grid_mono n (Nat.le_succ j)) hjt
    have h := InteractingSLE.LocalExt.integral_mul_martingale_eq_of_integrable hM hle (hθm _) (hi j _)
    simp only [mul_sub]
    rw [integral_sub (hi j _) (hi j _), h, min_eq_left hjt, sub_self]
  · push Not at hjt
    have h1 : min (grid n j) t = t := min_eq_right hjt.le
    have h2 : min (grid n (j + 1)) t = t := min_eq_right (hjt.le.trans (grid_mono n (Nat.le_succ j)))
    simp [h1, h2]

/-- **A bounded stochastic integral has mean zero.** -/
theorem integral_stochIntegral [IsProbabilityMeasure P] (hB : IsFilteredPreBrownian B 𝓕 P)
    (hθm : StronglyAdapted 𝓕 θ) {C : ℝ} (hθb : ∀ t ω, |θ t ω| ≤ C) (hθreg : IsRiemannRegular P θ)
    (t : ℝ≥0) : ∫ ω, stochIntegral P 𝓕 B θ t ω ∂P = 0 := by
  have h := (isRiemannLimit_stochIntegral hB hθm hθb hθreg t).2
  have hI := (memLp_stochIntegral hB hθm hθb hθreg t).integrable one_le_two
  have hR : ∀ n, Integrable (riemannSum B θ n t) P := fun n =>
    (memLp_riemannSum hB hθm hθb n t).integrable one_le_two
  have h1 : Tendsto (fun n => eLpNorm (riemannSum B θ n t - stochIntegral P 𝓕 B θ t) 1 P) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => ?_
    exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two ((hR n).sub hI).aestronglyMeasurable
  have h2 := tendsto_integral_of_L1' _ hI.aestronglyMeasurable (Eventually.of_forall hR) h1
  simp only [integral_riemannSum hB hθm hθb] at h2
  exact (tendsto_nhds_unique h2 tendsto_const_nhds)

end IGBlueprint.Lib.N7_2Fin
