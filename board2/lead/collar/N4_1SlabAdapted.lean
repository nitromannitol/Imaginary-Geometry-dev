import IGBlueprint.Lib.N4_1SlabContact
import IGBlueprint.Lib.N4_1SlabObserve

/-! Adaptedness of both the correction and the transformed driving
system from the stopped real coordinates and two chart derivatives. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} [Fintype ι] {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} {p : ∀ ω, SharedSlab ι (σ ω)}

structure Observed (𝓕 : Filtration ℝ≥0 mΩ) (p : ∀ ω, SharedSlab ι (σ ω))
    (R : Ω → ℝ → ℝ) : Prop where
  stop : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)
  w : StronglyAdapted 𝓕 fun t ω => (p ω).w (cut (σ ω) t)
  v : ∀ i, StronglyAdapted 𝓕 fun t ω => (p ω).v (cut (σ ω) t) i
  W : StronglyAdapted 𝓕 fun t ω => (p ω).W ((p ω).s (cut (σ ω) t))
  V : ∀ i, StronglyAdapted 𝓕 fun t ω => (p ω).V ((p ω).s (cut (σ ω) t)) i
  clock : StronglyAdapted 𝓕 fun t ω => (p ω).s (cut (σ ω) t)
  slope : StronglyAdapted 𝓕 fun t ω => (p ω).a (cut (σ ω) t)
  second : StronglyAdapted 𝓕 fun t ω =>
    deriv (deriv ((p ω).f (cut (σ ω) t))) ((p ω).w (cut (σ ω) t))
  remote : StronglyAdapted 𝓕 fun t ω => R ω (cut (σ ω) t)

variable {R : Ω → ℝ → ℝ}

theorem Observed.chart (h : Observed 𝓕 p R) (q : ℝ) (b : ι → ℝ) :
    AdaptedChart 𝓕 p q b := by
  refine adapted_of_observations q b h.stop h.slope ?_ h.clock h.W h.V
  intro t
  exact ((measurable_const.mul (Complex.continuous_re.measurable.comp
    (h.second t).measurable)).div_const _).stronglyMeasurable

theorem Observed.drift (h : Observed 𝓕 p R) (q : ℝ) (b : ι → ℝ) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω => (p ω).correction q b (R ω) (cut (σ ω) t) := by
  have hi (i : ι) := measurable_contact (mΩ := 𝓕 t) (a := p)
    (t := fun ω => cut (σ ω) t) i (fun ω => cut_mem _ _)
    (h.w t).measurable (h.v i t).measurable (h.W t).measurable (h.V i t).measurable
    (h.slope t).measurable (h.second t).measurable
  have hc := Complex.continuous_ofReal.measurable
  unfold correction chartDrift
  simp_rw [fun ω => (p ω).slope _ (cut_mem (σ ω) t)]
  exact (Complex.continuous_re.measurable.comp
    ((((measurable_const.mul (h.second t).measurable).div (hc.comp (h.slope t).measurable)).sub
      (Finset.measurable_sum _ fun i _ => measurable_const.mul (hi i))).add
        (hc.comp (h.remote t).measurable))).div_const _

end IGBlueprint.Lib.N4_1.SharedSlab
