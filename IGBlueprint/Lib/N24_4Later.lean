import IGBlueprint.Lib.N24_4Skew

/-! Recover later observations from the phase and increments at an earlier cut. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal
namespace IGBlueprint.Lib.N24_4
open N20_0
open QuantumZipper.RS QuantumZipper.StrongMarkov
local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

theorem later_le (q ρ μ : ℝ) :
    Antitone (fun t => observed (phaseFuture q ρ μ t)) := by
  intro s t hst
  let u := (t-s).toNNReal
  have hu : s + (u : ℝ) = t := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hst)]
    ring
  let read (y : AddCircle fullTurn × (ℝ≥0 → ℝ)) :=
    (y.1 + (2 / (ρ+2) * (Real.sqrt q * y.2 u + q * μ * (t-s)) : ℝ),
      fun v => y.2 (u+v) - y.2 u)
  have hm : Measurable read :=
    (measurable_fst.add (AddCircle.measurable_mk'.comp (measurable_const.mul
      ((measurable_const.mul ((measurable_pi_apply u).comp measurable_snd)).add
        measurable_const)))).prodMk (Measurable.of_eval fun v =>
      ((measurable_pi_apply (u+v)).comp measurable_snd).sub
        ((measurable_pi_apply u).comp measurable_snd))
  have he : phaseFuture q ρ μ t = read ∘ phaseFuture q ρ μ s := by
    funext p
    apply Prod.ext
    · simp only [Function.comp_apply,read,phaseFuture,phasePast,noiseAhead,entranceFuture,
        hu,add_assoc,← AddCircle.coe_add]
      congr 2
      unfold phaseIncrement
      ring
    · funext v
      simp only [Function.comp_apply,read,phaseFuture,noiseAhead,entranceFuture,
        NNReal.coe_add,← add_assoc,hu,sub_sub_sub_cancel_right]
  change observed (phaseFuture q ρ μ t) ≤ observed (phaseFuture q ρ μ s)
  rw [he]
  exact (hm.comp (show Measurable[observed (phaseFuture q ρ μ s)] (phaseFuture q ρ μ s)
    from Measurable.of_comap_le le_rfl)).comap_le

end IGBlueprint.Lib.N24_4
