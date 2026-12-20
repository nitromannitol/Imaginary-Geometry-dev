import IGBlueprint.Lib.N24_4FutureMix

/-! A rectangle of future marked increments tested against a past event. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal
namespace IGBlueprint.Lib.N24_4
open N20_0
open QuantumZipper.RS QuantumZipper.StrongMarkov
local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

def phaseFuture (q ρ μ t : ℝ) (p : EntranceSample) :=
  ((phasePast q ρ μ t p).2, noiseAhead t p)

theorem measurable_phaseFuture (q ρ μ t : ℝ) : Measurable (phaseFuture q ρ μ t) :=
  (measurable_phasePast q ρ μ t).snd.prodMk (measurable_noiseAhead t)

theorem phaseFuture_iterate (q ρ μ t d : ℝ) (n : ℕ) (p : EntranceSample) :
    phaseFuture q ρ μ t ((shiftEntranceSample q ρ μ d)^[n] p) =
      phaseFuture q ρ μ (n*d+t) p := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h : phaseFuture q ρ μ t ∘ shiftEntranceSample q ρ μ d =
        phaseFuture q ρ μ (d+t) :=
      funext fun x => Prod.ext (angular_shift q ρ μ t d x) (noiseAhead_shift q ρ μ t d x)
    rw [show ∀ x, phaseFuture q ρ μ t (shiftEntranceSample q ρ μ d x) = phaseFuture q ρ μ (d+t) x from fun x => congrFun h x,ih]
    congr 1
    push_cast
    ring

theorem skew_rectangle {W : Measure CPath} [IsProbabilityMeasure W]
    (hB : IsBrownianReal RadTransfer.canonBM0 W) (hW : ∀ᵐ f ∂W, f.1 0 = 0)
    {q ρ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (μ s t : ℝ) {d : ℝ} (hd : 0 < d)
    {A : Set EntranceSample} (hA : MeasurableSet[phasePastSpace q ρ μ s] A)
    {B : Set (AddCircle fullTurn)} (hD : MeasurableSet B)
    {C : Set (ℝ≥0 → ℝ)} (hC : MeasurableSet C) :
    let P := (W.prod W).prod circleAngleLaw
    let U := phaseFuture q ρ μ t ⁻¹' (B ×ˢ C)
    Tendsto (fun n : ℕ => P.real (A ∩ (shiftEntranceSample q ρ μ d)^[n] ⁻¹' U))
      atTop (𝓝 (P.real A * P.real U)) := by
  intro P U
  have ht : Tendsto (fun n : ℕ => (n : ℝ)*d+t) atTop atTop :=
    tendsto_atTop_add_const_right atTop t (tendsto_natCast_atTop_atTop.atTop_mul_const hd)
  have hh := mix_moving_cut hB hW hq hρ μ s hA hD hC ht
  have hU : P.real U = circleAngleLaw.real B * (P.map (noiseAhead 0)).real C :=
    future_mass hB hW q ρ μ t hD hC
  rw [hU]
  refine hh.congr fun n => ?_
  congr 2
  ext p
  change (phaseFuture q ρ μ (n*d+t) p ∈ B ×ˢ C) ↔
    phaseFuture q ρ μ t ((shiftEntranceSample q ρ μ d)^[n] p) ∈ B ×ˢ C
  rw [phaseFuture_iterate]

end IGBlueprint.Lib.N24_4
