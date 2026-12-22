import IGBlueprint.Lib.N27_1Q11Chart

/-!
# Node 27.1, piece Q11: the conditional probability of a model event, read in a chart

`exists_reader`: the conditional probability `G` of an event `S` of the model ray in the half-plane, given the field
on `A`, has at least the probability of `S` as its mean, and it is a lower bound for the conditional probability that a
ray in a chart of `A` is the image of a ray of `S`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Sees)
open IGBlueprint.Lib.N28_2Fin (RayStd decR encR Fine)
open IGBlueprint.Lib.N22_1Fin (rayCode)
open IGBlueprint.Lib.N28_4Fin (cw)
open IGBlueprint.Lib.N27_1Q4 (rayKer)

namespace IGBlueprint.Lib.N27_1Q11

/-- **The conditional probability of a model event, read in a chart.** -/
theorem exists_reader {k : ℝ} (hk : flowing k) (hp : (Seed.flow k 0 0).good) (c : ℝ) {A : Window} (hA : A ≤ hWin)
    (hAI : Complex.I ∈ points A) (hAs : IsSimplyConnected (points A)) (hAb : Bornology.IsBounded (points A))
    {S : Set Ray} (hS : AnalyticSet (encR '' S)) (hSF : ∀ g ∈ S, Fine (around hWin Complex.I) g) :
    ∃ G : Fld A → ℝ≥0∞, Measurable G ∧ (∀ u, G u ≤ 1) ∧
      maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => c) {x | x.1 ∈ S} ≤
        ∫⁻ h, G (restrictField A h) ∂gffLaw hWin (fun _ => c) ∧
      ∀ {U : Window} (_ : LQGMetric.ZBAdmissible U) (_ : U ≠ ⊤) {z : ℂ} {θ : ℝ} {f : ℂ → ℂ} {α : ℂ → ℝ}
        (_ : DifferentiableOn ℂ f (points A)) (_ : InjOn f (points A)) (_ : MapsTo f (points A) (points U))
        (_ : f Complex.I = z) (_ : Lift (points A) f α)
        {μ : Measure (Fld U)} [IsProbabilityMeasure μ] {K : Kernel (Fld U) RayStd} [IsMarkovKernel K]
        (_ : ∀ᵐ u ∂μ, ∀ᵐ s ∂K u, Fine (around U z) (decR s))
        (_ : ∀ a b, (0 : ℂ) ∈ points (cw a) → IsConnected (points (cw a)) → insideCompactly (cw a) (cw b) →
          (∀ w ∈ closure (points (cw b)), w + z ∈ f '' points A) →
          ∀ᵐ u ∂μ, (K u).map (fun s => rayCode (Ray.stop (around U z) (cw a) (decR s))) =
            rayKer hp (cw a) (cw b) (moveField (cw b) z (θ * chi k) u))
        (_ : μ.map (coordField A f (fun w => α w - θ) (chi k)) ≪
          (gffLaw hWin fun _ => c).map (restrictField A)),
        ∀ᵐ u ∂μ, G (coordField A f (fun w => α w - θ) (chi k) u) ≤
          K u {s | ∃ g ∈ S, Sees k U z θ A f α g (decR s)} := by
  obtain ⟨T, hT, hTS, hTm⟩ := mod_set hp c hS
  have hP : IsProbabilityMeasure (maximal (.flow k 0 0) (around hWin Complex.I) fun _ => c) := (laws_half hp c).max.1
  have h1 := measurable_seenA hA
  have h2 : Measurable fun x : MaxPair (around hWin Complex.I) => encR x.1 :=
    N28_2Fin.measurable_encR.comp measurable_fst
  set Λ : Kernel (Fld A) RayStd := condDistrib (fun x => encR x.1) (seenA A)
    (maximal (.flow k 0 0) (around hWin Complex.I) fun _ => c)
  have hΛ : N21_2Fin.GivenL (maximal (.flow k 0 0) (around hWin Complex.I) fun _ => c) (seenA A)
      (fun x => encR x.1) Λ :=
    N21_2Fin.givenL_of_map_eq h1.aemeasurable h2.aemeasurable
      (compProd_map_condDistrib h1.aemeasurable h2.aemeasurable).symm
  have hG : Measurable fun v => Λ v T := Kernel.measurable_coe _ hT
  refine ⟨fun v => Λ v T, hG, fun v => prob_le_one, hTm.trans (le_of_eq ?_), ?_⟩
  · rw [Measure.map_apply h2 hT, ← lintegral_indicator_one (h2 hT)]
    have h3 := hΛ.test (fun y => T.indicator 1 y.2) ((measurable_one.indicator hT).comp measurable_snd)
    refine Eq.trans h3 ?_
    have h4 : ∀ v, ∫⁻ s, T.indicator 1 s ∂Λ v = Λ v T := fun v => lintegral_indicator_one hT
    simp only [h4]
    rw [← lintegral_map hG h1, law_seenA hp c hA, lintegral_map hG (N2_3R.measurable_restrictField hA)]
  · intro U _ _ z θ f α hfd hfi hfm hfz hα μ _ K _ hKF hKl hac
    subst hfz
    exact reader_chart hk hp c hA hAI hAs hAb hSF hT hTS hΛ hfd hfi hfm hα hKF hKl hac

end IGBlueprint.Lib.N27_1Q11
