import IGBlueprint.Lib.N20_0RandomGap
import IGBlueprint.Lib.OneStrong
import InteractingSLE.Spec.Sec2.RestartMarkov

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N21_1Pair

open OneLaw OneRad GapLimit RMk RadTransfer QuantumZipper.RS QuantumZipper.StrongMarkov

/-- A random initial gap known at time zero can be solved in an arbitrary
filtered Brownian space. The shifted driver absorbs the initial gap in the
regularized equations, so the measurable continuous version remains adapted
to the given filtration. -/
theorem exists_adapted_random_gap {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {q r μ : ℝ} (hq : 0 < q) (hr : -2 < r)
    {Z : Ω → ℝ} (hZm : Measurable[F 0] Z) (hZ : ∀ ω, Z ω ∈ Icc 0 (2 * π))
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0) :
    ∃ X : ℝ≥0 → Ω → ℝ, (∀ t, Measurable[F t] (X t)) ∧
      (∀ ω, Continuous (X · ω)) ∧ (∀ ω t, X t ω ∈ Icc 0 (2 * π)) ∧
      (∀ ω, X 0 ω = Z ω) ∧ ∀ᵐ ω ∂P, GoodGap q r μ (Z ω) (fun t => B t ω) (fun t => X t ω) := by
  classical
  let H := toCPath B hBc
  have hBm (t : ℝ≥0) : Measurable (B t) := (hB.2.1 t).mono (F.le t) le_rfl
  have hZm' : Measurable Z := hZm.mono (F.le 0) le_rfl
  have hHm : Measurable H := measurable_toCPath hBm hBc
  have hH₀ : ∀ᵐ b ∂P.map H, b.1 0 = 0 :=
    (ae_map_iff hHm.aemeasurable (measurableSet_eq_fun (measurable_canonBM 0) measurable_const)).2 (ae_of_all _ hB₀)
  have hBH := isBrownianReal_canonBM hB.1.toIsPreBrownianReal hBm hBc
  have hBH₀ : IsBrownianReal canonBM0 (P.map H) := by
    refine ⟨hBH.toIsPreBrownianReal.congr fun u => ?_, ae_of_all _ continuous_canonBM0⟩
    filter_upwards [hH₀] with b hb
    simp [canonBM, canonBM0, hb]
  have heB (ω : Ω) (t : ℝ≥0) : canonBM0 t (H ω) = B t ω := by
    change B t ω - B 0 ω = B t ω
    rw [hB₀, sub_zero]
  have hI : IndepFun Z H P := by
    have hi := InteractingSLE.Sec2.Restart.indep_future hB 0
    have hObs : Measurable[observed (smPath B (fun _ => 0))] H := by
      apply @measurable_toCPath Ω (observed (smPath B (fun _ => 0))) B ?_ hBc
      intro t
      have hm : Measurable[observed (smPath B (fun _ => 0))] (smPath B (fun _ => 0)) :=
        Measurable.of_comap_le le_rfl
      have he : (fun ω => smPath B (fun _ => 0) ω t) = B t := by
        funext ω
        simp [smPath, smShift, hB₀]
      rw [← he]
      exact (measurable_pi_apply t).comp hm
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hi hZm.comap_le) hObs.comap_le
  let E := (fun ω => (Z ω,H ω)) ⁻¹' N20_0.canonicalGapEvent q r μ
  have hEm : MeasurableSet E := (hZm'.prodMk hHm) (N20_0.measurableSet_canonicalGapEvent hq hr)
  have hEa : ∀ᵐ ω ∂P, ω ∈ E :=
    N20_0.ae_canonicalGapEvent_indep hq hr hZm' hHm hI (ae_of_all _ hZ) hBH₀
  have hE0 : MeasurableSet[F 0] E := by
    simpa only [compl_compl] using (hnull Eᶜ hEm.compl (ae_iff.1 hEa)).compl
  let X (t : ℝ≥0) (ω : Ω) := if ω ∈ E then gapPath q r μ (Z ω) canonBM0 (H ω) t else Z ω
  let e := -Real.sqrt q
  let B' (t : ℝ≥0) (ω : Ω) := B t ω + Z ω / e
  have hB'm (t : ℝ≥0) : Measurable[F t] (B' t) :=
    (hB.2.1 t).add ((hZm.mono (F.mono zero_le) le_rfl).div_const _)
  have hB'c (ω : Ω) : Continuous (B' · ω) := (hBc ω).add continuous_const
  have ha : 0 < (r + 2) / 2 := by linarith
  have hpath (t : ℝ≥0) (ω : Ω) :
      gapPath q r μ (Z ω) canonBM0 (H ω) t = gLim ((r + 2) / 2) (q * μ) e 0 B' t ω := by
    unfold gapPath
    rw [gLim_bsh continuous_canonBM0 (e_ne hq) ha]
    apply OneStrong.gLim_congr (continuous_bsh continuous_canonBM0 e) hB'c ha
      (t := t) (ω₁ := (Z ω,H ω)) (ω₂ := ω) ?_ le_rfl
    intro s _
    change canonBM0 s (H ω) + Z ω / e = B s ω + Z ω / e
    rw [heB]
  have hXm (t : ℝ≥0) : Measurable[F t] (X t) := by
    have hEq : X t = fun ω => if ω ∈ E then gLim ((r + 2) / 2) (q * μ) e 0 B' t ω else Z ω := by
      funext ω
      simp only [X, hpath]
    rw [hEq]
    exact Measurable.ite (F.mono zero_le E hE0) (gLim_measurable F hB'm hB'c ha t)
      (hZm.mono (F.mono zero_le) le_rfl)
  have hXgood (ω : Ω) (hω : ω ∈ E) : GoodGap q r μ (Z ω) (fun t => B t ω) (fun t => X t ω) := by
    have hg := N20_0.goodGap_of_canonicalGapEvent hr hω
    have h1 : (fun t => canonBM0 t (H ω)) = fun t => B t ω := funext (heB ω)
    have h2 : gapPath q r μ (Z ω) canonBM0 (H ω) = fun t => X t ω := by
      funext t
      simp only [X, hω, if_true]
    rwa [h1,h2] at hg
  refine ⟨X, hXm, fun ω => ?_, fun ω t => ?_, fun ω => ?_, hEa.mono hXgood⟩
  · by_cases hω : ω ∈ E
    · exact (hXgood ω hω).1
    · simp only [X,hω,if_false]; exact continuous_const
  · by_cases hω : ω ∈ E
    · exact (hXgood ω hω).2.1 t
    · simpa only [X,hω,if_false] using hZ ω
  · by_cases hω : ω ∈ E
    · exact goodGap_zero (hXgood ω hω) (hB₀ ω)
    · simp only [X,hω,if_false]

end IGBlueprint.Lib.N21_1Pair
