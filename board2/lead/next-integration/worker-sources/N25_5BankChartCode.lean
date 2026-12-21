import IGBlueprint.Lib.N30_2KnownMean
import IGBlueprint.Lib.N4_6CompactInverse

/-! Countable compact chart codes relative to the actual recorded sigma
algebra. No measurability of the set of conformal candidate functions is
needed, and values outside the genuine chart domain are irrelevant. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open IGBlueprint LQGMetric

namespace IGBlueprint.Lib.N25_5BankChartCode

/-- A fixed coordinate of a recorded chart has a measurable representative
for the observation sigma algebra. -/
theorem exists_recorded_eval {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {G : MeasurableSpace Ω} {f : Ω → ℂ → ℂ} (hc : letI := mΩ; Recorded P G f) (z : ℂ) :
    ∃ g : Ω → ℂ, Measurable[G] g ∧ (fun ω => f ω z) =ᵐ[P] g := by
  letI := mΩ
  have hr (q : ℚ) : letI := mΩ; Known P G {ω | (f ω z).re < (q : ℝ)} :=
    hc.2 _ (measurableSet_lt (Complex.measurable_re.comp (measurable_pi_apply z)) measurable_const)
  have hi (q : ℚ) : letI := mΩ; Known P G {ω | (f ω z).im < (q : ℝ)} :=
    hc.2 _ (measurableSet_lt (Complex.measurable_im.comp (measurable_pi_apply z)) measurable_const)
  obtain ⟨a,ha,hae⟩ := N30_2KnownMean.exists_measurable_of_known_cuts hr
  obtain ⟨b,hb,hbe⟩ := N30_2KnownMean.exists_measurable_of_known_cuts hi
  refine ⟨fun ω => (a ω : ℂ) + (b ω : ℂ)*Complex.I,?_,?_⟩
  · exact (Complex.continuous_ofReal.measurable.comp ha).add
      ((Complex.continuous_ofReal.measurable.comp hb).mul_const Complex.I)
  · filter_upwards [hae,hbe] with ω h₁ h₂
    exact Complex.ext (by simpa using h₁) (by simpa using h₂)

/-- A continuous-map code on a fixed compact subset of the source chart,
measurable in the original observation sigma algebra and equal to the
actual chart almost surely on that entire compact set. -/
theorem exists_recorded_compact_code {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {G : MeasurableSpace Ω} {f : Ω → ℂ → ℂ} (hf : letI := mΩ; Recorded P G f)
    {K : Set ℂ} (hK : IsCompact K) (hcont : ∀ᵐ ω ∂P, ContinuousOn (f ω) K) :
    ∃ F : Ω → C(K,ℂ), Measurable[G] F ∧ ∀ᵐ ω ∂P, ∀ z : K, F ω z = f ω z := by
  letI := mΩ
  letI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  by_cases hne : Nonempty K
  · letI : Nonempty K := hne
    let q := TopologicalSpace.denseSeq K
    choose g hg hge using fun n : ℕ => exists_recorded_eval hf (q n)
    let E (F : C(K,ℂ)) (n : ℕ) := F (q n)
    have hE : Measurable E := measurable_pi_iff.2 fun n => ContinuousMap.measurable_eval (q n)
    have hi : Function.Injective E := by
      intro F H he
      apply ContinuousMap.ext
      intro z
      exact (closure_minimal (show range q ⊆ {z | F z = H z} from by
        rintro _ ⟨n,rfl⟩; exact congrFun he n) (isClosed_eq F.continuous H.continuous))
          (TopologicalSpace.denseRange_denseSeq K z)
    let e := hE.measurableEmbedding hi
    let F (ω : Ω) := e.invFun (fun n => g n ω)
    have hgm : Measurable[G] (fun ω n => g n ω) := by
      letI := G
      exact measurable_pi_iff.2 hg
    have hFm : Measurable[G] F := e.measurable_invFun.comp hgm
    refine ⟨F,hFm,?_⟩
    filter_upwards [hcont,ae_all_iff.2 hge] with ω hω heω
    let H : C(K,ℂ) := ⟨fun z => f ω z,continuousOn_iff_continuous_restrict.1 hω⟩
    have he : (fun n => g n ω) = E H := funext fun n => (heω n).symm
    have hEq : F ω = H := by dsimp only [F]; rw [he,e.leftInverse_invFun]
    exact fun z => congrArg (fun F : C(K,ℂ) => F z) hEq
  · refine ⟨fun _ => ContinuousMap.const K 0,measurable_const,?_⟩
    exact ae_of_all _ fun ω z => (hne ⟨z⟩).elim

end IGBlueprint.Lib.N25_5BankChartCode
