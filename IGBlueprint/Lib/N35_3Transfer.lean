import IGBlueprint.Targets
import IGBlueprint.S35FusionData
import IGBlueprint.Lib.N34_2_Retune
import IGBlueprint.Lib.N24_2_StopObs

/-!
# Node 35.3: facts of the radial path pass to the target branch

* `transfer35`: a path which together with its field has the disk law lives forever, is valid,
  tends to the center, and for `K < 8` fuses its force points, almost surely.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N35_3

/-- The path of the disk law has the radial law. -/
theorem diskK_fst (K : ℝ) (hK : 0 < K) (a : CircleWord) (ha : a.legal) (C : ℝ) :
    (diskK K 0 C a).map Prod.fst = radial K (0/Real.sqrt K) a := by
  have hs : DiskSurvival K 0 C a (diskK K 0 C a) :=
    N24_1.diskSurvival_of_diskKernels hK
      (Classical.epsilon_spec (N21_1Pair.exists_diskKernels_all K 0 C hK)) ha
  exact hs.2.1.1

theorem transfer35 (K : ℝ) (hK : 0 < K) (a : CircleWord) (ha : a.legal)
    (C : ℝ) (P : Measure HField) (X : HField → Radial) (g : HField → DiskField)
    (hd : HasLawOn P (fun h => (X h,g h)) (diskK K 0 C a))
    (ht : ∀ᵐ r ∂radial K (0/Real.sqrt K) a,
      r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0))
    (hf : K < 8 → lastFusion K 0 C a) :
    ∀ᵐ h ∂P, (X h).life = ⊤ ∧ (X h).valid ∧
      Tendsto (X h).tip atTop (𝓝 0) ∧ (K < 8 → (X h).fuses a) := by
  have h1 : ∀ᵐ x ∂diskK K 0 C a,
      x.1.life = ⊤ ∧ x.1.valid ∧ Tendsto x.1.tip atTop (𝓝 0) := by
    rw [← diskK_fst K hK a ha C] at ht
    exact ae_of_ae_map measurable_fst.aemeasurable ht
  have h2 : ∀ᵐ x ∂diskK K 0 C a, K < 8 → x.1.fuses a := by
    by_cases h8 : K < 8
    · obtain ⟨-, F, -, hF, -⟩ := hf h8
      filter_upwards [hF] with x hx _
      exact hx.1
    · exact Eventually.of_forall fun x h => absurd h h8
  have h3 := h1.and h2
  rw [← hd.2] at h3
  filter_upwards [ae_of_ae_map hd.1 h3] with h hh
  exact ⟨hh.1.1, hh.1.2.1, hh.1.2.2, hh.2⟩

end IGBlueprint.Lib.N35_3
