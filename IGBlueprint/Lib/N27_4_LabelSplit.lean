import IGBlueprint.Lib.N27_4_PairReplay
import IGBlueprint.Lib.N27_4SingleSlitSplit
import IGBlueprint.Lib.N25_1Positive
import IGBlueprint.Lib.N2_3Write
import IGBlueprint.Lib.N21_1DiskJointStop

/-!
# Node 27.4: the split of the field given both slits

Two slits that are determined by the field have a common mean on the intersection of their windows, given
both windows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem hWin_ne_top : (hWin : Window) ≠ ⊤ := fun h => by
  have h0 : (0 : ℂ) ∈ (hWin : Window) := h ▸ (trivial : (0 : ℂ) ∈ (⊤ : Window))
  have h1 : (0 : ℝ) < (0 : ℂ).im := h0
  exact lt_irrefl _ h1

theorem split_labelled_pair {m : ℂ → ℝ} {P : Measure HField} [IsProbabilityMeasure P]
    (hb : (Background.proper hWin m).valid) (hP : P = (Background.proper hWin m).law)
    {A B : HField → Window} (hA : Measurable A) (hB : Measurable B)
    (hle : ∀ h, A h ≤ hWin)
    (hne : ∀ᵐ h ∂P, (points hWin \ points (A h)).Nonempty)
    (hcA : Containment (Background.proper hWin m) P id A)
    (hcB : Containment (Background.proper hWin m) P id B) :
    ∃ M : HField → HField, Measurable M ∧
      SplitMean (Background.proper hWin m) P
        (readSigma P (fun h => ((A h, B h), M h))) id (fun h => A h ⊓ B h) M := by
  have hh : HasLawOn P (id : HField → HField) (Background.proper hWin m).law :=
    ⟨aemeasurable_id, Measure.map_id.trans hP⟩
  have hZ : Measurable fun h => (A h, B h) := hA.prodMk hB
  have hRec : Recovers P (fun h => (A h, B h)) (fun h => A h ⊓ B h) :=
    ⟨hZ.aemeasurable, fun q => q.1 ⊓ q.2, N2_3.measurable_inf_window, ae_of_all _ fun _ => rfl⟩
  have hsub : ∀ x, A x ⊓ B x ≤ hWin := fun x => inf_le_left.trans (hle x)
  have key : ∃ M₀ : HField → HField, AEMeasurable M₀ P ∧ SplitMean (Background.proper hWin m) P
      (readSigma P fun h => ((A h, B h), M₀ h)) id (fun h => A h ⊓ B h) M₀ := by
    obtain ⟨M₀, -, hM₀⟩ := N25_1.germMean_of_local hb (fun h => absurd h hWin_ne_top) hh hZ.aemeasurable
      hRec hsub (ae_of_all _ fun x => LQGMetric.zbAdmissible_of_subset_H (hsub x))
      (hne.mono fun x ⟨z, hz⟩ => ⟨z, hz.1, fun hzA => hz.2 hzA.1⟩)
      (fun W hW _ => localOn_pair hA hB hcA hcB hh.1.measurable_mk hh.1.ae_eq_mk.symm hW)
    exact ⟨M₀, hM₀.2.1, hM₀⟩
  obtain ⟨M₀, hMae, hM₀⟩ := key
  have he : M₀ =ᵐ[P] hMae.mk M₀ := hMae.ae_eq_mk
  have hσ : readSigma P (fun h => ((A h, B h), M₀ h)) = readSigma P (fun h => ((A h, B h), hMae.mk M₀ h)) :=
    N21_1Pair.disk_readSigma_congr (he.mono fun x hx => by
      show ((A x, B x), M₀ x) = ((A x, B x), hMae.mk M₀ x)
      rw [← hx])
  refine ⟨hMae.mk M₀, hMae.measurable_mk, ?_⟩
  rw [← hσ]
  exact splitMean_congr _ (ae_of_all _ fun _ => rfl) he hM₀

end IGBlueprint.Lib.N27_4
