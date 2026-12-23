import IGBlueprint.Lib.Stm43_1
import IGBlueprint.Lib.Stm27_3
import IGBlueprint.Lib.Stm28_3
import IGBlueprint.Lib.N43_1FinHalf
import IGBlueprint.Lib.N43_1FinCell
import IGBlueprint.HalfRays

/-!
# Node 43.1: interior representative of a crosscut

`n43_1_of`: the frozen statement, from the exact frozen statements of 27.3 and 28.3.

* The rays are functions of the field (`ray_known`), so `halfRay` is a version (`half_version`).
* The conditional clause is `cell`.
* The clause on the boundary sample is the conditional clause with a trivial past and the identity chart
  (`half_pieces`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint

variable {k θ : ℝ} {b : Steps}

/-- **The rays from the seeds of the half-plane are versions.** -/
theorem half_version (h273 : IGBlueprint.Lib.Stm.n27_3) (h283 : IGBlueprint.Lib.Stm.n28_3)
    (hk : flowing k) (hb : b.valid) {z : ℂ} (hz : z ∈ points hWin) : HalfVersion k θ b z (halfRay k θ b z) := by
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  exact Classical.epsilon_spec (ray_known h273 h283 hk hHG hHt hHc (N25_6Fin.mean_spec hb).1 hz θ)

theorem half_fits (hb : b.valid) : (Background.proper hWin b.mean).fits (.flow k 0 0) := by
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  exact ⟨Or.inl ⟨hHG, hHt, (N25_6Fin.mean_spec hb).1, rfl⟩, hHc, fun h => absurd h hHt⟩

/-- **The boundary sample has interior representatives.** -/
theorem half_pieces (hk : flowing k) (hC : conditionalHelpers k θ) (hb : b.valid)
    (hr : (b.word k 0 θ).ready) {z : ℕ → ℂ} (hz : denseList hWin z) {F : ℂ → HField → Ray}
    (hF : ∀ n, HalfVersion k θ b (z n) (F (z n))) :
    ∀ᵐ h ∂b.law, (boundarySample k θ b h).interiorPieces id (geometries hWin z (fun n => F (z n) h)) := by
  have hP : IsProbabilityMeasure b.law := by
    rw [← N42_1Fin.field_word hk.1 hb]; exact N7_1F.isProb_word k _
  have hHt := half_greenian.2.1
  have hlaw : (Background.proper hWin b.mean).law = b.law := ite_eq_right hHt
  have hSF : SameField (.proper hWin b.mean) k b.law z (fun _ => θ) id fun h n => F (z n) h :=
    ⟨hk, half_fits hb, hP, ⟨aemeasurable_id, by rw [hlaw]; exact Measure.map_id⟩, fun n => (hF n).2⟩
  have hG : Given b.law (fun _ => ()) id fun _ => b.law := by
    refine ⟨aemeasurable_const, aemeasurable_id, aemeasurable_const, ae_of_all _ fun _ => hP, fun A S _ _ => ?_⟩
    by_cases hA : () ∈ A
    · have e : (fun _ : HField => ()) ⁻¹' A = univ := eq_univ_of_forall fun _ => hA
      rw [e, Measure.restrict_univ, lintegral_const, measure_univ, mul_one]
      congr 1
      ext h; simp [hA]
    · have e : (fun _ : HField => ()) ⁻¹' A = ∅ := eq_empty_of_forall_notMem fun _ => hA
      rw [e, Measure.restrict_empty, lintegral_zero_measure]
      have : {h : HField | () ∈ A ∧ id h ∈ S} = ∅ := eq_empty_of_forall_notMem fun h hh => hA hh.1
      rw [this, measure_empty]
  have e0 : localCoord id = fun z => z := rfl
  have h1 := hC b.law (.proper hWin b.mean) id z (fun h n => F (z n) h) (fun _ => ()) (fun _ => b.law)
    (fun _ => b) (fun _ => id) (fun _ _ => 0) id hSF hz hG aemeasurable_id (ae_of_all _ fun _ => by
      refine ⟨?_, ?_, ⟨continuousOn_const, fun x _ => ?_⟩, hb, hr, ⟨aemeasurable_id, Measure.map_id⟩,
        ae_of_all _ fun h => ?_⟩
      · rw [image_id]
        exact ⟨N1_2.isRegion_half, N1_2.isRegion_half, bijOn_id _, continuousOn_id, fun x _ _ => by
          rw [e0]; exact differentiableAt_id⟩
      · rw [image_id]; exact subset_rfl
      · rw [e0]
        refine ⟨by rw [deriv_id'']; exact one_ne_zero, ?_⟩
        rw [deriv_id'']; simp [cis]
      · show h = pullAdd hWin (localCoord id) (fun _ => -chi k * 0) h
        rw [e0]
        simp only [mul_zero]
        rw [N27_3Fin.pullAdd_self le_rfl, N28_2Fin.restrict_self])
  have hne : NeZero (b.law.map fun _ => ()) := ⟨fun h => by
    have h2 := ((Measure.isProbabilityMeasure_map_iff (μ := b.law) (f := fun _ : HField => ())
      aemeasurable_const).2 hP).measure_univ
    rw [h] at h2; simp at h2⟩
  obtain ⟨_, h2⟩ := h1.exists
  exact h2

/-- **Node 43.1**, from the exact frozen statements of 27.3 and 28.3. -/
theorem n43_1_of (h273 : IGBlueprint.Lib.Stm.n27_3) (h283 : IGBlueprint.Lib.Stm.n28_3) :
    IGBlueprint.Lib.Stm.n43_1 := by
  intro k θ b z hk hb hr hz
  have hC : conditionalHelpers k θ := cell hk (h273 k hk).1 (version_of h283 hk) θ
  have hH : ∀ n, HalfVersion k θ b (z n) (halfRay k θ b (z n)) := fun n =>
    half_version h273 h283 hk hb (hz.1 ⟨n, rfl⟩)
  exact ⟨hH, half_pieces hk hC hb hr hz hH, hC⟩

end IGBlueprint.Lib.N43_1Fin
