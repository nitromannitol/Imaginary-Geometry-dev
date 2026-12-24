import IGBlueprint.Lib.P4R1DThin
import InteractingSLE.WangWu.UnboundedComponent

/-!
# The mean of a Green law grows at most logarithmically

The harmonic function which represents the conditional mean on the set off the lines is bounded by
a multiple of the logarithms of the norm and of the distance to the complement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric InnerProductSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.P4R1D

theorem ae_log_growth {Ω : Type} {G mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hlaw : HasLawOn P h b.law) (hG : G ≤ mΩ) {M : Ω → HField}
    {V : Ω → Set ℂ} (hM : GreenGiven P G h M V)
    (hV : ∀ᵐ ω ∂P, IsOpen (V ω) ∧ V ω ⊆ QuantumZipper.H) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ v : ℂ → ℝ, Harmonic (V ω) v → Represents (M ω) (V ω) v →
      ∀ z ∈ V ω, |v z| ≤ C * (1 + Real.log (1 + ‖z‖) + Real.log (1 + 1 / infDist z (V ω)ᶜ)) := by
  obtain ⟨h', hgff, hcond⟩ := exists_gff_mean hb hlaw hM hV
  have hmean := (N25_6Fin.mean_spec hb).1
  have hml : LocallyIntegrableOn b.mean (points hWin) :=
    (show ContinuousOn b.mean (points hWin) from fun w hw =>
      (hmean w hw).1.continuousAt.continuousWithinAt).locallyIntegrableOn hWin.isOpen.measurableSet
  have hzb : LQGMetric.IsZeroBoundaryGFF hWin (fun ω => h' ω - regular hWin b.mean) P :=
    ((N25_2.gff_iff hml).1 hgff).2.2
  obtain ⟨MF, hMF⟩ := (N25_6Fin.mean_spec hb).2.1
  have hfun : ∀ φ : HTest, (fun ω => (h' ω - regular hWin b.mean) φ + ∫ z, b.mean z * φ z)
      = fun ω => h' ω φ := fun φ => by
    funext ω
    show h' ω φ - regular hWin b.mean φ + ∫ z, b.mean z * φ z = h' ω φ
    rw [N25_2.regular_apply hml φ, sub_add_cancel]
  have hset : ∀ ω, V ω ⊆ QuantumZipper.H → QuantumZipper.H \ (V ω)ᶜ = V ω := fun ω hω => by
    rw [sdiff_compl]
    exact inter_eq_right.2 hω
  have key := InteractingSLE.WangWu.ae_abs_le_log_global_of_condMean_add (P := P) hzb hG
    (F₀ := b.mean) (MF := MF) hMF (A := fun ω => (V ω)ᶜ) (h₁ := M)
    (fun φ => by rw [hfun]; exact hcond φ) (hV.mono fun ω hω => by
      rw [hset ω hω.2]
      exact hω.1)
  filter_upwards [key, hV] with ω ⟨C, hC⟩ hω
  refine ⟨C, fun v hv hr z hz => ?_⟩
  have h1 := hC v (by rw [hset ω hω.2]; exact hv) (by rw [hset ω hω.2]; exact hr) z
    (by rw [hset ω hω.2]; exact hz)
  rwa [hset ω hω.2] at h1

end IGBlueprint.Lib.P4R1D
