import IGBlueprint.Lib.N78_MvaFol
import IGBlueprint.Lib.N78_MstStp

/-!
# Node 78.1, `PathSidesStep`: the density of the record is the mean `flowMean`

`same_mean`: for the boundary line stopped at a closed set, the harmonic part of any record is `flowMean` off the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvp

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N78_Mva (Rec)
open IGBlueprint.Lib.N78_Mco (gff_word)
open IGBlueprint.Lib.N78_Kmn (bmp)

/-- Records which agree almost surely tell the same. -/
theorem sigma_same {Ω K : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace K] {P : Measure Ω} {F F' : Ω → K} (h : F =ᵐ[P] F') : readSigma P F = readSigma P F' := by
  have key : ∀ {F F' : Ω → K}, F =ᵐ[P] F' → ∀ t, MeasurableSet[readSigma P F] t → MeasurableSet[readSigma P F'] t := fun {F F'} h t ht => by
    obtain ⟨hm, _, ⟨B, hB, rfl⟩, h1⟩ := N42_1Fin.mem_readSigma.1 ht
    refine N42_1Fin.mem_readSigma.2 ⟨hm, F' ⁻¹' B, ⟨B, hB, rfl⟩, ?_⟩
    filter_upwards [h1, h] with ω h2 h3
    rw [h2]; show F ω ∈ B ↔ F' ω ∈ B; rw [h3]
  exact le_antisymm (key h) (key h.symm)

/-- **The harmonic part of a record of the stopped line is `flowMean`.** -/
theorem same_mean {q : ℝ} (hq : flowing q) {w : Word} (hw : w.ready) {C : Set Sph} (hC : IsClosed C) {g : Curve → ℂ → ℝ}
    (R : Rec (w.field q) (fun h => (graphPath q w h).through C) Curve.finiteTrace g) :
    ∀ᵐ h ∂w.field q, EqOn (g ((graphPath q w h).through C)) (flowMean q w ((graphPath q w h).through C))
      (H \ ((graphPath q w h).through C).finiteTrace) := by
  have hgff := gff_word q w
  have hP : IsProbabilityMeasure (w.field q) := hgff.1
  have hG : FieldGraph q w (graphPath q w) := N47_3Fin.graph_spec hq.1 hw.1
  obtain ⟨h1, L, hL, he, hgr⟩ := N78_Mst.stop_loc hq.1 hq.2 hw hG hC
  have hint : ∀ᵐ h ∂w.field q, LocallyIntegrableOn (flowMean q w ((graphPath q w h).through C)) (points hWin) := by
    have h2 := (N78_Kme.flowMean_stopped q hq.1 hq.2 w hw C hC).2.1
    rw [N78_Mst.paired_eq hq.1 hw.1 hG] at h2
    exact (ae_of_ae_map (hG.1.prodMk measurable_id).aemeasurable h2).mono fun _ h => h.1
  have R' : Rec (w.field q) L Curve.finiteTrace (flowMean q w) := by
    refine ⟨hL, R.sets, R.opens, ?_, ?_, hgr, ?_⟩
    · filter_upwards [h1, he] with h a b; rw [b]; exact a
    · filter_upwards [hint, he] with h a b; rw [b]; exact a
    · filter_upwards [R.thin, he] with h a b; rw [b]; exact a
  have ht : ∀ φ : HTest, ∀ᵐ h ∂w.field q, regular hWin (g ((graphPath q w h).through C)) φ = regular hWin (flowMean q w (L h)) φ := fun φ => by
    have a := R.kern.condExp_apply hgff φ
    have b := R'.kern.condExp_apply hgff φ
    rw [sigma_same he] at b
    filter_upwards [a, b] with h a b
    rw [← a, ← b]
  filter_upwards [ae_all_iff.2 fun n : ℕ => ae_all_iff.2 fun i : ℕ => ht (bmp n (TopologicalSpace.denseSeq ℂ i)), h1, hint, he, R.harm, R.int] with h a b c d e f
  rw [d] at a
  refine N78_Kmv.eq_of_bumps (R.opens _) sdiff_subset (fun z hz => (e z hz).1.continuousAt.continuousWithinAt) (fun z hz => (b z hz).1.continuousAt.continuousWithinAt) fun n i _ => ?_
  rw [← N25_2.regular_apply f, ← N25_2.regular_apply c]
  exact a n i

end IGBlueprint.Lib.N78_Mvp
