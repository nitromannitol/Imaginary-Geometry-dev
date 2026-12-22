import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N27_4CapAngle
import IGBlueprint.Lib.N62_4ActiveComponent
import IGBlueprint.Lib.N62_4ImReflection
import InteractingSLE.Spec.Sec7.SideHeightGeom

/-!
# Node 27.4: the incoming record misses the image of the local chart (card 33)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar)
open Sec2.Assembly Exist.Param12

theorem incoming_miss {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {j : LocalRecSpec p} {w : Fld p.obsWin} (hp : IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf))
    (hb : MapsTo (localRec_F Ψ j w) (halfDisk 4) (Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8)))
    (ht : localRec_tRec Ψ j w < 1)
    (hf : ∀ u ∈ Ico (0 : ℝ) 1, (Ψ w).2.run u ≠ pole)
    (hs : ∀ u ∈ Icc 0 (localRec_tRec Ψ j w),
      (j.D.δ : ℝ) ≤ dist (value ((Ψ w).2.run u)) (rotPole j.D (pythUnit j.u))) :
    ∀ z ∈ halfDisk 4, ∀ u ∈ Icc 0 (localRec_tRec Ψ j w),
      localRec_F Ψ j w z ≠ value ((Ψ w).2.run u) := by
  intro z hz u hu heq
  have hr : 0 < (j.D.rad : ℝ) := j.hDv.1
  have hcb : localRec_F Ψ j w z ∈ j.D.cball := by
    have h := hb hz
    rw [Metric.mem_closedBall] at h
    show dist (localRec_F Ψ j w z) j.D.center ≤ (j.D.rad : ℝ)
    linarith
  have hpole : localRec_F Ψ j w z ∉ Metric.ball (rotPole j.D (pythUnit j.u)) (j.D.δ : ℝ) := by
    rw [Metric.mem_ball, not_lt, heq]
    exact hs u hu
  have hbase : localRec_F Ψ j w z ∈ rotCompactBase j.D (pythUnit j.u) := ⟨hcb, hpole⟩
  have hu1 : u < 1 := hu.2.trans_lt ht
  have hpt : pt (localRec_F Ψ j w z) = (Ψ w).2.run u := by
    rw [heq]; exact N74_1Full.pt_value (hf u ⟨hu.1, hu1⟩)
  have hK : rotMobiusDiskToH j.D (pythUnit j.u) (localRec_F Ψ j w z) ∈ localRec_Kpre Ψ j w :=
    ⟨localRec_F Ψ j w z, ⟨pt (localRec_F Ψ j w z),
      ⟨⟨localRec_F Ψ j w z, hbase, rfl⟩, Or.inr ⟨u, hu, hpt.symm⟩⟩, rfl⟩, rfl⟩
  have h2 := (localRec_F_conformal_of_preconnected Ψ j hp).2.1
  obtain ⟨⟨hζH, hζK⟩, -⟩ := h2 z hz.1
  have hne : localRec_ζInv Ψ j w z ≠ -Complex.I := fun h => by
    have h' : 0 < (localRec_ζInv Ψ j w z).im := hζH
    rw [h, Complex.neg_im, Complex.I_im] at h'
    linarith
  have hback : rotMobiusDiskToH j.D (pythUnit j.u) (localRec_F Ψ j w z) = localRec_ζInv Ψ j w z := by
    unfold localRec_F
    exact rotMobiusDiskToH_rotMobiusHToDisk j.hDv (norm_pythUnit j.u) hne
  exact hζK ⟨hζH, Or.inl (subset_closure (by rw [← hback]; exact hK))⟩

end IGBlueprint.Lib.N27_4
