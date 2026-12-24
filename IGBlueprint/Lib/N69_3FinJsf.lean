import IGBlueprint.Lib.N69_3FinJmk
import IGBlueprint.Lib.N69_3FinJge
import IGBlueprint.Lib.N69_3FinJfk
import IGBlueprint.Lib.N69_3FinJfb

/-!
# Node 69.3, `JunctStep`: the chart of a stage near the joint

**`stage_chart`**: near the closing of the copy, the chart of a stage has an end chart, and the field of the stage read there is the field of the copy.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Path atStage_succ Conf)
open IGBlueprint.Lib.N59_1Fin (View view_first view_step)
open IGBlueprint.Lib.N62_6Fin.QC (chF chF_sector)

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField}

theorem view_run (hP : Path k b u h) (n : ℕ) : ∃ f θ, View k id (Outward.atStage k b u h n) h f θ := by
  induction n with
  | zero =>
    have h1 := view_first (k := k) (b := b) (u := u) 0 h
    have e1 : pullAdd hWin (fun z => z + ((0:ℝ) : ℂ)) (fun _ => 0) h = h := N42_1Fin.pullAdd_zero h
    have e2 : translate ((0:ℝ) : ℂ) = id := N42_1Fin.translate_zero
    rw [e1, e2] at h1
    exact ⟨_, _, h1⟩
  | succ n ih =>
    obtain ⟨f, θ, hv⟩ := ih
    rw [atStage_succ]
    exact view_step (hP.launch n) hv

/-- **The chart of a stage near the end.** -/
theorem stage_chart (hP : Path k b u h) {n : ℕ} (hd : (Outward.atStage k b u h n).state.done = false) (s : Side) {G : ℝ} (hG : 0 < G) :
    ∃ F : EndChart, ∃ r₁ > 0, ∀ r, 0 < r → r < r₁ → F.sector r .left pole ∧
      (∀ p ∈ EndChart.base r, s.toRight ((Outward.atStage k b u h n).state.chart (s.toRight (F.f p))) = (chF G).f p) ∧
      ∀ c, F.pull k r (sgF s (shift (Outward.atStage k b u h n).state.h c)) = (chF G).pull k r (sgF s (shift h c)) := by
  obtain ⟨f, θ, hv⟩ := view_run hP n
  have hgeo := ((hP.st n).live hd).1.geo
  set C := (Outward.atStage k b u h n).state.chart
  have hC : FarC C f θ := farC_of hgeo (fun z hz => (hv.eq z hz).symm) hv.plate hv.tame
  have hC' : FarC (s.toRight ∘ C ∘ s.toRight) (sgR s f) (sgA s θ) := by
    cases s
    exacts [hC.mir, hC]
  obtain ⟨F, r₁, h1, h2⟩ := far_inv hC' (E := chF G) (r₀ := G) (fun r h3 h4 => chF_sector hG h3 h4) hG
  refine ⟨F, r₁, h1, fun r h3 h4 => ?_⟩
  obtain ⟨h5, h6, h7⟩ := h2 r h3 h4
  refine ⟨h5, fun p hp => (h6 p hp).1, fun c => ?_⟩
  have hp := hv.plate
  have hf : Conf f := ⟨hp.hol, hp.inj, hp.up⟩
  have hp' := hC'.plate
  have hf' : Conf (sgR s f) := ⟨hp'.hol, hp'.inj, hp'.up⟩
  rw [hv.fld, sg_shift, sg_coord s hf hp.lift.1, sg_shift, ← h7 k]
  congr 1
  exact (N40_3Fin.coord_shift hf'.hol hf'.inj hf'.maps hp'.lift.1 (chi k) _ _).symm

end IGBlueprint.Lib.N69_3Fin
