import IGBlueprint.Lib.N27_4_ShoreReflect
import IGBlueprint.Lib.N27_4_DiskReading

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper (Hbar)
open QuantumZipper.RS (shiftDrive)

theorem disk_extension {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {j : LocalRecSpec p} {Q : Stage}
    {P f : ℂ → ℂ} {S : Set ℂ} {a b : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₀ t₀ t₁ σ : ℝ}
    {h : HeldCut σ Q P f j.D.cball S a b X φ s₀ t₀ t₁} {K' : Set ℂ} {U : ℂ → ℂ} {ε : ℝ}
    (d : DiskReading Ψ j w h K' U ε) :
    ∃ J : ℂ → ℂ, DifferentiableOn ℂ J (ball 0 (2*ε)) ∧ InjOn J (ball 0 (2*ε)) ∧
      EqOn J (fun z => ConformalImage.mapOut (fillH (localRec_Kpre Ψ j w)) (diskCode j (U z)))
        (halfDisk (2*ε)) ∧
      MapsTo J (halfDisk (2*ε)) H ∧
      (∀ z ∈ ball (0 : ℂ) (2*ε), z.im = 0 → (J z).im = 0) ∧
      (∀ z ∈ ball (0 : ℂ) (2*ε), z.im < 0 → (J z).im < 0) := by
  have hc := disk_code j
  have hA : IsHPHull (fillH (localRec_Kpre Ψ j w)) :=
    (localRec_F_conformal_of_preconnected Ψ j d.pre).1
  have hsub : halfDisk (2*ε) ⊆ shoreDisk (2*ε) := fun z hz => ⟨le_of_lt hz.1, by simpa using hz.2⟩
  have hmem : MapsTo U (shoreDisk (2*ε)) j.D.ball := fun z hz => d.small (d.maps hz)
  refine shore_reflect hA (M := diskCode j ∘ U) (by linarith [d.pos]) ?_ ?_
    ((d.inj).1.mono hsub) d.live d.inj.2
  · exact hc.1.continuousOn.comp d.cont hmem
  · exact hc.1.comp d.diff (hmem.mono_left hsub)

end IGBlueprint.Lib.N27_4
