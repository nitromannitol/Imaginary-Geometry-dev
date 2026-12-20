import IGBlueprint.Lib.N62_4ProbeLawBase
import IGBlueprint.Lib.N62_4RestartTest
import IGBlueprint.Lib.N62_4ForceCarrier

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N62_4
open InteractingSLE N5_2 N7_1N

/-- The Borel stage and its physical path use the same probe graph, and
every genuine positive landing of this sampled probe obeys the carrier. -/
theorem ae_probeCarrier {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ordered) (x : ℝ)
    (hv : (N42_1RootCode.root k w x).ready)
    {E : Set (Word × (Curve × HField))} (hE : MeasurableSet E)
    (hfull : ∀ u,u.ready → ∀ᵐ z ∂paired k u,(u,z)∈E) :
    ∀ᵐ p ∂paired k w,
      (N42_1RootCode.root k w x,((probeStage k w x p.2).path,probeField x p.2))∈E ∧
      (N42_1RootCode.root k w x,(probeStage k w x p.2,probeField x p.2))∈restartCarrier k E ∧
      (probeStage k w x p.2).path=probeGraph k w x p.2 ∧
      (N42_1RootCode.root k w x,probeStage k w x p.2)∈forceCarrier := by
  let v := N42_1RootCode.root k w x
  have hL := probeStage_law hk hw x
  have h1 := ae_restartCarrier hk.1 hv.1 hE hfull
  have h2 := hfull v hv
  have h3 := (N5_3.uniformGraph_spec hk.1 hv.1).2
  unfold paired at h2 h3
  have hm := N4_1.aemeasurable_pathPair hk.1 hv.1
  have h2' := ae_of_ae_map hm h2
  have h3' := ae_of_ae_map hm h3
  have hF := ae_forceCarrier hk.1 hv.1
  rw [←hL.2] at h1 h2' h3' hF
  filter_upwards [ae_of_ae_map hL.1 h1,ae_of_ae_map hL.1 h2',ae_of_ae_map hL.1 h3',ae_of_ae_map hL.1 hF] with p h₁ h₂ h₃ h₄
  exact ⟨h₂,h₁,h₃.symm,h₄⟩

end IGBlueprint.Lib.N62_4
