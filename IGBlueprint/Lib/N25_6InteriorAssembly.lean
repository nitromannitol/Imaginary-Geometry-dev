import IGBlueprint.Lib.N25_6ProperInterior
import IGBlueprint.Lib.N22_1FullLocalUnique

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N22_1

/-- The exact interior statement follows from the arbitrary-cap disk
comparison and survival of legal disk-kernel fibers. The proper part
uses the actual unique exit law, with its common conditional kernel. -/
theorem interior_of_disk {k : ℝ} (hDisk : DiskInteriorTest k)
    (hSurv : ∀ (p : Seed),p.good→p.q=k→∀ L,DiskKernels p.q p.b p.C L→
      ∀ a,a.legal→DiskSurvival p.q p.b p.C a (L a)) : InteriorTests k := by
  refine ⟨hDisk,?_⟩
  intro U V m hU hV p hp hq J τ hτ
  have hJ : ExitPrescription p m V J := Classical.epsilon_spec (local_exit_unique p hp hU hV).exists
  have hDisk' : DiskInteriorTest p.q := hq.symm ▸ hDisk
  simpa only [hq] using proper_interior hU hV p hp hJ (hSurv p hp hq) hDisk' hτ

end IGBlueprint.Lib.N25_6
