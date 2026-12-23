import IGBlueprint.Lib.N11_4WlkRusFar
import IGBlueprint.Lib.N11_4WlkChd
import IGBlueprint.Lib.N11_4WlkFrC

/-!
# Node 11.4, the departure of the redrawn chord, part R9: the chart of the chord against the alternative one

`UseStepA` is `UseStep` of `N11_4RdgDefs` with one more hypothesis, `Disjoint P (J.box .free).F.box.area`: without it
nothing keeps the later parts of the flanks off the box. `FlankStep` gives this property of `P`, so the assembly has it.

Copy of `N11_4RusRoot` for a walk, written by `scratch/F114K/go2.py`: `Fit J` for `Fit J`, `Chd` for `x.OK J .redraw`, the level `6L`
for `5L`; the proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Wlk.Rus

open IGBlueprint.Lib.N11_4Rus

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg

/-- **Part R9.** -/
theorem useStepG : UseStepG := by
  intro J hJ P Z r₀ K₁ U₀ S seat D hS r N₀ B₀ x ok hf hk ε U Q b ℓ R C hQ hp
  obtain ⟨N, B, δ, -, hQ⟩ := hQ
  have hPb := seat.area
  replace hf := hf.facts
  exact ⟨meet_region hJ ok hf hPb D hS R C hp, keep_off hJ ok hf hk D hS R C hp,
    far_joined hJ ok hf hk D R C hQ hp (use_regions hJ ok hf hk hPb D hS R C hQ hp),
    fun c hc hc0 hch hfr => front_lift hJ ok hf hk D hS R C c hc hc0 hch hfr⟩

end Lib.N11_4Wlk.Rus
end IGBlueprint
