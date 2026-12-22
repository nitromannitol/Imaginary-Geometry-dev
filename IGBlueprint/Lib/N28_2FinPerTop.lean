import IGBlueprint.Lib.N28_2FinPerAsm
import IGBlueprint.Lib.N28_2FinPerOrd
import IGBlueprint.Lib.N28_2P2
import IGBlueprint.Lib.N28_2P5
import IGBlueprint.Lib.N28_2P7
import IGBlueprint.Lib.N28_2P7Side
import IGBlueprint.Lib.N28_2P8a
import IGBlueprint.Lib.N28_2P8bScene
import IGBlueprint.Lib.N28_2P10
import IGBlueprint.Lib.N28_2P11

/-!
# Node 28.2, persistence: the proved pieces put together

`persistence_from`: `Persistence k` from the landing of the conical ray (`ConeLand`, P3), the landing at a first contact
from the boundary values (`GateAhead`, P9) and the second family (`Doubles`, P8f).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2FinPer

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2Fin

theorem landings : Landings := by
  obtain ⟨𝒩, h1, h2, h3⟩ := N28_2P5.exists_landing
  refine ⟨𝒩, h1, h2, fun a u t S s y a1 a2 a3 a4 a5 a6 B hB δ hδ a7 a8 => ?_⟩
  obtain ⟨D, b1, b2, b3, N, b4, i, e, τ, η, χ, c1, c2, c3, c4, c5, c6, c7⟩ := h3 a u t S s y a1 a2 a3 a4 a5 a6 B hB δ hδ a7 a8
  exact ⟨D, b1, b2, b3, N, b4, i, e, τ, η, χ, c1, c2, c3, c5, c6, c4, c7⟩

theorem scenePersists {k : ℝ} (hk : flowing k) : ScenePersists k := by
  intro 𝒩 hv hN U V O l p θ γ h g z φ ε _ hS c pc hp z₁ hc m s v hs hf hfv he hO hi
  refine N28_2P8.persist_scene_of ?_ hk hv hN hS pc hp hc m hs hf hfv he hO hi
  intro k hk 𝒩 a1 a2 O V a3 h g a4 a c₀ c a5 a6 a7 a8 a9 a10 u t S s y a11 a12 y₀ y₁ σ a13 a14 z₀ z₁ a15 a16 a17 a18 v a19 a20 a21
  exact N28_2P8.contact_step hk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21

theorem ordLand {k : ℝ} (hk : flowing k) (h9 : GateAhead k) : OrdLand k :=
  ordLand_of (N28_2P11.ae_seen hk (N28_2P2.gate_land hk) (N28_2P7.gate_first hk) h9)

/-- **`Persistence` from the open pieces P3, P9, P8f.** -/
theorem persistence_from {k : ℝ} (hk : flowing k) (h3 : ConeLand k) (h9 : GateAhead k) (hD : Doubles k) :
    Persistence k :=
  persistence_of hk h3 landings (N28_2P10.cone_recurs hk) (ordLand hk h9) (scenePersists hk) hD

end IGBlueprint.Lib.N28_2FinPer
