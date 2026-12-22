import IGBlueprint.Lib.N29_5Uniformize
import IGBlueprint.Lib.N29_5PinOrder
import IGBlueprint.Lib.N29_5Projection
import IGBlueprint.Lib.N29_5Crosses
import IGBlueprint.Lib.N29_2AngleNormalize
import IGBlueprint.Lib.N29_1PlaneVersion
import IGBlueprint.Lib.N29_1ShareAssembly
import IGBlueprint.Lib.N29_1ContactRule
import IGBlueprint.Lib.N29_1V
import IGBlueprint.S29Lifts
import IGBlueprint.S24Order

/-!
# Node 29.5: the strip between two rays of one angle difference

The sampled lines satisfy the deterministic hypotheses almost surely, so the four geometric
facts give the logarithmic partition.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_5
open IGBlueprint

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ}
  {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}

theorem sampled (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) :
    ∀ᵐ x ∂P, StripData (sheets p (θ 0) (γ x 0) 0) (sheets p (θ 1) (γ x 1) 0)
      (sheets p (θ 0) (γ x 0) 1) := by
  have hσ := Lib.N29_2.seed_sigma_pos hp hk
  obtain ⟨F, hF⟩ := Lib.N29_1.exists_planeVersion_of_good hp hk
  have hn := Lib.N29_1.ae_no_sharedAny_of_all_contacts hp hk hg hF (n24_4 p hp).1
    (mul_pos hd.1 hσ) ((lt_div_iff₀ hσ).1 hd.2) (Lib.N29_1.ae_localRule_all_contacts hp hk hg)
  filter_upwards [Lib.N29_1.ae_isLine' hp hk hg, n29_2 p P θ h γ hp hk hg hd, hn] with x hl hb hno
  refine ⟨hl 0 (θ 0) 0, hl 1 (θ 1) 0, hl 0 (θ 0) 1, ?_, hb, hno⟩
  funext t
  simp [sheets, Passage.logLine, deck, Function.comp]

/-- Node 29.5, with the text of `IGBlueprint.n29_5`. -/
theorem n29_5_link (p : Seed) (P : Measure Ω) (θ : Fin 2 → ℝ) (h : Ω → PlaneField)
    (γ : Ω → Fin 2 → Ray) (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) :
    ∀ᵐ x ∂P,
      let a := sheets p (θ 0) (γ x 0)
      let b := sheets p (θ 1) (γ x 1)
      logPartition (a 0) (b 0) (a 1) := by
  filter_upwards [sampled hp hk hg hd] with x hs
  have ho := pinOrder hs
  obtain ⟨hproj, hcomp⟩ := projection hs
  obtain ⟨hc, hcross⟩ := cells hs ho
  refine ⟨ho.1, ho.2.1, ho.2.2.1, hproj, ?_, hcross, ?_⟩
  · intro U hU
    obtain ⟨u, v, he⟩ := hc U hU
    obtain ⟨l, hl, heq, -, -⟩ := uniformize hs ho he
    exact ⟨hcomp U hU, l, hl, heq⟩
  · intro l j hl hj hle
    exact ho.2.2.2 l.exit ⟨hl.2.2.1.2.1, hl.2.2.2.1.2.1⟩
      j.entry ⟨hj.2.2.1.1, hj.2.2.2.1.1⟩ hle

end IGBlueprint.Lib.N29_5
