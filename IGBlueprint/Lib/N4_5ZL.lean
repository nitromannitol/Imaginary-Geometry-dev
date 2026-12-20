import IGBlueprint.Lib.N4_5ZK
import IGBlueprint.Lib.N6_3Zip

/-!
# Node 4.5: the frozen value

`frozenValue`: `N4_5W.FrozenValue k w` holds for every `k` and `w`. Condition (d) at every
eligible pocket is `N4_5ZK.flowData6`, and `N4_5ZF.frozenValue_of_flow6` assembles the rest.

At any lifetime: `frozen_good` gives the frozen value (`Frozen`) at every pocket of the flow chain
(`N4_5ZF.Good`: closed before the end of the path, or the last pocket with a fresh exit).
`frozen_eligible` covers every eligible pocket unless the word is legal with a finite lifetime,
and `ae_frozen` is the almost sure statement under the stage law, since legal words have
infinite lifetime almost surely (`N6_3.ae_life_legal`).
-/

set_option autoImplicit false

open Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N4_5ZL

open IGBlueprint

/-- **The frozen value of node 4.5.** -/
theorem frozenValue (k : ℝ) (w : Word) : IGBlueprint.Lib.N4_5W.FrozenValue k w :=
  IGBlueprint.Lib.N4_5ZF.frozenValue_of_flow6 k w fun _ ha hf hs hW0 htr hl _ hp =>
    IGBlueprint.Lib.N4_5ZK.flowData6 k w hp.1 ha hs (Or.inl (Or.inl hl))
      (IGBlueprint.Lib.N4_5W.continuous_W_of_frozen hf) hW0 htr

/-- **The frozen value at a pocket**: the closing time is at most the lifetime, the chart image
avoids the hull before closing, and as `s` increases to the closing time the stage means read
through the chart converge locally uniformly on `H` to the pocket mean. -/
def Frozen (k : ℝ) (w : Word) (a : Stage) (p : Pocket) : Prop :=
  IGBlueprint.Lib.N4_5ZE.closeTime a p ≤ a.life ∧
  (∀ᶠ s : ℝ≥0 in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞))
      (𝓝[<] IGBlueprint.Lib.N4_5ZE.closeTime a p),
    ∀ z ∈ QuantumZipper.H,
      localCoord p.chart z ∉ QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ)) ∧
  ∃ u : ℂ → ℝ, InteractingSLE.IsBoundedHarmonicExtension (p.pocketHeights w k) (p.changes w) u ∧
    TendstoLocallyUniformlyOn
      (fun (s : ℝ≥0) (z : ℂ) => IGBlueprint.Lib.N4_5W.stageMean k w a s (localCoord p.chart z))
      (fun z => u z + chi k * p.arg z)
      (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] IGBlueprint.Lib.N4_5ZE.closeTime a p))
      QuantumZipper.H

open IGBlueprint.Lib.N2_8 in
/-- **The frozen value at a pocket of the flow chain**, at any lifetime. -/
theorem frozen_good (k : ℝ) (w : Word) {a : Stage} (ha : a.generated) (hf : a.toDrive.frozen w)
    (hs : SimpleStage a) (hW0 : a.W 0 = 0) (htr : a.toDrive.transports w) {p : Pocket}
    (hp : p.ofChord a.path) (hB : IGBlueprint.Lib.N4_5ZF.Good a p) : Frozen k w a p := by
  have hcW := IGBlueprint.Lib.N4_5W.continuous_W_of_frozen hf
  have h6 := IGBlueprint.Lib.N4_5ZK.flowData6 k w hp ha hs hB hcW hW0 htr
  have h5 := IGBlueprint.Lib.N4_5ZF.flowData5_of_6 k w hp ha hB hs h6
  have h4 := IGBlueprint.Lib.N4_5ZE.flowData4_of_5 k w hp ha
    (IGBlueprint.Lib.N4_5ZF.recAt_of_good hp ha hs hB) h5
  have h3 := IGBlueprint.Lib.N4_5ZD.flowData3_of_4 k w a p hp ha _ hcW hW0 h4
  have h2 := IGBlueprint.Lib.N4_5W.flowData2_of_3 k w a p hp ha _ hcW hW0 h3
  have hout := h2.choose_spec.2.1
  obtain ⟨hW, lam, μ, r, hlam, hr, hout', ⟨ψ, hψ, hP⟩, ⟨x₀, hx₀, hbase⟩, J, hJ, c₀, α, b, e,
    hb, hrep, hset, hval⟩ := IGBlueprint.Lib.N4_5W.flowData_of_2 k w a p hp _ hcW h2
  exact ⟨IGBlueprint.Lib.N4_5ZE.closeTime_le hp ha, hout,
    IGBlueprint.Lib.N4_5W.frozen_of_flow k w a p hp _ hW hlam hr hout' hψ hP hx₀ hbase c₀ α hb
      hrep hset hval⟩

open IGBlueprint.Lib.N2_8 in
/-- **The frozen value at every eligible pocket**, at any lifetime, unless the word is legal and
the lifetime finite. -/
theorem frozen_eligible (k : ℝ) (w : Word) {a : Stage} (ha : a.generated)
    (hf : a.toDrive.frozen w) (hs : SimpleStage a) (hW0 : a.W 0 = 0)
    (htr : a.toDrive.transports w) (hleg : w.legal → a.life = ⊤) {p : Pocket}
    (hp : p.eligible w a.path) : Frozen k w a p := by
  refine frozen_good k w ha hf hs hW0 htr hp.1 ?_
  by_cases hl : a.life = ⊤
  · exact Or.inl (Or.inl hl)
  rcases hp.2 with h1 | h2 | ⟨hne, -, hfr⟩
  · exact Or.inl (Or.inr h1)
  · exact absurd (hleg h2) hl
  · by_cases h1 : p.last < 1
    · exact Or.inl (Or.inr h1)
    · exact Or.inr ⟨hl, le_antisymm hp.1.2.2.1 (not_lt.1 h1), hne, hfr⟩

open IGBlueprint.Lib.N2_8 in
/-- **The frozen value at any lifetime, almost surely under the stage law.** -/
theorem ae_frozen (k : ℝ) (w : Word) (hk : 0 < k) :
    ∀ᵐ a ∂stageLaw k w, a.generated → a.toDrive.frozen w → SimpleStage a → a.W 0 = 0 →
      a.toDrive.transports w → ∀ p : Pocket, p.eligible w a.path → Frozen k w a p := by
  have hlife : ∀ᵐ a ∂stageLaw k w, w.legal → a.life = ⊤ := by
    by_cases hw : w.legal
    · filter_upwards [IGBlueprint.Lib.N6_3.ae_life_legal hk hw] with a ha _ using ha
    · exact ae_of_all _ fun a h => absurd h hw
  filter_upwards [hlife] with a hl ha hf hs hW0 htr p hp
  exact frozen_eligible k w ha hf hs hW0 htr hl hp

end IGBlueprint.Lib.N4_5ZL
