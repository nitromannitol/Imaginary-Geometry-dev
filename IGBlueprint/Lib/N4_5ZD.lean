import IGBlueprint.Lib.N4_5W
import IGBlueprint.Lib.N4_5ZC
import IGBlueprint.Lib.N1_1Access

/-!
# Node 4.5, the frozen value: flow data with the boundary limits from the chart

`FlowData4` is `FlowData3` (N4_5W) with condition (b), the boundary limits of `g_s ∘ φ`, replaced
by a condition on the chart alone: for `|x| < r_s`, the boundary point `φ(x)` is real or a point
of the trace up to time `s`. The limits then follow from `N4_5ZC.fwd_limit` (`flowData3_of_4`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N4_5ZD

open IGBlueprint IGBlueprint.Lib.N4_5W

local notation "QH" => QuantumZipper.H

/-- **The chart has a limit at every real point** whose image is not the pole. -/
theorem chart_tendsto {p : Pocket} {c : Curve} (hp : p.ofChord c) {x : ℝ}
    (hx : p.chart (pt x) ≠ pole) :
    Tendsto (localCoord p.chart) (𝓝[QH] (x : ℂ)) (𝓝 (value (p.chart (pt x)))) := by
  have hcont : ContinuousOn p.chart (closure half) := hp.2.2.2.2.1.1.1.2
  have hptx : pt (x : ℂ) ∈ closure half := IGBlueprint.Lib.N1_1.pt_mem_cl (by simp)
  have hpt : Tendsto pt (𝓝[QH] (x : ℂ)) (𝓝[closure half] (pt (x : ℂ))) :=
    tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz => subset_closure ⟨z, hz, rfl⟩⟩
  exact (IGBlueprint.Lib.N4_5.continuousAt_value hx).tendsto.comp ((hcont _ hptx).tendsto.comp hpt)

/-- A point of the trace up to time `s` in `ℍ` lies in the hull at time `s`. -/
theorem mem_hull_of_trace {a : Stage} (hgen : a.generated) {s : ℝ≥0} (hsl : (s : ℝ≥0∞) < a.life)
    {q : ℂ} (hq : q ∈ a.η '' Icc 0 s) (hqH : q ∈ QH) :
    q ∈ QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ) := by
  have hfill := hgen.1.2.2 s hsl
  have hA : IsCompact (a.η '' Icc 0 s) :=
    isCompact_Icc.image_of_continuousOn (hgen.1.2.1.mono fun t ht => by
      show (t : ℝ≥0∞) ≤ a.life
      exact le_trans (by exact_mod_cast ht.2) hsl.le)
  have h := (InteractingSLE.isFilling_iff_inter_H_eq_fillH hA.isBounded hA.isClosed).1 hfill
  have : q ∈ InteractingSLE.fillH (a.η '' Icc 0 s) := ⟨hqH, Or.inl (subset_closure hq)⟩
  rw [← h] at this
  exact this.1

/-- **The flow data with the boundary limits read on the chart.** -/
def FlowData4 (k : ℝ) (w : Word) (a : Stage) (p : Pocket) (σ : ℝ≥0∞) : Prop :=
  ∃ r : ℝ≥0 → ℝ, Tendsto r (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ)) atTop ∧
    (∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ), 0 < s ∧
      ∀ x : ℝ, |x| < r s → p.chart (pt x) ≠ pole ∧
        ((value (p.chart (pt x))).im ≤ 0 ∨ value (p.chart (pt x)) ∈ a.η '' Icc 0 s)) ∧
    (∃ x₀ ∈ p.side.ray, ∃ y : ℝ, Tendsto (localCoord p.chart) (𝓝[QH] (x₀ : ℂ)) (𝓝 (y : ℂ)) ∧
      ∃ Q : Set ℂ, Convex ℝ Q ∧ IsClosed Q ∧ ¬ Bornology.IsBounded Q ∧ (∀ q ∈ Q, q.im = 0) ∧
        (y : ℂ) ∈ Q ∧
        ∀ᶠ (s : ℝ≥0) in Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ),
          (s : ℝ≥0∞) < a.life ∧ Disjoint (a.η '' Icc 0 s) Q) ∧
    ∃ e : Unit ⊕ (Fin w.left.length ⊕ Fin w.right.length) → EReal,
      (∀ j, Tendsto (fun s => ((lamF a p s * fjumps w (fun _ : Unit => a) () s j + muF a p s : ℝ) :
        EReal)) (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] σ)) (𝓝 (e j))) ∧
      IGBlueprint.Lib.N4_5Y.jset e ⊆ p.changes w ∧
      ∀ x ∉ p.changes w,
        IGBlueprint.Lib.N4_5Y.jstepSum (fconst k w) (fweights k w) e x = p.pocketHeights w k x

theorem flowData3_of_4 (k : ℝ) (w : Word) (a : Stage) (p : Pocket) (hp : p.ofChord a.path)
    (hgen : a.generated) (σ : ℝ≥0∞) (hW : Continuous fun r : ℝ => a.W r.toNNReal)
    (hW0 : a.W 0 = 0) (h : FlowData4 k w a p σ) : FlowData3 k w a p σ := by
  obtain ⟨r, hr, hBL, ⟨x₀, hx₀, y, hφ, Q, hQc, hQcl, hQu, hQR, hyQ, hev⟩, e, he, hset,
    hval⟩ := h
  obtain ⟨hφd, hφH, -, -, -⟩ := IGBlueprint.Lib.N4_5J.pocket_facts hp
  refine ⟨r, hr, (hBL.and hev).mono fun s hs x hx => ?_,
    ⟨x₀, hx₀, y, hφ, Q, hQc, hQcl, hQu, hQR, hyQ, hev⟩, e, he, hset, hval⟩
  obtain ⟨⟨hs0, hxs⟩, hsl, hdis⟩ := hs
  obtain ⟨hpole, hq⟩ := hxs x hx
  have hoff := (off_hull a p hp hgen s hsl hQc hQcl hQu hQR hdis hyQ hφ
    (dom_disjoint hp hgen s)).1
  refine IGBlueprint.Lib.N4_5ZC.fwd_limit hgen hW hW0 hs0 hsl one_pos
    (fun z hz => ⟨hφH hz.1, hoff z hz.1⟩) (hφd.continuousOn.mono inter_subset_left)
    (chart_tendsto hp hpole) ?_
  rintro ⟨hqH, hqK⟩
  rcases hq with hq | hq
  · exact absurd hqH (not_lt.2 hq)
  · exact hqK (mem_hull_of_trace hgen hsl hq hqH)

/-- **The frozen value from `FlowData4` at every eligible pocket.** -/
theorem frozenValue_of_flow4 (k : ℝ) (w : Word)
    (h : ∀ a : Stage, a.generated → a.toDrive.frozen w → SimpleStage a → a.W 0 = 0 →
        a.toDrive.transports w →
      a.life = ⊤ → ∀ p : Pocket,
      p.eligible w a.path → ∃ σ : ℝ≥0∞, σ ≤ a.life ∧ FlowData4 k w a p σ) :
    FrozenValue k w :=
  frozenValue_of_flow3 k w fun a ha hf hs hW0 htr hl p hp => by
    obtain ⟨σ, hσ, h4⟩ := h a ha hf hs hW0 htr hl p hp
    exact ⟨σ, hσ, flowData3_of_4 k w a p hp.1 ha σ (continuous_W_of_frozen hf) hW0 h4⟩

end IGBlueprint.Lib.N4_5ZD
