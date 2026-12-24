import IGBlueprint.Lib.N14_1Tests
import IGBlueprint.Lib.N14_1ConditionalRead
import IGBlueprint.Lib.N6_4Sup
import IGBlueprint.Lib.N5_2L

/-! # Node 14.1, existence at four: the root

IG.tex 6775-6792. At four the two flow lines of one field have the required conditionals once
each global flow line is the chart image of the flow line of the pocket left by the other one.
This module reduces that identity to a launch agreement and a continuation step
(`Matched`), and derives the existence of a `Bichord` law with the two marginals from them. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- What remains to be shown about the pocket flow line `X` and the global flow line `Y`:
both are simple chords, the chart keeps the two ends, the chart image of some proper prefix of
`X` is a proper prefix of `Y`, and every such agreement extends. -/
structure Matched (p : Pocket) (X Y : Curve) : Prop where
  chordX : halfChord X
  simpleX : X.Simple
  chordY : halfChord Y
  simpleY : Y.Simple
  chart_zero : p.chart (pt 0) = pt 0
  chart_pole : p.chart pole = pole
  launch : ∃ t ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Ioo (0 : ℝ) 1, (X.part 0 t).map p.chart = Y.part 0 s
  step : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, (X.part 0 t).map p.chart = Y.part 0 s →
    ∃ b e, t < b ∧ b ≤ 1 ∧ s < e ∧ e ≤ 1 ∧ (X.part 0 b).map p.chart = Y.part 0 e

theorem Matched.eq_map {p : Pocket} {c X Y : Curve} (hc : p.ofChord c) (h : Matched p X Y) :
    Y = X.map p.chart := by
  obtain ⟨hcont, hinj, -⟩ := N5_2L.pocket_chart hc
  refine (N6_4.map_eq_of_prefix_growth (K := closure half) isClosed_closure.isCompact
    h.chordX.2.2 hcont hinj h.simpleX h.simpleY ?_ ?_ h.launch h.step).symm
  · rw [h.chordX.1, h.chordY.1, h.chart_zero]
  · rw [h.chordX.2.1, h.chordY.2.1, h.chart_pole]

/-- The flow line of the field in the right pocket, in pocket coordinates. -/
def rightPocketLine (k : ℝ) (w : Word) (p : Pocket) (H : HField) : Curve :=
  graphPath k (⟨[], w.rechart p.chart .right⟩ : Word) (p.inPocket k (shift H (-(2*lam k))))

/-- The flow line of the field in the left pocket, in pocket coordinates. -/
def leftPocketLine (k : ℝ) (w : Word) (p : Pocket) (H : HField) : Curve :=
  graphPath k (⟨w.rechart p.chart .left, []⟩ : Word) (p.inPocket k (shift H (2*lam k)))

/-- **Existence at four** from the matching of each global flow line with the pocket flow
line, for any version of the conditional field law. -/
theorem exists_bichord_of_matched {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (hR : ∀ K : Curve → Measure HField,
      Given ((w.more 0 2).field k) (pathL k w) id K →
      (∀ᵐ c ∂chordal k (w.more 0 2), PocketFields k (w.more 0 2) c (K c)) →
      ∀ᵐ c ∂chordal k (w.more 0 2), ∀ p : Pocket, p.ofChord c → p.side = .right →
        ∀ᵐ H ∂K c, Matched p (rightPocketLine k w p H) (pathR k w H))
    (hL : ∀ K : Curve → Measure HField,
      Given ((w.more 0 2).field k) (pathR k w) (fun H => shift H (-(2*lam k))) K →
      (∀ᵐ c ∂chordal k (w.more 2 0), PocketFields k (w.more 2 0) c (K c)) →
      ∀ᵐ c ∂chordal k (w.more 2 0), ∀ p : Pocket, p.ofChord c → p.side = .left →
        ∀ᵐ H ∂K c, Matched p (leftPocketLine k w p H) (pathL k w (shift H (2*lam k)))) :
    ∃ ν, Bichord k w ν ∧ ν.map Prod.fst = chordal k (w.more 0 2) ∧
      ν.map Prod.snd = chordal k (w.more 2 0) := by
  obtain ⟨K, hK, hf⟩ := given_right_graph_field hk hw
  obtain ⟨K', hK', hf'⟩ := given_left_graph_field hk hw
  have h1 := pair_given_right_of_pocket_graph hk hw hK' hf' (by
    filter_upwards [hR K' hK' hf'] with c hc p hp hs
    filter_upwards [hc p hp hs] with H hH
    exact hH.eq_map hp)
  have h2 := pair_given_left_of_pocket_graph hk hw hK hf (by
    filter_upwards [hL K hK hf] with c hc p hp hs
    filter_upwards [hc p hp hs] with H hH
    exact hH.eq_map hp)
  exact ⟨pairLaw k w, pairLaw_bichord_of_conditionals hk hw h2 h1,
    pair_marginals hk.1 hw.1⟩

end IGBlueprint.Lib.N14_1
