import IGBlueprint.Lib.N11_3WidArr
import IGBlueprint.Lib.N11_3WidDep
import IGBlueprint.Lib.N11_3FinDep
import IGBlueprint.Lib.N11_3FinMkvB
import IGBlueprint.Lib.N11_3FinRevB

/-! # Node 11.3 for wider gates

`n11_3_wide`: node 11.3 in the wording of the shared main (with `F.fixed.launch ∉ F.box.w`), with `Comparison.valid'` for
`Comparison.valid` in the inputs, so with `Gate.clear'` for `Gate.clear`. `n11_3_present` is the present statement, as a
special case. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_3Wid

open IGBlueprint

variable {F : BoxData} {k B δ H p p' M M' : ℝ} {r : Side → ℝ} {N : ℕ}

theorem arrivals_mono (h : arrivals' F k r N B δ H p M) (hp : p' ≤ p) (hM : M ≤ M') :
    arrivals' F k r N B δ H p' M' := by
  obtain ⟨g, ok, h1, h2⟩ := h
  refine ⟨g, ok, fun A hA => ?_, h2⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1 A hA
  exact ⟨a1, fun h => hp.trans (a2 h), a3, a4, fun c hc => (a5 c hc).trans hM⟩

theorem departures_mono (h : departures' F k r N B δ H p M) (hp : p' ≤ p) (hM : M ≤ M') :
    departures' F k r N B δ H p' M' := by
  obtain ⟨h0, E, g, ok, h1, h2⟩ := h
  refine ⟨h0, E, g, ok, fun A hA => ?_, h2⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1 A hA
  exact ⟨a1, a2, a3.mono fun c hc => ⟨hc.1, fun h => hp.trans (hc.2 h)⟩, a4, fun c hc => (a5 c hc).trans hM, a6⟩

/-- **Node 11.3 for the wider gates.** -/
theorem n11_3_wide (k δ B H : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (_hH : 0 < H)
    (N : ℕ) (r : Side → ℝ) (hr : ∀ s, -2 < r s) (F : BoxData) (hf : F.valid N H)
    (hq : F.fixed.launch ∉ F.box.w) :
    ∃ p M : ℝ, 0 < p ∧ 0 < M ∧
      arrivals' F k r N B δ H p M ∧ departures' F k r N B δ H p M := by
  obtain ⟨p, M, hp, hM, h1⟩ := arrivals k δ B H hk hd hB N r hr F hf
  obtain ⟨p', M', hp', hM', h2⟩ := departures N11_3Fin.markov N11_3Fin.reverse k δ B H hk hd hB N r hr F hf hq
  exact ⟨min p p', max M M', lt_min hp hp', lt_max_of_lt_left hM,
    arrivals_mono h1 (min_le_left _ _) (le_max_left _ _), departures_mono h2 (min_le_right _ _) (le_max_right _ _)⟩

/-- The present statement, from the new one. -/
theorem n11_3_present (k δ B H : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (hH : 0 < H)
    (N : ℕ) (r : Side → ℝ) (hr : ∀ s, -2 < r s) (F : BoxData) (hf : F.valid N H)
    (hq : F.fixed.launch ∉ F.box.w) :
    ∃ p M : ℝ, 0 < p ∧ 0 < M ∧
      F.arrivals k r N B δ H p M ∧ F.departures k r N B δ H p M := by
  obtain ⟨p, M, hp, hM, h1, h2⟩ := n11_3_wide k δ B H hk hd hB hH N r hr F hf hq
  exact ⟨p, M, hp, hM, arrivals_present h1, departures_present h2⟩

end IGBlueprint.Lib.N11_3Wid
