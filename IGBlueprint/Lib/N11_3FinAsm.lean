import IGBlueprint.Lib.N11_3FinDep

/-! # Node 11.3: the assembly -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint

variable {F : BoxData} {k B δ H p p' M M' : ℝ} {r : Side → ℝ} {N : ℕ}

theorem arrivals_mono (h : F.arrivals k r N B δ H p M) (hp : p' ≤ p) (hM : M ≤ M') : F.arrivals k r N B δ H p' M' := by
  obtain ⟨g, ok, h1, h2⟩ := h
  refine ⟨g, ok, fun A hA => ?_, h2⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1 A hA
  exact ⟨a1, fun h => hp.trans (a2 h), a3, a4, fun c hc => (a5 c hc).trans hM⟩

theorem departures_mono (h : F.departures k r N B δ H p M) (hp : p' ≤ p) (hM : M ≤ M') : F.departures k r N B δ H p' M' := by
  obtain ⟨h0, E, g, ok, h1, h2⟩ := h
  refine ⟨h0, E, g, ok, fun A hA => ?_, h2⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1 A hA
  exact ⟨a1, a2, a3.mono fun c hc => ⟨hc.1, fun h => hp.trans (hc.2 h)⟩, a4, fun c hc => (a5 c hc).trans hM, a6⟩

/-- **Node 11.3 from the fact on the reversal**: the arrivals as typed in the blueprint, the departures if the auxiliary
point is not on `w`, with the same constants. -/
theorem both_of (hMk : Markov) (hRv : Reverse) (k δ B H : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (N : ℕ)
    (r : Side → ℝ) (hr : ∀ s, -2 < r s) (F : BoxData) (hf : F.valid N H) :
    ∃ p M : ℝ, 0 < p ∧ 0 < M ∧ F.arrivals k r N B δ H p M ∧
      (F.fixed.launch ∉ F.box.w → F.departures k r N B δ H p M) := by
  obtain ⟨p, M, hp, hM, h1⟩ := arrivals k δ B H hk hd hB N r hr F hf
  by_cases hq : F.fixed.launch ∈ F.box.w
  · exact ⟨p, M, hp, hM, h1, fun h => absurd hq h⟩
  obtain ⟨p', M', hp', hM', h2⟩ := departures hMk hRv k δ B H hk hd hB N r hr F hf hq
  exact ⟨min p p', max M M', lt_min hp hp', lt_max_of_lt_left hM, arrivals_mono h1 (min_le_left _ _) (le_max_left _ _),
    fun _ => departures_mono h2 (min_le_right _ _) (le_max_right _ _)⟩

end IGBlueprint.Lib.N11_3Fin
