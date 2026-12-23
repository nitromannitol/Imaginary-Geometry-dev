import IGBlueprint.Lib.N47_4FinNby

/-!
# Node 47.4: the inner words of two cells match along a change of the chart

`inner_mark`: the marks of an inner word are 0 and the jumps of its data. `words_match`: if the data of two inner words correspond to each other along an increasing
map off a finite set, then the marks and the heights correspond.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.PiecewiseConstantBoundaryData (jumpSet leftLim rightLim)
open IGBlueprint.Lib.N19_1Cor (retS)

variable {K : ℝ} {b b' : Steps}

theorem inner_lims (hK : 0 < K) (hb : b.valid) : leftLim ((b.innerWord K).heights K) = leftLim (retS K b).value ∧
    rightLim ((b.innerWord K).heights K) = rightLim (retS K b).value := by
  obtain ⟨S, hS, hh⟩ := N33_1FinBd.word_heights hK (N19_1Cor.retS_valid (K := K) hb)
  have hh' : ∀ y ∉ hS.toFinset, ((retS K b).word K 0 0).heights K y = (retS K b).value y := fun y hy => hh y (by simpa using hy)
  rw [N47_2Fin.Wal.inner_eq]
  exact ⟨InteractingSLE.Restart.leftLim_congr hh', InteractingSLE.Restart.rightLim_congr hh'⟩

/-- **The marks of an inner word.** -/
theorem inner_mark (hK : 0 < K) (hb : b.valid) {x : ℝ} (hx : x ≠ 0) :
    x ∈ (b.innerWord K).marks ↔ leftLim (retS K b).value x ≠ rightLim (retS K b).value x := by
  obtain ⟨h1, h2⟩ := inner_lims hK hb
  constructor
  · intro h
    rw [← N7_1H.coe_marksF, Finset.mem_coe] at h
    unfold N7_1H.marksF at h
    rw [N47_2Fin.Wal.inner_eq, N8_1Fin.word_left, N8_1Fin.word_right] at h
    have hj : ∀ y ∈ jumpSet (retS K b).value (retS K b).changes, (N8_1Fin.jmark K (retS K b).value 0 y).1 = x →
        leftLim (retS K b).value x ≠ rightLim (retS K b).value x := fun y hy e => by
      have e' : y - 0 = x := e
      rw [sub_zero] at e'
      subst e'
      exact (Finset.mem_filter.1 hy).2
    simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_reverse,
      Finset.mem_sort, Finset.mem_filter] at h
    rcases h with h | (h | ⟨_, ⟨y, ⟨hy, -⟩, rfl⟩, e⟩) | (h | ⟨_, ⟨y, ⟨hy, -⟩, rfl⟩, e⟩)
    · exact absurd h hx
    · exact absurd h hx
    · exact hj y hy e
    · exact absurd h hx
    · exact hj y hy e
  · intro h
    rw [← h1, ← h2] at h
    rw [← N7_1H.coe_marksF]
    exact N14_1.mem_marksF_of_jump hK _ h

theorem zero_mark (w : Word) : (0 : ℝ) ∈ w.marks := mem_insert _ _

/-- The height at an unmarked point. -/
theorem inner_height (hK : 0 < K) (hb : b.valid) {x : ℝ} (hx : x ∉ (b.innerWord K).marks) : (b.innerWord K).heights K x = rightLim (retS K b).value x := by
  have h1 := N7_3Fin.breaks_valid (b.innerWord K) K x (by
    rw [N8_2Fin.breaks_eq]; intro h; exact hx (by rw [← N7_1H.coe_marksF]; exact h))
  obtain ⟨z, h2, h3⟩ := ((N5_2Fin.eventually_limR (N7_3Fin.breaks_valid (b.innerWord K) K) x).and (nhdsWithin_le_nhds h1)).exists
  rw [← (inner_lims hK hb).2]
  exact h3.symm.trans h2.2

/-- The one-sided limits correspond along an increasing map. -/
theorem lims_match (hb : b.valid) (hb' : b'.valid) {ζ : ℝ → ℝ} {c : ℝ} (hm : StrictMonoOn ζ (Ioo (-c) c)) (hc : ContinuousOn ζ (Ioo (-c) c)) {F : Set ℝ}
    (hF : F.Finite) (h : ∀ x ∈ Ioo (-c) c, x ∉ F → b.value x = b'.value (ζ x)) {x : ℝ} (hx : x ∈ Ioo (-c) c) :
    leftLim b.value x = leftLim b'.value (ζ x) ∧ rightLim b.value x = rightLim b'.value (ζ x) := by
  have hI : Ioo (-c) c ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
  have hct : Tendsto ζ (𝓝 x) (𝓝 (ζ x)) := (hc x hx).continuousAt hI
  constructor
  · have h1 : Tendsto ζ (𝓝[<] x) (𝓝[<] (ζ x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hct.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hI] with z hz hz' using hm hz' hx hz
    have h2 : ∀ᶠ z in 𝓝[<] x, z ∉ F := N8_2Fin.ne_of_finite' hF x
    obtain ⟨z, a1, a2, a3, a4⟩ := ((N5_2Fin.eventually_limL hb x).and ((h1.eventually (N5_2Fin.eventually_limL hb' (ζ x))).and
      (h2.and (nhdsWithin_le_nhds hI)))).exists
    exact a1.2.symm.trans ((h z a4 a3).trans a2.2)
  · have h1 : Tendsto ζ (𝓝[>] x) (𝓝[>] (ζ x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hct.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hI] with z hz hz' using hm hx hz' hz
    have h2 : ∀ᶠ z in 𝓝[>] x, z ∉ F := N8_2Fin.ne_of_finite hF x
    obtain ⟨z, a1, a2, a3, a4⟩ := ((N5_2Fin.eventually_limR hb x).and ((h1.eventually (N5_2Fin.eventually_limR hb' (ζ x))).and
      (h2.and (nhdsWithin_le_nhds hI)))).exists
    exact a1.2.symm.trans ((h z a4 a3).trans a2.2)

/-- **The inner words match.** -/
theorem words_match (hK : 0 < K) (hb : b.valid) (hb' : b'.valid) {ζ : ℝ → ℝ} {c : ℝ} (hm : StrictMonoOn ζ (Ioo (-c) c)) (hc : ContinuousOn ζ (Ioo (-c) c))
    (h0 : ζ 0 = 0) {F : Set ℝ} (hF : F.Finite) (h : ∀ x ∈ Ioo (-c) c, x ∉ F → (retS K b).value x = (retS K b').value (ζ x)) {x : ℝ} (hx : x ∈ Ioo (-c) c) :
    (x ∈ (b.innerWord K).marks ↔ ζ x ∈ (b'.innerWord K).marks) ∧
      (x ∉ (b.innerWord K).marks → (b.innerWord K).heights K x = (b'.innerWord K).heights K (ζ x)) := by
  obtain ⟨h1, h2⟩ := lims_match (N19_1Cor.retS_valid (K := K) hb) (N19_1Cor.retS_valid (K := K) hb') hm hc hF h hx
  have hc0 : (0 : ℝ) ∈ Ioo (-c) c := by constructor <;> linarith [hx.1, hx.2]
  have hiff : x ∈ (b.innerWord K).marks ↔ ζ x ∈ (b'.innerWord K).marks := by
    by_cases hx0 : x = 0
    · rw [hx0, h0]; exact ⟨fun _ => zero_mark _, fun _ => zero_mark _⟩
    · have h3 : ζ x ≠ 0 := fun e => hx0 (hm.injOn hx hc0 (e.trans h0.symm))
      rw [inner_mark hK hb hx0, inner_mark hK hb' h3, h1, h2]
  refine ⟨hiff, fun hn => ?_⟩
  rw [inner_height hK hb hn, inner_height hK hb' fun hh => hn (hiff.2 hh), h2]

end IGBlueprint.Lib.N47_4Fin
