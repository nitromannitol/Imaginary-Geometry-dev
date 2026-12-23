import IGBlueprint.Lib.N49_2FinNstGra
import IGBlueprint.Lib.N49_2FinTgrPhs
import IGBlueprint.Lib.N49_2Fin

/-!
# Node 49.2 with the clause which fixes the order

`n49_2_nested`: there is a rooted filling which satisfies `nestedPlain`, for each `K` in `(4,8)` and each side. `n49_2_unique`: two curves with
`rooted` and `nestedPlain` agree almost surely. `n49_2_repaired`: the whole statement of 49.2 for the chosen curve with both clauses. Open inputs: 34.2, 34.3, 34.4, 35.3, as for `n49_2_of`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (Open34_2 Open34_3 Open34_4)

variable {K : ℝ} {s : Side} {G G' : HGraph}

/-- The clauses of `rooted` for one curve. -/
theorem chordy_of (S : Steps) (hK : narrow K) (hG : rooted K s G) : ∀ᵐ h ∂s.rootLaw K, Chordy (G h) := by
  obtain ⟨hm, -, -, -, hS, hD, -, -⟩ := hG
  have hP : IsProbabilityMeasure (s.rootLaw K) := by
    have hl := ((S.law K s hK).1 0).1
    have h1 : IsProbabilityMeasure ((s.rootLaw K).map (rootSigned K 0)) := by rw [hl.2]; exact prob_JR
    exact ⟨by rw [← h1.measure_univ, Measure.map_apply_of_aemeasurable hl.1 MeasurableSet.univ, preimage_univ]⟩
  have hon : ∀ v ∈ H, ∀ᵐ h ∂s.rootLaw K, Once (G h) v := fun v hv => by
    obtain ⟨z, hz, m, rfl⟩ := exists_inHalf_mem hv
    exact (hD z hz).mono fun h hh => hh.1 m
  obtain ⟨z, hz⟩ := exists_inHalf
  filter_upwards [hS, N36_2Fin.Phy.ae_once hm hon, hD z hz] with h h1 h2 h3
  exact ⟨h1.1.1, h1.1.2.1, h1.2, sparse_of h1.2 h2 hz h3⟩

/-- The gaps `1/(n+1)`. -/
theorem lv_mem (n : ℕ) : ((n:ℝ)+1)⁻¹ ∈ Ioo 0 fullTurn := lvl_mem .right n

/-- **`nestedPlain` fixes the order of the curve.** -/
theorem sorted_of_nested (S : Steps) (hK : narrow K) (hG : rooted K s G) (hN : nestedPlain K s G) :
    ∀ᵐ h ∂s.rootLaw K, Loop ((G h).map exchange) ∧ SortedR K s ((G h).map exchange) (rootSigned K 0 h) := by
  have h1 := ae_all_iff.2 fun n : ℕ => hN Complex.I I_mem _ (lv_mem n)
  have h2 := pull0 S hK (ae_all_iff.2 fun n : ℕ => cutL_ae (s := s) S hK I_mem (lv_mem n))
  filter_upwards [chordy_of S hK hG, h1, h2, pull0 S hK (S.fine K s hK _ I_mem), pull0 S hK (S.time K s hK _ I_mem).2]
    with h a b c d ⟨e1, _, e2⟩
  have hL : Loop ((G h).map exchange) := by rw [← rootBack_zero]; exact loop_back a 0
  have hT : Tendsto (fun n : ℕ => tcut K s Complex.I ((n:ℝ)+1)⁻¹ (rootSigned K 0 h)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e2 (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [e1] with n hn
    exact csInf_le (OrderBot.bddBelow _) hn
  exact ⟨hL, sorted_of_blocks S I_mem d hL.2.2.1 hT c fun n => ⟨(b n).2.2.2.2.2.2.1, (b n).2.2.2.2.2.2.2⟩⟩

/-- **Uniqueness**, from the steps. -/
theorem nested_unique (S : Steps) (hK : narrow K) (hG : rooted K s G) (hN : nestedPlain K s G) (hG' : rooted K s G')
    (hN' : nestedPlain K s G') : G =ᵐ[s.rootLaw K] G' := by
  filter_upwards [sorted_of_nested S hK hG hN, sorted_of_nested S hK hG' hN'] with h a b
  have e := loop_unique a.1 a.2 b.1 b.2
  rw [← rootBack_zero] at e
  have e' := congrArg (fun A : Curve => A.map (rootMap 0)) e
  simpa only [map_forth] using e'

/-- **Node 49.2 with `nestedPlain`.** Open inputs: 34.2, 34.3, 34.4, 35.3. -/
theorem n49_2_nested (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4) (h35 : Open35_3) (K : ℝ) (s : Side) (hK : narrow K) :
    ∃ G : HGraph, rooted K s G ∧ nestedPlain K s G :=
  nested_of (steps_of (N49_1Fin.steps36 h2 h3 h4 h35)) hK

/-- **`rooted` and `nestedPlain` determine the curve** almost surely. -/
theorem n49_2_unique (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4) (h35 : Open35_3) (K : ℝ) (s : Side) (hK : narrow K) (G G' : HGraph)
    (hG : rooted K s G ∧ nestedPlain K s G) (hG' : rooted K s G' ∧ nestedPlain K s G') : G =ᵐ[s.rootLaw K] G' :=
  nested_unique (steps_of (N49_1Fin.steps36 h2 h3 h4 h35)) hK hG.1 hG.2 hG'.1 hG'.2

/-- The rooted filling. It has the clause `nestedPlain`, which is a part of `rooted`. -/
abbrev rootFillN : ℝ → Side → HGraph := IGBlueprint.rootFill

theorem rootFillN_eq : rootFillN = IGBlueprint.rootFill := rfl

/-- **The whole statement of 49.2 for `rootFillN`**: the heights, `rooted` with `nestedPlain`, and the images in bounded domains. -/
theorem n49_2_repaired (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4) (h35 : Open35_3) (K : ℝ) (s : Side) (hK : narrow K) :
    (Side.left.rootHeight K = Side.right.rootHeight K ↔ K = 6) ∧ (rooted K s (rootFillN K s) ∧ nestedPlain K s (rootFillN K s)) ∧
      ∀ U f, Bornology.IsBounded (points U) → Extended f half (onSphere U) → physicalOf K s (rootFillN K s) U f :=
  have h := n49_2_of h2 h3 h4 h35 K s hK
  ⟨h.1, ⟨h.2.1, nested_of_rooted h.2.1⟩, h.2.2⟩

end IGBlueprint.Lib.N49_2Fin
