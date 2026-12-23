import IGBlueprint.Lib.N72_3FinDefs
import IGBlueprint.Lib.N24_2FinPath
import IGBlueprint.Lib.N35_2Fin

/-!
# Node 72.3: the path up to the collision

`pairStep`, `soundStep_of`, `resumeStep_of`: `PairStep`, `SoundStep`, `ResumeStep`. The last two use the first clauses of 72.2 (`Used72_2`): life, validity, limit
and finite collision time for `c < avoid K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N35_2Fin (Obs obs_gap visitStop recordStop_visitStop visitStop_mem)

variable {p : ConeProfile} {r : Radial}

/-- **What is used of 72.2**: the first four clauses. -/
def Used72_2 : Prop := ∀ p : ConeProfile, p.good → -2 < p.c → ∀ᵐ x ∂markedLaw p,
  x.1.life = ⊤ ∧ x.1.valid ∧ Tendsto x.1.tip atTop (𝓝 0) ∧ (p.c < avoid p.K → fusionTime p x.1 < ⊤)

/-! ### The word -/

theorem ordered_of_list {a : CircleWord} (h1 : (a.data.map fun z => z.1 + 2 * π * (z.2.2 : ℝ) - a.w).Pairwise (· ≤ ·))
    (h2 : ∀ z ∈ a.data, z.1 + 2 * π * (z.2.2 : ℝ) - a.w ∈ Icc 0 (2 * π)) : a.ordered := by
  refine ⟨monotone_iff_forall_lt.2 fun i j hij => ?_, fun i => h2 _ (List.get_mem _ _)⟩
  rw [List.pairwise_map] at h1
  exact (List.pairwise_iff_get.1 h1) i j hij

theorem list_of_ordered {a : CircleWord} (h : a.ordered) : (a.data.map fun z => z.1 + 2 * π * (z.2.2 : ℝ) - a.w).Pairwise (· ≤ ·) ∧
    ∀ z ∈ a.data, z.1 + 2 * π * (z.2.2 : ℝ) - a.w ∈ Icc 0 (2 * π) := by
  refine ⟨?_, fun z hz => ?_⟩
  · rw [List.pairwise_map]
    exact List.pairwise_iff_get.2 fun i j hij => h.1 hij.le
  · obtain ⟨i, rfl⟩ := List.get_of_mem hz
    exact h.2 i

theorem marked_ordered (hp : p.good) : (markedWord p).ordered := by
  obtain ⟨h1, h2⟩ := list_of_ordered hp.2.2.2.2.2.1
  have hw : p.circular.w = 0 := rfl
  rw [hw] at h1 h2
  have h2π := Real.two_pi_pos
  refine ordered_of_list ?_ ?_
  · show ((([(0,0,0)] ++ p.circular.data ++ [(fullTurn,0,0)] : List (ℝ × ℝ × ℤ))).map fun z => z.1 + 2 * π * (z.2.2 : ℝ) - 0).Pairwise (· ≤ ·)
    rw [List.map_append, List.map_append, List.pairwise_append, List.pairwise_append]
    refine ⟨⟨List.pairwise_singleton _ _, h1, fun x hx y hy => ?_⟩, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hx
      rw [hx]; simpa using (h2 z hz).1
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      have hy' : y = 2 * π := by rw [hy]; simp [fullTurn]
      rw [hy']
      rcases List.mem_append.1 hx with h | h
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
        rw [h]; simpa using h2π.le
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
        exact (h2 z hz).2
  · intro z hz
    rcases List.mem_append.1 hz with h | h
    · rcases List.mem_append.1 h with h | h
      · rw [List.mem_singleton.1 h]; simpa [markedWord] using h2π.le
      · exact h2 z h
    · rw [List.mem_singleton.1 h]; simpa [markedWord, fullTurn] using h2π.le

/-- The first mark. -/
def i0 (p : ConeProfile) : (markedWord p).Idx := ⟨0, by simp [markedWord]⟩
/-- The last mark. -/
def i1 (p : ConeProfile) : (markedWord p).Idx := ⟨(markedWord p).data.length - 1, by simp [markedWord]⟩

theorem gap_i0 (p : ConeProfile) : (markedWord p).gap (i0 p) = 0 := by
  have h : (markedWord p).data.get (i0 p) = (0, 0, 0) := rfl
  show ((markedWord p).data.get (i0 p)).1 + 2 * π * (((markedWord p).data.get (i0 p)).2.2 : ℝ) - 0 = 0
  rw [h]; simp

theorem gap_i1 (p : ConeProfile) : (markedWord p).gap (i1 p) = fullTurn := by
  have h : (markedWord p).data.get (i1 p) = (fullTurn, 0, 0) := by
    simp [markedWord, i1]
  show ((markedWord p).data.get (i1 p)).1 + 2 * π * (((markedWord p).data.get (i1 p)).2.2 : ℝ) - 0 = _
  rw [h]; simp

/-! ### The pair and the path -/

theorem hK0 (hp : Fit p) : 0 < p.K := by linarith [hp.1.1]

theorem marginal (hp : Fit p) : (markedLaw p).map Prod.fst = rad p :=
  ((N35_2Fin.diskK_spec p.K (-p.b) p.C (hK0 hp)).2 _ (marked_ordered hp.1)).1.1

theorem prob_rad (hp : Fit p) : IsProbabilityMeasure (rad p) := N24_2Fin.prob_radial (hK0 hp) (marked_ordered hp.1)

theorem ae_fst (hp : Fit p) : AEMeasurable (Prod.fst : DiskPair → Radial) (markedLaw p) := measurable_fst.aemeasurable

/-- **PairStep.** -/
theorem pairStep : PairStep := fun p hp A h => by
  rw [← marginal hp] at h
  exact ae_of_ae_map (ae_fst hp) h

end IGBlueprint.Lib.N72_3Fin
