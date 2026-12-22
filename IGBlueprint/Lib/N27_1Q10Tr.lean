import IGBlueprint.Lib.N27_3K8Det
import IGBlueprint.Lib.N27_1Q1

/-!
# Node 27.1, piece Q10: trials of passages which agree up to a time

`trial_tr`, `approaching_tr`: a trial and an approach from one side pass to passages which agree with the given
ones (`N27_3K8.Agree`). `before_exit`: a ray whose past stays in a window has not left it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N27_1Q10

open IGBlueprint IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_3K8 (Agree)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)

variable {a a' c c' : Passage} {k T s τ τ' : ℝ} {e : Side}

theorem earlier_eq (h : Agree a a' τ) {t : ℝ} (ht : t ≤ τ) : a.earlier t = a'.earlier t := by
  unfold Passage.earlier
  rw [(h.cut ht).1, (h.cut ht).2, h.image (Iic_subset_Iic.2 ht)]

/-- **A trial of one pair is a trial of the other pair.** -/
theorem trial_tr {O O' : Set ℂ} (h : Agree a' a τ) (h' : Agree c' c τ') (hT : T ≤ τ) (hO : O' ⊆ O)
    (hsub : ∀ t ∈ c'.I, c'.earlier t ⊆ O' → t < τ') (ht : a'.trial c' k e T O') : a.trial c k e T O := by
  obtain ⟨s, t, h1, h2, h3, h4⟩ := ht
  have htτ : t < τ' := hsub t h1.2.2.2.1.2.1.1 h2
  refine ⟨s, t, h.firstAt h' hT htτ.le h1, ?_, signed_tr (h.twin (h1.2.1.trans_le hT)) (h'.twin htτ) h3, ?_⟩
  · rw [← earlier_eq h' htτ.le]; exact h2.trans hO
  · filter_upwards [h4, self_mem_nhdsWithin] with u h5 h6
    rw [← h'.pos u ((mem_Iio.1 h6).le.trans htτ.le), ← earlier_eq h hT]
    exact h5

/-- An approach from one side, for the other passage and for a tail of the sequence. -/
theorem approaching_tr (h : Agree a a' τ) (hs : s < τ) {z : ℕ → ℂ} (hz : a.approaching s e z) (N : ℕ) :
    a'.approaching s e fun n => z (n + N) := by
  obtain ⟨h1, F, h2, h3⟩ := hz
  refine ⟨?_, F, (h.twin hs).straight h2, (tendsto_add_atTop_nat N).eventually h3⟩
  rw [← h.pos s hs.le]
  exact h1.comp (tendsto_add_atTop_nat N)

/-- A ray whose past stays in `B` has not left `B`. -/
theorem before_exit {p : Seed} {U B : Window} {z : ℂ} {g : Ray} (h : Rg p (around U z) g)
    (hf : Fine (around U z) g) (h0 : (0 : ℂ) ∈ points (around B z))
    (hB : insideCompactly (around B z) (around U z)) {θ t : ℝ} (ht : t ∈ (Passage.ray U z g k θ).I)
    (hs : (Passage.ray U z g k θ).earlier t ⊆ points B) :
    t < (Ray.stop (around U z) (around B z) g).exitTime (around B z) := by
  have ht' : t ∈ Alive (around U z) g := ht
  obtain ⟨c, hc⟩ := ht
  refine h.lt_of_trace_sub h0 hB hc (insert_subset h0 ?_)
  rintro _ ⟨s, hst, rfl⟩
  have hsI : s ∈ Alive (around U z) g := low_alive ht' hst
  have h1 := hs (subset_closure ⟨s, ⟨hsI, hst⟩, rfl⟩)
  have h2 : (Passage.ray U z g k θ).pos s = posAt (around U z) g s + z := hf.pos_eq hsI
  rw [h2, (hf.walks.read (le_trans hst hc)).2] at h1
  exact mem_around.2 h1

end IGBlueprint.Lib.N27_1Q10
