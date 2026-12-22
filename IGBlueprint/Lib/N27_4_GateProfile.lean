import IGBlueprint.Lib.N27_4GateReady
import IGBlueprint.Lib.N27_4_SlotDefs
import IGBlueprint.Lib.N5_2WeightRead

/-! The gate word has plain heights near its root (Node 27.4, card 190). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem gate_profile {g : GatePair} {k x θ d : ℝ} (hk : 0 < k) (hg : g.steps.valid)
    (hf : g.freeAt k x θ) (hd : d = -θ * chi k) :
    ∃ r > 0, PlainWord k r (g.steps.word k x θ) ∧
      ∀ u ∈ Ioo (x-r) (x+r), u ≠ x → (g.steps.word k 0 0).heights k u =
        (if u < x then -lam k else lam k) + d := by
  obtain ⟨b, hb, b1, b2⟩ := freeAt_word_heights hk hg hf
  have hrd := freeAt_word_ready hk hg hf
  obtain ⟨a, ha, hv⟩ := hf
  have hfin : ((insert 0 (g.steps.changes : Set ℝ)) \ {x}).Finite :=
    ((Finset.finite_toSet g.steps.changes).insert 0).subset diff_subset
  obtain ⟨c, hc, hcb⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl x
    (fun h => h.2 (mem_singleton x))
  have m1 := min_le_left a (min b c)
  have m2 := (min_le_right a (min b c)).trans (min_le_left b c)
  have m3 := (min_le_right a (min b c)).trans (min_le_right b c)
  refine ⟨min a (min b c), lt_min ha (lt_min hb hc), ⟨hrd, fun t ht h0 => ?_⟩, fun u hu hux => ?_⟩
  · have h1 : t ∈ Ioo (-b) b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨b2 t h1 h0, b1 t h1 h0⟩
  · have h1 : u ∈ ball x c := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h2 : u ∉ insert 0 (g.steps.changes : Set ℝ) := fun h => hcb h1 ⟨h, hux⟩
    have h3 := N5_2.heights_flowWord hk hg 0 0 u (fun h => h2 (Or.inl h)) (by
      rw [add_zero]
      exact fun h => h2 (Or.inr h))
    have h4 := hv (u - x) ⟨by linarith [hu.1], by linarith [hu.2]⟩ (sub_ne_zero.2 hux)
    rw [add_sub_cancel] at h4
    rw [h3, add_zero, zero_mul, add_zero, h4, hd]
    by_cases h5 : u < x
    · rw [if_pos h5, if_pos (sub_neg.2 h5)]
      ring
    · rw [if_neg h5, if_neg fun h => h5 (sub_neg.1 h)]
      ring

end IGBlueprint.Lib.N27_4
