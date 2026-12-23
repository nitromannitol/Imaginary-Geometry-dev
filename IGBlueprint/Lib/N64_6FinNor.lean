import IGBlueprint.Lib.N64_6FinIng
import IGBlueprint.Lib.N63_6FinHsc
import IGBlueprint.Lib.N63_1FinRds

/-!
# 64.6: the law of the field determines a normal word
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_6Fin

open N47_2Fin.Wal (norms reads reads_inj)

/-- Two ordered words with the same field have the same heights off their marks. -/
theorem heights_of_field {k : ℝ} (hk : 0 < k) {v w : Word} (hv : v.ordered) (hw : w.ordered) (h : v.field k = w.field k) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, v.heights k y = w.heights k y := by
  have : IsProbabilityMeasure (v.field k) := by
    have := N4_1.isProbabilityMeasure_paired hk hv
    rw [← N37_3.paired_snd hk hv]; infer_instance
  obtain ⟨R, -, hR, hR'⟩ := N63_1Fin.exists_reads k
  have h1 := hR v hv
  have h2 := hR w hw
  rw [← h] at h2
  obtain ⟨g, g1, g2⟩ := (h1.and h2).exists
  refine ⟨v.marks ∪ w.marks, (N42_1Fin.marks_finite v).union (N42_1Fin.marks_finite w), fun y hy => ?_⟩
  obtain ⟨ε, he, a⟩ := N63_6Fin.read_near hk hv (hR' _ g1) fun h => hy (Or.inl h)
  obtain ⟨δ, hd, b⟩ := N63_6Fin.read_near hk hw (hR' _ g2) fun h => hy (Or.inr h)
  have hm : 0 < min ε δ := lt_min he hd
  refine N59_2Fin.boundaryValue_unique (I := Ioo (y - min ε δ) (y + min ε δ)) isOpen_Ioo ⟨y, by linarith, by linarith⟩
    (N62_8Fin.bv_mono a (Ioo_subset_Ioo ?_ ?_)) (N62_8Fin.bv_mono b (Ioo_subset_Ioo ?_ ?_))
  · linarith [min_le_left ε δ]
  · linarith [min_le_left ε δ]
  · linarith [min_le_right ε δ]
  · linarith [min_le_right ε δ]

/-- **The law of the field determines a normal word.** -/
theorem norms_inj {k : ℝ} (hk : 0 < k) {v w : Word} (hv : v ∈ norms k) (hw : w ∈ norms k) (h : v.field k = w.field k) : v = w := by
  obtain ⟨S, hS, hh⟩ := heights_of_field hk hv.1 hw.1 h
  refine reads_inj hk hv hw (funext fun q => ?_)
  exact congrFun (InteractingSLE.Restart.rightLim_congr (J := hS.toFinset) fun y hy => hh y (by simpa using hy)) _

end IGBlueprint.Lib.N64_6Fin
