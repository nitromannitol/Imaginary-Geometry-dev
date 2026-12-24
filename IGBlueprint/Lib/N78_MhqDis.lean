import IGBlueprint.Lib.N78_MotMsr
import IGBlueprint.Lib.N4_5K

/-! # Node 78.1, `flowMean_sq_log`: the distance to the trace is measurable -/

set_option autoImplicit false
noncomputable section

open Set Metric MeasureTheory

namespace IGBlueprint.Lib.N78_Mhq

open IGBlueprint IGBlueprint.Lib.N78_Mot

theorem measurable_infDist (z : ℂ) : Measurable fun c : Curve => infDist z c.finiteTrace := by
  have hem : MeasurableSet {c : Curve | c.finiteTrace = ∅} := by
    have e : {c : Curve | c.finiteTrace = ∅} = ⋂ n : ℕ, {c : Curve | Near c z n}ᶜ := by
      ext c
      simp only [mem_iInter, mem_compl_iff, mem_ofPred_eq]
      constructor
      · rintro h n ⟨y, hy, -⟩
        exact (h ▸ hy : y ∈ (∅ : Set ℂ))
      · intro h
        refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
        obtain ⟨n, hn⟩ := exists_nat_ge (dist z y)
        exact h n ⟨y, hy, hn⟩
    rw [e]
    exact MeasurableSet.iInter fun n => (measurable_near_at z _).compl
  refine measurable_of_Iic fun a => ?_
  rcases lt_or_ge a 0 with ha | ha
  · have : (fun c : Curve => infDist z c.finiteTrace) ⁻¹' Iic a = ∅ :=
      eq_empty_iff_forall_notMem.2 fun c hc => absurd (infDist_nonneg.trans hc) (not_le.2 ha)
    rw [this]; exact MeasurableSet.empty
  · have : (fun c : Curve => infDist z c.finiteTrace) ⁻¹' Iic a = {c : Curve | c.finiteTrace = ∅} ∪ {c : Curve | Near c z a} := by
      ext c
      simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq]
      rcases eq_empty_or_nonempty c.finiteTrace with he | hne
      · simp [he, ha]
      · constructor
        · intro h
          obtain ⟨y, hy, hd⟩ := (N4_5K.isClosed_finiteTrace c).exists_infDist_eq_dist hne z
          exact Or.inr ⟨y, hy, hd ▸ h⟩
        · rintro (h | ⟨y, hy, hd⟩)
          · exact absurd h hne.ne_empty
          · exact (infDist_le_dist_of_mem (s := c.finiteTrace) (show y ∈ c.finiteTrace from hy)).trans hd
    rw [this]; exact hem.union (measurable_near_at z a)

end IGBlueprint.Lib.N78_Mhq
