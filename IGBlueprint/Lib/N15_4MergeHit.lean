import IGBlueprint.Lib.N5_2ChronologicalContact
import InteractingSLE.Frozen.Spec.AgreeAsCurvesAfter

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4
open IGBlueprint InteractingSLE

/-- When the original line has infinite lifetime, equal-angle agreement
carries every available subsequent point of the second line to the original,
with its entire intervening prefix. -/
theorem merge_preserves_hit {η₁ η₂ : ℝ≥0 → ℂ} {ζ₂ : ℝ≥0∞} {s₀ t₀ T : ℝ≥0}
    (hmerge : AgreeAsCurvesAfter η₁ ⊤ s₀ η₂ ζ₂ t₀) (hT : t₀ ≤ T) (hTζ : (T:ℝ≥0∞)≤ζ₂)
    {U : Set ℂ} (hA : η₁ '' Icc 0 s₀⊆U) (hB : η₂ '' Icc t₀ T⊆U) :
    ∃ s : ℝ≥0,s₀ ≤ s ∧ η₁ s=η₂ T ∧ η₁ '' Icc 0 s ⊆ U := by
  obtain ⟨a,c,ha,ha',hc,hc',hwhole,e,he⟩ := hmerge
  have hTc : (T:ℝ≥0∞) ≤ c := by
    rcases hwhole with htop|hcEq
    · subst a
      by_contra! hn
      have hcfin : c≠⊤ := ne_top_of_lt hn
      have hcEq : (c.toNNReal:ℝ≥0∞)=c := ENNReal.coe_toNNReal hcfin
      have htmax : t₀ ≤ c.toNNReal := by exact ENNReal.coe_le_coe.1 (hcEq.symm ▸ hc)
      let z : {t : ℝ≥0 // t₀ ≤ t ∧ (t:ℝ≥0∞) ≤ c} := ⟨c.toNNReal,htmax,hcEq.le⟩
      let v := e.symm z
      let vp : {s : ℝ≥0 // s₀ ≤ s ∧ (s:ℝ≥0∞)≤⊤} := ⟨v+1,v.property.1.trans (le_self_add),le_top⟩
      have hlt : z<e vp := by
        rw [← e.apply_symm_apply z]
        exact e.strictMono (show (v:ℝ≥0)<vp from lt_add_of_pos_right _ zero_lt_one)
      have hle : e vp ≤ z := by
        change ((e vp):ℝ≥0) ≤ c.toNNReal
        exact ENNReal.coe_le_coe.1 (hcEq.symm ▸ (e vp).property.2)
      exact hlt.not_ge hle
    · exact hcEq ▸ hTζ
  let z : {t : ℝ≥0 // t₀ ≤ t ∧ (t:ℝ≥0∞) ≤ c} := ⟨T,hT,hTc⟩
  let s := e.symm z
  refine ⟨s,s.property.1,?_ ,?_⟩
  · have h := he s
    rw [e.apply_symm_apply z] at h
    exact h.symm
  · rintro _ ⟨r,hr,rfl⟩
    by_cases h : r ≤ s₀
    · exact hA ⟨r,⟨hr.1,h⟩,rfl⟩
    have hr₀ := le_of_not_ge h
    let v : {p : ℝ≥0 // s₀ ≤ p ∧ (p:ℝ≥0∞) ≤ a} :=
      ⟨r,hr₀,(ENNReal.coe_le_coe.2 hr.2).trans s.property.2⟩
    have hvt : e v ≤ z := by rw [←e.apply_symm_apply z]; exact e.monotone hr.2
    exact hB ⟨e v,⟨(e v).property.1,hvt⟩,he v⟩

end IGBlueprint.Lib.N15_4
