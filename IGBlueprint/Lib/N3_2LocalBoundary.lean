import IGBlueprint.Lib.N3_2UnionCollar
import InteractingSLE.Spec.Supplement.S9BSide

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.Supp9B QuantumZipper

/-- At every point of a finite stopped neighbor prefix other than its
current tip, the remaining proper simple curve is locally absent. -/
theorem complete_union_locally_stopped {L R : ℝ≥0→ℂ} (hR : IsProperCurve R)
    {t : ℝ≥0} {z : ℂ} (hz : z∈R '' Icc 0 t) (hne : z≠R t) :
    ∃ r>0,((range L∪range R)∩H)∩ball z r⊆(range L∪R '' Icc 0 t)∩H := by
  have hclosed : IsClosed (R '' Ici t) := Supp9B.isClosed_image hR isClosed_Ici
  have hnot : z∉R '' Ici t := by
    rintro ⟨v,hv,he⟩
    obtain ⟨u,hu,huZ⟩ := hz
    have huv : u=v := hR.2.1 (huZ.trans he.symm)
    have hut : u=t := le_antisymm hu.2 (huv ▸ hv)
    exact hne (hut ▸ huZ.symm)
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl z hnot
  refine ⟨r,hr,?_⟩
  rintro w ⟨⟨hL|⟨u,rfl⟩,hH⟩,hw⟩
  · exact ⟨Or.inl hL,hH⟩
  · have hut : u<t := lt_of_not_ge fun hu=>hball hw ⟨u,hu,rfl⟩
    exact ⟨Or.inr ⟨u,⟨zero_le,hut.le⟩,rfl⟩,hH⟩

/-- A point outside the stopped neighboring prefix has a neighborhood
where the actual stopped union is exactly the holder. -/
theorem stopped_union_locally_holder {L R : ℝ≥0→ℂ} (hR : Continuous R)
    {t : ℝ≥0} {z : ℂ} (hz : z∉R '' Icc 0 t) :
    ∃ r>0,((range L∪R '' Icc 0 t)∩H)∩ball z r⊆range L∩H := by
  have hclosed : IsClosed (R '' Icc 0 t) := (isCompact_Icc.image hR).isClosed
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl z hz
  refine ⟨r,hr,?_⟩
  rintro w ⟨⟨hL|hR,hH⟩,hw⟩
  · exact ⟨hL,hH⟩
  · exact (hball hw hR).elim

/-- The two local comparisons required by Proposition 6.1 for a complete
holder and a stopped neighbor cover every physical boundary point except
the active neighbor tip. -/
theorem stopped_union_boundary_dichotomy {L R : ℝ≥0→ℂ} (hR : IsProperCurve R)
    {t : ℝ≥0} {z : ℂ} (hz : z∈((range L∪R '' Icc 0 t)∩H)∪{w : ℂ | w.im=0}) (hne : z≠R t) :
    (z∈((range L∪R '' Icc 0 t)∩H)∪{w : ℂ | w.im=0} ∧
      ∃ r>0,((range L∪range R)∩H)∩ball z r⊆(range L∪R '' Icc 0 t)∩H) ∨
    (z∈(range L∩H)∪{w : ℂ | w.im=0} ∧
      ∃ r>0,((range L∪R '' Icc 0 t)∩H)∩ball z r⊆range L∩H) := by
  by_cases h : z∈R '' Icc 0 t
  · exact Or.inl ⟨hz,complete_union_locally_stopped hR h hne⟩
  · refine Or.inr ⟨?_,stopped_union_locally_holder hR.1 h⟩
    rcases hz with ⟨hL|hR,hH⟩|hReal
    · exact Or.inl ⟨hL,hH⟩
    · exact False.elim (h hR)
    · exact Or.inr hReal

end IGBlueprint.Lib.N3_2
