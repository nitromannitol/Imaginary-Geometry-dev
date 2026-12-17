import IGBlueprint.Lib.N29_1W

/-!
# Node 29.2, the order of proper lines

`Above f g`: the line `g` lies weakly above the proper line `f`, i.e. in the closure of its upper
side. For proper lines this relation nests the sides (`Above.down_subset`, `Above.up_subset`), is
transitive, and is antisymmetric up to equality of ranges. The strict version `Lt` (weakly above
with a different range) is a strict order. Two comparisons `Above f g`, `Above g h` give `g`
between `f` and `h` in the sense of `Passage.between` (`between_of_above`).

This is the "deck order" and "nesting of upper sides" used in the printed proofs of 28.3 and 29.2.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N29_1

variable {f g k : ℝ → ℂ}

/-- `g` lies weakly above `f`. -/
def Above (f g : ℝ → ℂ) : Prop := range g ⊆ closure (upSet f)

/-- `g` lies strictly above `f`: weakly above, with a different range. -/
def Lt (f g : ℝ → ℂ) : Prop := Above f g ∧ range f ≠ range g

theorem ProperLine.disjoint_closure_up (hf : ProperLine f) :
    Disjoint (downSet f) (closure (upSet f)) := by
  obtain ⟨hU, hD, hdisj, -⟩ := hf.sides
  exact (hdisj.symm.closure_right hD)

theorem ProperLine.disjoint_closure_down (hf : ProperLine f) :
    Disjoint (upSet f) (closure (downSet f)) := by
  obtain ⟨hU, hD, hdisj, -⟩ := hf.sides
  exact hdisj.closure_right hU

/-- Points in both closed sides lie on the line. -/
theorem ProperLine.closure_inter (hf : ProperLine f) :
    closure (upSet f) ∩ closure (downSet f) ⊆ range f := by
  obtain ⟨-, -, -, hcov, -⟩ := hf.sides
  rintro z ⟨hu, hd⟩
  by_contra hz
  have : z ∈ upSet f ∪ downSet f := by rw [hcov]; exact hz
  rcases this with h | h
  · exact Set.disjoint_left.1 hf.disjoint_closure_down h hd
  · exact Set.disjoint_left.1 hf.disjoint_closure_up h hu

theorem ProperLine.closure_up_inter (hf : ProperLine f) :
    closure (upSet f) ∩ closure (downSet f) = range f :=
  subset_antisymm hf.closure_inter fun _ hz =>
    ⟨(hf.subset_closure_sides hz).1, (hf.subset_closure_sides hz).2⟩

/-- **Nesting of lower sides.** -/
theorem Above.down_subset (hf : ProperLine f) (hg : ProperLine g) (h : Above f g) :
    downSet f ⊆ downSet g := by
  obtain ⟨-, hD, -, -, -, hDc, -, ⟨Y₁, hY₁⟩⟩ := hf.sides
  obtain ⟨hU', hD', hdisj', hcov', -, -, -, ⟨Y₂, hY₂⟩⟩ := hg.sides
  have hmiss : downSet f ⊆ upSet g ∪ downSet g := by
    rw [hcov']
    intro z hz hzg
    exact Set.disjoint_left.1 hf.disjoint_closure_up hz (h hzg)
  rcases hDc.subset_or_subset hU' hD' hdisj' hmiss with hsub | hsub
  · exfalso
    set y := min Y₁ Y₂
    have h1 := hY₁ y (min_le_left _ _)
    have h2 := hY₂ y (min_le_right _ _)
    exact Set.disjoint_left.1 hdisj' (hsub h1) h2
  · exact hsub

/-- **Nesting of upper sides.** -/
theorem Above.up_subset (hf : ProperLine f) (hg : ProperLine g) (h : Above f g) :
    upSet g ⊆ upSet f := by
  obtain ⟨-, -, -, hcov, -⟩ := hf.sides
  intro z hz
  have hdown := Above.down_subset hf hg h
  have hzf : z ∉ range f := fun hzf =>
    Set.disjoint_left.1 hg.disjoint_closure_down hz
      (closure_mono hdown (hf.subset_closure_sides hzf).2)
  have hzd : z ∉ downSet f := fun hzd => by
    obtain ⟨-, -, hdisj', -⟩ := hg.sides
    exact Set.disjoint_left.1 hdisj' hz (hdown hzd)
  have : z ∈ upSet f ∪ downSet f := by rw [hcov]; exact hzf
  exact this.resolve_right hzd

/-- The dual comparison: if `g` is weakly above `f`, then `f` is weakly below `g`. -/
theorem Above.dual (hf : ProperLine f) (hg : ProperLine g) (h : Above f g) :
    range f ⊆ closure (downSet g) := fun _ hz =>
  closure_mono (Above.down_subset hf hg h) (hf.subset_closure_sides hz).2

theorem Above.trans (hf : ProperLine f) (hg : ProperLine g) (h₁ : Above f g) (h₂ : Above g k) :
    Above f k :=
  Set.Subset.trans h₂ (closure_mono (Above.up_subset hf hg h₁))

theorem Above.range_eq (hf : ProperLine f) (hg : ProperLine g) (h₁ : Above f g)
    (h₂ : Above g f) : range f = range g := by
  apply subset_antisymm
  · rw [← hg.closure_up_inter]
    exact fun z hz => ⟨h₂ hz, Above.dual hf hg h₁ hz⟩
  · rw [← hf.closure_up_inter]
    exact fun z hz => ⟨h₁ hz, Above.dual hg hf h₂ hz⟩

theorem Lt.irrefl (f : ℝ → ℂ) : ¬ Lt f f := fun h => h.2 rfl

theorem Lt.asymm (hf : ProperLine f) (hg : ProperLine g) (h₁ : Lt f g) : ¬ Lt g f :=
  fun h₂ => h₁.2 (Above.range_eq hf hg h₁.1 h₂.1)

theorem Lt.trans (hf : ProperLine f) (hg : ProperLine g) (h₁ : Lt f g)
    (h₂ : Lt g k) : Lt f k := by
  refine ⟨Above.trans hf hg h₁.1 h₂.1, fun heq => ?_⟩
  have hgf : Above g f := by
    unfold Above
    rw [heq]
    exact h₂.1
  exact h₁.2 (Above.range_eq hf hg h₁.1 hgf)

/-- Two comparisons give betweenness. -/
theorem between_of_above (hg : ProperLine g) (hk : ProperLine k) (h₁ : Above f g)
    (h₂ : Above g k) : range g ⊆ closure (upSet f) ∩ closure (downSet k) :=
  fun _ hz => ⟨h₁ hz, Above.dual hg hk h₂ hz⟩

end IGBlueprint.Lib.N29_1
