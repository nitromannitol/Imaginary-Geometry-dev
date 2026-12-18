import IGBlueprint.Lib.N29_1RationalTransfer
import IGBlueprint.Lib.N29_1SideTranslate

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_3
open IGBlueprint.Lib.N29_1

/-- Inclusion of the upper sides in a sufficiently far right half-plane.
The strict comparison is inclusion in only one of the two orders. -/
def tailUpperIncluded (f g : ℝ → ℂ) : Prop :=
  ∃ R : ℝ, ∀ z : ℂ, R < z.re → z ∈ upSet f → z ∈ upSet g

theorem tailUpperIncluded_refl (f : ℝ → ℂ) : tailUpperIncluded f f := ⟨0,fun _ _ h => h⟩

theorem tailUpperIncluded_trans {f g j : ℝ → ℂ} (hfg : tailUpperIncluded f g)
    (hgj : tailUpperIncluded g j) : tailUpperIncluded f j := by
  obtain ⟨R,hR⟩ := hfg
  obtain ⟨S,hS⟩ := hgj
  exact ⟨max R S,fun z hz h => hS z ((le_max_right _ _).trans_lt hz)
    (hR z ((le_max_left _ _).trans_lt hz) h)⟩

/-- If the second line stays weakly above the first, its upper side is
contained in the first upper side, with both low anchors in the lower side. -/
theorem upSet_subset_of_range_upper {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g)
    (h : range g ⊆ closure (upSet f)) : upSet g ⊆ upSet f := by
  obtain ⟨hfU,hfD,hfd,hfc,-,hfDc,-,⟨a,ha⟩⟩ := hf.sides
  obtain ⟨hgU,hgD,hgd,hgc,-,hgDc,-,⟨b,hb⟩⟩ := hg.sides
  have hD : downSet f ⊆ (range g)ᶜ := fun z hz hz' =>
    Set.disjoint_left.1 (hfd.closure_left hfD) (h hz') hz
  have hzD : (min a b : ℝ) * Complex.I ∈ downSet f := ha _ (min_le_left _ _)
  have hzD' : (min a b : ℝ) * Complex.I ∈ downSet g := hb _ (min_le_right _ _)
  have hsub : downSet f ⊆ downSet g := by
    have hpart := hfDc.subset_connectedComponentIn hzD hD
    rwa [cc_eq_of_split hgD hgU hgd.symm (by rw [union_comm]; exact hgc) hgDc hzD'] at hpart
  intro z hz
  have hzD0 : z ∉ downSet f := fun hzD => Set.disjoint_left.1 hgd hz (hsub hzD)
  have hzL : z ∉ range f := fun hzL => Set.disjoint_left.1 (hgd.symm.closure_left hgU)
    (closure_mono hsub (hf.subset_closure_sides hzL).2) hz
  have hmem : z ∈ upSet f ∪ downSet f := hfc ▸ (show z ∈ (range f)ᶜ from hzL)
  exact hmem.resolve_right hzD0

/-- The two upper sides are nested when the second line lies on one
of the first line's closed sides. -/
theorem tailUpperIncluded_total_of_oneSided {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g)
    (h : range g ⊆ closure (upSet f) ∨ range g ⊆ closure (downSet f)) :
    tailUpperIncluded f g ∨ tailUpperIncluded g f := by
  rcases h with h | h
  · exact Or.inr ⟨0,fun _ _ hz => upSet_subset_of_range_upper hf hg h hz⟩
  · obtain ⟨hfU,hfD,hfd,hfc,hfUc,-,⟨a,ha⟩,-⟩ := hf.sides
    obtain ⟨hgU,hgD,hgd,hgc,hgUc,-,⟨b,hb⟩,-⟩ := hg.sides
    have hU : upSet f ⊆ (range g)ᶜ := fun z hz hz' => Set.disjoint_left.1 (hfd.symm.closure_left hfU) (h hz') hz
    have hzU := ha (max a b) (le_max_left _ _)
    have hzU' := hb (max a b) (le_max_right _ _)
    have hsub := hfUc.subset_connectedComponentIn hzU hU
    rw [cc_eq_of_split hgU hgD hgd hgc hgUc hzU'] at hsub
    exact Or.inl ⟨0,fun _ _ hz => hsub hz⟩

/-- A common translation preserves the far-right comparison, in either
order, even when both original lines have no global height bound. -/
theorem tailUpperIncluded_translate_iff {f g F G : ℝ → ℂ}
    (hf : ProperLine f) (hg : ProperLine g) (hF : ProperLine F) (hG : ProperLine G)
    {w : ℂ} (hF' : range F = (fun z => z+w) '' range f)
    (hG' : range G = (fun z => z+w) '' range g) :
    tailUpperIncluded F G ↔ tailUpperIncluded f g := by
  constructor
  · rintro ⟨R,hR⟩
    refine ⟨R-w.re,fun z hz h => (sides_translate hg hG hG' z).1.1 ?_⟩
    apply hR (z+w)
    · rw [Complex.add_re]; linarith
    · exact (sides_translate hf hF hF' z).1.2 h
  · rintro ⟨R,hR⟩
    refine ⟨R+w.re,fun z hz h => ?_⟩
    have he : z-w+w = z := sub_add_cancel _ _
    have hf' := (sides_translate hf hF hF' (z-w)).1
    have hg' := (sides_translate hg hG hG' (z-w)).1
    rw [he] at hf' hg'
    apply hg'.2 (hR (z-w) ?_ (hf'.1 h))
    rw [Complex.sub_re]; linarith

/-- Countable rational-disk centers decide the far-right side inclusion.
If a putative counterexample lies on the second line itself, the open
upper side of the first line also meets the lower side of the second. -/
theorem tailUpperIncluded_iff_probes {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) :
    tailUpperIncluded f g ↔ ∃ n : ℕ, ∀ b : ℚ × ℚ × ℚ,
      (n : ℝ) < (IGBlueprint.Lib.N14_1.ctr b).re →
      ¬ (IGBlueprint.Lib.N14_1.ctr b ∈ upSet f ∧ IGBlueprint.Lib.N14_1.ctr b ∈ downSet g) := by
  obtain ⟨hfU,-,-,-,-,-,-,-⟩ := hf.sides
  obtain ⟨hgU,hgD,hgd,hgc,-,-,-,-⟩ := hg.sides
  constructor
  · rintro ⟨R,hR⟩
    obtain ⟨n,hn⟩ := exists_nat_ge R
    exact ⟨n,fun b hb h => Set.disjoint_left.1 hgd (hR _ (hn.trans_lt hb) h.1) h.2⟩
  · rintro ⟨n,hn⟩
    refine ⟨n,fun z hz h => ?_⟩
    by_contra hnot
    let O := upSet f ∩ {w : ℂ | (n : ℝ) < w.re}
    have hO : IsOpen O := hfU.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hzO : z ∈ O := ⟨h,hz⟩
    have hne : (O ∩ downSet g).Nonempty := by
      by_cases hzL : z ∈ range g
      · exact mem_closure_iff.1 (hg.subset_closure_sides hzL).2 O hO hzO
      · have hmem : z ∈ upSet g ∪ downSet g := hgc ▸ (show z ∈ (range g)ᶜ from hzL)
        exact ⟨z,hzO,hmem.resolve_left hnot⟩
    obtain ⟨x,hx⟩ := hne
    obtain ⟨b,hb,hcb,-⟩ := IGBlueprint.Lib.N14_1.exists_rat_ball (hO.inter hgD) hx
    obtain ⟨hzU,hzD⟩ := hcb (mem_closedBall_self hb.le)
    exact hn b hzU.2 ⟨hzU.1,hzD⟩

end IGBlueprint.Lib.N28_3
