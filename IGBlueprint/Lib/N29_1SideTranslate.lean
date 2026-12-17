import IGBlueprint.Lib.N29_1W

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N29_1

private theorem shifted_anchors {f : ℝ → ℂ} (hf : ProperLine f) (w : ℂ) :
    (∀ᶠ y : ℝ in atTop, w + (y : ℂ) * Complex.I ∈ upSet f) ∧
    (∀ᶠ y : ℝ in atBot, w + (y : ℂ) * Complex.I ∈ downSet f) := by
  obtain ⟨H, hH⟩ := hf.exists_im_bound w.re w.re
  constructor
  · filter_upwards [eventually_ge_atTop (H - w.im)] with y hy
    apply hf.mem_upSet_of_ray
    intro t ht
    rintro ⟨s, hs⟩
    have hr : (f s).re = w.re := by rw [hs]; simp
    have hi : (f s).im = w.im + y + t := by rw [hs]; simp
    have hbound := hH s (by rw [hr]; exact ⟨le_rfl, le_rfl⟩)
    linarith [le_abs_self (f s).im]
  · filter_upwards [eventually_le_atBot (-H - w.im)] with y hy
    apply hf.mem_downSet_of_ray
    intro t ht
    rintro ⟨s, hs⟩
    have hr : (f s).re = w.re := by rw [hs]; simp
    have hi : (f s).im = w.im + y - t := by rw [hs]; simp
    have hbound := hH s (by rw [hr]; exact ⟨le_rfl, le_rfl⟩)
    linarith [neg_le_abs (f s).im]

/-- Translating a proper line transports its upper and lower sides by the same translation. -/
theorem sides_translate {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) {w : ℂ}
    (hrange : range g = (fun z => z + w) '' range f) (z : ℂ) :
    (z + w ∈ upSet g ↔ z ∈ upSet f) ∧ (z + w ∈ downSet g ↔ z ∈ downSet f) := by
  obtain ⟨hu, hd, hdis, hcov, huc, hdc, ⟨Y₁, hY₁⟩, ⟨Y₂, hY₂⟩⟩ := hf.sides
  obtain ⟨hu', hd', hdis', hcov', -, -, -, -⟩ := hg.sides
  have hcompl {s : Set ℂ} (hs : s ⊆ (range f)ᶜ) :
      (fun x => x + w) '' s ⊆ upSet g ∪ downSet g := by
    rw [hcov', hrange]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact hs hx (add_right_cancel he ▸ hy)
  have hsubU : upSet f ⊆ (range f)ᶜ := hcov ▸ subset_union_left
  have hsubD : downSet f ⊆ (range f)ᶜ := hcov ▸ subset_union_right
  have htransU : (fun x => x + w) '' upSet f ⊆ upSet g := by
    rcases (huc.image _ (continuous_id.add continuous_const).continuousOn).subset_or_subset
      hu' hd' hdis' (hcompl hsubU) with h | h
    · exact h
    · obtain ⟨y, hy, hy'⟩ := ((shifted_anchors hg w).1.and (eventually_ge_atTop Y₁)).exists
      have hpt := h (mem_image_of_mem (fun x : ℂ => x + w) (hY₁ y hy'))
      exact False.elim (Set.disjoint_left.1 hdis' (by simpa only [add_comm] using hy) hpt)
  have htransD : (fun x => x + w) '' downSet f ⊆ downSet g := by
    rcases (hdc.image _ (continuous_id.add continuous_const).continuousOn).subset_or_subset
      hu' hd' hdis' (hcompl hsubD) with h | h
    · obtain ⟨y, hy, hy'⟩ := ((shifted_anchors hg w).2.and (eventually_le_atBot Y₂)).exists
      have hpt := h (mem_image_of_mem (fun x : ℂ => x + w) (hY₂ y hy'))
      exact False.elim (Set.disjoint_left.1 hdis' hpt (by simpa only [add_comm] using hy))
    · exact h
  have hnot (h : z + w ∈ upSet g ∪ downSet g) : z ∈ upSet f ∪ downSet f := by
    rw [hcov', hrange] at h
    rw [hcov]
    exact fun hz => h (mem_image_of_mem (fun x : ℂ => x + w) hz)
  refine ⟨⟨fun hz => ?_, fun hz => htransU ⟨z, hz, rfl⟩⟩, ⟨fun hz => ?_, fun hz => htransD ⟨z, hz, rfl⟩⟩⟩
  · exact (hnot (Or.inl hz)).resolve_right fun hd => Set.disjoint_left.1 hdis' hz (htransD ⟨z, hd, rfl⟩)
  · exact (hnot (Or.inr hz)).resolve_left fun hu => Set.disjoint_left.1 hdis' (htransU ⟨z, hu, rfl⟩) hz

end IGBlueprint.Lib.N29_1
