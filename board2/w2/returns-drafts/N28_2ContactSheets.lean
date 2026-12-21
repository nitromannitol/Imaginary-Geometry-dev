import IGBlueprint.Lib.N28_2TranslatedSheets

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Two helper seeds use independently translated argument cuts,
with the two actual marked lift values retained at the contact. -/
def translatedSheet (z : ℂ) (b : Fin 2) (j : ℤ) : Sheet :=
  ⟨z,fun w => N29_1.sheetLog b j (w-z)⟩

theorem translatedSheet_over {W : Window} {z : ℂ} {b : Fin 2} {j : ℤ}
    (hW : MapsTo (fun w : ℂ => w-z) (points W) (points (N29_1.sheetWin b))) :
    (translatedSheet z b j).«over» W := by
  have hS := N29_1.sheetAt_over b j
  refine ⟨hS.1.comp (differentiable_id.sub_const z).differentiableOn hW,?_⟩
  intro w hw
  simpa [translatedSheet,N29_1.sheetAt] using hS.2 (w-z) (hW hw)

/-- At every two-helper contact the two actual log values occur
on one member of the rational dense-list disk family, simultaneously
inside any prescribed common field neighborhood. -/
theorem exists_contact_sheets {U : Window} {z : ℕ→ℂ} (hz : denseList U z)
    {w w₁ w₂ z₁ z₂ : ℂ} {A : Set ℂ} (hw : w∈points U) (hA : A∈𝓝 w)
    (h₁ : Complex.exp w₁=w-z₁) (h₂ : Complex.exp w₂=w-z₂) :
    ∃ i : ℕ,∃ r : ℚ,∃ b₁ b₂ : Fin 2,∃ j₁ j₂ : ℤ,
      let W := ballWin (z i) (r:ℝ)
      let L := translatedSheet z₁ b₁ j₁
      let J := translatedSheet z₂ b₂ j₂
      w∈points W ∧ 0<r ∧ closure (points W)⊆A ∧ insideCompactly W U ∧
      L.«over» W ∧ J.«over» W ∧ L.log w=w₁ ∧ J.log w=w₂ := by
  obtain ⟨b₁,j₁,hm₁,hlog₁⟩ := N29_1.exists_sheet (Complex.exp_ne_zero w₁)
  obtain ⟨b₂,j₂,hm₂,hlog₂⟩ := N29_1.exists_sheet (Complex.exp_ne_zero w₂)
  rw [h₁] at hm₁ hlog₁
  rw [h₂] at hm₂ hlog₂
  let B₁ := (fun q : ℂ => q-z₁) ⁻¹' points (N29_1.sheetWin b₁)
  let B₂ := (fun q : ℂ => q-z₂) ⁻¹' points (N29_1.sheetWin b₂)
  have hB₁ : B₁∈𝓝 w := ((N29_1.sheetWin b₁).isOpen.preimage (continuous_id.sub continuous_const)).mem_nhds hm₁
  have hB₂ : B₂∈𝓝 w := ((N29_1.sheetWin b₂).isOpen.preimage (continuous_id.sub continuous_const)).mem_nhds hm₂
  obtain ⟨i,r,hr,hmem,hsub⟩ := exists_buffered_list_disk hz hw (inter_mem (inter_mem hA hB₁) hB₂)
  let W := ballWin (z i) (r:ℝ)
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hW : points W=ball (z i) (r:ℝ) := N25_2.points_ballWin _ _
  have hcl : closure (points W)=closedBall (z i) (r:ℝ) := by rw [hW,closure_ball _ hr'.ne']
  have hclSub : closure (points W)⊆(A∩B₁)∩B₂ := hcl.symm ▸ hsub.trans inter_subset_left
  have hclU : closure (points W)⊆points U := hcl.symm ▸ hsub.trans inter_subset_right
  refine ⟨i,r,b₁,b₂,j₁,j₂,hW.symm ▸ hmem,hr,hclSub.trans (inter_subset_left.trans inter_subset_left),
    ⟨hcl.symm ▸ isCompact_closedBall _ _,hclU⟩,?_,?_,hlog₁,hlog₂⟩
  · exact translatedSheet_over (fun q hq => (hclSub (subset_closure hq)).1.2)
  · exact translatedSheet_over (fun q hq => (hclSub (subset_closure hq)).2)

end IGBlueprint.Lib.N28_2
