import IGBlueprint.Lib.N59_2RealBoundary

set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N59_2

/-- Removing two finite real endpoints splits the spherical half-plane
boundary into the finite interval and the exterior arc through the pole. -/
theorem real_boundary_split {x : ℝ} (hx : x≠0) :
    (realPt '' Ioo (min 0 x) (max 0 x)) ∪
      insert pole (realPt '' (Iio (min 0 x)∪Ioi (max 0 x)))=
    (closure half\half)\{realPt 0,realPt x} := by
  have hpart : Ioo (min 0 x) (max 0 x)∪(Iio (min 0 x)∪Ioi (max 0 x))=({0,x}:Set ℝ)ᶜ := by
    ext y
    rcases lt_or_gt_of_ne hx with hn|hp
    · simp only [min_eq_right hn.le,max_eq_left hn.le,mem_union,mem_Ioo,mem_Iio,mem_Ioi,mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or]
      constructor
      · rintro (h|h|h) <;> constructor <;> first | linarith [h.1,h.2] | linarith
      · intro h
        rcases lt_or_gt_of_ne h.2 with h1|h1
        · exact Or.inr (Or.inl h1)
        · rcases lt_or_gt_of_ne h.1 with h2|h2
          · exact Or.inl ⟨h1,h2⟩
          · exact Or.inr (Or.inr h2)
    · simp only [min_eq_left hp.le,max_eq_right hp.le,mem_union,mem_Ioo,mem_Iio,mem_Ioi,mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or]
      constructor
      · rintro (h|h|h) <;> constructor <;> first | linarith [h.1,h.2] | linarith
      · intro h
        rcases lt_or_gt_of_ne h.1 with h1|h1
        · exact Or.inr (Or.inl h1)
        · rcases lt_or_gt_of_ne h.2 with h2|h2
          · exact Or.inl ⟨h1,h2⟩
          · exact Or.inr (Or.inr h2)
  have hi : Function.Injective realPt := fun x y h => Complex.ofReal_injective (OnePoint.coe_injective h)
  have him : realPt '' ({0,x}:Set ℝ)ᶜ=range realPt\{realPt 0,realPt x} := by
    rw [image_compl_eq_range_sdiff_image hi,image_insert_eq,image_singleton]
  rw [real_half_boundary,union_insert,←image_union,hpart,him]
  ext p
  simp only [mem_insert_iff,mem_sdiff,mem_singleton_iff,not_or]
  constructor
  · rintro (rfl|h)
    · exact ⟨Or.inl rfl,OnePoint.infty_ne_coe _,OnePoint.infty_ne_coe _⟩
    · exact ⟨Or.inr h.1,h.2⟩
  · rintro ⟨rfl|h,hp,hx⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h,hp,hx⟩

end IGBlueprint.Lib.N59_2
