import IGBlueprint.Lib.N14_1Field
import IGBlueprint.Lib.N7_1Heights

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology

namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- The field law of a word whose heights differ by a constant is the actual
translated field law, even if the two words have different passive marks. -/
theorem field_shift_of_diffBy {k d : ℝ} {w v : Word} (h : DiffBy k d w v) :
    v.field k = (w.field k).map (fun T => shift T (-d)) := by
  let S := w.marks ∪ v.marks
  have hfin : S.Finite := (N7_1H.finite_marks w).union (N7_1H.finite_marks v)
  have hw := N37_3.mean_spec k w
  have hv := N37_3.mean_spec k v
  have h₁ : InteractingSLE.IsBoundedHarmonicExtension (v.heights k) S
      (fun z => w.mean k z-d) := by
    obtain ⟨hh,⟨C,hC⟩,hl⟩ := hw
    refine ⟨fun z hz => (hh z hz).sub (InnerProductSpace.harmonicAt_const _),
      ⟨C+|d|,fun z hz => (abs_sub _ _).trans (add_le_add (hC z hz) le_rfl)⟩,?_⟩
    intro x hx
    have hx' : x ∉ w.marks := fun hm => hx (Or.inl hm)
    have he := (hl x hx').sub_const d
    rwa [h x hx,add_sub_cancel_right] at he
  have h₂ : InteractingSLE.IsBoundedHarmonicExtension (v.heights k) S (v.mean k) :=
    ⟨hv.1,hv.2.1,fun x hx => hv.2.2 x (fun hm => hx (Or.inr hm))⟩
  have he := InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension hfin h₁ h₂
  unfold Word.field
  rw [←N14_1.gffLaw_sub_const (N37_3.locInt_mean k _) d]
  have e : ∀ φ : HTest, ∫ x, v.mean k x * φ x =
      ∫ x, (fun z => w.mean k z-d) x * φ x := fun φ => by
    congr 1
    funext x
    by_cases hx : x ∈ points hWin
    · rw [he hx]
    · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (φ.tsupport_subset hm)
      rw [hz,mul_zero,mul_zero]
  unfold gffLaw GFF
  simp_rw [e]

end IGBlueprint.Lib.N5_3
