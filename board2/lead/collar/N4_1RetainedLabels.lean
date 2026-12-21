import IGBlueprint.Lib.N10_1Word
import Mathlib.Data.Fin.Embedding

/-! The marks retained between two unmarked collar endpoints are
exact initial prefixes on the two banks. All omitted labels are
strictly farther out than the selected endpoints. -/
set_option autoImplicit false
noncomputable section
open Set
open InteractingSLE
namespace IGBlueprint.Lib.N4_1

theorem exists_retained_labels {w : Word} (hw : w.ordered) {l r : ℝ}
    (hl : l<0) (hr : 0<r) (hlm : l∉w.marks) (hrm : r∉w.marks) :
    ∃ (nL nR : ℕ) (hL : nL≤w.left.length) (hR : nR≤w.right.length),
      (∀ i : Fin nL, w.xL (Fin.castLE hL i)∈Ioo l r) ∧
      (∀ i : Fin nR, w.xR (Fin.castLE hR i)∈Ioo l r) ∧
      (∀ i, i∉range (Fin.castLEEmb hL) → w.xL i<l) ∧
      (∀ i, i∉range (Fin.castLEEmb hR) → r<w.xR i) := by
  have hlne (i : Fin w.left.length) : w.xL i ≠ l := by
    intro he
    apply hlm
    unfold Word.marks forceJumpSet
    exact Or.inr (Or.inl ⟨i,he⟩)
  have hrne (i : Fin w.right.length) : w.xR i ≠ r := by
    intro he
    apply hrm
    unfold Word.marks forceJumpSet
    exact Or.inr (Or.inr ⟨i,he⟩)
  obtain ⟨nL,hL,hLl,hLr⟩ := N10_1.exists_cut (fun i => -w.xL i)
    (fun i j h => neg_le_neg (hw.1 h)) (-l)
  obtain ⟨nR,hR,hRl,hRr⟩ := N10_1.exists_cut w.xR hw.2.2.1 r
  refine ⟨nL,nR,hL,hR,?_,?_,?_,?_⟩
  · intro i
    have h := neg_le_neg_iff.1 (hLl (Fin.castLE hL i) i.isLt)
    exact ⟨lt_of_le_of_ne h (Ne.symm (hlne _)),(hw.2.1 _).trans_lt hr⟩
  · intro i
    exact ⟨hl.trans_le (hw.2.2.2 _),lt_of_le_of_ne (hRl (Fin.castLE hR i) i.isLt) (hrne _)⟩
  · intro i hi
    have he : nL≤(i:ℕ) := by
      by_contra! hn
      apply hi
      exact ⟨⟨i,hn⟩,Fin.ext rfl⟩
    exact lt_of_le_of_ne (neg_le_neg_iff.1 (hLr i he)) (hlne i)
  · intro i hi
    have he : nR≤(i:ℕ) := by
      by_contra! hn
      apply hi
      exact ⟨⟨i,hn⟩,Fin.ext rfl⟩
    exact lt_of_le_of_ne (hRr i he) (Ne.symm (hrne i))

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.exists_retained_labels
