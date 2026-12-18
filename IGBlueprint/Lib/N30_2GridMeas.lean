import IGBlueprint.Lib.N30_2GridCoding

/-! Measurability of the actual frozen relative-grid windows, including
all unbounded-wall alternatives. A square intersecting an open test
region must be selected: its strict interior also meets that region
and no other square contains the strict point. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open IGBlueprint

namespace IGBlueprint.Lib.N30_2GridMeas

/-- Every point of the plane lies in a square of the given mesh. -/
theorem exists_gridSquare (n : ℕ) (z : ℂ) : ∃ i j : ℤ, z ∈ gridSquare n i j := by
  refine ⟨⌊z.re*2^n⌋,⌊z.im*2^n⌋,?_⟩
  exact ⟨⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩,⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩⟩

/-- The strict rectangle of a grid square is dense in that square. -/
theorem gridSquare_subset_closure_strict (n : ℕ) (i j : ℤ) :
    gridSquare n i j ⊆ closure {z : ℂ | (i:ℝ) < z.re*2^n ∧ z.re*2^n < (i:ℝ)+1 ∧
      (j:ℝ) < z.im*2^n ∧ z.im*2^n < (j:ℝ)+1} := by
  let d := (2:ℝ)^n
  have hd : 0 < d := by positivity
  let F (p : ℝ × ℝ) : ℂ := ⟨p.1/d,p.2/d⟩
  have hF : Continuous F := by
    have he : F = fun p : ℝ × ℝ => ((p.1/d : ℝ) : ℂ) + ((p.2/d : ℝ) : ℂ)*Complex.I := by
      funext p
      apply Complex.ext <;> simp [F,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    rw [he]
    fun_prop
  intro z hz
  let p := (z.re*d,z.im*d)
  have hp : p ∈ closure (Ioo (i:ℝ) ((i:ℝ)+1) ×ˢ Ioo (j:ℝ) ((j:ℝ)+1)) := by
    rw [closure_prod_eq,closure_Ioo (by linarith : (i:ℝ) ≠ (i:ℝ)+1),closure_Ioo (by linarith : (j:ℝ) ≠ (j:ℝ)+1)]
    exact hz
  have hmap : MapsTo F (Ioo (i:ℝ) ((i:ℝ)+1) ×ˢ Ioo (j:ℝ) ((j:ℝ)+1))
      {z : ℂ | (i:ℝ) < z.re*2^n ∧ z.re*2^n < (i:ℝ)+1 ∧ (j:ℝ) < z.im*2^n ∧ z.im*2^n < (j:ℝ)+1} := by
    intro a ha
    change (i:ℝ) < a.1/d*d ∧ a.1/d*d < (i:ℝ)+1 ∧ (j:ℝ) < a.2/d*d ∧ a.2/d*d < (j:ℝ)+1
    rw [div_mul_cancel₀ _ (ne_of_gt hd),div_mul_cancel₀ _ (ne_of_gt hd)]
    exact ⟨ha.1.1,ha.1.2,ha.2.1,ha.2.2⟩
  have he : F p = z := by
    apply Complex.ext <;> change _ * d / d = _ <;> exact mul_div_cancel_right₀ _ (ne_of_gt hd)
  rw [← he]
  exact map_mem_closure hF hp hmap

/-- A strict interior point is contained in no other grid square. -/
theorem gridSquare_unique_of_strict {n : ℕ} {i j k l : ℤ} {z : ℂ}
    (hi₁ : (i:ℝ) < z.re*2^n) (hi₂ : z.re*2^n < (i:ℝ)+1)
    (hj₁ : (j:ℝ) < z.im*2^n) (hj₂ : z.im*2^n < (j:ℝ)+1)
    (hz : z ∈ gridSquare n k l) : k=i ∧ l=j := by
  obtain ⟨⟨hk₁,hk₂⟩,⟨hl₁,hl₂⟩⟩ := hz
  have hki : (k:ℝ) < (i:ℝ)+1 := hk₁.trans_lt hi₂
  have hik : (i:ℝ) < (k:ℝ)+1 := hi₁.trans_le hk₂
  have hlj : (l:ℝ) < (j:ℝ)+1 := hl₁.trans_lt hj₂
  have hjl : (j:ℝ) < (l:ℝ)+1 := hj₁.trans_le hl₂
  norm_cast at hki hik hlj hjl
  omega

/-- The grid-window map is measurable in the actual complement
window observation. -/
theorem measurable_grid (U : Window) (n : ℕ) : Measurable fun A : Window => grid U (points U \ points A) n := by
  classical
  refine measurable_generateFrom ?_
  rintro _ ⟨O,hO,rfl⟩
  let S (i j : ℤ) : Set Window := {A : Window |
      (∃ w ∈ gridSquare n i j, ∃ u ∈ points U \ points A, max |w.re-u.re| |w.im-u.im| ≤ 2/(2:ℝ)^n) ∨
      (¬ Bornology.IsBounded (points U \ points A) ∧ ∀ w ∈ gridSquare n i j, (2:ℝ)^n ≤ max |w.re| |w.im|)}
  have hS (i j : ℤ) : MeasurableSet (S i j) := N30_2GridCoding.measurableSet_grid_selected U n i j
  have he : {A : Window | O ⊆ points (grid U (points U \ points A) n)} =
      if O ⊆ points U then ⋂ i : ℤ, ⋂ j : ℤ, if (gridSquare n i j ∩ O).Nonempty then S i j else Set.univ else ∅ := by
    ext A
    simp only [mem_setOf_eq]
    by_cases hOU : O ⊆ points U
    · rw [if_pos hOU]
      simp only [mem_iInter]
      constructor
      · intro h i j
        by_cases hs : (gridSquare n i j ∩ O).Nonempty
        · rw [if_pos hs]
          obtain ⟨z,hz,hzO⟩ := hs
          have hzcl := gridSquare_subset_closure_strict n i j hz
          obtain ⟨w,hwO,hw⟩ := mem_closure_iff.1 hzcl O hO hzO
          have hg := interior_subset (h hwO)
          change w ∈ (U : Set ℂ) ∩ {z | ∃ k l : ℤ, z ∈ gridSquare n k l ∧ A ∈ S k l} at hg
          obtain ⟨_,k,l,hwkl,hsel⟩ := hg
          obtain ⟨rfl,rfl⟩ := gridSquare_unique_of_strict hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 hwkl
          exact hsel
        · rw [if_neg hs]; exact mem_univ _
      · intro h
        apply interior_maximal _ hO
        intro z hz
        obtain ⟨i,j,hzij⟩ := exists_gridSquare n z
        have hsel : A ∈ S i j := by
          have hi := h i j
          rwa [if_pos (show (gridSquare n i j ∩ O).Nonempty from ⟨z,hzij,hz⟩)] at hi
        exact ⟨hOU hz,i,j,hzij,hsel⟩
    · rw [if_neg hOU]
      refine ⟨fun h => (hOU (h.trans (interior_subset.trans inter_subset_left))).elim,fun h => h.elim⟩
  have hM : MeasurableSet {A : Window | O ⊆ points (grid U (points U \ points A) n)} := by
    rw [he]
    split_ifs
    · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => by
        split_ifs
        · exact hS i j
        · exact MeasurableSet.univ
    · exact MeasurableSet.empty
  have hEq : (fun A : Window => grid U (points U \ points A) n) ⁻¹' {V : Window | (O \ points V).Nonempty} =
      {A : Window | O ⊆ points (grid U (points U \ points A) n)}ᶜ := by
    ext A
    simp [Set.nonempty_iff_ne_empty,Set.diff_eq_empty]
  rw [hEq]
  exact hM.compl

end IGBlueprint.Lib.N30_2GridMeas
