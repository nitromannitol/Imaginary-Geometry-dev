import IGBlueprint.Lib.N4_6Component
import Mathlib.Analysis.Normed.Module.Convex

/-! Forward real intervals carry a single component of the relative open
domain, even when the available local collar widths have no global lower
bound. Compact subintervals admit uniform connected collars. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N4_6BankStrip

open QuantumZipper (H)

/-- Half-balls on an open interval of a boundary bank all belong to the one
component selected by any one of its collars. -/
theorem collars_same_component {U : Set ℂ} {l r x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l r)
    (hcollar : ∀ x ∈ Ioo l r, ∃ ε > 0, ball (x : ℂ) ε ∩ H ⊆ U)
    {a : ℂ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (h₀ : ball (x₀ : ℂ) ε₀ ∩ H ⊆ connectedComponentIn U a) :
    ∀ x ∈ Ioo l r, ∃ ε > 0, ball (x : ℂ) ε ∩ H ⊆ connectedComponentIn U a := by
  intro x hx
  let S : Set ℂ := Complex.ofReal '' Icc (min x₀ x) (max x₀ x)
  let O := interior (U ∪ {z : ℂ | z.im ≤ 0})
  have hS : IsCompact S := isCompact_Icc.image continuous_ofReal
  have hSc : Convex ℝ S := (convex_Icc _ _).linear_image Complex.ofRealCLM.toLinearMap
  have hxS : (x : ℂ) ∈ S := ⟨x,⟨min_le_right _ _,le_max_right _ _⟩,rfl⟩
  have hx₀S : (x₀ : ℂ) ∈ S := ⟨x₀,⟨min_le_left _ _,le_max_left _ _⟩,rfl⟩
  have hSO : S ⊆ O := by
    rintro _ ⟨y,hy,rfl⟩
    have hy' : y ∈ Ioo l r := ⟨(lt_min hx₀.1 hx.1).trans_le hy.1,
      hy.2.trans_lt (max_lt hx₀.2 hx.2)⟩
    obtain ⟨ε,hε,hball⟩ := hcollar y hy'
    apply mem_interior_iff_mem_nhds.2
    refine Filter.mem_of_superset (ball_mem_nhds (y : ℂ) hε) fun z hz => ?_
    rcases le_or_gt z.im 0 with hz0 | hz0
    · exact Or.inr hz0
    · exact Or.inl (hball ⟨hz,hz0⟩)
  obtain ⟨δ,hδ,hδO⟩ := hS.exists_thickening_subset_open isOpen_interior hSO
  let D := thickening δ S ∩ H
  have hDc : Convex ℝ D := (hSc.thickening δ).inter (convex_halfSpace_im_gt 0)
  have hDU : D ⊆ U := by
    intro z hz
    rcases interior_subset (hδO hz.1) with h | h
    · exact h
    · exact (not_le_of_gt (show 0 < z.im from hz.2) (show z.im ≤ 0 from h)).elim
  have hsub (y : ℂ) (hy : y ∈ S) : ball y δ ∩ H ⊆ D := fun z hz =>
    ⟨mem_thickening_iff.2 ⟨y,hy,hz.1⟩,hz.2⟩
  let d := min δ ε₀ / 2
  have hd : 0 < d := div_pos (lt_min hδ hε₀) (by norm_num)
  have hdδ : d < δ := by dsimp [d]; linarith [min_le_left δ ε₀]
  have hdε : d < ε₀ := by dsimp [d]; linarith [min_le_right δ ε₀]
  let z := (x₀ : ℂ) + (d : ℂ)*I
  have hzH : z ∈ H := by change 0 < z.im; simpa [z] using hd
  have hdist : dist z (x₀ : ℂ) = d := by
    rw [Complex.dist_eq]
    change ‖(x₀ : ℂ)+(d : ℂ)*I-(x₀ : ℂ)‖ = d
    rw [add_sub_cancel_left,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hd]
  have hzD := hsub _ hx₀S ⟨by rwa [mem_ball,hdist],hzH⟩
  have hzC := h₀ ⟨by rwa [mem_ball,hdist],hzH⟩
  have hDC : D ⊆ connectedComponentIn U a := by
    rw [connectedComponentIn_eq hzC]
    exact hDc.isPreconnected.subset_connectedComponentIn hzD hDU
  exact ⟨δ,hδ,(hsub _ hxS).trans hDC⟩

end IGBlueprint.Lib.N4_6BankStrip
