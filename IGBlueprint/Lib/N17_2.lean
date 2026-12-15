import IGBlueprint.Curves

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib

open IGBlueprint

/-- The spherical distance is nonnegative. -/
theorem sdist_nonneg (x y : Sph) : 0 ≤ sdist x y := by
  induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
    simp only [sdist, OnePoint.elim_infty, OnePoint.elim_some] <;>
    exact mul_nonneg (by norm_num) (Real.arcsin_nonneg.mpr (by positivity))

/-- A single increasing matching with uniform spherical error at most `ε`
bounds the matching cost by `ε`. -/
theorem matchCost_le (f g : RawCurve) (e : unitInterval ≃o unitInterval) (ε : ℝ)
    (h : ∀ u, sdist (f u) (g (e u)) ≤ ε) : matchCost f g ≤ ε := by
  have hle : sSup (range fun u => sdist (f u) (g (e u))) ≤ ε :=
    csSup_le ⟨_, 0, rfl⟩ (by rintro _ ⟨u, rfl⟩; exact h u)
  unfold matchCost
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨e, rfl⟩) hle
  rintro r ⟨e', rfl⟩
  exact Real.sSup_nonneg (by rintro _ ⟨u, rfl⟩; exact sdist_nonneg _ _)

/-- Points of `[0,1]` at mutual distance at least `δ > 0` form a finite set. -/
theorem finite_of_separated (S : Set ℝ) (δ : ℝ) (hδ : 0 < δ) (hS : S ⊆ Icc 0 1)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) : S.Finite := by
  refine Set.Finite.of_finite_image (f := fun x => ⌊x / δ⌋₊)
    ((Set.finite_Iic ⌊1 / δ⌋₊).subset ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact Nat.floor_mono (div_le_div_of_nonneg_right (hS hx).2 hδ.le)
  · intro x hx y hy hxy
    have hxy' : ⌊x / δ⌋₊ = ⌊y / δ⌋₊ := hxy
    by_contra hne
    have h1 := hsep x hx y hy hne
    have hx0 : 0 ≤ x / δ := div_nonneg (hS hx).1 hδ.le
    have hy0 : 0 ≤ y / δ := div_nonneg (hS hy).1 hδ.le
    have a1 := Nat.floor_le hx0
    have a2 := Nat.lt_floor_add_one (x / δ)
    have b1 := Nat.floor_le hy0
    have b2 := Nat.lt_floor_add_one (y / δ)
    rw [hxy'] at a1 a2
    have h2 : |x / δ - y / δ| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at h2
    linarith

end IGBlueprint.Lib
