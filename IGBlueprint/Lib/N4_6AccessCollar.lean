import IGBlueprint.Lib.N4_6ComponentAccess

/-! Once a continuous access enters a specified receiving component, every
real landpoint with an ambient upper collar has that same component's collar. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N4_6AccessCollar

open IGBlueprint.Lib.N4_6ComponentAccess
open QuantumZipper (H Hbar)

/-- The forward physical collar is in the component of the chosen access. -/
theorem collar_of_access {U : Set ℂ} (hUH : U ⊆ H) {a : ℂ}
    {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn F (ball (0 : ℂ) r ∩ Hbar))
    (hm : MapsTo F (ball (0 : ℂ) r ∩ H) (connectedComponentIn U a))
    {p y : ℝ} (hp : (p : ℂ) ∈ ball (0 : ℂ) r) (he : F p = y)
    {ε : ℝ} (hε : 0 < ε) (hcol : ball (y : ℂ) ε ∩ H ⊆ U) :
    ball (y : ℂ) ε ∩ H ⊆ connectedComponentIn U a := by
  let q := (y : ℂ) + ((ε/2 : ℝ) : ℂ)*I
  have hq : q ∈ ball (y : ℂ) ε ∩ H := by
    refine ⟨?_,?_⟩
    · change dist ((y : ℂ)+((ε/2 : ℝ) : ℂ)*I) (y : ℂ) < ε
      rw [Complex.dist_eq,add_sub_cancel_left,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
      linarith
    · change 0 < q.im; simp [q,show 0 < ε/2 by linarith]
  have hF := image_component_of_boundary_contact hUH hr hc
    (hm.mono subset_rfl (connectedComponentIn_subset _ _)) hp he hε hcol hq
  let z := ((r/2 : ℝ) : ℂ)*I
  have hz : z ∈ ball (0 : ℂ) r ∩ H := by
    refine ⟨?_,?_⟩
    · rw [mem_ball_zero_iff,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]; linarith
    · change 0 < z.im; simp [z,show 0 < r/2 by linarith]
  have heq : connectedComponentIn U q = connectedComponentIn U a :=
    (connectedComponentIn_eq (hF ⟨z,hz,rfl⟩)).trans (connectedComponentIn_eq (hm hz)).symm
  rw [← heq]
  exact ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.subset_connectedComponentIn hq hcol

end IGBlueprint.Lib.N4_6AccessCollar
