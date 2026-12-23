import IGBlueprint.Lib.N29_5FinExp
import IGBlueprint.Lib.N48_4FinFrn

/-!
# Node 40.4: a gap between two lines projects onto a component

`gap_comp`: the exponential of a component of the gap between two proper lines is a component of the plane without the origin and the
images of the lines.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

variable {f g : ℝ → ℂ} {U : Set ℂ}

/-- The complement of the two projected lines. -/
def offTwo (f g : ℝ → ℂ) : Set ℂ := (insert 0 (Complex.exp '' (range f ∪ range g)))ᶜ

/-- A connected set off the lines which meets the gap lies in the gap. -/
theorem stay_gap (hf : ProperLine f) (hg : ProperLine g) {V : Set ℂ} (hV : IsPreconnected V) (h1 : Disjoint V (range f)) (h2 : Disjoint V (range g))
    {z : ℂ} (hz : z ∈ V) (hG : z ∈ Gap f g) : V ⊆ Gap f g := by
  obtain ⟨a1, a2, a3, a4, -⟩ := hf.sides'
  obtain ⟨b1, b2, b3, b4, -⟩ := hg.sides'
  have c1 : V ⊆ upSet f ∪ downSet f := fun x hx => by rw [a4]; exact disjoint_left.1 h1 hx
  have c2 : V ⊆ downSet g ∪ upSet g := fun x hx => by rw [union_comm, b4]; exact disjoint_left.1 h2 hx
  exact fun x hx => ⟨hV.subset_left_of_subset_union a1 a2 a3 c1 ⟨z, hz, hG.1⟩ hx,
    hV.subset_left_of_subset_union b2 b1 b3.symm c2 ⟨z, hz, hG.2⟩ hx⟩

theorem gap_comp (hf : ProperLine f) (hg : ProperLine g) (hU : IsComp (Gap f g) U) (hS : IsOpen (offTwo f g))
    (hW : ∀ t, Complex.exp (f t) ∉ Complex.exp '' U ∧ Complex.exp (g t) ∉ Complex.exp '' U) :
    IsComp (offTwo f g) (Complex.exp '' U) := by
  obtain ⟨z₀, hz₀, rfl⟩ := hU
  set U := connectedComponentIn (Gap f g) z₀ with hU
  have hO : IsOpen (Gap f g) := isOpen_Gap hf hg
  have hUo : IsOpen U := hO.connectedComponentIn
  have hUG : U ⊆ Gap f g := connectedComponentIn_subset _ _
  refine N48_4Fin.isComp_of (Complex.isOpenMap_exp _ hUo) ((isConnected_connectedComponentIn_iff.2 hz₀).image _ Complex.continuous_exp.continuousOn)
    ?_ ?_
  · rintro w hw (h | ⟨_, ⟨t, rfl⟩ | ⟨t, rfl⟩, h⟩)
    · obtain ⟨z, -, e⟩ := hw; exact Complex.exp_ne_zero z (e.trans h)
    · exact (hW t).1 (h ▸ hw)
    · exact (hW t).2 (h ▸ hw)
  · refine disjoint_left.2 fun w hw hwS => ?_
    rw [(Complex.isOpenMap_exp _ hUo).frontier_eq] at hw
    have hw0 : w ≠ 0 := fun h => hwS (Or.inl h)
    obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 hS w hwS
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    set ρ := min r (‖w‖ / 4) with hρ
    have hρ0 : 0 < ρ := lt_min hr (by positivity)
    obtain ⟨_, hy, z', hz', rfl⟩ := mem_closure_iff.1 hw.1 _ isOpen_ball (mem_ball_self hρ0 : w ∈ ball w ρ)
    set y := Complex.exp z' with hyd
    have hy0 : y ≠ 0 := Complex.exp_ne_zero _
    set L : ℂ → ℂ := fun x => z' + Complex.log (x / y) with hL
    have hslit : ∀ x ∈ ball w ρ, x / y ∈ Complex.slitPlane := by
      intro x hx
      have a1 : dist x w < ‖w‖ / 4 := (mem_ball.1 hx).trans_le (min_le_right _ _)
      have a2 : dist y w < ‖w‖ / 4 := (mem_ball.1 hy).trans_le (min_le_right _ _)
      have a3 : ‖x - y‖ < ‖y‖ := by
        have b1 : dist x y ≤ dist x w + dist w y := dist_triangle _ _ _
        have b2 : ‖w‖ ≤ ‖y‖ + dist w y := by
          have := norm_add_le y (w - y); rw [dist_eq_norm]; simpa using this
        rw [dist_comm w y] at b1 b2
        rw [← dist_eq_norm]; linarith
      refine Complex.mem_slitPlane_of_norm_lt_one (z := x / y - 1) ?_ |> fun h => by simpa using h
      rw [show x / y - 1 = (x - y) / y by field_simp, norm_div, div_lt_one (norm_pos_iff.2 hy0)]
      exact a3
    have hE : ∀ x ∈ ball w ρ, Complex.exp (L x) = x := fun x hx => by
      have h0 : x / y ≠ 0 := Complex.slitPlane_ne_zero (hslit x hx)
      rw [hL]; simp only
      rw [Complex.exp_add, Complex.exp_log h0, ← hyd]; field_simp
    have hLc : ContinuousOn L (ball w ρ) := continuousOn_const.add
      ((continuousOn_id.div_const y).clog hslit)
    have hV : IsPreconnected (L '' ball w ρ) := (convex_ball w ρ).isPreconnected.image _ hLc
    have hoff' : ∀ x ∈ ball w ρ, L x ∉ range f ∧ L x ∉ range g := fun x hx => by
      have := hrS (ball_subset_ball (min_le_left _ _) hx)
      exact ⟨fun h => this (Or.inr ⟨L x, Or.inl h, hE x hx⟩), fun h => this (Or.inr ⟨L x, Or.inr h, hE x hx⟩)⟩
    have hLy : L y = z' := by simp [hL, div_self hy0]
    have hyb : y ∈ ball w ρ := hy
    have h3 := stay_gap hf hg hV (disjoint_left.2 (by rintro _ ⟨x, hx, rfl⟩; exact (hoff' x hx).1))
      (disjoint_left.2 (by rintro _ ⟨x, hx, rfl⟩; exact (hoff' x hx).2)) (z := z') ⟨y, hyb, hLy⟩ (hUG hz')
    have h4 := hV.subset_connectedComponentIn (x := z') ⟨y, hyb, hLy⟩ h3
    rw [← connectedComponentIn_eq hz'] at h4
    exact hw.2 ⟨L w, h4 ⟨w, mem_ball_self hρ0, rfl⟩, hE w (mem_ball_self hρ0)⟩

end IGBlueprint.Lib.N40_4Fin
