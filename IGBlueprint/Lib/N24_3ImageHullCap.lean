import IGBlueprint.Lib.N24_3ActualIncrement
import IGBlueprint.Lib.N24_3ShrinkHull

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- A shrinking source hull cap has a shrinking target cap under
the actual fixed-time chart transition, which is continuous
at the driving access. No uniform boundary convergence in time
of the original hull charts is needed here. -/
theorem image_cap_shrinks {A : ℂ→ℂ} {p : ℂ}
    (hA : ContinuousWithinAt A D p) {K : ℕ→ Set ℂ}
    (hKD : ∀ n,K n⊆D)
    (hsmall : ∀ δ>0,∀ᶠ n in atTop,K n⊆ball p δ) :
    ∀ ε>0,∀ᶠ n in atTop,A '' K n⊆ball (A p) ε := by
  intro ε hε
  obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (hA.tendsto.eventually (ball_mem_nhds (A p) hε))
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhds_iff.1 hU
  filter_upwards [hsmall δ hδ] with n hn z hz
  obtain ⟨w,hw,rfl⟩ := hz
  exact hsub ⟨hδU (hn hw),hKD n hw⟩

/-- Every fixed free circle point admits a fixed doubled ball whose
interior part is eventually in the actual surviving domain. -/
theorem shrinking_hull_free_ball {p : ℂ} {A : ℕ→ Set ℂ}
    (hsmall : ∀ δ>0,∀ᶠ n in atTop,D\A n⊆ball p δ)
    {q : ℂ} (hqp : q≠p) :
    ∃ r>0,r<1 ∧ ∀ᶠ n in atTop,D∩ball q (2*r)⊆A n := by
  let r := min (dist q p/4) (1/2)
  have hr : 0< r := lt_min (div_pos (dist_pos.mpr hqp) (by norm_num)) (by norm_num)
  have hr1 : r<1 := (min_le_right _ _).trans_lt (by norm_num)
  have hrd : 4*r≤ dist q p := by dsimp [r];linarith [min_le_left (dist q p/4) (1/2)]
  refine ⟨r,hr,hr1,?_⟩
  filter_upwards [hsmall r hr] with n hn z hz
  by_contra h
  have hnz := mem_ball.1 (hn ⟨hz.1,h⟩)
  have hzq := mem_ball.1 hz.2
  have hh := dist_triangle q z p
  rw [dist_comm q z] at hh
  linarith

end IGBlueprint.Lib.N24_3
