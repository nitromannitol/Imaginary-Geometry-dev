import IGBlueprint.S25Germ
import Mathlib.Topology.MetricSpace.Thickening

/-! The exact frozen relative-grid germ neighborhoods eventually lie
inside every fixed open neighborhood of a compact wall. In particular,
the unbounded-wall escape clause is inactive on the compact records. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open IGBlueprint

namespace IGBlueprint.Lib.N30_2GridClearance

/-- Any two points of a grid square differ by at most the mesh in each
coordinate. -/
theorem gridSquare_coord_dist {n : ℕ} {i j : ℤ} {z w : ℂ}
    (hz : z ∈ gridSquare n i j) (hw : w ∈ gridSquare n i j) :
    |z.re-w.re| ≤ 1/(2:ℝ)^n ∧ |z.im-w.im| ≤ 1/(2:ℝ)^n := by
  have hpos : 0 < (2:ℝ)^n := by positivity
  simp only [gridSquare, mem_setOf_eq, mem_Icc, Int.cast_add, Int.cast_one] at hz hw
  rcases hz with ⟨⟨hzr₁,hzr₂⟩,⟨hzi₁,hzi₂⟩⟩
  rcases hw with ⟨⟨hwr₁,hwr₂⟩,⟨hwi₁,hwi₂⟩⟩
  constructor <;> rw [abs_le] <;> constructor
  · rw [show -(1/(2:ℝ)^n) = (-1)/(2:ℝ)^n by ring,div_le_iff₀ hpos]; nlinarith [hzr₁,hwr₂]
  · rw [le_div_iff₀ hpos]; nlinarith [hzr₂,hwr₁]
  · rw [show -(1/(2:ℝ)^n) = (-1)/(2:ℝ)^n by ring,div_le_iff₀ hpos]; nlinarith [hzi₁,hwi₂]
  · rw [le_div_iff₀ hpos]; nlinarith [hzi₂,hwi₁]

/-- Every point of the compact-wall grid is at distance at most six
meshes from some point of the wall itself. -/
theorem exists_wall_near_of_grid {U : Window} {K : Set ℂ} (hK : IsCompact K) {n : ℕ} {z : ℂ}
    (hz : z ∈ grid U K n) : ∃ u ∈ K, dist z u ≤ 6/(2:ℝ)^n := by
  have h := interior_subset hz
  change z ∈ (U : Set ℂ) ∩ {z | ∃ i j : ℤ, z ∈ gridSquare n i j ∧
    ((∃ w ∈ gridSquare n i j, ∃ u ∈ K, max |w.re-u.re| |w.im-u.im| ≤ 2/(2:ℝ)^n) ∨
    (¬ Bornology.IsBounded K ∧ ∀ w ∈ gridSquare n i j, (2:ℝ)^n ≤ max |w.re| |w.im|))} at h
  obtain ⟨_,i,j,hzi,hmem | hbad⟩ := h
  · obtain ⟨w,hw,u,hu,hwu⟩ := hmem
    obtain ⟨hre,him⟩ := gridSquare_coord_dist hzi hw
    have har := (max_le_iff.1 hwu).1
    have hai := (max_le_iff.1 hwu).2
    refine ⟨u,hu,?_⟩
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re,Complex.sub_im]
    have hr : |z.re-u.re| ≤ |z.re-w.re|+|w.re-u.re| := by
      rw [show z.re-u.re = (z.re-w.re)+(w.re-u.re) by ring]; apply abs_add_le
    have hi : |z.im-u.im| ≤ |z.im-w.im|+|w.im-u.im| := by
      rw [show z.im-u.im = (z.im-w.im)+(w.im-u.im) by ring]; apply abs_add_le
    calc
      |z.re-u.re|+|z.im-u.im| ≤ (1/(2:ℝ)^n+2/(2:ℝ)^n)+(1/(2:ℝ)^n+2/(2:ℝ)^n) :=
        add_le_add (hr.trans (add_le_add hre har)) (hi.trans (add_le_add him hai))
      _ = 6/(2:ℝ)^n := by ring
  · exact (hbad.1 hK.isBounded).elim

/-- Compact containment is eventually recognized by the exact relative
grid of the frozen germ. -/
theorem eventually_grid_subset {U : Window} {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∀ᶠ n : ℕ in atTop, (grid U K n : Set ℂ) ⊆ O := by
  obtain ⟨δ,hδ,hinc⟩ := hK.exists_thickening_subset_open hO hKO
  have ht : Tendsto (fun n : ℕ => 6/(2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,inv_pow, mul_zero] using
      (tendsto_const_nhds (x := (6:ℝ))).mul (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (by norm_num : (2:ℝ)⁻¹ < 1))
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn z hz
  obtain ⟨u,hu,hu'⟩ := exists_wall_near_of_grid hK hz
  exact hinc (mem_thickening_iff.2 ⟨u,hu,hu'.trans_lt hn⟩)

end IGBlueprint.Lib.N30_2GridClearance
