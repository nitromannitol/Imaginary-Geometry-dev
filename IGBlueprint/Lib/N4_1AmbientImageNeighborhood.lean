import IGBlueprint.Lib.KoebeScaling
import IGBlueprint.Lib.N4_1Refl

/-! A reflected univalent neighborhood of the real driver contains
an upper image neighborhood of explicit radius. This gives uniform
separation for the remaining active points. -/
set_option autoImplicit false
noncomputable section
open Set Metric Complex
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N4_1

theorem ambient_image_halfball {f : ℂ → ℂ} {w : ℝ} {r a : ℝ}
    (hr : 0 < r) (ha : 0 < a)
    (hd : DifferentiableOn ℂ f (ball (w:ℂ) r))
    (hi : InjOn f (ball (w:ℂ) r))
    (hder : a ≤ ‖deriv f (w:ℂ)‖)
    (hH : MapsTo f (ball (w:ℂ) r ∩ H) H)
    (hconj : ∀ z ∈ ball (w:ℂ) r, f (conj z) = conj (f z)) :
    ball (f (w:ℂ)) (r*a/4) ∩ H ⊆ f '' (ball (w:ℂ) r ∩ H) := by
  intro y hy
  have hrad : r*a/4 ≤ r*‖deriv f (w:ℂ)‖/4 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hder hr.le) (by norm_num)
  obtain ⟨z,hz,rfl⟩ := KoebeScaling.ball_subset_image_quarter_disk hr hd hi (ball_subset_ball hrad hy.1)
  refine ⟨z,⟨hz,?_⟩,rfl⟩
  by_contra hn
  have hzn : z.im ≤ 0 := le_of_not_gt hn
  rcases hzn.eq_or_lt with he|he
  · have hc : conj z = z := by apply Complex.ext <;> simp [he]
    have h := hconj z hz
    rw [hc] at h
    have h' := congrArg Complex.im h
    simp only [conj_im] at h'
    have hpos : 0 < (f z).im := hy.2
    linarith
  · have hneg : conj z ∈ H := by change 0 < (conj z).im; rw [conj_im]; linarith
    have h := hH ⟨conj_mem_ball hz,hneg⟩
    rw [hconj z hz] at h
    change 0 < (conj (f z)).im at h
    rw [conj_im] at h
    have hpos : 0 < (f z).im := hy.2
    linarith

end IGBlueprint.Lib.N4_1
