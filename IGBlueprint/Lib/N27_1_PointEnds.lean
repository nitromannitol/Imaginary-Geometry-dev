import IGBlueprint.Lib.N27_1_FlipEnds

/-! Node 27.1, card 242: put the second endpoint on the prescribed side. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.SphereRiemann (HoloAt shiftH shiftH_pt)
open IGBlueprint.Lib.HydroBdry (mulH mulH_pt extended_comp isRegion_half' toPole_pt)
open IGBlueprint.Lib.SphereTopology (toPole)

theorem PointEnds {U : Set Sph} {F : SphereMap} (hf : Extended F half U)
    {x y : ℝ} (hxy : x ≠ y) (e : Side) :
    ∃ (G : SphereMap) (v : ℝ), Extended G half U ∧ v ∈ e.ray ∧
      G (realPt 0) = F (realPt x) ∧ G (realPt v) = F (realPt y) := by
  by_cases hm : y - x ∈ e.ray
  · have hS : shiftH (x:ℂ) '' half = half := by
      apply Subset.antisymm
      · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        have hz' : 0 < z.im := hz
        refine ⟨z + x, ?_, (shiftH_pt _ _).symm⟩
        show 0 < (z + (x:ℂ)).im
        rwa [Complex.add_im, Complex.ofReal_im, add_zero]
      · rintro _ ⟨w, hw, rfl⟩
        have hw' : 0 < w.im := hw
        refine ⟨pt (w - x), ⟨w - x, ?_, rfl⟩, by rw [shiftH_pt, sub_add_cancel]⟩
        show 0 < (w - (x:ℂ)).im
        rwa [Complex.sub_im, Complex.ofReal_im, sub_zero]
    have hG : Extended (F ∘ shiftH (x:ℂ)) half U := by
      refine extended_comp hf hS isRegion_half' (fun z _ => ⟨z + x, shiftH_pt _ _, ?_⟩)
      have he : (value ∘ shiftH (x:ℂ) ∘ pt) = fun w : ℂ => w + x := rfl
      unfold HoloAt
      rw [he]
      exact differentiableAt_id.add_const _
    refine ⟨F ∘ shiftH (x:ℂ), y - x, hG, hm, ?_, ?_⟩
    · show F (shiftH (x:ℂ) (pt ((0:ℝ):ℂ))) = F (pt (x:ℂ))
      rw [shiftH_pt, Complex.ofReal_zero, zero_add]
    · show F (shiftH (x:ℂ) (pt ((y-x:ℝ):ℂ))) = F (pt (y:ℂ))
      rw [shiftH_pt]
      congr 2
      push_cast
      ring
  · obtain ⟨G, v, hG, hv, h0, h1⟩ := FlipEnds hf hxy
    refine ⟨G, v, hG, ?_, h0, h1⟩
    have hyx : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
    have hm' : ¬ 0 < e.sign * (y - x) := hm
    have hs : e.sign = 1 ∨ e.sign = -1 := by cases e <;> simp [Side.sign]
    show 0 < e.sign * v
    rcases hs with hs | hs <;> rw [hs] at hm' ⊢
    · have h2 : y - x < 0 := lt_of_le_of_ne (by linarith) hyx
      have h3 : 0 < v := by
        by_contra h
        nlinarith [mul_nonneg_of_nonpos_of_nonpos h2.le (not_lt.1 h)]
      linarith
    · have h2 : 0 < y - x := lt_of_le_of_ne (by linarith) hyx.symm
      have h3 : v < 0 := by
        by_contra h
        nlinarith [mul_nonneg h2.le (not_lt.1 h)]
      linarith

end IGBlueprint.Lib.N27_1
