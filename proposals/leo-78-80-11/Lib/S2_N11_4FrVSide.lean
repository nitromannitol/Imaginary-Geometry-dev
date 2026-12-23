import IGBlueprint.Lib.S2_N11_4Orient
import IGBlueprint.Lib.S2_N11_4LineValues

/-!
# Node 11.4, the comparison of the reversed chord: a change of charts keeps the side

`keep_side` is `N11_4F.change_side` for a map of the half plane together with an open interval of the line; nothing is
asked at infinity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint
namespace Lib.N11_4FrV

theorem sign_ray {s : Side} {x y : ℝ} (hy : y ∈ s.ray) (h1 : 0 < y → 0 < x) (h2 : y < 0 → x < 0) : x ∈ s.ray := by
  cases s
  · have k : 0 < (-1 : ℝ) * y := hy
    show 0 < (-1 : ℝ) * x
    linarith [h2 (by linarith)]
  · have k : 0 < (1 : ℝ) * y := hy
    show 0 < (1 : ℝ) * x
    linarith [h1 (by linarith)]

/-- **A conformal map of the half plane which fixes `0` keeps the two sides of an interval about `0`.** -/
theorem keep_side {φ : SphereMap} {α β : ℝ} (hα : α < 0) (hβ : 0 < β)
    (hc : ContinuousOn φ (half ∪ realPt '' Ioo α β)) (hm : MapsTo φ half half)
    (hd : ∀ z, pt z ∈ half → DifferentiableAt ℂ (localCoord φ) z) (h0 : φ (pt 0) = pt 0)
    (hr : ∀ t ∈ Ioo α β, ∃ x : ℝ, φ (realPt t) = realPt x) (hi : InjOn φ (realPt '' Ioo α β))
    {s : Side} {y : ℝ} (hy : y ∈ s.ray) (hyI : y ∈ Ioo α β) : ∃ x ∈ s.ray, φ (realPt y) = realPt x := by
  set f : ℂ → ℂ := fun z => value (φ (pt z)) with hf
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hrf : ∀ t ∈ Ioo α β, φ (realPt t) = realPt (f t).re ∧ (f t).im = 0 := by
    intro t ht
    obtain ⟨x, hx⟩ := hr t ht
    have e : f t = (x : ℂ) := by
      show value (φ (realPt t)) = _
      rw [hx]; rfl
    rw [e, ofReal_re, ofReal_im]
    exact ⟨hx, rfl⟩
  have hhalf : ∀ {w : ℂ}, pt w ∈ half → 0 < w.im := by
    rintro w ⟨v, hv, e⟩
    exact OnePoint.coe_injective e ▸ hv
  have hval : ∀ {q : Sph}, q ≠ pole → pt (value q) = q := by
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact absurd rfl hq
    | coe z => rfl
  have hhp : ∀ {q : Sph}, q ∈ half → q ≠ pole := by
    rintro _ ⟨w, -, rfl⟩
    exact OnePoint.coe_ne_infty w
  -- the domain in coordinates
  set S : Set ℂ := {z : ℂ | 0 < z.im ∨ (z.im = 0 ∧ z.re ∈ Ioo α β)} with hS
  have hSm : MapsTo pt S (half ∪ realPt '' Ioo α β) := by
    rintro z (k | ⟨k, k'⟩)
    · exact Or.inl ⟨z, k, rfl⟩
    · exact Or.inr ⟨z.re, k', congrArg pt (Complex.ext rfl (by rw [ofReal_im, k]))⟩
  have hSv : ∀ z ∈ S, pt (f z) = φ (pt z) := by
    rintro z (k | ⟨k, k'⟩)
    · exact hval (hhp (hm ⟨z, k, rfl⟩))
    · refine hval ?_
      have e : pt z = realPt z.re := congrArg pt (Complex.ext rfl (by rw [ofReal_im, k]))
      rw [e, (hrf _ k').1]
      exact OnePoint.coe_ne_infty _
  have hfc : ContinuousOn f S := by
    intro z hz
    have h1 : ContinuousWithinAt (fun w => φ (pt w)) S z := (hc _ (hSm hz)).comp hpt.continuousWithinAt hSm
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuousWithinAt_iff.2 ?_
    refine h1.congr_of_eventuallyEq ?_ (hSv z hz)
    filter_upwards [self_mem_nhdsWithin] with w hw using hSv w hw
  set δ : ℝ := min (-α) β with hδd
  have hδ : 0 < δ := lt_min (by linarith) hβ
  have hδα : α ≤ -δ := by linarith [min_le_left (-α) β]
  have hδβ : δ ≤ β := min_le_right _ _
  have hball : ∀ z ∈ ball (0 : ℂ) δ, z.re ∈ Ioo α β := fun z hz => by
    have h1 := (abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)
    obtain ⟨h2, h3⟩ := abs_lt.1 h1
    exact ⟨by linarith, by linarith⟩
  have hinj : InjOn (fun t : ℝ => (f t).re) (Ioo α β) := by
    intro t ht u hu e
    have e1 : φ (realPt t) = φ (realPt u) := by
      rw [(hrf t ht).1, (hrf u hu).1]
      exact congrArg realPt e
    have e2 := hi (mem_image_of_mem _ ht) (mem_image_of_mem _ hu) e1
    exact_mod_cast OnePoint.coe_injective e2
  have hmono : StrictMonoOn (fun t : ℝ => (f t).re) (Ioo (-δ) δ) := by
    refine N11_4F.strictMonoOn_of_upper hδ (hfc.mono ?_) ?_ ?_ ?_
      (hinj.mono (Ioo_subset_Ioo hδα hδβ))
    · rintro z ⟨h1, h2⟩
      rcases lt_or_eq_of_le (show 0 ≤ z.im from h2) with k | k
      · exact Or.inl k
      · exact Or.inr ⟨k.symm, hball z h1⟩
    · rintro z ⟨-, h2⟩
      exact (hd z ⟨z, h2, rfl⟩).differentiableWithinAt
    · intro z hz k
      have e : z = (z.re : ℂ) := Complex.ext rfl (by rw [ofReal_im, k])
      rw [e]
      exact (hrf _ (hball z hz)).2
    · intro z _ k
      have := hm ⟨z, k, rfl⟩
      rw [← hSv z (Or.inl k)] at this
      exact hhalf this
  have hg0 : (f ((0 : ℝ) : ℂ)).re = 0 := by
    show (value (φ (pt ((0 : ℝ) : ℂ)))).re = 0
    rw [ofReal_zero, h0]
    exact zero_re
  -- the whole interval
  set a : ℝ := min y (-(δ / 2)) with ha
  set b : ℝ := max y (δ / 2) with hb
  have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
  have hI : Icc a b ⊆ Ioo α β := fun t ht =>
    ⟨(lt_min hyI.1 (by linarith)).trans_le ht.1, ht.2.trans_lt (max_lt hyI.2 (by linarith))⟩
  have hgc : ContinuousOn (fun t : ℝ => (f t).re) (Icc a b) := by
    refine continuous_re.comp_continuousOn (hfc.comp continuous_ofReal.continuousOn fun t ht => ?_)
    exact Or.inr ⟨ofReal_im t, by rw [ofReal_re]; exact hI ht⟩
  have m0 : (0 : ℝ) ∈ Icc a b := ⟨(min_le_right _ _).trans (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
  have mδ : δ / 2 ∈ Icc a b := ⟨(min_le_right _ _).trans (by linarith), le_max_right _ _⟩
  have my : y ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  refine ⟨(f y).re, ?_, (hrf y hyI).1⟩
  rcases hgc.strictMonoOn_of_injOn_Icc' hab (hinj.mono hI) with h1 | h1
  · refine sign_ray hy (fun k => ?_) fun k => ?_
    · have := h1 m0 my k
      simp only at this
      rwa [hg0] at this
    · have := h1 my m0 k
      simp only at this
      rwa [hg0] at this
  · exfalso
    have k1 := h1 m0 mδ (by linarith)
    have k2 := hmono (show (0 : ℝ) ∈ Ioo (-δ) δ from ⟨by linarith, hδ⟩)
      (show δ / 2 ∈ Ioo (-δ) δ from ⟨by linarith, by linarith⟩) (by linarith)
    exact lt_asymm k1 k2

end Lib.N11_4FrV
end IGBlueprint
