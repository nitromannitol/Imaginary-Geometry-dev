import IGBlueprint.Lib.N5_3LiftGenuine
import IGBlueprint.Lib.N5_3LiftComposition

/-! Schwarz reflection supplies the diagonal calibration of a genuine finite real base
from the original chart and its prescribed derivative-argument limit. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N5_3LiftReflection

open IGBlueprint IGBlueprint.Lib.N4_2 IGBlueprint.Lib.N5_3LiftGenuine IGBlueprint.Lib.N5_3LiftComposition

/-- A finite genuine real base admits the required local holomorphic extension by
reflection; the original divided-difference lift has limit zero at the boundary diagonal. -/
theorem dd_genuine_diagonal_limit {f : ℂ → ℂ} {b : ℂ × ℂ → ℝ} {a : ℂ → ℝ}
    (hb : ContinuousOn b (H ×ˢ H)) (hb' : ∀ p ∈ H ×ˢ H, ArgOf (b p) (dd f p.1 p.2))
    (hdiag : ∀ z ∈ H, b (z,z) = a z) {x δ : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn f (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}))
    (hf : DifferentiableOn ℂ f (ball (x : ℂ) δ ∩ H))
    (hup : ∀ z ∈ ball (x : ℂ) δ, 0 < z.im → 0 < (f z).im)
    (hr : ∀ t ∈ Ioo (x-δ) (x+δ), (f t).im = 0)
    (hm : StrictMonoOn (fun t : ℝ => (f t).re) (Ioo (x-δ) (x+δ)))
    (ha : Tendsto a (𝓝[H] (x : ℂ)) (𝓝 0)) :
    Tendsto b (𝓝[H ×ˢ H] ((x : ℂ),(x : ℂ))) (𝓝 0) := by
  have hreal (z : ℂ) (hz : z ∈ ball (x : ℂ) δ) (hzi : z.im = 0) : (f z).im = 0 := by
    have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hzi)
    have hdist : |z.re - x| < δ := by
      have h := abs_re_le_norm (z - x)
      rw [sub_re, ofReal_re] at h
      exact h.trans_lt (by simpa only [mem_ball, Complex.dist_eq] using hz)
    rw [hzr]
    exact hr _ ⟨by linarith [(abs_lt.1 hdist).1], by linarith [(abs_lt.1 hdist).2]⟩
  obtain ⟨g,hg,hgf⟩ := reflection f x δ hc hf hreal
  have ht (t : ℝ) (ht : t ∈ Ioo (x-δ) (x+δ)) : (t : ℂ) ∈ ball (x : ℂ) δ := by
    rw [mem_ball, Complex.dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpos := deriv_pos_of_upper g x δ hδ hg
    (fun z hz hzi => by rw [hgf z hz hzi.le]; exact hup z hz hzi)
    (fun t ht' => by rw [hgf t (ht t ht') (by simp)]; exact hr t ht')
    (fun s hs t' ht' hst => by
      change (g (s : ℂ)).re < (g (t' : ℂ)).re
      rw [hgf s (ht s hs) (by simp), hgf t' (ht t' ht') (by simp)]
      exact hm hs ht' hst)
  let D := ball (x : ℂ) δ ∩ H
  have hDo : IsOpen D := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hD : Convex ℝ D := (convex_ball _ _).inter InteractingSLE.convex_H
  have hxB : (x : ℂ) ∈ ball (x : ℂ) δ := mem_ball_self hδ
  have hxH : (x : ℂ) ∈ closure H := by
    change (x : ℂ) ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOfPred_lt_im 0]
    simp
  have hxD : (x : ℂ) ∈ closure D := isOpen_ball.inter_closure ⟨hxB,hxH⟩
  have hsub : D ×ˢ D ⊆ H ×ˢ H := fun p hp => ⟨hp.1.2,hp.2.2⟩
  have he : EqOn f g D := fun z hz => (hgf z hz.1 hz.2.le).symm
  have harg (p : ℂ × ℂ) (hp : p ∈ D ×ˢ D) : ArgOf (b p) (dd g p.1 p.2) := by
    rw [← dd_eq_of_eqOn hDo he p hp]
    exact hb' p (hsub hp)
  have hn : deriv g x ≠ 0 := fun h => hpos.2.ne' (by simp [h])
  have hlim := dd_diagonal_limit hD hDo isOpen_ball (hg.mono inter_subset_left) hg
    (hb.mono hsub) harg (fun z hz => hdiag z hz.2) hxD hxB hn
    (ha.mono_left (nhdsWithin_mono _ inter_subset_right))
  have hprod : D ×ˢ D = (ball (x : ℂ) δ ×ˢ ball (x : ℂ) δ) ∩ (H ×ˢ H) := by
    ext p
    simp only [D, mem_prod, mem_inter_iff]
    tauto
  rw [hprod, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hxB,hxB⟩))] at hlim
  exact hlim

end IGBlueprint.Lib.N5_3LiftReflection
