import IGBlueprint.Lib.N14_1FinTrcInnDom
import IGBlueprint.Lib.N14_1FinTrcFwdEmb
import IGBlueprint.Lib.N74_1Cross
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Node 14.1, room at a tip: the box in the plane

`F` is continuous and injective on the open rectangle `fr`.

* `compl_conn`: the image of a closed convex set does not separate the plane (Schoenflies).
* `rad_unif`, `size_unif`: uniform radii along the line `re = x₀`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1FinTrcRom
open IGBlueprint IGBlueprint.Lib.N30_1Arc
open IGBlueprint.Lib.N14_1FinTrcInn (cover_disc open_image)

/-- The image of the closed disc under an embedding does not separate the plane. -/
theorem disc_conn {f : ℂ → ℂ} (hc : ContinuousOn f (closedBall 0 1)) (hi : InjOn f (closedBall 0 1)) : IsPreconnected (f '' closedBall 0 1)ᶜ := by
  obtain ⟨G, hG, -⟩ := exists_homeo_param (hc.mono sphere_subset_closedBall) (hi.mono sphere_subset_closedBall)
  set g : ℂ → ℂ := fun z => G.symm (f z)
  have gc : ContinuousOn g (closedBall 0 1) := G.symm.continuous.comp_continuousOn hc
  have gi : InjOn g (closedBall 0 1) := fun z hz w hw h => hi hz hw (G.symm.injective h)
  have gid : ∀ z ∈ sphere (0 : ℂ) 1, g z = z := fun z hz => by
    show G.symm (f z) = z; rw [← hG z hz, G.symm_apply_apply]
  have h1 : closedBall (0 : ℂ) 1 ⊆ g '' closedBall 0 1 := fun p hp => by
    rcases (mem_closedBall_zero_iff.1 hp).lt_or_eq with h | h
    · exact cover_disc gc gid (mem_ball_zero_iff.2 h)
    · exact ⟨p, hp, gid p (mem_sphere_zero_iff_norm.2 h)⟩
  have h2 : g '' ball 0 1 ⊆ ball 0 1 := by
    have hconn : IsPreconnected (g '' ball 0 1) := (convex_ball (0 : ℂ) 1).isPreconnected.image _ (gc.mono ball_subset_closedBall)
    obtain ⟨z, hz, e⟩ := cover_disc gc gid (mem_ball_self (x := (0 : ℂ)) one_pos)
    have hz' : z ∈ ball (0 : ℂ) 1 := by
      refine mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun h => ?_)
      rw [gid z (mem_sphere_zero_iff_norm.2 h)] at e
      rw [e, norm_zero] at h; exact zero_ne_one h
    refine hconn.subset_left_of_subset_union isOpen_ball isClosed_closedBall.isOpen_compl
      (disjoint_compl_right.mono_left ball_subset_closedBall) ?_ ⟨0, ⟨z, hz', e⟩, mem_ball_self one_pos⟩
    rintro _ ⟨z, hz, rfl⟩
    rcases lt_trichotomy ‖g z‖ 1 with h | h | h
    · exact Or.inl (mem_ball_zero_iff.2 h)
    · have h3 := gi (ball_subset_closedBall hz) (mem_closedBall_zero_iff.2 h.le) (gid _ (mem_sphere_zero_iff_norm.2 h)).symm
      rw [← h3] at h; exact absurd (mem_ball_zero_iff.1 hz) (by rw [h]; exact lt_irrefl _)
    · exact Or.inr fun h4 => absurd (mem_closedBall_zero_iff.1 h4) (not_le.2 h)
  have h3 : g '' closedBall 0 1 = closedBall 0 1 := by
    refine Subset.antisymm ?_ h1
    rintro _ ⟨z, hz, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact ball_subset_closedBall (h2 ⟨z, mem_ball_zero_iff.2 h, rfl⟩)
    · rw [gid z (mem_sphere_zero_iff_norm.2 h)]; exact hz
  have h4 : f '' closedBall 0 1 = G '' closedBall 0 1 := by
    conv_rhs => rw [← h3, image_image]
    exact image_congr fun z _ => (G.apply_symm_apply (f z)).symm
  rw [h4, ← image_compl_eq G.bijective]
  exact (N74_1Cross.isPreconnected_compl_closedBall 0 zero_le_one).image _ G.continuous.continuousOn

/-- **The image of a closed convex set does not separate the plane.** -/
theorem compl_conn {F : ℂ → ℂ} {R : Set ℂ} (hR : IsCompact R) (hRc : Convex ℝ R) (hRi : (interior R).Nonempty) (hc : ContinuousOn F R) (hi : InjOn F R) :
    IsPreconnected (F '' R)ᶜ := by
  obtain ⟨e, -, he, -⟩ := exists_homeomorph_image_eq (convex_closedBall (0 : ℂ) 1) (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
    ((NormedSpace.isVonNBounded_iff ℝ).2 isBounded_closedBall) hRc hRi ((NormedSpace.isVonNBounded_iff ℝ).2 hR.isBounded)
  rw [isClosed_closedBall.closure_eq, hR.isClosed.closure_eq] at he
  have hm : MapsTo e (closedBall 0 1) R := fun z hz => he ▸ mem_image_of_mem _ hz
  have h := disc_conn (f := F ∘ e) (hc.comp e.continuous.continuousOn hm) fun z hz w hw h => e.injective (hi (hm hz) (hm hw) h)
  rwa [image_comp, he] at h

/-- The open rectangle of a box. -/
def fr : Set ℂ := {z | (-3 < z.re ∧ z.re < 5) ∧ -4 < z.im ∧ z.im < 4}

theorem fr_open : IsOpen fr :=
  ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))

/-- The open square around a point. -/
def sq (z₀ : ℂ) (s : ℝ) : Set ℂ := {z | |z.re - z₀.re| < s ∧ |z.im - z₀.im| < s}

theorem sq_open (z₀ : ℂ) (s : ℝ) : IsOpen (sq z₀ s) :=
  (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
    (isOpen_lt (Complex.continuous_im.sub continuous_const).abs continuous_const)

theorem sq_fr {x y s : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1 / 2) (hs : s ≤ 1) : sq ⟨x, y⟩ s ⊆ fr := fun z hz => by
  have h1 := abs_lt.1 hz.1
  have h2 := abs_lt.1 hz.2
  obtain ⟨h3, h4⟩ := abs_le.1 hx
  obtain ⟨h5, h6⟩ := abs_le.1 hy
  simp only at h1 h2
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩

/-- **Uniform radii** along the line `re = x`. -/
theorem rad_unif {F : ℂ → ℂ} (hc : ContinuousOn F fr) (hi : InjOn F fr) {x s : ℝ} (hx : |x| ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ r > 0, ∀ y ∈ Icc (-(1 / 2) : ℝ) (1 / 2), closedBall (F ⟨x, y⟩) r ⊆ F '' sq ⟨x, y⟩ s := by
  have key : ∀ y ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∃ t ∈ 𝓝[Icc (-(1 / 2) : ℝ) (1 / 2)] y, ∃ r > 0, ∀ y' ∈ t ∩ Icc (-(1 / 2) : ℝ) (1 / 2),
      closedBall (F ⟨x, y'⟩) r ⊆ F '' sq ⟨x, y'⟩ s := fun y hy => by
    have hsub : sq ⟨x, y⟩ (s / 2) ⊆ fr := sq_fr hx (abs_le.2 ⟨by linarith [hy.1], hy.2⟩) (by linarith)
    have h1 : IsOpen (F '' sq ⟨x, y⟩ (s / 2)) := open_image (sq_open _ _) (hc.mono hsub) (hi.mono hsub)
    have hm : (⟨x, y⟩ : ℂ) ∈ sq ⟨x, y⟩ (s / 2) := ⟨by simpa using hs, by simpa using hs⟩
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 h1 _ ⟨_, hm, rfl⟩
    have hcy : ContinuousWithinAt (fun y : ℝ => F ⟨x, y⟩) (Icc (-(1 / 2) : ℝ) (1 / 2)) y := by
      refine ContinuousWithinAt.comp (t := fr) (hc _ (hsub hm)) ?_ fun y' hy' => ?_
      · have : Continuous fun y : ℝ => (⟨x, y⟩ : ℂ) := by simp only [Complex.mk_eq_add_mul_I]; fun_prop
        exact this.continuousWithinAt
      · exact sq_fr (y := y') (s := 1) hx (abs_le.2 ⟨by linarith [hy'.1], hy'.2⟩) le_rfl ⟨by simp, by simp⟩
    refine ⟨{y' | ‖F ⟨x, y'⟩ - F ⟨x, y⟩‖ < r / 2 ∧ |y' - y| < s / 2}, ?_, r / 3, by positivity, fun y' hy' => ?_⟩
    · have a1 := hcy.eventually (ball_mem_nhds _ (half_pos hr))
      have a2 : ∀ᶠ y' in 𝓝[Icc (-(1 / 2) : ℝ) (1 / 2)] y, |y' - y| < s / 2 := mem_nhdsWithin_of_mem_nhds (by
        have := ball_mem_nhds y (half_pos hs)
        filter_upwards [this] with y' h; rwa [mem_ball, Real.dist_eq] at h)
      filter_upwards [a1, a2] with y' b1 b2 using ⟨by rwa [← dist_eq_norm], b2⟩
    · intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      obtain ⟨z, hz, rfl⟩ := hb (show w ∈ ball (F ⟨x, y⟩) r by
        rw [mem_ball, dist_eq_norm]
        have := norm_sub_le_norm_sub_add_norm_sub w (F ⟨x, y'⟩) (F ⟨x, y⟩)
        linarith [hy'.1.1])
      refine ⟨z, ⟨by have := hz.1; simp only at this ⊢; linarith, ?_⟩, rfl⟩
      have h2 := hz.2
      have h3 := hy'.1.2
      simp only at h2 ⊢
      rw [abs_lt] at h2 h3 ⊢
      exact ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩
  obtain ⟨r, hr, h⟩ := isCompact_Icc.induction_on (p := fun t => ∃ r > 0, ∀ y ∈ t ∩ Icc (-(1 / 2) : ℝ) (1 / 2), closedBall (F ⟨x, y⟩) r ⊆ F '' sq ⟨x, y⟩ s)
    ⟨1, one_pos, fun y hy => absurd hy.1 (notMem_empty y)⟩ (fun t t' h ⟨r, a, b⟩ => ⟨r, a, fun y hy => b y ⟨h hy.1, hy.2⟩⟩)
    (fun t t' ⟨r, a, b⟩ ⟨r', a', b'⟩ => ⟨min r r', lt_min a a', fun y hy => hy.1.elim
      (fun h => (closedBall_subset_closedBall (min_le_left _ _)).trans (b y ⟨h, hy.2⟩))
      fun h => (closedBall_subset_closedBall (min_le_right _ _)).trans (b' y ⟨h, hy.2⟩)⟩) key
  exact ⟨r, hr, fun y hy => h y ⟨hy, hy⟩⟩

/-- **Uniform sizes** at the line `re = 0`. -/
theorem size_unif {F : ℂ → ℂ} (hc : ContinuousOn F fr) {r : ℝ} (hr : 0 < r) :
    ∃ s > 0, s ≤ 1 ∧ ∀ y ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ z ∈ sq ⟨0, y⟩ s, ‖F z - F ⟨0, y⟩‖ ≤ r := by
  set K : Set ℂ := Icc (-1) 1 ×ℂ Icc (-(3 / 2)) (3 / 2)
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hKf : K ⊆ fr := fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  obtain ⟨d, hd, h⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous (hc.mono hKf)) r hr
  refine ⟨min (d / 2) 1, by positivity, min_le_right _ _, fun y hy z hz => ?_⟩
  have h1 : |z.re| < min (d / 2) 1 := by have := hz.1; simpa using this
  have h2 : |z.im - y| < min (d / 2) 1 := hz.2
  have a1 := abs_lt.1 (h1.trans_le (min_le_right _ _))
  have a2 := abs_lt.1 (h2.trans_le (min_le_right _ _))
  have := h z ⟨⟨a1.1.le, a1.2.le⟩, by linarith [hy.1, a2.1], by linarith [hy.2, a2.2]⟩ ⟨0, y⟩ ⟨⟨by norm_num, by norm_num⟩, by linarith [hy.1], by linarith [hy.2]⟩ (by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [Complex.sub_re, Complex.sub_im]
    simp only [sub_zero]
    linarith [h1.trans_le (min_le_left _ _), h2.trans_le (min_le_left _ _)])
  rw [dist_eq_norm] at this; exact this.le

end IGBlueprint.Lib.N14_1FinTrcRom
