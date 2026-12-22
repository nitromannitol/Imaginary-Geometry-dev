import IGBlueprint.Lib.N27_1HalfData
import IGBlueprint.Lib.N27_1_BankAxis
import IGBlueprint.Lib.N62_4ImReflection
import IGBlueprint.Lib.N4_6PositiveReal
import IGBlueprint.Lib.N27_1Data
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N25_6

variable {i : ℕ} {s : ℚ} {k d y : ℝ} {e : Side} {r : Rec}
    {f : ℂ → ℂ} {a m : ℂ → ℝ} {I : Set ℝ} {obs : Window}

/-- IG 27.1 piece 3.04: points near the receiving point land by reflection. -/
theorem realLanding (hr : ReadyAt i s k e r y f a) (hd : 0 < d) :
    ∀ᶠ x' in 𝓝 y, ∃ x ∈ Ioo (-min d 2) (min d 2), receives e f a x' x := by
  obtain ⟨t0, b⟩ := r
  obtain ⟨hrs, -, -, -, c, j, q, d', U, F, S, -, h253, hf, hbank, -⟩ := hr
  obtain ⟨hside, hdf, hif, hmap, -, hphase, -⟩ := hbank
  obtain ⟨hfc, hfH, hcomp, hext, -, -, -, -, -, -, -, -, hFy, -, -, -, hqim, hre, -⟩ := h253
  change t0 = (s : ℝ) at hrs
  subst hrs
  set V := cutResidual WallU ((s : ℝ), b) with hV
  change MapsTo f IGBlueprint.H (points V) at hmap
  have hVI : ∀ z ∈ points V, 0 < (z + I).im := by
    intro z hz
    have h : z ∈ points WallU := by
      have hle : points V ⊆ points WallU := by
        rw [hV]
        exact interior_subset.trans diff_subset
      exact hle hz
    rw [points_aroundI] at h
    exact h
  have hfI : ∀ z : ℂ, f z + I = localCoord F z := fun z => by rw [hf]; simp
  have hax := BankAxis hcomp hext hFy hfc hfH hre hqim
  have hsgn : ∀ᶠ t : ℝ in 𝓝 y, t ∈ e.ray :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hside
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hax.and (hsgn.and hphase))
  have hreal : ∀ t : ℝ, (t:ℂ) ∈ ball (y:ℂ) δ → t ∈ ball y δ := by
    intro t ht
    rw [mem_ball, Complex.dist_of_im_eq (by simp)] at ht
    simpa [Real.dist_eq] using ht
  have haxis : ∀ t : ℝ, (t:ℂ) ∈ ball (y:ℂ) δ → ∃ r : ℝ, localCoord F t = r := by
    intro t ht
    obtain ⟨r, hr⟩ := (hball t (hreal t ht)).1
    refine ⟨r, ?_⟩
    show value (F (pt t)) = r
    rw [show F (pt t) = pt r from hr]
    rfl
  have hlim : ∀ t : ℝ, (t:ℂ) ∈ ball (y:ℂ) δ →
      Tendsto (fun z => f z + I) (𝓝[IGBlueprint.H] (t:ℂ)) (𝓝 (localCoord F t)) := by
    intro t ht
    obtain ⟨r, hr⟩ := (hball t (hreal t ht)).1
    have hmaps : ∀ z ∈ IGBlueprint.H, pt z ∈ closure half := fun z hz =>
      subset_closure ⟨z, hz, rfl⟩
    have hmem : pt (t:ℂ) ∈ closure half := by
      have hcl : (t:ℂ) ∈ closure IGBlueprint.H := by
        have : (t:ℂ) ∈ closure QuantumZipper.H := by
          rw [show closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOf_lt_im 0]
          simp
        exact this
      exact (OnePoint.continuous_coe.continuousAt.continuousWithinAt).mem_closure hcl
        (fun z hz => (⟨z, hz, rfl⟩ : pt z ∈ half))
    have h1 : Tendsto (fun z : ℂ => pt z) (𝓝[IGBlueprint.H] (t:ℂ)) (𝓝[closure half] (pt t)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (OnePoint.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_of_mem self_mem_nhdsWithin hmaps)
    have h2 : Tendsto (fun z : ℂ => F (pt z)) (𝓝[IGBlueprint.H] (t:ℂ)) (𝓝 (F (pt t))) :=
      (hext.2 (pt t) hmem).tendsto.comp h1
    have hv : ContinuousAt value (F (pt t)) := by
      rw [show F (pt t) = pt r from hr]
      exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 continuousAt_id
    have h3 : Tendsto (fun z => localCoord F z) (𝓝[IGBlueprint.H] (t:ℂ)) (𝓝 (localCoord F t)) :=
      hv.tendsto.comp h2
    exact h3.congr fun z => (hfI z).symm
  have hdP : DifferentiableOn ℂ (fun z => f z + I) (ball (y:ℂ) δ ∩ IGBlueprint.H) :=
    (hdf.mono inter_subset_right).add_const I
  obtain ⟨G, hGd, hGP, hGreal⟩ := N62_4.reflection_of_im_limit hδ hdP (fun t ht => by
    obtain ⟨r, hr⟩ := haxis t ht
    have h := (Complex.continuous_im.continuousAt.tendsto).comp (hlim t ht)
    rw [hr] at h
    have h' : Tendsto (fun z => (f z + I).im) (𝓝[IGBlueprint.H] (t:ℂ)) (𝓝 0) := by
      simpa [Function.comp_def] using h
    exact h')
  have hGax : ∀ t : ℝ, (t:ℂ) ∈ ball (y:ℂ) δ → G t = f t + I := by
    intro t ht
    have hH : (𝓝[IGBlueprint.H] (t:ℂ)).NeBot := by
      apply mem_closure_iff_nhdsWithin_neBot.1
      have : (t:ℂ) ∈ closure QuantumZipper.H := by
        rw [show closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOf_lt_im 0]
        simp
      exact this
    have h1 : Tendsto G (𝓝[IGBlueprint.H] (t:ℂ)) (𝓝 (G t)) :=
      ((hGd.differentiableAt (isOpen_ball.mem_nhds ht)).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto G (𝓝[IGBlueprint.H] (t:ℂ)) (𝓝 (localCoord F t)) := by
      refine (hlim t ht).congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds ht)]
        with z hz hzb
      exact (hGP ⟨hzb, hz⟩).symm
    rw [tendsto_nhds_unique h1 h2, hfI]
  have hGy : G y = 0 := by
    rw [hGax y (mem_ball_self hδ), hfI]
    show value (F (pt (y:ℂ))) = 0
    rw [show F (pt (y:ℂ)) = pt 0 from hFy]
    rfl
  have hGre : ContinuousAt (fun t : ℝ => (G t).re) y :=
    Complex.continuous_re.continuousAt.comp
      (((hGd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ))).continuousAt).comp
        (Complex.continuous_ofReal.continuousAt))
  have hsmall : ∀ᶠ t : ℝ in 𝓝 y, (G t).re ∈ Ioo (-min d 2) (min d 2) := by
    have h0 : (G y).re = 0 := by rw [hGy]; rfl
    have hm : 0 < min d 2 := lt_min hd two_pos
    exact hGre.eventually_mem (Ioo_mem_nhds (by rw [h0]; linarith) (by rw [h0]; exact hm))
  filter_upwards [hsmall, ball_mem_nhds y (half_pos hδ)] with x' hx hx'
  have hx'b : x' ∈ ball y δ := ball_subset_ball (half_le_self hδ.le) hx'
  have hsub : ball (x':ℂ) (δ/2) ⊆ ball (y:ℂ) δ := by
    refine ball_subset_ball' ?_
    have h1 : dist (x':ℂ) (y:ℂ) = dist x' y := by
      rw [Complex.dist_of_im_eq (by simp)]
      simp [Real.dist_eq]
    rw [h1]
    have := mem_ball.1 hx'
    linarith
  have hx'c : (x':ℂ) ∈ ball (y:ℂ) δ := hsub (mem_ball_self (half_pos hδ))
  have hGx : G x' = ((G x').re : ℂ) := by
    refine Complex.ext (by simp) ?_
    simpa using hGreal x' hx'c (by simp)
  refine ⟨(G x').re, hx, (hball x' hx'b).2.1, ?_, ?_, ?_⟩
  · rw [← hGx]
    exact (hGax x' hx'c).symm
  · have hF' : EqOn (fun z => G z - I) f (ball (x':ℂ) (δ/2) ∩ closure IGBlueprint.H) := by
      rintro z ⟨hzb, hzc⟩
      have hzc' : z ∈ closure QuantumZipper.H := hzc
      rw [show closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOf_lt_im 0] at hzc'
      change 0 ≤ z.im at hzc'
      rcases hzc'.lt_or_eq with hz | hz
      · show G z - I = f z
        rw [hGP ⟨hsub hzb, hz⟩]
        ring
      · have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← hz])
        have hzm : (z.re : ℂ) ∈ ball (y:ℂ) δ := hzr ▸ hsub hzb
        show G z - I = f z
        rw [hzr, hGax z.re hzm]
        ring
    have hm : MapsTo G (ball (x':ℂ) (δ/2) ∩ QuantumZipper.H) QuantumZipper.H := by
      rintro z ⟨hzb, hz⟩
      show 0 < (G z).im
      rw [hGP ⟨hsub hzb, hz⟩]
      exact hVI _ (hmap hz)
    have hi : InjOn G (ball (x':ℂ) (δ/2) ∩ QuantumZipper.H) := by
      intro z hz w hw h
      rw [hGP ⟨hsub hz.1, hz.2⟩, hGP ⟨hsub hw.1, hw.2⟩] at h
      exact hif hz.2 hw.2 (add_right_cancel h)
    obtain ⟨l, hl, hder⟩ := N4_6PositiveReal.reflected_deriv_positive (half_pos hδ)
      (hGd.mono hsub) (fun z hz hz0 => hGreal z (hsub hz) hz0) hm hi
    refine ⟨δ/2, fun z => G z - I, half_pos hδ, (hGd.mono hsub).sub_const I, hF', l, hl, ?_⟩
    rw [deriv_sub_const]
    exact hder
  · have hn : ((e.select (-1) 1 : ℤ) : ℝ) = e.sign := by
      cases e <;> simp [Side.select, Side.sign]
    have h := (hball x' hx'b).2.2
    rwa [hn] at h

end IGBlueprint.Lib.N27_1.Q025
