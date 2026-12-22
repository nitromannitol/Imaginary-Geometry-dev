import IGBlueprint.Lib.N27_1Pieces2
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N21_3Kern
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N25_6
open IGBlueprint.Lib.N21_3
namespace Items

variable {s x' x : ℝ} {e : Side} {b : PlaneRay} {f g : ℂ → ℂ} {a : ℂ → ℝ} {δ θ : ℂ → ℝ}

/-- IG 27.1 piece 2.06: the receiving point has a disk germ outside the image of the launch. -/
theorem receivingDisk (hr : reciprocalDisk (b.trace s) s (b.inv s))
    (hb : b.trace s ⊆ closedBall 0 (1/2))
    (hf : MapsTo f IGBlueprint.H (points (bankWindow b s)))
    (hg : DiskData b s f a g δ θ) (hx : receives e f a x' x) :
    (x:ℂ) - Complex.I ∈ b.exterior s ∧
    FarGerm x' g (b.jCoord s ((x:ℂ) - Complex.I)) := by
  have hext : (x:ℂ) - Complex.I ∈ b.exterior s := by
    set γ : ℝ → Sph := fun t => pt ((x:ℂ) - (t:ℂ) * Complex.I) with hγ
    have hγc : Continuous γ := OnePoint.continuous_coe.comp (by fun_prop)
    have hγt : Tendsto γ atTop (𝓝 pole) := by
      have h1 : Tendsto (fun t : ℝ => (x:ℂ) - (t:ℂ) * Complex.I) atTop (cocompact ℂ) := by
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono (f := fun t : ℝ => t) (fun t => ?_) tendsto_id
        have h2 := Complex.abs_im_le_norm ((x:ℂ) - (t:ℂ) * Complex.I)
        have h3 : ((x:ℂ) - (t:ℂ) * Complex.I).im = -t := by simp
        rw [h3, abs_neg] at h2
        exact (le_abs_self t).trans h2
      rw [← Filter.coclosedCompact_eq_cocompact] at h1
      exact OnePoint.tendsto_coe_infty.comp h1
    have hpre : IsPreconnected (insert pole (γ '' Ici 1)) := by
      refine (isPreconnected_Ici.image γ hγc.continuousOn).subset_closure (subset_insert _ _) ?_
      rintro y (rfl | hy)
      · refine mem_closure_of_tendsto hγt ?_
        filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
        exact mem_image_of_mem _ ht
      · exact subset_closure hy
    have hsub : insert pole (γ '' Ici 1) ⊆ (pt '' b.trace s)ᶜ := by
      rintro y (rfl | ⟨t, ht, rfl⟩)
      · rintro ⟨z, -, hz⟩
        exact pt_ne_pole z hz
      · rintro ⟨z, hz, hzt⟩
        have h1 : z = (x:ℂ) - (t:ℂ) * Complex.I := pt_injective hzt
        have h2 := mem_closedBall_zero_iff.1 (hb hz)
        have h3 := Complex.abs_im_le_norm z
        have h4 : z.im = -t := by rw [h1]; simp
        rw [h4, abs_neg] at h3
        have h5 : (1:ℝ) ≤ t := ht
        linarith [le_abs_self t]
    have h6 := hpre.subset_connectedComponentIn (mem_insert _ _) hsub
    have h7 : γ 1 ∈ insert pole (γ '' Ici 1) :=
      mem_insert_of_mem _ (mem_image_of_mem _ (self_mem_Ici))
    have h8 : γ 1 = pt ((x:ℂ) - Complex.I) := by simp [hγ]
    show pt ((x:ℂ) - Complex.I) ∈ unboundedComp (b.trace s)
    rw [← h8]
    exact h6 h7
  refine ⟨hext, jCoord_mem hr hext, ?_, ?_⟩
  · rintro ⟨z, hz, hgz⟩
    have h1 : f z = (x:ℂ) - Complex.I := by
      rw [hg.2.2.2.2.1 z hz, hgz]
      exact chart_jCoord hr hext
    have h2 : f z ∈ points WallU := (interior_subset (hf hz)).1
    rw [h1] at h2
    have h3 := mem_aroundI.1 h2
    simp at h3
  · obtain ⟨-, hfx, ⟨ρ, F, hρ, hFd, hFe, l, hl, hFl⟩, -⟩ := hx
    have hx'cl : (x':ℂ) ∈ closure IGBlueprint.H := by
      rw [show IGBlueprint.H = {w : ℂ | 0 < w.im} from rfl, Complex.closure_setOf_lt_im]
      show (0:ℝ) ≤ (x':ℂ).im
      simp
    have hFx : F x' = (x:ℂ) - Complex.I := by
      rw [hFe ⟨mem_ball_self hρ, hx'cl⟩, ← hfx]
      ring
    have hexo : IsOpen (b.exterior s) := hr.1.1.2.1.1.preimage OnePoint.continuous_coe
    have hFc : ContinuousAt F x' :=
      (hFd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).continuousAt
    have h1 : ∀ᶠ z in 𝓝 (x':ℂ), F z ∈ b.exterior s ∧ z ∈ ball (x':ℂ) ρ := by
      refine Filter.Eventually.and (hFc.eventually (hexo.mem_nhds ?_)) (ball_mem_nhds _ hρ)
      rwa [hFx]
    obtain ⟨R, hR, hRs⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have hFD : HasDerivAt F (l:ℂ) x' := by
      rw [← hFl]
      exact (hFd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).hasDerivAt
    have hjd := hasDerivAt_jCoord hr hext
    have hjn : (deriv (chart (b.inv s)) (b.jCoord s ((x:ℂ) - Complex.I)))⁻¹ ≠ 0 := by
      have hL := (extLog_L_spec hr).2.2 _ hext
      rw [hjd.deriv] at hL
      intro h0
      rw [h0, mul_zero, zero_div] at hL
      exact Complex.exp_ne_zero _ hL
    have hG : HasDerivAt (fun z => b.jCoord s (F z))
        ((deriv (chart (b.inv s)) (b.jCoord s ((x:ℂ) - Complex.I)))⁻¹ * (l:ℂ)) x' := by
      have h2 : HasDerivAt (b.jCoord s)
          (deriv (chart (b.inv s)) (b.jCoord s ((x:ℂ) - Complex.I)))⁻¹ (F x') := by
        rwa [hFx]
      exact h2.comp (x':ℂ) hFD
    refine ⟨R, fun z => b.jCoord s (F z), hR, ?_, ?_, ?_, ?_⟩
    · exact (differentiableOn_jCoord hr).comp (hFd.mono fun z hz => (hRs z hz).2)
        fun z hz => (hRs z hz).1
    · intro z hz
      show b.jCoord s (F z) = g z
      rw [hFe ⟨(hRs z hz.1).2, subset_closure hz.2⟩]
      exact (hg.2.2.2.1 hz.2).symm
    · show b.jCoord s (F x') = _
      rw [hFx]
    · rw [hG.deriv]
      exact mul_ne_zero hjn (Complex.ofReal_ne_zero.2 hl.ne')

end Items
end IGBlueprint.Lib.N27_1.Q025
