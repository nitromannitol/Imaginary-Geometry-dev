import IGBlueprint.Lib.N27_4_LinkFacts
import IGBlueprint.Lib.N27_4_SlitDefs
import IGBlueprint.Lib.N27_4_SlotDefs
import IGBlueprint.Lib.N27_4_WallLaunch
import IGBlueprint.Lib.N27_4_WallLift
import IGBlueprint.Lib.N27_4_WallOrigin
import IGBlueprint.Lib.N27_4_WallRadius

/-! The bare launch after a cut is thin on a small nest (Node 27.4, card 189). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem thin_wall {a : Stage} {t : ℝ≥0} (ha : InnerStage a) (ht : 0 < t)
    {x r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) {f τ : ℂ → ℂ} {α : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) (hl : Lift H f α)
    (hf : MapsTo f H (H \ fillH (a.track t)))
    (hlim : Tendsto f (𝓝[H] (x : ℂ)) (𝓝 (a.η t)))
    (hc : R16.IsRealBoundaryConformal τ x δ)
    (he : ∀ z ∈ H, cutTransition a t f x z = τ (z + (x : ℂ)))
    (hang : ∀ u ∈ Ioo (-δ) δ, Tendsto (postCutArg a t f α x) (𝓝[H] (u : ℂ)) (𝓝 0)) :
    ∃ ε > 0, ε < δ ∧ ∀ N : Nest, N.valid → N.outer.flat ⊆ Ioo (-ε) ε →
      ThinLaunch N r (bareCut a t f α x) := by
  have hb := wallTest_of_transition (half_pos hδ) (half_lt_self hδ) hc he
  obtain ⟨t1, t2, t3, t4⟩ := cutTransition_analytic (link_hull ha t) hd hi hl hf x
  have t5 := cutTransition_zero ha ht hf hlim
  have hball : ∀ u : ℝ, |u| < δ → (u : ℂ) + (x : ℂ) ∈ ball (x : ℂ) δ := fun u hu => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
    exact hu
  have hcS := hc.differentiableOn_schwarzReflect.continuousOn
  have hadd : Continuous fun z : ℂ => z + (x : ℂ) := continuous_id.add continuous_const
  have hS : ∀ u : ℝ, |u| < δ → Tendsto (cutTransition a t f x) (𝓝[H] (u : ℂ))
      (𝓝 (QuantumZipper.CA.schwarzReflect τ ((u : ℂ) + (x : ℂ)))) := fun u hu => by
    have h1 := (hcS.continuousAt (Metric.isOpen_ball.mem_nhds (hball u hu))).tendsto.comp
      (hadd.tendsto (u : ℂ))
    refine (h1.mono_left nhdsWithin_le_nhds).congr' (eventually_mem_nhdsWithin.mono fun z hz => ?_)
    have h2 : 0 ≤ (z + (x : ℂ)).im := (show 0 < (z + (x : ℂ)).im from add_real_mem_H (x := x) hz).le
    rw [he z hz]
    simp only [Function.comp_apply, QuantumZipper.CA.schwarzReflect, if_pos h2]
  have hNe : ∀ u : ℝ, (𝓝[H] (u : ℂ)).NeBot := fun u =>
    N27_4CapBoundary.neBot_nhdsWithin_H (Complex.ofReal_im u).ge
  have hS0 : QuantumZipper.CA.schwarzReflect τ (((0 : ℝ) : ℂ) + (x : ℂ)) = 0 := by
    haveI := hNe 0
    refine tendsto_nhds_unique (hS 0 (by rw [abs_zero]; exact hδ)) ?_
    rw [Complex.ofReal_zero]
    exact t5
  have hcr : ContinuousAt (fun u : ℝ =>
      QuantumZipper.CA.schwarzReflect τ ((u : ℂ) + (x : ℂ))) 0 :=
    ContinuousAt.comp (f := fun u : ℝ => (u : ℂ) + (x : ℂ))
      (hcS.continuousAt (Metric.isOpen_ball.mem_nhds (hball 0 (by rw [abs_zero]; exact hδ))))
      (hadd.comp Complex.continuous_ofReal).continuousAt
  obtain ⟨ε₀, hε₀, hb0⟩ := Metric.continuousAt_iff.1 hcr r hr
  have m1 := min_le_left (δ / 2) ε₀
  have m2 := min_le_right (δ / 2) ε₀
  refine ⟨min (δ / 2) ε₀, lt_min (half_pos hδ) hε₀, m1.trans_lt (half_lt_self hδ),
    fun N hN hflat => ?_⟩
  have hsub : N.outer.flat ⊆ Ioo (-(δ / 2)) (δ / 2) := fun u hu => by
    have h1 := hflat hu
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨v1, -, -⟩ := wall_launch hN (half_pos hδ) hsub t1 t2 t3 t4 t5 hb N4_6.ready_bare
  refine ⟨v1, rfl, fun u hu => ?_, fun u hu => ?_⟩
  · have h1 := hflat hu
    have h2 : |u| < δ := abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have h3 : (u : ℂ) ∉ QuantumZipper.H := fun h => by
      have h4 : 0 < ((u : ℂ)).im := h
      rw [Complex.ofReal_im] at h4
      exact lt_irrefl _ h4
    haveI := hNe u
    have h4 : N4_6LaunchGeometry.closedValue (cutTransition a t f x) (u : ℂ) =
        QuantumZipper.CA.schwarzReflect τ ((u : ℂ) + (x : ℂ)) :=
      (if_neg h3).trans (hS u h2).limUnder_eq
    have h5 : (bareCut a t f α x).wall u =
        (QuantumZipper.CA.schwarzReflect τ ((u : ℂ) + (x : ℂ))).re := congrArg Complex.re h4
    have h6 := hb0 (x := u) (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
    rw [hS0, dist_zero_right] at h6
    rw [h5]
    exact abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h6)
  · have h1 := hflat (⟨hu.1.le, hu.2.le⟩ : u ∈ N.outer.flat)
    exact hang u ⟨by linarith [h1.1], by linarith [h1.2]⟩

end IGBlueprint.Lib.N27_4
