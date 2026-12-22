import IGBlueprint.Lib.N27_1Pieces2
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N17_2Window

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace IGBlueprint.Lib.N27_1.Q025
namespace Items

variable {k s t x' : ℝ} {b : PlaneRay} {γ : Ray} {c : Curve} {f : ℂ → ℂ} {a : ℂ → ℝ}

/-- IG 27.1 piece 2.02: the disk points along the wall ray after the launch. -/
theorem alongWall (ho : orderedPrefixes s b f γ c t x')
    (hd : LaunchData b s k f a) :
    ∃ u, Along s x' f (wallLog k γ) u := by
  obtain ⟨-, -, hreg, hs, -, ht, hst, hrt, -, hhalf, τ, hτm, hτb, hpt⟩ := ho
  obtain ⟨hJo, -, -, -, -, -, hve⟩ := hreg
  obtain ⟨-, -, -, o, r₁, g, Gd, R, δ, θ, hld⟩ := hd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfm, -⟩ := hld
  have hv : deck 0 ∘ Ray.logPath WallU γ = Ray.logPath WallU γ := by
    funext u; simp [deck]
  show ∃ u, Along s x' f ⟨{u | Ray.live WallU γ u}, deck 0 ∘ Ray.logPath WallU γ,
    logSecants {u | Ray.live WallU γ u} (deck 0 ∘ Ray.logPath WallU γ), _⟩ u
  rw [hv]
  obtain ⟨J, hJ⟩ : ∃ J : Set ℝ, J = {u | Ray.live WallU γ u} := ⟨_, rfl⟩
  rw [← hJ]
  have hJo' : IsOpen J := by rw [hJ]; exact hJo
  have hsJ : s ∈ J := by rw [hJ]; exact hs
  have hτb' : BijOn τ (J ∩ Ioi s) (Ioo 0 t) := by rw [hJ]; exact hτb
  have hτm' : StrictMonoOn τ (J ∩ Ioi s) := by rw [hJ]; exact hτm
  have hDo : IsOpen (J ∩ Ioi s) := hJo'.inter isOpen_Ioi
  have hτI : ∀ v ∈ J ∩ Ioi s, τ v ∈ Ioo 0 t := fun v hv => hτb'.mapsTo hv
  have hsur : ∀ y ∈ Ioo 0 t, ∃ w ∈ J ∩ Ioi s, τ w = y := fun y hy => hτb'.surjOn hy
  have ht0 : (0:ℝ) < t := ht.1
  have hτ0 : Tendsto τ (𝓝[J ∩ Ioi s] s) (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · exact eventually_nhdsWithin_of_forall fun v hv => ha.trans (hτI v hv).1
    · have h1 : 0 < min a t := lt_min ha ht0
      obtain ⟨w, hw, hτw⟩ := hsur (min a t / 2)
        ⟨by linarith, by linarith [min_le_right a t]⟩
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show s < w from hw.2))] with v hv hvw
      have h2 := hτm' hv hw hvw
      linarith [min_le_left a t]
  have hτc : ∀ v ∈ J ∩ Ioi s, ContinuousAt τ v := by
    intro v hv
    obtain ⟨h0, h1⟩ := hτI v hv
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have h2 : max a 0 < τ v := max_lt ha h0
      obtain ⟨w, hw, hτw⟩ := hsur ((max a 0 + τ v) / 2)
        ⟨by linarith [le_max_right a 0], by linarith⟩
      have hwv : w < v := (hτm'.lt_iff_lt hw hv).1 (by linarith)
      filter_upwards [hDo.mem_nhds hv, Ioi_mem_nhds hwv] with z hz hzw
      have h3 := hτm' hw hz hzw
      linarith [le_max_left a 0]
    · have h2 : τ v < min a t := lt_min ha h1
      obtain ⟨w, hw, hτw⟩ := hsur ((τ v + min a t) / 2)
        ⟨by linarith, by linarith [min_le_right a t]⟩
      have hvw : v < w := (hτm'.lt_iff_lt hv hw).1 (by linarith)
      filter_upwards [hDo.mem_nhds hv, Iio_mem_nhds hvw] with z hz hzw
      have h3 := hτm' hz hw hzw
      linarith [min_le_left a t]
  have hlate : ∀ w ∈ J, J ∩ Ioi w ∈ late J := fun w hw =>
    mem_iInf_of_mem w (mem_iInf_of_mem hw (mem_principal_self _))
  have hτt : Tendsto τ (late J) (𝓝 t) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have h2 : max a 0 < t := max_lt ha ht0
      obtain ⟨w, hw, hτw⟩ := hsur ((max a 0 + t) / 2)
        ⟨by linarith [le_max_right a 0], by linarith⟩
      filter_upwards [hlate w hw.1] with z hz
      have h3 := hτm' hw ⟨hz.1, lt_trans (show s < w from hw.2) hz.2⟩ hz.2
      linarith [le_max_left a 0]
    · filter_upwards [hlate s hsJ] with z hz
      exact (hτI z hz).2.trans ha
  have hval : ∀ z : ℂ, ContinuousAt value (pt z) := fun z =>
    (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 continuousAt_id
  have hrun : Continuous c.run := N17_2Window.continuous_run c
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℂ, u = fun v => if s < v then value (c.run (τ v)) else 0 :=
    ⟨_, rfl⟩
  have huD : ∀ v ∈ J ∩ Ioi s, u v = value (c.run (τ v)) := by
    intro v hv
    rw [hu]; exact if_pos hv.2
  have hus : u s = 0 := by rw [hu]; exact if_neg (lt_irrefl s)
  have hzH : ∀ v ∈ J ∩ Ioi s, ∃ z ∈ IGBlueprint.H, c.run (τ v) = pt z := by
    intro v hv
    obtain ⟨z, hz, h1⟩ := hhalf (hτI v hv)
    exact ⟨z, hz, h1.symm⟩
  have huH : ∀ v ∈ J ∩ Ioi s, u v ∈ IGBlueprint.H := by
    intro v hv
    obtain ⟨z, hz, h1⟩ := hzH v hv
    rw [huD v hv, h1]
    exact hz
  have hfu : ∀ v ∈ J ∩ Ioi s, Complex.exp (Ray.logPath WallU γ v) = f (u v) := by
    intro v hv
    have hvJ : v ∈ {w | Ray.live WallU γ w} := hJ ▸ hv.1
    have h1 := hpt v (hJ ▸ hv)
    unfold Ray.atPoint at h1
    have h2 := add_right_cancel h1
    rw [hve v hvJ, huD v hv]
    exact h2
  refine ⟨u, hus, ?_, huH, ?_, ?_, hfu⟩
  · intro v hv
    rcases eq_or_lt_of_le (show s ≤ v from hv.2) with h0 | h0
    · subst h0
      have h1 : J ∩ Ici s = insert s (J ∩ Ioi s) := by
        ext w
        constructor
        · rintro ⟨h2, h3⟩
          rcases eq_or_lt_of_le (show s ≤ w from h3) with h4 | h4
          · exact Or.inl h4.symm
          · exact Or.inr ⟨h2, h4⟩
        · rintro (h2 | ⟨h2, h3⟩)
          · rw [h2]; exact ⟨hsJ, le_refl s⟩
          · exact ⟨h2, le_of_lt (show s < w from h3)⟩
      rw [h1, continuousWithinAt_insert_self]
      have h2 : c.run 0 = pt 0 := hst
      have h3 : Tendsto (fun w => value (c.run (τ w))) (𝓝[J ∩ Ioi s] s) (𝓝 (value (pt 0))) := by
        rw [← h2]
        have h4 : ContinuousAt value (c.run 0) := by rw [h2]; exact hval 0
        exact h4.tendsto.comp ((hrun.tendsto 0).comp hτ0)
      show Tendsto u (𝓝[J ∩ Ioi s] s) (𝓝 (u s))
      rw [hus]
      exact h3.congr' (eventually_nhdsWithin_of_forall fun w hw => (huD w hw).symm)
    · have hvD : v ∈ J ∩ Ioi s := ⟨hv.1, h0⟩
      refine ContinuousAt.continuousWithinAt ?_
      obtain ⟨z, -, h1⟩ := hzH v hvD
      have h2 : ContinuousAt value (c.run (τ v)) := by rw [h1]; exact hval z
      have h3 : ContinuousAt (fun w => value (c.run (τ w))) v :=
        h2.comp (f := fun w => c.run (τ w)) (hrun.continuousAt.comp (hτc v hvD))
      refine h3.congr ?_
      filter_upwards [hDo.mem_nhds hvD] with w hw
      exact (huD w hw).symm
  · have h1 : c.run t = pt (x':ℂ) := hrt
    have h2 : Tendsto (fun w => value (c.run (τ w))) (late J) (𝓝 (value (c.run t))) := by
      have h3 : ContinuousAt value (c.run t) := by rw [h1]; exact hval _
      exact h3.tendsto.comp ((hrun.tendsto t).comp hτt)
    have h4 : value (c.run t) = (x':ℂ) := by rw [h1]; rfl
    rw [h4] at h2
    refine h2.congr' ?_
    filter_upwards [hlate s hsJ] with w hw
    exact (huD w hw).symm
  · filter_upwards [hlate s hsJ] with v hv
    show Complex.exp (Ray.logPath WallU γ v) + Complex.I ∈ IGBlueprint.H
    rw [hfu v hv]
    have h1 := IGBlueprint.Lib.N27_1.mem_aroundI.1 (hfm (Or.inl (huH v hv)))
    show 0 < (f (u v) + Complex.I).im
    rw [Complex.add_im, Complex.I_im]
    linarith

end Items
end IGBlueprint.Lib.N27_1.Q025
