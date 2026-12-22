import IGBlueprint.Lib.N27_4_ExposedRead
import IGBlueprint.Lib.N27_4CorridorMatchActual
import IGBlueprint.Lib.N27_4SingleTipLimit

/-! The joint mean matches the gate word at an exposed tip (Node 27.4, card 125). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem matched_tip {a : Stage} (ha : InnerStage a) {s : ℝ≥0} (hs : 0 < s)
    {k c d x δ r : ℝ} {w v : Word} {M J : HField}
    (hm : SlitRead k w s a M c) (ho : ExposedRead a s M J)
    (hr : 0 < r) (hv : ∀ u ∈ Ioo (x - r) (x + r), u ≠ x →
      v.heights k u = (if u < x then -lam k else lam k) + (c + d))
    {K : Set ℂ} {f τ : ℂ → ℂ} (hf : MapsTo f H (H \ fillH (a.track s)))
    (hx : Tendsto f (𝓝[H] (x : ℂ)) (𝓝 (a.η s)))
    {u : ℝ} (he : EqOn τ (fun z => ConformalImage.mapOut (fillH (a.track s)) (f z) - (u : ℂ)) H)
    (hδ : 0 < δ) (ht : R16.IsRealBoundaryConformal τ x δ) (htx : τ (x : ℂ) = 0)
    (hl : ∀ t ∈ Ioo (x - δ) (x + δ),
      Tendsto (fun z => (Restart.canonDerivLog (fillH (a.track s)) (f z)).im -
        (Restart.canonDerivLog K (f z)).im) (𝓝[H] (t : ℂ)) (𝓝 0)) :
    ∃ ε > 0, ∀ t ∈ Ioo (x - ε) (x + ε),
      Tendsto (fun z => (hvalue J (f z) + d) - chi k * (-(Restart.canonDerivLog K (f z)).im) -
        v.mean k z) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  obtain ⟨ρ, hρ, hodd⟩ := ho
  obtain ⟨l, hl0, hfree⟩ := hm.2 (eta_mem_H_of_pos ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1
    ha.2.2.2.2.2.1 ha.2.2.2.2.2.2 hs)
  obtain ⟨-, -, -, -, -, i6, -, i8⟩ := slit_inverse ha hs
  have hball : ∀ t ∈ Ioo (x - δ) (x + δ), (t : ℂ) ∈ ball (x : ℂ) δ := fun t h1 => by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hxm : x ∈ Ioo (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
  have hτ : ∀ t ∈ Ioo (x - δ) (x + δ), Tendsto τ (𝓝[H] (t : ℂ)) (𝓝 (τ (t : ℂ))) := fun t h1 => by
    have h2 : ContinuousWithinAt τ (QuantumZipper.Hbar ∩ ball (x : ℂ) δ) (t : ℂ) :=
      ht.2.1 (t : ℂ) ⟨(Complex.ofReal_im t).ge, hball t h1⟩
    refine h2.tendsto.mono_left (nhdsWithin_le_iff.2 ?_)
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (hball t h1))] with z h3 h4
    exact ⟨(show 0 < z.im from h3).le, h4⟩
  have hu : u = a.W s := by
    have h1 : Tendsto f (𝓝[H] (x : ℂ)) (𝓝[H \ fillH (a.track s)] (a.η s)) :=
      tendsto_nhdsWithin_iff.2 ⟨hx, eventually_mem_nhdsWithin.mono fun z hz => hf hz⟩
    have h2 := (i8.comp h1).sub (hτ x hxm)
    rw [htx, sub_zero] at h2
    have h3 : Tendsto (fun _ : ℂ => (u : ℂ) - (a.W s : ℂ)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
      refine h2.congr' (eventually_mem_nhdsWithin.mono fun z hz => ?_)
      have h4 : τ z = ConformalImage.mapOut (fillH (a.track s)) (f z) - (u : ℂ) := he hz
      change ConformalImage.mapOut (fillH (a.track s)) (f z) - (a.W s : ℂ) - τ z = _
      rw [h4]
      ring
    haveI : (𝓝[H] (x : ℂ)).NeBot := N27_4CapBoundary.neBot_nhdsWithin_H (Complex.ofReal_im x).ge
    have h5 := tendsto_nhds_unique h3 tendsto_const_nhds
    exact Complex.ofReal_injective (sub_eq_zero.1 h5.symm)
  have hτf : ∀ z ∈ H, τ z = slitForward a s (f z) := fun z hz => by
    have h4 : τ z = ConformalImage.mapOut (fillH (a.track s)) (f z) - (u : ℂ) := he hz
    rw [h4, hu]
    rfl
  have hcr : Tendsto (fun t : ℝ => τ (t : ℂ)) (𝓝 x) (𝓝 (τ (x : ℂ))) := by
    have h2 : ContinuousWithinAt τ (QuantumZipper.Hbar ∩ ball (x : ℂ) δ) (x : ℂ) :=
      ht.2.1 (x : ℂ) ⟨(Complex.ofReal_im x).ge, hball x hxm⟩
    refine h2.tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨Complex.continuous_ofReal.tendsto x, ?_⟩)
    filter_upwards [Ioo_mem_nhds hxm.1 hxm.2] with t h1
    exact ⟨(Complex.ofReal_im t).ge, hball t h1⟩
  obtain ⟨ε₀, hε₀, hb⟩ := Metric.tendsto_nhds_nhds.1 hcr (min l (ρ / 2))
    (lt_min hl0 (half_pos hρ))
  refine ⟨min ε₀ (min δ r), lt_min hε₀ (lt_min hδ hr), fun t h1 => ?_⟩
  have m1 := min_le_left ε₀ (min δ r)
  have m2 := min_le_right ε₀ (min δ r)
  have m3 := min_le_left δ r
  have h2 : t ∈ Ioo (x - min δ r) (x + min δ r) := ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have h3 : t ∈ Ioo (x - δ) (x + δ) := ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have h4 : ‖τ (t : ℂ)‖ < min l (ρ / 2) := by
    have h5 := hb (x := t) (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
    rwa [htx, dist_zero_right] at h5
  have T2 := tendsto_singleTip_mean_matched (k := k) (c_gate := c + d) hl0 hr hδ hfree hv ht htx h2
    (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt (h4.trans_le (min_le_left _ _))))
  have hmem : ∀ᶠ z in 𝓝[H] (t : ℂ), τ z ∈ halfDisk (ρ / 2) := by
    have h5 : τ (t : ℂ) ∈ ball (0 : ℂ) (ρ / 2) := by
      rw [mem_ball_zero_iff]
      exact h4.trans_le (min_le_right _ _)
    filter_upwards [hτ t h3 (Metric.isOpen_ball.mem_nhds h5), eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (hball t h3))] with z h6 h7 h8
    exact ⟨ht.2.2.2.1 ⟨h7, h8⟩, h6⟩
  have him : Tendsto (fun z => (τ z).im) (𝓝[H] (t : ℂ)) (𝓝 0) := by
    have h5 := (Complex.continuous_im.tendsto _).comp (hτ t h3)
    rw [ht.2.2.1 (t : ℂ) (hball t h3) (Complex.ofReal_im t)] at h5
    exact h5
  have T1 := tendsto_zero_of_oddAcross_and_im_zero hρ hodd hmem him
  have T := (T1.add T2).sub ((hl t h3).const_mul (chi k))
  rw [add_zero, mul_zero, sub_zero] at T
  refine T.congr' (eventually_mem_nhdsWithin.mono fun z hz => ?_)
  have e1 : a.unzip s (τ z) = f z := by
    rw [hτf z hz]
    exact i6 (hf hz)
  have e2 : hvalue M (f z) = (a.reword w s).mean k (τ z) -
      chi k * (Restart.canonDerivLog (fillH (a.track s)) (f z)).im + c := by
    rw [hτf z hz]
    exact hm.1 (hf hz)
  simp only [e1, e2]
  ring

end IGBlueprint.Lib.N27_4
