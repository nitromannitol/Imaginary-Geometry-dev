import IGBlueprint.Lib.G19Mean
import IGBlueprint.Lib.N25_6ArbitraryAimedPhase
import IGBlueprint.Lib.N21_2FinKoebe

/-!
At a boundary point of a conformal map into the exterior of the trace whose extended boundary values lie on the trace,
the disc coordinate of the trace continues as a bank. A point of a curve other than its tip has its neighbourhood on
the curve already at an earlier time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.G19

open IGBlueprint IGBlueprint.Lib.N21_3

set_option quotPrecheck false in
local notation "U" => {z : ℂ | 0 < z.im}

theorem arc_near {η : ℝ → ℂ} (hc : Continuous η) {q : ℂ} {T : ℝ} (hq : η T ≠ q) :
    ∃ t0 < T, ∃ δ > (0:ℝ),
      insert 0 (η '' Iic T) ∩ ball q δ ⊆ insert 0 (η '' Iic t0) := by
  obtain ⟨e, he, hne⟩ := Metric.eventually_nhds_iff_ball.1
    ((hc.continuousAt (x := T)).eventually (isOpen_compl_singleton.mem_nhds hq))
  set t0 := T - e / 2 with ht0
  have hK : IsCompact (η '' Icc t0 T) := isCompact_Icc.image hc
  have hqK : q ∉ η '' Icc t0 T := by
    rintro ⟨r, hr, hrq⟩
    refine hne r ?_ hrq
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl _ hqK
  refine ⟨t0, by linarith, δ, hδ, ?_⟩
  rintro x ⟨rfl | ⟨r, hr, rfl⟩, hx⟩
  · exact mem_insert _ _
  · rcases le_total r t0 with h | h
    · exact mem_insert_of_mem _ ⟨r, h, rfl⟩
    · exact absurd ⟨r, ⟨h, hr⟩, rfl⟩ (hball hx)

theorem bank_at {a : PlaneRay} (he : a.generated) (t : ℝ) {z : ℂ} {f fb : ℂ → ℂ} {ξ R : ℝ}
    (hR : 0 < R) (hfd : DifferentiableOn ℂ f U) (hfi : InjOn f U)
    (hfbc : ContinuousOn fb {w : ℂ | 0 ≤ w.im}) (hfbe : EqOn fb f U)
    (hm : ∀ w ∈ U, f w - z ∈ a.exterior t)
    (hb : ∀ x : ℝ, |x - ξ| < R → fb x - z ∈ a.trace t) :
    ∃ Φ : ℂ → ℂ, Bank (fun w => a.jCoord t (f w - z)) Φ ξ := by
  have hrd := Lib.N21_2Fin.rd he t
  set G : ℂ → ℂ := fun w => a.jCoord t (f w - z) with hG
  set H0 : ℂ → ℂ := fun w => G ((ξ:ℂ) + w) with hH0
  have hu : ∀ w ∈ halfDisk R, (ξ:ℂ) + w ∈ U := fun w hw => by
    have h : 0 < w.im := hw.1
    show 0 < ((ξ:ℂ) + w).im
    simpa using h
  have hmem : ∀ w ∈ halfDisk R, H0 w ∈ (Lib.N21_3.puncDisc : Set ℂ) := fun w hw =>
    jCoord_mem hrd (hm _ (hu w hw))
  have hd : DifferentiableOn ℂ H0 (halfDisk R) := by
    refine (differentiableOn_jCoord hrd).comp ?_ fun w hw => hm _ (hu w hw)
    exact (hfd.comp ((differentiableOn_const _).add differentiableOn_id) hu).sub_const z
  have h0 : ∀ w ∈ halfDisk R, H0 w ≠ 0 := fun w hw => (hmem w hw).2
  have h1 : ∀ w ∈ halfDisk R, ‖H0 w‖ < 1 := fun w hw => mem_ball_zero_iff.1 (hmem w hw).1
  have hi : InjOn H0 (halfDisk R) := by
    intro x hx y hy h
    have h2 := Lib.N21_2Fin.injOn_jCoord he t (hm _ (hu x hx)) (hm _ (hu y hy)) h
    have h3 : f ((ξ:ℂ) + x) = f ((ξ:ℂ) + y) := sub_left_inj.1 h2
    exact add_left_cancel (hfi (hu x hx) (hu y hy) h3)
  have hmod : ∀ y ∈ Ioo (-R) R, Tendsto (fun w => ‖H0 w‖) (𝓝[halfDisk R] (y : ℂ)) (𝓝 1) := by
    intro y hy
    have hy' : |(ξ + y) - ξ| < R := by
      rw [add_sub_cancel_left]
      exact abs_lt.2 hy
    refine Lib.N25_6.reciprocal_norm_limit hrd (f := fun w => f ((ξ:ℂ) + w) - z)
      (y := pt (fb ((ξ + y : ℝ) : ℂ) - z)) (mem_image_of_mem pt (hb _ hy'))
      (eventually_mem_nhdsWithin.mono fun w hw => hm _ (hu w hw)) ?_
    have hx : (((ξ + y : ℝ)) : ℂ) ∈ {w : ℂ | 0 ≤ w.im} := by simp
    have hcont : Tendsto (fun w : ℂ => fb ((ξ:ℂ) + w)) (𝓝[halfDisk R] (y:ℂ))
        (𝓝 (fb ((ξ + y : ℝ) : ℂ))) := by
      refine (hfbc _ hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have h : Tendsto (fun w : ℂ => (ξ:ℂ) + w) (𝓝 (y:ℂ)) (𝓝 ((ξ:ℂ) + y)) :=
          (continuous_const.add continuous_id).tendsto _
        rw [Complex.ofReal_add]
        exact h.mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun w hw =>
          le_of_lt (show (0:ℝ) < ((ξ:ℂ) + w).im from hu w hw)
    have h2 : Tendsto (fun w : ℂ => f ((ξ:ℂ) + w) - z) (𝓝[halfDisk R] (y:ℂ))
        (𝓝 (fb ((ξ + y : ℝ) : ℂ) - z)) := by
      refine (hcont.sub_const z).congr' (eventually_mem_nhdsWithin.mono fun w hw => ?_)
      rw [hfbe (hu w hw)]
    exact (OnePoint.continuous_coe.tendsto _).comp h2
  obtain ⟨r, hr, -, Φ, l, hl, hΦ, hGΦ, hre, him⟩ := reflect_unit hR hd h0 h1 hi hmod
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff l).1 hl
  have hsh : ∀ w ∈ ball (ξ:ℂ) r, w - ξ ∈ ball (0:ℂ) r := fun w hw => by
    rw [mem_ball_zero_iff, ← dist_eq_norm]
    exact hw
  refine ⟨fun w => Φ (w - ξ) + θ * I, r, hr, ?_, fun w hw => ?_, fun s hs => ?_, ?_⟩
  · exact (hΦ.comp (differentiableOn_id.sub_const _) hsh).add_const _
  · have hw' : w - ξ ∈ halfDisk r := by
      refine ⟨?_, hsh w hw.1⟩
      have h : 0 < w.im := hw.2
      show 0 < (w - ξ).im
      simpa using h
    have h := hGΦ _ hw'
    simp only [hH0, add_sub_cancel] at h
    rw [exp_add, hθ, mul_comm]
    exact h
  · have h := hsh _ hs
    rw [← ofReal_sub, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at h
    have h2 := hre _ h
    rw [ofReal_sub] at h2
    simp [h2]
  · have h := him 0 (by simpa using hr)
    have hfun : deriv (fun w => Φ (w - ξ) + θ * I) (ξ:ℂ) = deriv Φ 0 := by
      rw [deriv_add_const, deriv_comp_sub_const, sub_self]
    rw [hfun]
    simpa using h

end IGBlueprint.Lib.G19
