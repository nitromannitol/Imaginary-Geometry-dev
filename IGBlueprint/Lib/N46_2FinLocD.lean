import IGBlueprint.RegularPair
import IGBlueprint.Lib.N77_3FinChart
import IGBlueprint.Lib.N74_1Full

/-!
# Node 46.2: the chart of a slit

`slit_spec`: every simple curve off the pole has the normalized chart of `Curve.slitChart`.
`slit_real`: a real point at which such a chart is finite goes to the slit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.HydroBdry (mulH mulH_pt extended_comp isRegion_half')

/-- The normalization of the slit chart. -/
def Slit (c : Curve) (f : SphereMap) : Prop :=
  Extended f half c.traceᶜ ∧ f (pt 0) = c.start ∧ f pole = c.finish ∧ ∃ z ∈ H, ‖z‖ = 1 ∧ f (pt z) = pole

theorem mulH_pole (a : ℂ) (ha : a ≠ 0) : mulH a ha pole = pole := rfl

theorem exists_slit {c : Curve} (hs : c.Simple) (hp : pole ∉ c.trace) : ∃ f, Slit c f := by
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hcl := N74_1Full.closure_compl_trace hs
  have hne : c.start ≠ c.finish := fun h => zero_ne_one (hs h0 h1 h)
  obtain ⟨z₁, hz₁⟩ := (N74_1Full.isConnected_compl_trace hs).nonempty
  obtain ⟨g, hg, hg0, hgp⟩ := N77_3Fin.exists_chordChart (F := c.trace) (U := c.traceᶜ) (a := c.start) (b := c.finish)
    N74_1Full.isCompact_trace N74_1Full.isConnected_trace (N74_1Full.trace_nontrivial hs)
    (N77_3Fin.locConn_trace c)
    ⟨z₁, hz₁, ((N74_1Full.isConnected_compl_trace hs).isPreconnected.connectedComponentIn hz₁).symm⟩
    ⟨by rw [hcl]; trivial, fun h => h ⟨0, h0, rfl⟩⟩ ⟨by rw [hcl]; trivial, fun h => h ⟨1, h1, rfl⟩⟩ hne
  obtain ⟨_, ⟨z, hz, rfl⟩, hgz⟩ := hg.1.2.2.1.surjOn (show pole ∈ c.traceᶜ from hp)
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hn' : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
  have him : ∀ (r : ℝ) (w : ℂ), ((r : ℂ) * w).im = r * w.im := fun r w => by simp
  refine ⟨g ∘ mulH _ hn', extended_comp hg ?_ isRegion_half' fun w _ => ⟨_, mulH_pt _ _ w, ?_⟩, ?_, ?_,
    ((‖z‖⁻¹ : ℝ) : ℂ) * z, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨_, ?_, rfl⟩
      show 0 < ((‖z‖ : ℂ) * w).im
      rw [him]; exact mul_pos hn hw
    · rintro ⟨w, hw, rfl⟩
      refine ⟨pt (((‖z‖⁻¹ : ℝ) : ℂ) * w), ⟨_, ?_, rfl⟩, ?_⟩
      · show 0 < (((‖z‖⁻¹ : ℝ) : ℂ) * w).im
        rw [him]; exact mul_pos (inv_pos.2 hn) hw
      · rw [mulH_pt, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_mul]
  · exact (differentiableAt_id.const_mul ((‖z‖ : ℝ) : ℂ) : DifferentiableAt ℂ (fun v : ℂ => ((‖z‖ : ℝ) : ℂ) * v) w)
  · rw [Function.comp_apply, mulH_pt, mul_zero, hg0]
  · rw [Function.comp_apply, mulH_pole, hgp]
  · show 0 < (((‖z‖⁻¹ : ℝ) : ℂ) * z).im
    rw [him]; exact mul_pos (inv_pos.2 hn) hz
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hn.le), inv_mul_cancel₀ hn.ne']
  · rw [Function.comp_apply, mulH_pt, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne',
      Complex.ofReal_one, one_mul, hgz]

theorem slit_spec {c : Curve} (hs : c.Simple) (hp : pole ∉ c.trace) : Slit c c.slitChart :=
  Classical.epsilon_spec (p := fun f : SphereMap => Extended f half c.traceᶜ ∧ f (pt 0) = c.start ∧
    f pole = c.finish ∧ ∃ z ∈ H, ‖z‖ = 1 ∧ f (pt z) = pole) (exists_slit hs hp)

theorem pt_mem_closure {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half :=
  image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, by
    show z ∈ closure {w : ℂ | 0 < w.im}
    rw [Complex.closure_setOfPred_lt_im]; exact hz, rfl⟩

theorem contAt_value {q : Sph} (hq : q ≠ pole) : ContinuousAt value q := by
  induction q using OnePoint.rec with
  | infty => exact absurd rfl hq
  | coe z => exact N74_1Full.continuousAt_value' z

theorem pt_val {q : Sph} (hq : q ≠ pole) : pt (value q) = q := by
  induction q using OnePoint.rec with
  | infty => exact absurd rfl hq
  | coe z => rfl

/-- A finite value at a real point is off the image of the half-plane. -/
theorem slit_real {f : SphereMap} {U : Region} (hf : Extended f half U) {t : ℝ} (ht : f (pt t) ≠ pole) :
    f (pt t) ∉ U := by
  intro hU
  obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hf.1.2.2.1.surjOn hU
  have hzi : 0 < z.im := hz
  have hho : IsOpen H := QuantumZipper.isOpen_H
  have hca : ContinuousAt f (pt z) := hf.1.2.2.2.1.continuousAt (hf.1.1.1.mem_nhds ⟨z, hz, rfl⟩)
  have hfz : f (pt z) ≠ pole := by rw [he]; exact ht
  have hev : ∀ᶠ w in 𝓝 z, w ∈ H ∧ f (pt w) ≠ pole :=
    (show ∀ᶠ w in 𝓝 z, w ∈ H from hho.mem_nhds hz).and ((hca.comp OnePoint.continuous_coe.continuousAt).eventually_ne hfz)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set δ := min ε (z.im / 2) with hδ
  have hδ0 : 0 < δ := lt_min hε (by linarith)
  have hb' : ∀ w ∈ ball z δ, w ∈ H ∧ f (pt w) ≠ pole := fun w hw => hb w (ball_subset_ball (min_le_left _ _) hw)
  have hd : DifferentiableOn ℂ (localCoord f) (ball z δ) := fun w hw =>
    (hf.1.2.2.2.2 w ⟨w, (hb' w hw).1, rfl⟩ (hb' w hw).2).differentiableWithinAt
  have hi : InjOn (localCoord f) (ball z δ) := fun a ha b hb₁ hab => by
    have h2 : f (pt a) = f (pt b) := by
      rw [← pt_val (hb' a ha).2, ← pt_val (hb' b hb₁).2]; exact congrArg pt hab
    exact OnePoint.coe_injective (hf.1.2.2.1.injOn ⟨a, (hb' a ha).1, rfl⟩ ⟨b, (hb' b hb₁).1, rfl⟩ h2)
  have hop : IsOpen (localCoord f '' ball z δ) :=
    QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hd hi isOpen_ball subset_rfl
  -- points near the real point go near the same value
  have hmem : localCoord f t ∈ localCoord f '' ball z δ :=
    ⟨z, mem_ball_self hδ0, congrArg value he⟩
  have hcw : ContinuousWithinAt (fun w : ℂ => localCoord f w) H t := by
    refine ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w : ℂ => f (pt w)) (contAt_value ht) ?_
    exact ((hf.2 (pt t) (pt_mem_closure (by simp))).comp OnePoint.continuous_coe.continuousWithinAt
      fun w hw => subset_closure ⟨w, hw, rfl⟩)
  have hne : (𝓝[H] (t : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    show (t : ℂ) ∈ closure {w : ℂ | 0 < w.im}
    rw [Complex.closure_setOfPred_lt_im]; simp
  have hnp : ∀ᶠ w in 𝓝[H] (t : ℂ), f (pt w) ≠ pole := by
    have : ContinuousWithinAt (fun w : ℂ => f (pt w)) H t :=
      (hf.2 (pt t) (pt_mem_closure (by simp))).comp OnePoint.continuous_coe.continuousWithinAt
        fun w hw => subset_closure ⟨w, hw, rfl⟩
    exact this.eventually_ne ht
  have hnear : ∀ᶠ w in 𝓝[H] (t : ℂ), w ∈ ball (t : ℂ) (z.im / 2) :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by linarith))
  obtain ⟨w, h1, h2, h3, h4⟩ := ((hcw.eventually (hop.mem_nhds hmem)).and
    (hnp.and (hnear.and self_mem_nhdsWithin))).exists
  obtain ⟨y, hy, hyw⟩ := h1
  have h5 : pt y = pt w := hf.1.2.2.1.injOn ⟨y, (hb' y hy).1, rfl⟩ ⟨w, h4, rfl⟩ (by
    rw [← pt_val (hb' y hy).2, ← pt_val h2]; exact congrArg pt hyw)
  have h6 : y = w := OnePoint.coe_injective h5
  have h7 : |(y - z).im| < z.im / 2 := (Complex.abs_im_le_norm _).trans_lt
    ((mem_ball_iff_norm.1 hy).trans_le (min_le_right _ _))
  have h8 : |(w - t).im| < z.im / 2 := (Complex.abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 h3)
  rw [h6] at h7
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h7 h8
  rw [abs_lt] at h7 h8
  linarith [h7.1, h8.2]

end IGBlueprint.Lib.N46_2Fin
