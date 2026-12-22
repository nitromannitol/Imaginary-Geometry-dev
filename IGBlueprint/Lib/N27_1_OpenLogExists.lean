import IGBlueprint.Lib.N27_1Pieces2
import IGBlueprint.Lib.N27_1_NormPairs
import IGBlueprint.Lib.N21_3ExtLog
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1
open IGBlueprint.Lib.N21_3
namespace Items

variable {s x' : ℝ} {e : Side} {b : PlaneRay} {f g : ℂ → ℂ} {a : ℂ → ℝ} {δ θ : ℂ → ℝ}

private theorem sub_const_of_exp {V : Set ℂ} (hV : IsPreconnected V) {m n : ℂ → ℂ}
    (hm : ContinuousOn m V) (hn : ContinuousOn n V)
    (h : ∀ z ∈ V, Complex.exp (m z) = Complex.exp (n z)) {z w : ℂ} (hz : z ∈ V) (hw : w ∈ V) :
    m z - n z = m w - n w := by
  have h1 : ∀ y ∈ V, ∃ k : ℤ, m y - n y = k * (2 * π * I) := by
    intro y hy
    refine Complex.exp_eq_one_iff.1 ?_
    rw [Complex.exp_sub, h y hy, div_self (Complex.exp_ne_zero _)]
  have h2 : ∀ y ∈ V, (m y - n y).re = 0 ∧ ∃ k : ℤ, (m y - n y).im = k * (2*π) := by
    intro y hy
    obtain ⟨k, hk⟩ := h1 y hy
    rw [hk]
    refine ⟨by simp, k, by simp⟩
  have h3 : (m z - n z).im = (m w - n w).im :=
    const_of_turns hV (Complex.continuous_im.comp_continuousOn (hm.sub hn))
      (fun y hy => (h2 y hy).2) hz hw
  exact Complex.ext ((h2 z hz).1.trans (h2 w hw).1.symm) h3

/-- IG 27.1 piece 2.07: the logarithm of the disk coordinate, open at both endpoints. -/
theorem openLogExists {v : ℂ} (hg : DiskData b s f a g δ θ)
    (hfar : FarGerm x' g v) (hside : x' ∈ e.ray) :
    ∃ q, OpenLog b s x' g v δ q := by
  obtain ⟨hgd, hgi, hgm, -, -, hδc, hδa, -, hδ0, -, -, R, G, hR, hGd, hGe, hG0, l, hl, hGl⟩ :=
    hg
  obtain ⟨hv, hvg, R', G', hR', hG'd, hG'e, hG'x, hG'D⟩ := hfar
  set U : ℝ := b.U s with hU
  have hHo : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  have hx'0 : x' ≠ 0 := by
    intro h0
    have h1 : 0 < e.sign * x' := hside
    rw [h0, mul_zero] at h1
    exact lt_irrefl _ h1
  have hg0 : ∀ z ∈ IGBlueprint.H, g z ≠ 0 := fun z hz h0 => (hgm hz).2 h0
  have hg1 : ∀ z ∈ IGBlueprint.H, ‖g z‖ < 1 := fun z hz =>
    mem_ball_zero_iff.1 (hgm hz).1
  have hv0 : v ≠ 0 := fun h0 => hv.2 h0
  have hv1 : ‖v‖ < 1 := mem_ball_zero_iff.1 hv.1
  set q0 : ℂ → ℂ := fun z => ((-Real.log ‖g z‖ : ℝ) : ℂ) + ((-U - δ z : ℝ) : ℂ) * I with hq0
  have hq0re : ∀ z, (q0 z).re = -Real.log ‖g z‖ := fun z => by simp [hq0]
  have hq0im : ∀ z, (q0 z).im = -U - δ z := fun z => by simp [hq0]
  have hq0e : ∀ z ∈ IGBlueprint.H, Complex.exp (-(U:ℂ)*I - q0 z) = g z := by
    intro z hz
    have h1 : -(U:ℂ)*I - q0 z = ((Real.log ‖g z‖ : ℝ) : ℂ) + ((δ z : ℝ) : ℂ) * I := by
      rw [hq0]
      push_cast
      ring
    rw [h1, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (norm_pos_iff.2 (hg0 z hz))]
    exact ((hδa z hz).2).symm
  have hq0c : ContinuousOn q0 IGBlueprint.H := by
    have h1 : ContinuousOn (fun z => Real.log ‖g z‖) IGBlueprint.H :=
      hgd.continuousOn.norm.log fun z hz => norm_ne_zero_iff.2 (hg0 z hz)
    exact (Complex.continuous_ofReal.comp_continuousOn h1.neg).add
      ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub hδc)).mul
        continuousOn_const)
  -- a local logarithm of a germ with a nonzero centre value
  have hloc : ∀ (c : ℂ) (H1 : ℂ → ℂ) (ρ : ℝ), 0 < ρ → DifferentiableOn ℂ H1 (ball c ρ) →
      H1 c ≠ 0 → ∃ r > 0, r ≤ ρ ∧
        DifferentiableOn ℂ (fun z => Complex.log (H1 z / H1 c)) (ball c r) ∧
        ∀ z ∈ ball c r, Complex.exp (Complex.log (H1 z / H1 c)) = H1 z / H1 c := by
    intro c H1 ρ hρ hd h0
    have hc : ContinuousAt H1 c :=
      (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).continuousAt
    have h1 : Tendsto (fun z => H1 z / H1 c) (𝓝 c) (𝓝 1) := by
      have := hc.tendsto.div_const (H1 c)
      rwa [div_self h0] at this
    have h2 : ∀ᶠ z in 𝓝 c, H1 z / H1 c ∈ slitPlane ∧ z ∈ ball c ρ := by
      refine Filter.Eventually.and ?_ (ball_mem_nhds _ hρ)
      exact h1.eventually (isOpen_slitPlane.mem_nhds (Or.inl (by simp)))
    obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1 h2
    refine ⟨min r ρ, lt_min hr hρ, min_le_right _ _, ?_, ?_⟩
    · intro z hz
      have h3 := hrs z (ball_subset_ball (min_le_left _ _) hz)
      exact (((hd.differentiableAt (isOpen_ball.mem_nhds h3.2)).div_const _).clog
        h3.1).differentiableWithinAt
    · intro z hz
      exact Complex.exp_log (slitPlane_ne_zero (hrs z (ball_subset_ball (min_le_left _ _) hz)).1)
  have hcis : G 0 = Complex.exp (-(U:ℂ)*I) := by
    rw [hG0]
    show Complex.exp (((-U : ℝ) : ℂ) * I) = _
    push_cast
    ring_nf
  have hG00 : G 0 ≠ 0 := hcis ▸ Complex.exp_ne_zero _
  have hG'0 : G' x' ≠ 0 := hG'x ▸ hv0
  obtain ⟨r1, hr1, hr1R, hq1d, hq1e⟩ := hloc 0 G R hR hGd hG00
  obtain ⟨r2, hr2, hr2R, hq2d, hq2e⟩ := hloc x' G' R' hR' hG'd hG'0
  set ρ1 : ℝ := min r1 (|x'|/2) with hρ1
  set ρ2 : ℝ := min r2 (|x'|/2) with hρ2
  have hx'p : 0 < |x'| := abs_pos.2 hx'0
  have hρ10 : 0 < ρ1 := lt_min hr1 (half_pos hx'p)
  have hρ20 : 0 < ρ2 := lt_min hr2 (half_pos hx'p)
  have hdisj : ∀ z : ℂ, z ∈ ball (0:ℂ) ρ1 → z ∉ ball (x':ℂ) ρ2 := by
    intro z h1 h2
    have h3 := mem_ball.1 h1
    have h4 := mem_ball.1 h2
    have h5 := dist_triangle_left (0:ℂ) (x':ℂ) z
    rw [dist_comm (0:ℂ) (x':ℂ), dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at h5
    linarith [min_le_right r1 (|x'|/2), min_le_right r2 (|x'|/2)]
  have hb1 : ball (0:ℂ) ρ1 ⊆ ball (0:ℂ) r1 := ball_subset_ball (min_le_left _ _)
  have hb2 : ball (x':ℂ) ρ2 ⊆ ball (x':ℂ) r2 := ball_subset_ball (min_le_left _ _)
  set q1 : ℂ → ℂ := fun z => -Complex.log (G z / G 0) with hq1
  have hq1e' : ∀ z ∈ ball (0:ℂ) ρ1, Complex.exp (-(U:ℂ)*I - q1 z) = G z := by
    intro z hz
    have h1 : -(U:ℂ)*I - q1 z = -(U:ℂ)*I + Complex.log (G z / G 0) := by
      rw [hq1]
      ring
    rw [h1, Complex.exp_add, hq1e z (hb1 hz), ← hcis, mul_div_cancel₀ _ hG00]
  -- the germ at `x'` with the branch which matches the launch
  have hz2 : (x':ℂ) + ((ρ2/2 : ℝ) : ℂ) * I ∈ ball (x':ℂ) ρ2 ∩ IGBlueprint.H := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hρ20)]
      exact half_lt_self hρ20
    · show 0 < ((x':ℂ) + ((ρ2/2 : ℝ) : ℂ) * I).im
      rw [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
      exact half_pos hρ20
  set z2 : ℂ := (x':ℂ) + ((ρ2/2 : ℝ) : ℂ) * I with hz2d
  set m2 : ℂ → ℂ := fun z => -(U:ℂ)*I - Complex.log v - Complex.log (G' z / G' x') with hm2
  set c2 : ℂ := q0 z2 - m2 z2 with hc2
  set q2 : ℂ → ℂ := fun z => m2 z + c2 with hq2
  have hm2e : ∀ z ∈ ball (x':ℂ) ρ2, Complex.exp (-(U:ℂ)*I - m2 z) = G' z := by
    intro z hz
    have h1 : -(U:ℂ)*I - m2 z = Complex.log v + Complex.log (G' z / G' x') := by
      rw [hm2]
      ring
    rw [h1, Complex.exp_add, Complex.exp_log hv0, hq2e z (hb2 hz), ← hG'x,
      mul_div_cancel₀ _ hG'0]
  have hc2e : Complex.exp c2 = 1 := by
    have h1 := hm2e z2 hz2.1
    have h2 := hq0e z2 hz2.2
    rw [hG'e ⟨ball_subset_ball ((min_le_left _ _).trans hr2R) hz2.1, hz2.2⟩,
      ← h2] at h1
    have h3 : c2 = (-(U:ℂ)*I - m2 z2) - (-(U:ℂ)*I - q0 z2) := by rw [hc2]; ring
    rw [h3, Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
  have hq2e' : ∀ z ∈ ball (x':ℂ) ρ2, Complex.exp (-(U:ℂ)*I - q2 z) = G' z := by
    intro z hz
    have h1 : -(U:ℂ)*I - q2 z = (-(U:ℂ)*I - m2 z) - c2 := by
      rw [hq2]
      ring
    rw [h1, Complex.exp_sub, hc2e, div_one, hm2e z hz]
  have hq2d' : DifferentiableOn ℂ q2 (ball (x':ℂ) ρ2) :=
    ((differentiableOn_const _).sub (hq2d.mono hb2)).add_const c2
  have hq1d' : DifferentiableOn ℂ q1 (ball (0:ℂ) ρ1) := (hq1d.mono hb1).neg
  have hHball : ∀ (c ρ : ℝ), Convex ℝ (ball (c:ℂ) ρ ∩ IGBlueprint.H) := fun c ρ =>
    (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have hG1 : ball (0:ℂ) ρ1 ⊆ ball (0:ℂ) R := hb1.trans (ball_subset_ball hr1R)
  have hG2 : ball (x':ℂ) ρ2 ⊆ ball (x':ℂ) R' := hb2.trans (ball_subset_ball hr2R)
  -- agreement with the launch logarithm on the two half balls
  have hag2 : ∀ z ∈ ball (x':ℂ) ρ2 ∩ IGBlueprint.H, q2 z = q0 z := by
    intro z hz
    have h1 : (-(U:ℂ)*I - q2 z) - (-(U:ℂ)*I - q0 z) =
        (-(U:ℂ)*I - q2 z2) - (-(U:ℂ)*I - q0 z2) := by
      refine sub_const_of_exp (hHball x' ρ2).isPreconnected
        (continuousOn_const.sub (hq2d'.continuousOn.mono inter_subset_left))
        (continuousOn_const.sub (hq0c.mono inter_subset_right)) (fun w hw => ?_) hz hz2
      simp only [Pi.sub_apply]
      rw [hq2e' w hw.1, hq0e w hw.2]
      exact hG'e ⟨hG2 hw.1, hw.2⟩
    have h2 : q2 z2 = q0 z2 := by
      rw [hq2]
      simp only [hc2]
      ring
    rw [h2] at h1
    linear_combination -h1
  have hag1 : ∀ z ∈ ball (0:ℂ) ρ1 ∩ IGBlueprint.H, q1 z = q0 z := by
    intro z hz
    have h0H : Convex ℝ (ball (0:ℂ) ρ1 ∩ IGBlueprint.H) := by simpa using hHball 0 ρ1
    have h1 : ∀ w ∈ ball (0:ℂ) ρ1 ∩ IGBlueprint.H,
        (-(U:ℂ)*I - q1 w) - (-(U:ℂ)*I - q0 w) = q0 z - q1 z := by
      intro w hw
      have h2 := sub_const_of_exp h0H.isPreconnected
        (m := fun y => -(U:ℂ)*I - q1 y) (n := fun y => -(U:ℂ)*I - q0 y)
        (continuousOn_const.sub (hq1d'.continuousOn.mono inter_subset_left))
        (continuousOn_const.sub (hq0c.mono inter_subset_right)) (fun y hy => by
          rw [hq1e' y hy.1, hq0e y hy.2]
          exact hGe ⟨hG1 hy.1, hy.2⟩) hw hz
      rw [h2]
      ring
    have hnb : (𝓝[ball (0:ℂ) ρ1 ∩ IGBlueprint.H] (0:ℂ)).NeBot := by
      apply mem_closure_iff_nhdsWithin_neBot.1
      refine isOpen_ball.inter_closure ⟨mem_ball_self hρ10, ?_⟩
      rw [show IGBlueprint.H = {w : ℂ | 0 < w.im} from rfl, Complex.closure_setOf_lt_im]
      show (0:ℝ) ≤ (0:ℂ).im
      simp
    -- both logarithms tend to zero at the launch point
    have hlim1 : Tendsto q1 (𝓝[ball (0:ℂ) ρ1 ∩ IGBlueprint.H] (0:ℂ)) (𝓝 0) := by
      have h2 : ContinuousAt q1 0 :=
        (hq1d'.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ10))).continuousAt
      have h3 : q1 0 = 0 := by
        rw [hq1]
        simp [div_self hG00]
      have h4 := h2.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ball (0:ℂ) ρ1 ∩ IGBlueprint.H))
      rwa [h3] at h4
    have hlim0 : Tendsto q0 (𝓝[ball (0:ℂ) ρ1 ∩ IGBlueprint.H] (0:ℂ)) (𝓝 0) := by
      have h2 : Tendsto g (𝓝[ball (0:ℂ) ρ1 ∩ IGBlueprint.H] (0:ℂ)) (𝓝 (G 0)) := by
        have h3 : Tendsto G (𝓝[ball (0:ℂ) ρ1 ∩ IGBlueprint.H] (0:ℂ)) (𝓝 (G 0)) :=
          ((hGd.differentiableAt (isOpen_ball.mem_nhds
            (mem_ball_self hR))).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        refine h3.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact hGe ⟨hG1 hy.1, hy.2⟩
      have h4 : Tendsto (fun y => Real.log ‖g y‖)
          (𝓝[ball (0:ℂ) ρ1 ∩ IGBlueprint.H] (0:ℂ)) (𝓝 0) := by
        have h5 : ‖G 0‖ = 1 := by
          rw [hG0]
          exact Complex.norm_exp_ofReal_mul_I _
        have h6 := h2.norm.log (by rw [h5]; exact one_ne_zero)
        rwa [h5, Real.log_one] at h6
      have h7 : Tendsto δ (𝓝[ball (0:ℂ) ρ1 ∩ IGBlueprint.H] (0:ℂ)) (𝓝 (-U)) :=
        hδ0.mono_left (nhdsWithin_mono _ inter_subset_right)
      have h8 := ((Complex.continuous_ofReal.tendsto _).comp h4.neg).add
        (((Complex.continuous_ofReal.tendsto _).comp (h7.const_sub (-U))).mul_const I)
      simpa [hq0, Function.comp_def] using h8
    have h9 : Tendsto (fun w => (-(U:ℂ)*I - q1 w) - (-(U:ℂ)*I - q0 w))
        (𝓝[ball (0:ℂ) ρ1 ∩ IGBlueprint.H] (0:ℂ)) (𝓝 0) := by
      have := (hlim1.const_sub (-(U:ℂ)*I)).sub (hlim0.const_sub (-(U:ℂ)*I))
      simpa using this
    have h10 : Tendsto (fun w => (-(U:ℂ)*I - q1 w) - (-(U:ℂ)*I - q0 w))
        (𝓝[ball (0:ℂ) ρ1 ∩ IGBlueprint.H] (0:ℂ)) (𝓝 (q0 z - q1 z)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (h1 w hw).symm
    have h11 := tendsto_nhds_unique h10 h9
    exact (sub_eq_zero.1 h11).symm
  -- the glued function
  set q : ℂ → ℂ := fun z => if z ∈ ball (0:ℂ) ρ1 then q1 z
    else if z ∈ ball (x':ℂ) ρ2 then q2 z else q0 z with hq
  have hqH : ∀ z ∈ IGBlueprint.H, q z = q0 z := by
    intro z hz
    rw [hq]
    by_cases h1 : z ∈ ball (0:ℂ) ρ1
    · simp only [if_pos h1]
      exact hag1 z ⟨h1, hz⟩
    by_cases h2 : z ∈ ball (x':ℂ) ρ2
    · simp only [if_neg h1, if_pos h2]
      exact hag2 z ⟨h2, hz⟩
    · simp only [if_neg h1, if_neg h2]
  have hq1q : ∀ z ∈ ball (0:ℂ) ρ1, q =ᶠ[𝓝 z] q1 := by
    intro z hz
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [hq]
    simp only [if_pos hw]
  have hq2q : ∀ z ∈ ball (x':ℂ) ρ2, q =ᶠ[𝓝 z] q2 := by
    intro z hz
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [hq]
    simp only [if_neg (fun h => hdisj w h hw), if_pos hw]
  -- derivative of the launch logarithm
  have hq0d : ∀ z ∈ IGBlueprint.H, DifferentiableAt ℂ q z ∧ deriv q z ≠ 0 := by
    intro z hz
    have hgz : DifferentiableOn ℂ g IGBlueprint.H := hgd
    obtain ⟨ρ, hρ, hρH⟩ := Metric.isOpen_iff.1 hHo z hz
    obtain ⟨r, hr, hrρ, hmd, hme⟩ := hloc z g ρ hρ (hgz.mono hρH) (hg0 z hz)
    set m : ℂ → ℂ := fun w => q0 z - Complex.log (g w / g z) with hm
    have hme' : ∀ w ∈ ball z r, Complex.exp (-(U:ℂ)*I - m w) = g w := by
      intro w hw
      have h1 : -(U:ℂ)*I - m w = (-(U:ℂ)*I - q0 z) + Complex.log (g w / g z) := by
        rw [hm]
        ring
      rw [h1, Complex.exp_add, hq0e z hz, hme w hw, mul_div_cancel₀ _ (hg0 z hz)]
    have hbH : ball z r ⊆ IGBlueprint.H := (ball_subset_ball hrρ).trans hρH
    have hmz : m z = q0 z := by
      rw [hm]
      simp [div_self (hg0 z hz)]
    have hqm : q =ᶠ[𝓝 z] m := by
      filter_upwards [ball_mem_nhds z hr] with w hw
      have h1 : (-(U:ℂ)*I - q0 w) - (-(U:ℂ)*I - m w) =
          (-(U:ℂ)*I - q0 z) - (-(U:ℂ)*I - m z) := by
        refine sub_const_of_exp (convex_ball z r).isPreconnected
          (continuousOn_const.sub (hq0c.mono hbH))
          (continuousOn_const.sub ((differentiableOn_const _).sub hmd).continuousOn)
          (fun y hy => ?_) hw (mem_ball_self hr)
        simp only [Pi.sub_apply]
        rw [hq0e y (hbH hy), hme' y hy]
      rw [hmz, sub_self] at h1
      rw [hqH w (hbH hw)]
      linear_combination -h1
    have hmd' : DifferentiableAt ℂ m z :=
      (((differentiableOn_const _).sub hmd) : DifferentiableOn ℂ m (ball z r)).differentiableAt
        (ball_mem_nhds z hr)
    have hqd : DifferentiableAt ℂ q z := hmd'.congr_of_eventuallyEq hqm
    refine ⟨hqd, fun h0 => ?_⟩
    have h1 : HasDerivAt g (Complex.exp (-(U:ℂ)*I - q z) * -deriv q z) z := by
      refine ((hqd.hasDerivAt.const_sub (-(U:ℂ)*I)).cexp).congr_of_eventuallyEq ?_
      filter_upwards [hHo.mem_nhds hz] with w hw
      rw [hqH w hw]
      exact (hq0e w hw).symm
    rw [h0, neg_zero, mul_zero] at h1
    exact QuantumZipper.CA.deriv_ne_zero_of_injOn hHo hgd hgi hz h1.deriv
  have hderiv_of : ∀ (h H1 : ℂ → ℂ) (c : ℂ) (ρ : ℝ), c ∈ ball c ρ →
      DifferentiableOn ℂ h (ball c ρ) → (∀ z ∈ ball c ρ, Complex.exp (-(U:ℂ)*I - h z) = H1 z) →
      deriv H1 c ≠ 0 → deriv h c ≠ 0 := by
    intro h H1 c ρ hc hd he hne h0
    have hda := hd.differentiableAt (isOpen_ball.mem_nhds hc)
    have h1 : HasDerivAt H1 (Complex.exp (-(U:ℂ)*I - h c) * -deriv h c) c := by
      refine ((hda.hasDerivAt.const_sub (-(U:ℂ)*I)).cexp).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hc] with w hw
      exact (he w hw).symm
    rw [h0, neg_zero, mul_zero] at h1
    exact hne h1.deriv
  have h0b : (0:ℂ) ∈ ball (0:ℂ) ρ1 := mem_ball_self hρ10
  have hxb : (x':ℂ) ∈ ball (x':ℂ) ρ2 := mem_ball_self hρ20
  have hq00 : q 0 = 0 := by
    rw [(hq1q 0 h0b).eq_of_nhds, hq1]
    simp [div_self hG00]
  have hqx : Complex.exp (-(U:ℂ)*I - q x') = v := by
    rw [(hq2q x' hxb).eq_of_nhds, hq2e' _ hxb, hG'x]
  have hends : ∀ z ∈ ends x', z = 0 ∨ z = x' ∨ z ∈ IGBlueprint.H := fun z hz => hz
  -- the values of the exponential on the three parts
  have hval0 : ‖Complex.exp (-(U:ℂ)*I - q 0)‖ = 1 := by
    rw [hq00, sub_zero, Complex.norm_exp]
    simp
  have hvalH : ∀ z ∈ IGBlueprint.H, Complex.exp (-(U:ℂ)*I - q z) = g z := fun z hz => by
    rw [hqH z hz]
    exact hq0e z hz
  have hinj : InjOn q (ends x') := by
    intro z hz w hw hzw
    have h1 : Complex.exp (-(U:ℂ)*I - q z) = Complex.exp (-(U:ℂ)*I - q w) := by rw [hzw]
    rcases hends z hz with rfl | rfl | hz' <;> rcases hends w hw with rfl | rfl | hw'
    · rfl
    · rw [hqx] at h1
      rw [h1] at hval0
      exact absurd hval0 hv1.ne
    · rw [hvalH w hw'] at h1
      rw [h1] at hval0
      exact absurd hval0 (hg1 w hw').ne
    · rw [hqx] at h1
      rw [← h1] at hval0
      exact absurd hval0 hv1.ne
    · rfl
    · rw [hqx, hvalH w hw'] at h1
      exact absurd ⟨w, hw', h1.symm⟩ hvg
    · rw [hvalH z hz'] at h1
      rw [← h1] at hval0
      exact absurd hval0 (hg1 z hz').ne
    · rw [hqx, hvalH z hz'] at h1
      exact absurd ⟨z, hz', h1⟩ hvg
    · rw [hvalH z hz', hvalH w hw'] at h1
      exact hgi hz' hw' h1
  refine ⟨q, ⟨ball (0:ℂ) ρ1 ∪ ball (x':ℂ) ρ2 ∪ IGBlueprint.H,
    (isOpen_ball.union isOpen_ball).union hHo, ?_, ?_⟩, hinj, ?_, hq00, ?_, ?_, hqx⟩
  · intro z hz
    rcases hends z hz with rfl | rfl | hz'
    · exact Or.inl (Or.inl h0b)
    · exact Or.inl (Or.inr hxb)
    · exact Or.inr hz'
  · rintro z ((hz | hz) | hz)
    · exact ((hq1d'.differentiableAt (isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq
        (hq1q z hz)).differentiableWithinAt
    · exact ((hq2d'.differentiableAt (isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq
        (hq2q z hz)).differentiableWithinAt
    · exact (hq0d z hz).1.differentiableWithinAt
  · intro z hz
    rcases hends z hz with rfl | rfl | hz'
    · rw [(hq1q 0 h0b).deriv_eq]
      refine hderiv_of q1 G 0 ρ1 h0b hq1d' hq1e' ?_
      rw [hGl]
      exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hl.ne') I_ne_zero) hG00
    · rw [(hq2q x' hxb).deriv_eq]
      exact hderiv_of q2 G' x' ρ2 hxb hq2d' hq2e' hG'D
    · exact (hq0d z hz').2
  · rintro z (rfl | hz)
    · show 0 < (q x').re
      have h1 := congrArg (‖·‖) hqx
      simp only [Complex.norm_exp] at h1
      have h2 : (-(U:ℂ)*I - q x').re = -(q x').re := by simp
      rw [h2] at h1
      have h3 : Real.exp (-(q x').re) < 1 := h1 ▸ hv1
      rw [Real.exp_lt_one_iff] at h3
      linarith
    · show 0 < (q z).re
      rw [hqH z hz, hq0re]
      linarith [Real.log_neg (norm_pos_iff.2 (hg0 z hz)) (hg1 z hz)]
  · intro z hz
    exact ⟨hvalH z hz, by rw [hqH z hz, hq0im]⟩

end Items
end IGBlueprint.Lib.N27_1.Q025
