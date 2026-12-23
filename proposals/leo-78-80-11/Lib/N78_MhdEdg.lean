import IGBlueprint.Lib.N79_1PosStaRef
import IGBlueprint.Lib.N27_3_Match
import IGBlueprint.Lib.N27_1FinRdB
import IGBlueprint.Lib.N6_4FieldMob

/-!
# Node 78.1, `held_off_self`: the argument of a chart is bounded near a straight edge

`turn_bound`: an injective map of a half disc into the half-plane which takes the diameter to the real line has a derivative whose
argument is bounded near `0`. `chart_bound`: so has the chart of a domain with a straight edge at a point of the edge, also when this
point is the end of the chart (then `-1/z` takes it to a finite point).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Mhd

open IGBlueprint
open IGBlueprint.Lib.N79_1PosSta (inv inv_spec inv_diff inv_inj inv_edge chart_pt chart_diff chart_inj isOpen_half4 half4_near near_bot)

/-- Two arguments of one map without zeros differ by a constant on a connected open set. -/
theorem arg_const {S : Set ℂ} (hS : IsOpen S) (hp : IsPreconnected S) {θ ψ : ℂ → ℝ} {w : ℂ → ℂ} (hθ : ContinuousOn θ S)
    (hψ : ContinuousOn ψ S) (h1 : ∀ z ∈ S, ArgOf (θ z) (w z)) (h2 : ∀ z ∈ S, ArgOf (ψ z) (w z)) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) :
    θ a - ψ a = θ b - ψ b := by
  have k := N78_Member.const_of_exp_eq_one hS hp (φ := fun z => ((θ z - ψ z : ℝ) : ℂ) * Complex.I)
    ((Complex.continuous_ofReal.comp_continuousOn (hθ.sub hψ)).mul continuousOn_const) (fun z hz => by
      obtain ⟨j, hj⟩ := N27_3.argOf_sub (h1 z hz) (h2 z hz)
      rw [hj, Complex.exp_eq_one_iff]
      exact ⟨j, by unfold fullTurn; push_cast; ring⟩) ha hb
  exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero k)

/-- The half disc of radius `ε`. -/
theorem half_open (ε : ℝ) : IsOpen (halfDisk ε) := QuantumZipper.isOpen_H.inter isOpen_ball
theorem half_conv (ε : ℝ) : IsPreconnected (halfDisk ε) :=
  ((convex_halfSpace_im_gt 0).inter (convex_ball 0 ε)).isPreconnected

/-- **The derivative of a map with a straight edge keeps its argument bounded near a point of the edge.** -/
theorem turn_bound {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (halfDisk 4)) (hi : InjOn h (halfDisk 4)) (hH : MapsTo h (halfDisk 4) H)
    (hl : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) 4 → Tendsto (fun z => (h z).im) (𝓝[H] (x : ℂ)) (𝓝 0)) {θ : ℂ → ℝ}
    (hθ : ContinuousOn θ (halfDisk 4)) {c : ℂ} (h1 : ∀ z ∈ halfDisk 4, ArgOf (θ z) (c * deriv h z)) :
    ∃ ε > 0, ∃ C, ∀ z ∈ halfDisk ε, |θ z| ≤ C := by
  obtain ⟨G, g1, g2, -, g4, -, -⟩ := N27_4.flat_reflect hd hi hH hl
  obtain ⟨d, hd0, hd1⟩ := g4 0 (by norm_num)
  rw [Complex.ofReal_zero] at hd1
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 4 := mem_ball_self (by norm_num)
  have hc : ContinuousAt (deriv G) 0 := (g1.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds m0)
  have hs : ∀ᶠ z in 𝓝 (0 : ℂ), deriv G z ∈ Complex.slitPlane := hc.eventually (Complex.isOpen_slitPlane.mem_nhds (by
    rw [hd1]; exact Complex.ofReal_mem_slitPlane.2 hd0))
  obtain ⟨ε, he, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hs.and (isOpen_ball.mem_nhds m0))
  have hsub : halfDisk ε ⊆ halfDisk 4 := fun z hz => ⟨hz.1, (hb z hz.2).2⟩
  have hc0 : c ≠ 0 := by
    have : ((Complex.I : ℂ)) ∈ halfDisk 4 := ⟨by show 0 < Complex.I.im; simp, by simp⟩
    exact left_ne_zero_of_mul (h1 _ this).1
  have hder : ∀ z ∈ halfDisk 4, deriv h z = deriv G z := fun z hz =>
    (Filter.eventuallyEq_of_mem (isOpen_half4.mem_nhds hz) fun u hu => (g2 hu).symm).deriv_eq
  have hz0 : ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ halfDisk ε := by
    refine ⟨by show 0 < (((ε / 2 : ℝ) : ℂ) * Complex.I).im; simp [he], ?_⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  set z₀ := ((ε / 2 : ℝ) : ℂ) * Complex.I
  set ψ : ℂ → ℝ := fun z => c.arg + (deriv G z).arg with hψ
  have hψc : ContinuousOn ψ (halfDisk ε) := continuousOn_const.add fun z hz =>
    ((Complex.continuousAt_arg (hb z hz.2).1).comp_continuousWithinAt
      (((g1.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds (hb z hz.2).2)).continuousWithinAt))
  have h2 : ∀ z ∈ halfDisk ε, ArgOf (ψ z) (c * deriv h z) := fun z hz => by
    rw [hder z (hsub hz)]
    exact N27_3.argOf_mul (N6_4.argOf_arg hc0) (N6_4.argOf_arg (Complex.slitPlane_ne_zero (hb z hz.2).1))
  refine ⟨ε, he, |θ z₀ - ψ z₀| + 2 * π, fun z hz => ?_⟩
  have h3 := arg_const (half_open ε) (half_conv ε) (hθ.mono hsub) hψc (fun z hz => h1 z (hsub hz)) h2 hz hz0
  have e : θ z = (θ z₀ - ψ z₀) + ψ z := by linarith
  rw [e]
  have k1 := Complex.abs_arg_le_pi c
  have k2 := Complex.abs_arg_le_pi (deriv G z)
  have k3 : |ψ z| ≤ 2 * π := (abs_add_le _ _).trans (by linarith)
  exact (abs_add_le _ _).trans (by linarith)

/-- The same for the argument of the inverse map. -/
theorem turn_bound_inv {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (halfDisk 4)) (hi : InjOn h (halfDisk 4)) (hH : MapsTo h (halfDisk 4) H)
    (hl : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) 4 → Tendsto (fun z => (h z).im) (𝓝[H] (x : ℂ)) (𝓝 0)) {θ : ℂ → ℝ}
    (hθ : ContinuousOn θ (halfDisk 4)) {c : ℂ} (hc : c ≠ 0) (h1 : ∀ z ∈ halfDisk 4, ArgOf (θ z) (c / deriv h z)) :
    ∃ ε > 0, ∃ C, ∀ z ∈ halfDisk ε, |θ z| ≤ C := by
  obtain ⟨ε, he, C, hC⟩ := turn_bound hd hi hH hl (θ := fun z => c.arg - θ z) (continuousOn_const.sub hθ) (c := 1) fun z hz => by
    have h2 := N27_1Fin.argOf_div' (N6_4.argOf_arg hc) (h1 z hz)
    have h3 := (h1 z hz).1
    have h4 : deriv h z ≠ 0 := fun h => h3 (by rw [h, div_zero])
    rwa [div_div_cancel₀ hc, ← one_mul (deriv h z)] at h2
  refine ⟨ε, he, C + |c.arg|, fun z hz => ?_⟩
  have := hC z hz
  calc |θ z| = |-(c.arg - θ z) + c.arg| := by ring_nf
    _ ≤ |-(c.arg - θ z)| + |c.arg| := abs_add_le _ _
    _ ≤ _ := by rw [abs_neg]; linarith

variable {f : SphereMap} {B : Set ℂ} {x y' : Sph}

/-- At a point of the edge other than the beginning, `-1` over the inverse of the chart has imaginary part tending to 0. -/
theorem flip_edge (hf : ChordChart f (pt '' B) x y') {w0 : ℂ} (h0 : w0 ∉ B) (hx : x ≠ pt w0) :
    Tendsto (fun w => (-1 / inv f w).im) (𝓝[B] w0) (𝓝 0) := by
  have im1 : ∀ ζ : ℂ, (-1 / ζ).im = ζ.im / Complex.normSq ζ := fun ζ => by
    rw [neg_div, one_div, Complex.neg_im, Complex.inv_im]; ring
  have hpos : ∀ᶠ w in 𝓝[B] w0, 0 < (-1 / inv f w).im := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have h : 0 < (inv f w).im := (inv_spec hf hw).1
    rw [im1]
    exact div_pos h (Complex.normSq_pos.2 fun h' => by rw [h'] at h; simp at h)
  refine tendsto_order.2 ⟨fun a ha => hpos.mono fun w hw => ha.trans hw, fun e he => ?_⟩
  set K : Set ℂ := {ζ : ℂ | e * Complex.normSq ζ ≤ ζ.im} with hK
  have hKb : ∀ ζ ∈ K, 0 ≤ ζ.im ∧ ‖ζ‖ ≤ 1 / e := fun ζ hζ => by
    have h1 : e * Complex.normSq ζ ≤ ζ.im := hζ
    refine ⟨(mul_nonneg he.le (Complex.normSq_nonneg _)).trans h1, ?_⟩
    rw [Complex.normSq_eq_norm_sq] at h1
    have h2 := (Complex.im_le_norm ζ)
    rw [le_div_iff₀ he]
    by_contra h3
    have h4 := norm_nonneg ζ
    rcases h4.eq_or_lt with h5 | h5
    · rw [← h5] at h3; norm_num at h3
    · nlinarith
  have hKc : IsCompact K := Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_const.mul Complex.continuous_normSq) Complex.continuous_im)
    (isBounded_iff_forall_norm_le.2 ⟨1 / e, fun ζ hζ => (hKb ζ hζ).2⟩)
  have hKs : pt '' K ⊆ closure half := by
    rintro p ⟨z, hz, rfl⟩
    exact N4_5.pt_mem_closure_half (hKb z hz).1
  have h2 : pt w0 ∉ f '' (pt '' K) := by
    rintro ⟨p, ⟨z, hz, rfl⟩, h⟩
    rcases (hKb z hz).1.eq_or_lt with h3 | h3
    · have h4 : e * Complex.normSq z ≤ z.im := hz
      have h5 : z = 0 := by
        rw [← h3] at h4
        exact Complex.normSq_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h4 he) (Complex.normSq_nonneg _))
      rw [h5, hf.2.1] at h
      exact hx h
    · obtain ⟨h3, h4⟩ := chart_pt hf h3
      exact h0 (OnePoint.coe_injective (h4.symm.trans h) ▸ h3)
  have h3 : IsClosed (f '' (pt '' K)) := ((hKc.image OnePoint.continuous_coe).image_of_continuousOn (hf.1.2.mono hKs)).isClosed
  have h4 : ∀ᶠ w in 𝓝 w0, pt w ∉ f '' (pt '' K) :=
    (OnePoint.continuous_coe.tendsto w0).eventually (h3.isOpen_compl.mem_nhds h2)
  filter_upwards [nhdsWithin_le_nhds h4, self_mem_nhdsWithin] with w h5 h6
  by_contra h7
  obtain ⟨h8, h9⟩ := inv_spec hf h6
  refine h5 ⟨pt (inv f w), ⟨_, ?_, rfl⟩, by rw [(chart_pt hf h8).2, h9]⟩
  have h10 : 0 < Complex.normSq (inv f w) := Complex.normSq_pos.2 fun h' => by
    have h8 : 0 < (inv f w).im := h8
    rw [h'] at h8; simp at h8
  rw [im1, not_lt, le_div_iff₀ h10] at h7
  exact h7

/-- **The argument of a chart, read at a straight edge of the domain, is bounded near a point of the edge.** -/
theorem chart_bound (hf : ChordChart f (pt '' B) x y') {τ : ℂ → ℝ} (hτ : Lift H (localCoord f) τ) {a b : ℂ} (ha : a ≠ 0)
    (hin : ∀ z ∈ halfDisk 4, a * z + b ∈ B) (hout : ∀ t : ℝ, |t| < 4 → a * t + b ∉ B)
    (hxy : (∀ t : ℝ, |t| < 4 → y' ≠ pt (a * t + b)) ∨ ∀ t : ℝ, |t| < 4 → x ≠ pt (a * t + b)) :
    ∃ ε > 0, ∃ C, ∀ z ∈ halfDisk ε, |τ (inv f (a * z + b))| ≤ C := by
  set L : ℂ → ℂ := fun z => a * z + b with hL
  have hLd : Differentiable ℂ L := by fun_prop
  have hLi : Function.Injective L := fun u v h => mul_left_cancel₀ ha (add_right_cancel h)
  set g : ℂ → ℂ := fun z => inv f (L z) with hg
  have gd : DifferentiableOn ℂ g (halfDisk 4) := (inv_diff hf).comp hLd.differentiableOn hin
  have gi : InjOn g (halfDisk 4) := fun u hu v hv h => hLi (inv_inj hf (hin u hu) (hin v hv) h)
  have gH : MapsTo g (halfDisk 4) H := fun z hz => (inv_spec hf (hin z hz)).1
  have hab : ∀ {t : ℝ}, (t : ℂ) ∈ ball (0 : ℂ) 4 → |t| < 4 := fun {t} h => by rwa [mem_ball_zero_iff, Complex.norm_real] at h
  have hto : ∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) 4 → Tendsto L (𝓝[H] (t : ℂ)) (𝓝[B] (L t)) := fun t ht => by
    rw [← half4_near ht]
    exact tendsto_nhdsWithin_iff.2 ⟨(hLd.continuous.tendsto _).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono hin⟩
  have hθ : ContinuousOn (fun z => τ (g z)) (halfDisk 4) := hτ.1.comp gd.continuousOn gH
  have hder : ∀ z ∈ halfDisk 4, deriv (localCoord f) (g z) * deriv g z = a := fun z hz => by
    have d1 := ((chart_diff hf).differentiableAt (QuantumZipper.isOpen_H.mem_nhds (gH hz))).hasDerivAt
    have d2 := (gd.differentiableAt (isOpen_half4.mem_nhds hz)).hasDerivAt
    have d3 : HasDerivAt (localCoord f ∘ g) a z := by
      have h : HasDerivAt L a z := by
        have h := ((hasDerivAt_id z).const_mul a).add_const b
        rwa [mul_one] at h
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_half4.mem_nhds hz] with u hu using (inv_spec hf (hin u hu)).2
    exact (d1.comp z d2).unique d3
  have hne : ∀ z ∈ halfDisk 4, deriv g z ≠ 0 := fun z hz h => ha (by rw [← hder z hz, h, mul_zero])
  have hA : ∀ z ∈ halfDisk 4, ArgOf (τ (g z)) (a / deriv g z) := fun z hz => by
    rw [← hder z hz, mul_div_cancel_right₀ _ (hne z hz)]; exact hτ.2 _ (gH hz)
  rcases hxy with hy | hx
  · exact turn_bound_inv gd gi gH (fun t ht => (inv_edge hf (hout t (hab ht)) (hy t (hab ht))).comp (hto t ht)) hθ ha hA
  have g0 : ∀ z ∈ halfDisk 4, g z ≠ 0 := fun z hz h => by
    have h1 : 0 < (g z).im := gH hz
    rw [h] at h1; simp at h1
  set k : ℂ → ℂ := fun z => -1 / g z with hk
  have kd : DifferentiableOn ℂ k (halfDisk 4) := (differentiableOn_const _).div gd g0
  have kH : MapsTo k (halfDisk 4) H := fun z hz => by
    have h : 0 < (g z).im := gH hz
    show 0 < (-1 / g z).im
    rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos h (Complex.normSq_pos.2 (g0 z hz))
  have ki : InjOn k (halfDisk 4) := fun u hu v hv h => gi hu hv (by
    have h1 : -1 / g u = -1 / g v := h
    rw [div_eq_div_iff (g0 u hu) (g0 v hv)] at h1
    linear_combination h1)
  have kc : ContinuousOn (fun z => (k z).arg) (halfDisk 4) := fun z hz =>
    (Complex.continuousAt_arg (Or.inr (ne_of_gt (show 0 < (k z).im from kH hz)))).comp_continuousWithinAt (kd.continuousOn z hz)
  obtain ⟨ε, he, C, hC⟩ := turn_bound_inv kd ki kH
    (fun t ht => (flip_edge hf (hout t (hab ht)) (hx t (hab ht))).comp (hto t ht))
    (θ := fun z => τ (g z) - ((k z).arg + (k z).arg)) (hθ.sub (kc.add kc)) ha fun z hz => by
      have k0 : k z ≠ 0 := div_ne_zero (by norm_num) (g0 z hz)
      have h1 := N27_1Fin.argOf_div' (hA z hz) (N27_3.argOf_mul (N6_4.argOf_arg k0) (N6_4.argOf_arg k0))
      have d : deriv k z = deriv g z / g z ^ 2 := by
        have h := (((gd.differentiableAt (isOpen_half4.mem_nhds hz)).hasDerivAt).inv (g0 z hz)).const_mul (-1)
        have h2 : HasDerivAt k (-1 * (-deriv g z / g z ^ 2)) z := by
          refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
          show -1 / g u = -1 * (g u)⁻¹
          rw [div_eq_mul_inv]
        rw [h2.deriv]; ring
      have e : a / deriv g z / (k z * k z) = a / deriv k z := by
        rw [d]
        have := g0 z hz; have := hne z hz
        show a / deriv g z / (-1 / g z * (-1 / g z)) = _
        field_simp
      rwa [e] at h1
  refine ⟨min ε 4, lt_min he (by norm_num), C + 2 * π, fun z hz => ?_⟩
  have h1 := hC z ⟨hz.1, ball_subset_ball (min_le_left _ _) hz.2⟩
  have k1 := Complex.abs_arg_le_pi (k z)
  calc |τ (g z)| = |(τ (g z) - ((k z).arg + (k z).arg)) + ((k z).arg + (k z).arg)| := by ring_nf
    _ ≤ |τ (g z) - ((k z).arg + (k z).arg)| + |(k z).arg + (k z).arg| := abs_add_le _ _
    _ ≤ C + 2 * π := add_le_add h1 ((abs_add_le _ _).trans (by linarith))

end IGBlueprint.Lib.N78_Mhd
