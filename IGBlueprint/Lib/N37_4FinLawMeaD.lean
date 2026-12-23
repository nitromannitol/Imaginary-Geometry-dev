import IGBlueprint.Lib.N37_4FinLfa
import IGBlueprint.Lib.N27_1FinFlat
import IGBlueprint.Lib.N4_6PositiveReal
import IGBlueprint.Lib.N29_5FinLog

/-!
# Node 37.4, bank heights: a map of the half plane which is real on an interval

`Edge ψ J`: an injective map of the half plane into itself whose imaginary part tends to zero on the interval `J`. It has real limits on `J`,
which are strictly increasing (`Edge.exists_val`), its images of half disks contain half disks (`Edge.full`), and its derivative has an
argument which tends to zero on all of `J` (`Edge.exists_turn`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open QuantumZipper (H)
open InteractingSLE.Analysis.SchwarzHarmonic

structure Edge (ψ : ℂ → ℂ) (J : Set ℝ) : Prop where
  op : IsOpen J
  oc : OrdConnected J
  diff : DifferentiableOn ℂ ψ H
  inj : InjOn ψ H
  maps : MapsTo ψ H H
  lim : ∀ x ∈ J, Tendsto (fun z => (ψ z).im) (𝓝[H] (x : ℂ)) (𝓝 0)

namespace Edge
variable {ψ : ℂ → ℂ} {J : Set ℝ} {x : ℝ}

theorem real_ball {x r t : ℝ} : (t : ℂ) ∈ ball (x : ℂ) r ↔ t ∈ Ioo (x - r) (x + r) := by
  rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt, mem_Ioo]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem half_ne (x : ℝ) {r : ℝ} (hr : 0 < r) : (x : ℂ) + ((r / 2 : ℝ) : ℂ) * I ∈ ball (x : ℂ) r ∩ H := by
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  · show 0 < ((x : ℂ) + ((r / 2 : ℝ) : ℂ) * I).im
    simpa using hr

theorem half_conn (x r : ℝ) : IsPreconnected (ball (x : ℂ) r ∩ H) := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected

/-- **The local extension.** -/
theorem exists_ext (E : Edge ψ J) (hx : x ∈ J) : ∃ (F : ℂ → ℂ) (r : ℝ), 0 < r ∧ (∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → t ∈ J) ∧
    DifferentiableOn ℂ F (ball (x : ℂ) r) ∧ EqOn F ψ (ball (x : ℂ) r ∩ H) ∧ (∀ z ∈ ball (x : ℂ) r, z.im = 0 → (F z).im = 0) ∧
      ∀ z ∈ ball (x : ℂ) r, z.im < 0 → (F z).im < 0 := by
  obtain ⟨r, hr, hrJ⟩ := Metric.isOpen_iff.1 E.op x hx
  have hJ : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → t ∈ J := fun t ht => hrJ (by
    rw [Real.ball_eq_Ioo]; exact real_ball.1 ht)
  have hDo : IsOpen (ball (x : ℂ) r ∩ H) := isOpen_ball.inter QuantumZipper.isOpen_H
  have hdD := E.diff.mono (inter_subset_right : ball (x : ℂ) r ∩ H ⊆ H)
  have hh : InnerProductSpace.HarmonicOnNhd (fun z => (ψ z).im) (ball (x : ℂ) r ∩ H) := fun z hz => (hdD.analyticAt (hDo.mem_nhds hz)).harmonicAt_im
  have ho := harmonicOnNhd_oddExtension isOpen_ball (fun z hz => N4_1.conj_mem_ball hz) hh fun t ht =>
    (E.lim t (hJ t ht)).mono_left (nhdsWithin_mono _ inter_subset_right)
  obtain ⟨G, hG, hGr⟩ := ho.exists_analyticOnNhd_ball_re_eq
  have hGr' : ∀ z ∈ ball (x : ℂ) r, (G z).re = oddExtension (fun z => (ψ z).im) z := fun z hz => hGr hz
  obtain ⟨c, hc⟩ := AnalyticOnNhd.eq_const_of_im_eq_const (c₀ := 0) (f := fun z => ψ z - I * G z)
    (((hdD.sub ((hG.differentiableOn.mono inter_subset_left).const_mul I))).analyticOnNhd hDo) (fun z hz => by
      have := hGr' z hz.1
      rw [oddExtension_of_pos hz.2] at this
      simp [this]) hDo ⟨⟨_, half_ne x hr⟩, half_conn x r⟩
  have hz0 := half_ne x hr
  have hc0 : c.im = 0 := by
    rw [← hc _ hz0]
    have := hGr' _ hz0.1
    rw [oddExtension_of_pos hz0.2] at this
    rw [Complex.sub_im, ← this, Complex.I_mul_im, sub_self]
  have him : ∀ z, (I * G z + c).im = (G z).re := fun z => by simp [hc0]
  refine ⟨fun z => I * G z + c, r, hr, hJ, (hG.differentiableOn.const_mul I).add_const c, fun z hz => ?_, fun z hz h => ?_, fun z hz h => ?_⟩
  · have := hc _ hz
    simp only at this ⊢
    rw [← this]; ring
  · show (I * G z + c).im = 0
    rw [him, hGr' z hz, oddExtension_of_im_eq_zero h]
  · show (I * G z + c).im < 0
    rw [him, hGr' z hz, oddExtension_of_neg h, neg_lt_zero]
    exact E.maps (show 0 < ((starRingEnd ℂ) z).im by rw [Complex.conj_im]; linarith)

/-- **The values on the interval**: real limits, with a positive derivative. -/
theorem exists_val (E : Edge ψ J) : ∃ g : ℝ → ℝ, StrictMonoOn g J ∧ ContinuousOn g J ∧ ∀ x ∈ J, Tendsto ψ (𝓝[H] (x : ℂ)) (𝓝[H] (g x : ℂ)) ∧
    (∃ d : ℝ, 0 < d ∧ Tendsto (deriv ψ) (𝓝[H] (x : ℂ)) (𝓝 (d : ℂ))) ∧ ∀ ρ > 0, ∃ δ > 0, ball (g x : ℂ) δ ∩ H ⊆ ψ '' (ball (x : ℂ) ρ ∩ H) := by
  have key : ∀ x ∈ J, ∃ y : ℝ, Tendsto ψ (𝓝[H] (x : ℂ)) (𝓝[H] (y : ℂ)) := fun x hx => by
    obtain ⟨F, r, hr, -, hF, hFe, hF0, -⟩ := E.exists_ext hx
    have hxr := mem_ball_self (x := (x : ℂ)) hr
    have h1 : F x = (((F x).re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using hF0 _ hxr (Complex.ofReal_im x))
    refine ⟨(F x).re, tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩⟩
    · rw [← h1]
      refine ((hF.differentiableAt (isOpen_ball.mem_nhds hxr)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hxr)] with z h2 h3 using hFe ⟨h3, h2⟩
    · filter_upwards [self_mem_nhdsWithin] with z hz using E.maps hz
  choose! g hg using key
  have hval : ∀ x ∈ J, ∀ F : ℂ → ℂ, ∀ r > 0, (∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → t ∈ J) → DifferentiableOn ℂ F (ball (x : ℂ) r) →
      EqOn F ψ (ball (x : ℂ) r ∩ H) → ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → F t = g t := by
    intro x hx F r hr hJ hF hFe t ht
    have := Lfa.neBot_real t
    refine tendsto_nhds_unique (((hF.differentiableAt (isOpen_ball.mem_nhds ht)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
      ((hg t (hJ t ht)).mono_right nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht)] with z h2 h3 using hFe ⟨h3, h2⟩
  have hder : ∀ x ∈ J, ∃ F : ℂ → ℂ, ∃ r > 0, DifferentiableOn ℂ F (ball (x : ℂ) r) ∧ EqOn F ψ (ball (x : ℂ) r ∩ H) ∧
      (∀ z ∈ ball (x : ℂ) r, z.im = 0 → (F z).im = 0) ∧ (∀ z ∈ ball (x : ℂ) r, z.im < 0 → (F z).im < 0) ∧ F x = g x ∧
      ∃ d : ℝ, 0 < d ∧ deriv F x = d ∧ HasDerivAt g d x := by
    intro x hx
    obtain ⟨F, r, hr, hJ, hF, hFe, hF0, hFn⟩ := E.exists_ext hx
    have hxr := mem_ball_self (x := (x : ℂ)) hr
    obtain ⟨d, hd, hdF⟩ := N4_6PositiveReal.reflected_deriv_positive hr hF hF0 (fun z hz => by rw [hFe hz]; exact E.maps hz.2)
      (fun z hz w hw h => by rw [hFe hz, hFe hw] at h; exact E.inj hz.2 hw.2 h)
    have hv := hval x hx F r hr hJ hF hFe
    refine ⟨F, r, hr, hF, hFe, hF0, hFn, hv x hxr, d, hd, hdF, ?_⟩
    have h1 : HasDerivAt F (d : ℂ) (x : ℂ) := hdF ▸ (hF.differentiableAt (isOpen_ball.mem_nhds hxr)).hasDerivAt
    have h2 := h1.real_of_complex
    rw [Complex.ofReal_re] at h2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(Complex.continuous_ofReal.tendsto x).eventually (isOpen_ball.mem_nhds hxr)] with t ht
    show g t = (F t).re
    rw [hv t ht, Complex.ofReal_re]
  refine ⟨g, ?_, fun x hx => ?_, fun x hx => ⟨hg x hx, ?_, fun ρ hρ => ?_⟩⟩
  · refine strictMonoOn_of_deriv_pos E.oc.convex (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨-, -, -, -, -, -, -, -, d, -, -, h⟩ := hder x hx
      exact h.continuousAt.continuousWithinAt
    · obtain ⟨-, -, -, -, -, -, -, -, d, h0, -, h⟩ := hder x (interior_subset hx)
      rw [h.deriv]; exact h0
  · obtain ⟨-, -, -, -, -, -, -, -, d, -, -, h⟩ := hder x hx
    exact h.continuousAt.continuousWithinAt
  · obtain ⟨F, r, hr, hF, hFe, -, -, -, d, h0, h, -⟩ := hder x hx
    have hxr := mem_ball_self (x := (x : ℂ)) hr
    refine ⟨d, h0, ?_⟩
    have hc := ((hF.analyticOnNhd isOpen_ball).deriv x hxr).continuousAt.tendsto
    rw [h] at hc
    refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hxr)] with z h2 h3
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [(isOpen_ball.inter QuantumZipper.isOpen_H).mem_nhds ⟨h3, h2⟩] with w hw using hFe hw
  · obtain ⟨F, r, hr, hF, hFe, hF0, hFn, hv, d, h0, h, -⟩ := hder x hx
    have hxr := mem_ball_self (x := (x : ℂ)) hr
    have hA := hF.analyticAt (isOpen_ball.mem_nhds hxr)
    have hs := hA.hasStrictDerivAt
    have hmap := hs.map_nhds_eq (by rw [h]; exact_mod_cast h0.ne')
    have h1 : F '' (ball (x : ℂ) ρ ∩ ball (x : ℂ) r) ∈ 𝓝 (g x : ℂ) := by
      rw [← hv, ← hmap]
      exact image_mem_map (inter_mem (ball_mem_nhds _ hρ) (ball_mem_nhds _ hr))
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨δ, hδ, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := h2 hy.1
    have hy2 : 0 < (F z).im := hy.2
    have hzH : z ∈ H := by
      show 0 < z.im
      rcases lt_trichotomy z.im 0 with h3 | h3 | h3
      · exact absurd (hFn z hz.2 h3) (not_lt.2 hy2.le)
      · exact absurd (hF0 z hz.2 h3) hy2.ne'
      · exact h3
    exact ⟨z, ⟨hz.1, hzH⟩, (hFe ⟨hz.2, hzH⟩).symm⟩

/-- **An argument of the derivative which vanishes on the interval.** -/
theorem exists_turn (E : Edge ψ J) (hJ : J.Nonempty) : ∃ ω : ℂ → ℝ, ContinuousOn ω H ∧ (∀ z ∈ H, ArgOf (ω z) (deriv ψ z)) ∧
    ∀ x ∈ J, Tendsto ω (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hne : ∀ z ∈ H, deriv ψ z ≠ 0 := fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H E.diff E.inj hz
  have hcd : ContinuousOn (deriv ψ) H := (E.diff.deriv QuantumZipper.isOpen_H).continuousOn
  obtain ⟨ℓ, hℓ, hℓe⟩ := N29_5Fin.exists_log_convex (convex_halfSpace_im_gt 0) QuantumZipper.isOpen_H ⟨I, by show 0 < I.im; simp⟩ hcd hne
  obtain ⟨g, -, -, hg⟩ := E.exists_val
  -- near a point the argument is a multiple of the full turn
  have key : ∀ x ∈ J, ∃ n : ℤ, Tendsto (fun z => (ℓ z).im) (𝓝[H] (x : ℂ)) (𝓝 (n * (2 * π))) := by
    intro x hx
    obtain ⟨-, ⟨d, hd, hlim⟩, -⟩ := hg x hx
    have hsl : (d : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 hd
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.1 (hlim.eventually (isOpen_slitPlane.mem_nhds hsl))
    set S := ball (x : ℂ) r ∩ H with hS
    have h1 : ∀ z ∈ S, ∃ n : ℤ, ℓ z = Complex.log (deriv ψ z) + n * (2 * π * I) := fun z hz => by
      have h2 : cexp (ℓ z) = cexp (Complex.log (deriv ψ z)) := by rw [hℓe z hz.2, Complex.exp_log (hne z hz.2)]
      exact Complex.exp_eq_exp_iff_exists_int.1 h2
    have hcl : ContinuousOn (fun z => Complex.log (deriv ψ z)) S := fun z hz =>
      (continuousAt_clog (hb hz)).comp_continuousWithinAt ((hcd z hz.2).mono inter_subset_right)
    choose! n hn using h1
    have hnc : ContinuousOn (fun z => ((n z : ℤ) : ℝ)) S := by
      have h3 : ContinuousOn (fun z => (ℓ z - Complex.log (deriv ψ z)).im / (2 * π)) S :=
        (Complex.continuous_im.comp_continuousOn ((hℓ.mono inter_subset_right).sub hcl)).div_const _
      refine h3.congr fun z hz => ?_
      show ((n z : ℤ) : ℝ) = (ℓ z - Complex.log (deriv ψ z)).im / (2 * π)
      rw [hn z hz, add_sub_cancel_left]
      have : ((n z : ℂ) * (2 * π * I)).im = n z * (2 * π) := by simp
      rw [this, mul_div_cancel_right₀ _ (by positivity)]
    have hn2 : ContinuousOn n S := by
      have := (Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff (f := n) (s := S)).2 hnc
      exact this
    have hz0 := half_ne x hr
    have hconst : ∀ z ∈ S, n z = n _ := fun z hz => (half_conn x r).constant hn2 hz hz0
    refine ⟨n ((x : ℂ) + ((r / 2 : ℝ) : ℂ) * I), ?_⟩
    have h4 : Tendsto (fun z => (Complex.log (deriv ψ z)).im + n ((x : ℂ) + ((r / 2 : ℝ) : ℂ) * I) * (2 * π)) (𝓝[H] (x : ℂ))
        (𝓝 (n ((x : ℂ) + ((r / 2 : ℝ) : ℂ) * I) * (2 * π))) := by
      have h5 := ((Complex.continuous_im.tendsto _).comp ((continuousAt_clog hsl).tendsto.comp hlim)).add_const
        ((n ((x : ℂ) + ((r / 2 : ℝ) : ℂ) * I) : ℝ) * (2 * π))
      have h6 : (Complex.log (d : ℂ)).im = 0 := by rw [Complex.log_im, Complex.arg_ofReal_of_nonneg hd.le]
      rw [h6, zero_add] at h5
      exact h5
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) hr)] with z h5 h6
    rw [← hconst z ⟨h6, h5⟩]
    conv_rhs => rw [hn z ⟨h6, h5⟩]
    simp
  choose! n hn using key
  have hloc : ∀ x ∈ J, ∀ᶠ y in 𝓝[J] x, n y = n x := by
    intro x hx
    have h1 := (hn x hx).eventually (Metric.ball_mem_nhds _ (show (0 : ℝ) < π by positivity))
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.1 h1
    have hN : ball x r ∈ 𝓝[J] x := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)
    filter_upwards [hN, self_mem_nhdsWithin] with y hy hyJ
    have := Lfa.neBot_real y
    have hyb : (y : ℂ) ∈ ball (x : ℂ) r := real_ball.2 (by rwa [Real.ball_eq_Ioo] at hy)
    have h2 : dist ((n y : ℝ) * (2 * π)) (n x * (2 * π)) ≤ π := by
      refine le_of_tendsto ((hn y hyJ).dist tendsto_const_nhds) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hyb)] with z h3 h4
      exact le_of_lt (hb ⟨h4, h3⟩)
    rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)] at h2
    have h3 : |((n y - n x : ℤ) : ℝ)| < 1 := by push_cast; nlinarith [Real.pi_pos]
    have h4 : |n y - n x| < 1 := by exact_mod_cast h3
    linarith [Int.abs_lt_one_iff.1 h4]
  obtain ⟨x₀, hx₀⟩ := hJ
  have hnc : ContinuousOn n J := fun x hx => by
    refine tendsto_nhds_of_eventually_eq ?_
    exact hloc x hx
  have hconst : ∀ x ∈ J, n x = n x₀ := fun x hx => E.oc.isPreconnected.constant hnc hx hx₀
  refine ⟨fun z => (ℓ z).im - n x₀ * (2 * π), (Complex.continuous_im.comp_continuousOn hℓ).sub continuousOn_const, fun z hz => ?_, fun x hx => ?_⟩
  · refine ⟨hne z hz, ?_⟩
    have h1 : cexp (ℓ z) = deriv ψ z := hℓe z hz
    rw [← h1, Complex.norm_exp, cis, Complex.ofReal_exp, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨n x₀, ?_⟩
    apply Complex.ext <;> simp
  · have := (hn x hx).sub_const ((n x₀ : ℝ) * (2 * π))
    rwa [hconst x hx, sub_self] at this

end Edge
end IGBlueprint.Lib.N37_4Fin
