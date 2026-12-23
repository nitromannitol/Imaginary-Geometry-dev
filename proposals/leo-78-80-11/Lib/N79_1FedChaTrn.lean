import IGBlueprint.Lib.N79_1FedChaRef
import IGBlueprint.Lib.N79_1FedChaCap
import IGBlueprint.Lib.N79_1FedChaStr
import IGBlueprint.Lib.N21_1DiskLog

/-!
# `ChartStep`: reading the cap in the strip, and the turning

`Lk`: the chart `Υ = i J (G (capT z))` on the half disc at `x₁`, with `G` the lifted inverse radial map. `Lk.read`: the clause `read`.
`Lk.turning`: the turning of the reference chart is the sum of the turnings of the inverse radial map, of the opening and of the inverse of `Υ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N79_1Fed.Cha

open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverLog)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2FinLaw (argMul argInv argDiv isOpen_H convex_H)

variable {I : AnnularCut} {J : ℂ → ℂ} {N : Set ℂ} {α : ℝ → ℝ} {d : ℝ} {o : Opening} {W : Angle} {s : ℝ≥0} {Υ : ℂ → ℂ} {x₁ δ : ℝ}

/-- The chart read through the cover. -/
structure Lk (I : AnnularCut) (J : ℂ → ℂ) (N : Set ℂ) (α : ℝ → ℝ) (d : ℝ) (o : Opening) (W : Angle) (s : ℝ≥0) (Υ : ℂ → ℂ) (x₁ δ : ℝ) :
    Prop where
  edge : Edge I J N α d
  gen : AllGen W
  val : o.valid
  good : Good Υ x₁ δ
  sub : ∀ z ∈ ball (x₁ : ℂ) δ, ‖z‖ < o.R
  low : ∀ z ∈ ball (x₁ : ℂ) δ, 0 ≤ z.im → (radialCoverInv W s (capT o z)).im < d
  eq : ∀ z ∈ ball (x₁ : ℂ) δ, 0 ≤ z.im → Υ z = Complex.I * J (radialCoverInv W s (capT o z))
  real : (radialCoverInv W s (capT o x₁)).im = 0
  log : Tendsto (fun u : ℂ => (logDeriv D (radialInv W s) (-(s : ℝ)) (Complex.exp (Complex.I * u))).im - (radialCoverInv W s u - u).re)
      (𝓝[H] (capT o x₁)) (𝓝 0)

theorem back_I (w : ℂ) : -Complex.I * (Complex.I * w) = w := by
  rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

variable (L : Lk I J N α d o W s Υ x₁ δ)
include L

theorem Lk.ball3 {z : ℂ} (hz : z ∈ ball (x₁ : ℂ) δ) : z ∈ ball (0 : ℂ) (3 * o.R) := by
  rw [mem_ball_zero_iff]; linarith [L.sub z hz, L.val.2.1]

theorem Lk.up {z : ℂ} (hz : z ∈ ball (x₁ : ℂ) δ) (h : 0 < z.im) : 0 < (radialCoverInv W s (capT o z)).im :=
  (radialCoverInv_spec L.gen.cont (L.gen.gen0 s)).2.2.2.1 (show capT o z ∈ H from cap_up L.val (L.ball3 hz) h)

/-- **The clause `read`.** -/
theorem Lk.read {z : ℂ} (hz : z ∈ ball (x₁ : ℂ) δ) (h : 0 < z.im) : -Complex.I * Υ z = J (radialCoverInv W s (capT o z)) ∧
    -Complex.I * Υ z ∈ I.openStrip ∧ stubMap I (-Complex.I * Υ z) = radialInv W s (o.f z) ∧
      refArg I (-Complex.I * Υ z) = (radialCoverInv W s (capT o z)).re := by
  have h1 := L.up hz h
  have h2 := L.low z hz h.le
  have e : -Complex.I * Υ z = J (radialCoverInv W s (capT o z)) := by rw [L.eq z hz h.le, back_I]
  obtain ⟨h3, h4⟩ := L.edge.inside _ (L.edge.sub _ h1.le h2) h1
  rw [e]
  refine ⟨rfl, h3, ?_, L.edge.arg h1 h2⟩
  rw [h4, (radialCoverInv_spec L.gen.cont (L.gen.gen0 s)).2.2.2.2.2.1 _ (cap_up L.val (L.ball3 hz) h).le, cap_exp L.val (L.ball3 hz)]

/-- **The turning.** -/
theorem Lk.turning {A : ℂ → ℝ} (a1 : ContinuousOn A (ball (x₁ : ℂ) δ)) (a2 : ∀ z ∈ ball (x₁ : ℂ) δ, ArgOf (A z) (deriv Υ z)) (a3 : A x₁ = 0)
    {z : ℂ} (hz : z ∈ ball (x₁ : ℂ) δ) (h : 0 < z.im) :
    refTurn I (-Complex.I * Υ z) - π / 2 = (logDeriv D (radialInv W s) (-(s : ℝ)) (o.f z)).im + (o.dlift z).im - A z := by
  have hxB : (x₁ : ℂ) ∈ ball (x₁ : ℂ) δ := mem_ball_self L.good.cht.pos
  have hx3 := L.ball3 hxB
  let B : Set ℂ := H ∩ ball (x₁ : ℂ) δ
  have hBo : IsOpen B := isOpen_H.inter isOpen_ball
  have hBc : IsPreconnected B := (convex_H.inter (convex_ball _ _)).isPreconnected
  obtain ⟨l1, -, l3⟩ := N21_1Pair.radialInv_logDeriv_spec (RadSew.contW L.gen.cont s)
  have hinv : DifferentiableOn ℂ (radialInv W s) D := (L.gen.gen0 s).2.1
  obtain ⟨-, d1, -, d3⟩ := N24_1.opening_log_specs o L.val.2.1 L.val.2.2.1
  have hfd : ∀ z ∈ B, HasDerivAt o.f (deriv o.f z) z := fun z hz =>
    ((N24_1.opening_full_disk o (im_pos L.val)).1.differentiableAt (isOpen_H.mem_nhds hz.1)).hasDerivAt
  have hfc : ContinuousOn o.f B := fun z hz => (hfd z hz).continuousAt.continuousWithinAt
  have hD : ∀ z ∈ B, o.f z ∈ D := fun z hz => f_disc L.val hz.1
  have hYc : ContinuousOn (fun z => -Complex.I * Υ z) (ball (x₁ : ℂ) δ) := continuousOn_const.mul L.good.cht.diff.continuousOn
  let K : ℂ → ℝ := fun z => refTurn I (-Complex.I * Υ z) - π / 2 - (logDeriv D (radialInv W s) (-(s : ℝ)) (o.f z)).im - (o.dlift z).im + A z
  have hKc : ContinuousOn K B := by
    refine (((((L.edge.turn.1.comp (hYc.mono inter_subset_right) fun z hz => (L.read hz.2 hz.1).2.1).sub continuousOn_const).sub ?_).sub ?_).add
      (a1.mono inter_subset_right))
    · exact Complex.continuous_im.comp_continuousOn (l1.continuousOn.comp hfc hD)
    · exact Complex.continuous_im.comp_continuousOn (d1.continuousOn.mono fun z hz => L.ball3 hz.2)
  have hKz : ∀ z ∈ B, ∃ n : ℤ, K z = n * fullTurn := fun z hz => by
    obtain ⟨-, r2, -, -⟩ := L.read hz.2 hz.1
    have hY := (L.good.cht.diff.differentiableAt (isOpen_ball.mem_nhds hz.2)).hasDerivAt
    have h1 := HasDerivAt.comp z (h := fun z => -Complex.I * Υ z)
      ((L.edge.hol.differentiableAt ((strip_open I).mem_nhds r2)).hasDerivAt) (hY.const_mul (-Complex.I))
    have h2 := HasDerivAt.comp z (h := o.f) ((hinv.differentiableAt (isOpen_ball.mem_nhds (hD z hz))).hasDerivAt) (hfd z hz)
    have h3 := (h1.congr_of_eventuallyEq (f₁ := radialInv W s ∘ o.f) (by
      filter_upwards [hBo.mem_nhds hz] with u hu
      exact (L.read hu.2 hu.1).2.2.1.symm)).unique h2
    have hI : ArgOf (-(π / 2)) (-Complex.I) := by
      have := N27_1Fin.argOf_im (L := ((-(π / 2) : ℝ) : ℂ) * Complex.I) (w := -Complex.I) (by
        rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, Complex.inv_I])
      simpa using this
    have b1 := argMul (L.edge.turn.2 _ r2) (argMul hI (a2 z hz.2))
    have b2 := argMul (N27_1Fin.argOf_im (l3 _ (hD z hz))) (N27_1Fin.argOf_im (d3 z (L.ball3 hz.2)))
    rw [h3] at b1
    obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff b1 b2
    exact ⟨n, by rw [← hn]; show refTurn I (-Complex.I * Υ z) - π / 2 - _ - _ + A z = _; ring⟩
  -- the limit at `x₁`
  set t : ℂ := capT o x₁ with ht
  have htr : (t.re : ℂ) = t := Complex.ext rfl (by simp [ht, cap_real L.val hx3])
  have hsp := radialCoverInv_spec L.gen.cont (L.gen.gen0 s)
  set g : ℝ := (radialCoverInv W s t).re with hg
  have hge : ((g : ℝ) : ℂ) = radialCoverInv W s t := Complex.ext rfl (by simp [L.real, ht])
  have hB : ∀ᶠ z in 𝓝[H] (x₁ : ℂ), z ∈ B := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hxB)] with z h1 h2 using ⟨h1, h2⟩
  have hid : Tendsto (fun z : ℂ => z) (𝓝[H] (x₁ : ℂ)) (𝓝 (x₁ : ℂ)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have t1 : Tendsto (capT o) (𝓝[H] (x₁ : ℂ)) (𝓝[H] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hB.mono fun z hz => cap_up L.val (L.ball3 hz.2) hz.1⟩
    exact (((cap_diff L.val).continuousOn.continuousAt (isOpen_ball.mem_nhds hx3)).tendsto).comp hid
  have t2 : Tendsto (radialCoverInv W s) (𝓝[H] t) (𝓝[H] (g : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => hsp.2.2.2.1 hz⟩
    rw [hge]
    exact ((hsp.1 t (show 0 ≤ t.im from (cap_real L.val hx3).ge)).mono fun z (hz : 0 < z.im) => hz.le)
  obtain ⟨y, -, y2⟩ := L.edge.real g
  have t3 : Tendsto (fun z => refTurn I (-Complex.I * Υ z) - refArg I (-Complex.I * Υ z)) (𝓝[H] (x₁ : ℂ)) (𝓝 π) := by
    refine ((L.edge.tlim y).comp ((L.edge.lim y2).comp (t2.comp t1))).congr' (hB.mono fun z hz => ?_)
    show refTurn I (J (radialCoverInv W s (capT o z))) - refArg I (J (radialCoverInv W s (capT o z))) = _
    rw [← (L.read hz.2 hz.1).1]
  have t4 := L.log.comp t1
  have t5 : Tendsto (fun z => (capT o z).re + π / 2 - (o.dlift z).im) (𝓝[H] (x₁ : ℂ)) (𝓝 0) := by
    have h1 : ContinuousAt (fun z => (capT o z).re + π / 2 - (o.dlift z).im) (x₁ : ℂ) :=
      ((Complex.continuous_re.continuousAt.comp ((cap_diff L.val).continuousOn.continuousAt (isOpen_ball.mem_nhds hx3))).add continuousAt_const).sub
        (Complex.continuous_im.continuousAt.comp (d1.continuousOn.continuousAt (isOpen_ball.mem_nhds hx3)))
    have h2 := h1.tendsto.comp hid
    have h3 := (N24_1.opening_real_arguments o L.val.2.1 L.val.2.2.1 x₁ (real_in.1 hx3)).2.2
    have h4 : (capT o x₁).re + π / 2 - (o.dlift x₁).im = 0 := by rw [cap_re, h3]; ring
    rw [h4] at h2; exact h2
  have t6 : Tendsto A (𝓝[H] (x₁ : ℂ)) (𝓝 0) := by
    have := (a1.continuousAt (isOpen_ball.mem_nhds hxB)).tendsto.comp hid
    rw [a3] at this; exact this
  have t7 : Tendsto K (𝓝[H] (x₁ : ℂ)) (𝓝 0) := by
    have h1 := (((t3.sub_const π).sub t4).add t5).add t6
    rw [show π - π - 0 + 0 + 0 = (0 : ℝ) by ring] at h1
    refine h1.congr' (hB.mono fun z hz => ?_)
    have e1 := (L.read hz.2 hz.1).2.2.2
    have e2 := cap_exp L.val (L.ball3 hz.2)
    show refTurn I (-Complex.I * Υ z) - refArg I (-Complex.I * Υ z) - π - ((logDeriv D (radialInv W s) (-(s : ℝ))
      (Complex.exp (Complex.I * capT o z))).im - (radialCoverInv W s (capT o z) - capT o z).re) + _ + A z = K z
    rw [e1, e2, Complex.sub_re]
    show _ = refTurn I (-Complex.I * Υ z) - π / 2 - _ - _ + A z
    ring
  have hne : (𝓝[H] (x₁ : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have : (H : Set ℂ) = Complex.im ⁻¹' Ioi 0 := rfl
    rw [this, Complex.closure_preimage_im, closure_Ioi]
    simp
  have h0 : K z = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hB.mono fun u hu =>
    N29_1.connected_turn_constant hBc hKc hKz (show z ∈ B from ⟨h, hz⟩) hu)) t7
  have h1 : refTurn I (-Complex.I * Υ z) - π / 2 - (logDeriv D (radialInv W s) (-(s : ℝ)) (o.f z)).im - (o.dlift z).im + A z = 0 := h0
  linarith

end IGBlueprint.Lib.N79_1Fed.Cha
