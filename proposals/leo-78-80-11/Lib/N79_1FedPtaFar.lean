import IGBlueprint.Lib.N79_1FedPtaBtw
import IGBlueprint.Lib.N79_1FedPtdDch
import IGBlueprint.Lib.N79_1FedTafClk
import IGBlueprint.Lib.N79_1FedRwlFlt
import IGBlueprint.Lib.N29_5FinLog

/-!
# Part O1a of `LateDoorS` (node 79.1): the path of a cap and a line of a small half disc

`far_disc`: a point of a circle sees the inside of the disc from outside. `far_chart`: the same for the end of a line in a small half disc, read by the inverse of a chart.
`line_way`: a line of the half disc, read by the inverse of the chart, is a `Way`. `line_end`: a line which goes to the pole ends on the half circle.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_1FedPta

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Fed.Cha (Good bk bk_left bk_spec real_mem)
open IGBlueprint.Lib.N79_1FedPtd (good_real)
open IGBlueprint.Lib.N79_1Clo (InHalf half_mem)
open IGBlueprint.Lib.N79_1Edge (halfD)

variable {γ : ℝ → ℂ} {τ a Y R : ℝ} {p : ℂ}

theorem seg_ball {x r : ℝ} {b c t : ℝ} (hb : |b - x| < r) (hc : |c - x| < r) (ht : t ∈ uIcc b c) : |t - x| < r := by
  rw [abs_lt] at *
  rcases mem_uIcc.1 ht with h | h <;> constructor <;> linarith [h.1, h.2]

theorem far_disc (hR : 0 < R) (hp : ‖p‖ = R) (h : ∀ t ∈ Icc 0 τ, ‖γ t‖ < R) (ha : |a| < R) (hY : |Y| < R) : Far γ τ a Y p := by
  have hp0 : p ≠ 0 := norm_pos_iff.1 (by rw [hp]; exact hR)
  have hre : ∀ z ∈ ball (0:ℂ) R, 0 < (1 + -(z / p)).re := fun z hz => re_pos (by
    rw [norm_neg, norm_div, hp, div_lt_one hR]; exact mem_ball_zero_iff.1 hz)
  refine ⟨ball 0 R, fun z => log (1 + -(z / p)) + log p, ?_, fun z hz => ?_, fun t ht => mem_ball_zero_iff.2 (h t ht), fun r hr => ?_⟩
  · exact ((show Continuous fun z : ℂ => 1 + -(z / p) by fun_prop).continuousOn.clog fun z hz => Or.inl (hre z hz)).add continuousOn_const
  · rw [exp_add, exp_log hp0, exp_log fun e => by have := hre z hz; rw [e] at this; simp at this]
    field_simp; ring
  · rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]
    have := seg_ball (x := 0) (by simpa using ha) (by simpa using hY) hr
    simpa using this

variable {Ψ : ℂ → ℂ} {x₁ δ c' ε' : ℝ}

/-- A chart is increasing on the real line. -/
theorem good_mono (h : Good Ψ x₁ δ) : StrictMonoOn (fun t : ℝ => (Ψ t).re) (Ioo (x₁ - δ) (x₁ + δ)) := by
  have hm : ∀ t ∈ Ioo (x₁ - δ) (x₁ + δ), |t - x₁| < δ := fun t ht => abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd : ∀ t ∈ Ioo (x₁ - δ) (x₁ + δ), HasDerivAt (fun t : ℝ => (Ψ t).re) (deriv Ψ t).re t := fun t ht =>
    (h.cht.diff.differentiableAt (isOpen_ball.mem_nhds (real_mem.2 (hm t ht)))).hasDerivAt.real_of_complex
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Ioo] at ht
  rw [(hd t ht).deriv]; exact (h.der t (hm t ht)).1

/-- The end of a line in the half disc, read by the inverse of the chart. -/
theorem far_chart (h : Good Ψ x₁ δ) (hε : 0 < ε') (hp : p ∈ ball (x₁ : ℂ) δ) (hpe : ‖Ψ p + c'‖ = ε') (hγ : ∀ t ∈ Icc 0 τ, γ t ∈ ball (x₁ : ℂ) δ ∧ ‖Ψ (γ t) + c'‖ < ε')
    (ha : |a - x₁| < δ) (hY : |Y - x₁| < δ) (ha' : ‖Ψ a + c'‖ < ε') (hY' : ‖Ψ Y + c'‖ < ε') : Far γ τ a Y p := by
  have hq0 : Ψ p + c' ≠ 0 := norm_pos_iff.1 (by rw [hpe]; exact hε)
  have hpn := isOpen_ball.mem_nhds hp
  have hds : ContinuousOn (dslope Ψ p) (ball (x₁ : ℂ) δ) := (continuousOn_dslope hpn).2 ⟨h.cht.diff.continuousOn, h.cht.diff.differentiableAt hpn⟩
  have hdn : ∀ z ∈ ball (x₁ : ℂ) δ, dslope Ψ p z ≠ 0 := fun z hz => by
    by_cases e : z = p
    · rw [e, dslope_same]; exact QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball h.cht.diff h.cht.inj hp
    · rw [dslope_of_ne _ e, slope_def_field]
      exact div_ne_zero (sub_ne_zero.2 fun e' => e (h.cht.inj hz hp e')) (sub_ne_zero.2 e)
  obtain ⟨ℓ, l1, l2⟩ := N29_5Fin.exists_log_convex (convex_ball (x₁ : ℂ) δ) isOpen_ball ⟨p, hp⟩ hds hdn
  set S : Set ℂ := {z | z ∈ ball (x₁ : ℂ) δ ∧ ‖Ψ z + c'‖ < ε'} with hS
  have hre : ∀ z ∈ S, 0 < (1 + -((Ψ z + c') / (Ψ p + c'))).re := fun z hz => re_pos (by
    rw [norm_neg, norm_div, hpe, div_lt_one hε]; exact hz.2)
  refine ⟨S, fun z => log (1 + -((Ψ z + c') / (Ψ p + c'))) + log (Ψ p + c') - ℓ z, ?_, fun z hz => ?_, hγ, fun r hr => ?_⟩
  · have hc : ContinuousOn Ψ S := h.cht.diff.continuousOn.mono fun z hz => hz.1
    refine (((continuousOn_const.add ((hc.add continuousOn_const).div_const _).neg).clog fun z hz => Or.inl (hre z hz)).add continuousOn_const).sub (l1.mono fun z hz => hz.1)
  · have e1 := sub_smul_dslope Ψ p z
    rw [smul_eq_mul] at e1
    rw [exp_sub, exp_add, exp_log hq0, exp_log (fun e => by have := hre z hz; rw [e] at this; simp at this), l2 z hz.1, div_eq_iff (hdn z hz.1)]
    field_simp
    linear_combination e1
  · have hr1 := seg_ball ha hY hr
    refine ⟨real_mem.2 hr1, ?_⟩
    have hre : ∀ t : ℝ, |t - x₁| < δ → Ψ t = (((Ψ t).re : ℝ) : ℂ) := fun t ht => Complex.ext rfl (by simp [h.cht.real t ht])
    have hI : ∀ t : ℝ, |t - x₁| < δ → t ∈ Ioo (x₁ - δ) (x₁ + δ) := fun t ht => ⟨by linarith [(abs_lt.1 ht).1], by linarith [(abs_lt.1 ht).2]⟩
    have hm := (good_mono h).monotoneOn
    have h3 : ∀ t : ℝ, |t - x₁| < δ → ‖Ψ t + c'‖ = |(Ψ t).re - -c'| := fun t ht => by
      rw [hre t ht, ← ofReal_add, norm_real, Real.norm_eq_abs, ofReal_re, sub_neg_eq_add]
    rw [h3 _ hr1]
    rw [h3 _ ha] at ha'
    rw [h3 _ hY] at hY'
    refine seg_ball ha' hY' (mem_uIcc.2 ?_)
    rcases mem_uIcc.1 hr with q | q
    · exact Or.inl ⟨hm (hI _ ha) (hI _ hr1) q.1, hm (hI _ hr1) (hI _ hY) q.2⟩
    · exact Or.inr ⟨hm (hI _ hY) (hI _ hr1) q.1, hm (hI _ hr1) (hI _ ha) q.2⟩

variable {L : Curve} {y : ℝ}

/-- **A line of the half disc**, read by the inverse of the chart. -/
theorem line_way (h : Good Ψ x₁ δ) (hε : 0 < ε') (hcov : ∀ ζ : ℂ, ‖ζ + c'‖ < 2 * ε' → ζ ∈ Ψ '' ball (x₁ : ℂ) δ) (hL : InHalf c' ε' y L)
    (hend : ∀ z : ℂ, L.run 1 = pt z → ‖z + c'‖ = ε') (hτ : τ ∈ Ioo (0:ℝ) 1) (hY : |Y - x₁| < δ) (hit : L.run τ = pt (Ψ Y)) :
    ∃ b : ℝ, |b - x₁| < δ ∧ Ψ b = ((-y : ℝ) : ℂ) ∧ Way (fun t => bk Ψ x₁ δ (value (L.run t))) τ b Y := by
  have hin : ∀ t ∈ Icc (0:ℝ) 1, ∃ z : ℂ, L.run t = pt z ∧ ‖z + c'‖ ≤ ε' ∧ 0 ≤ z.im := fun t ht => by
    obtain ⟨z, hz, e⟩ := hL.near ⟨t, ht, rfl⟩
    obtain ⟨z', e', h0⟩ := half_mem (hL.half ⟨t, ht, rfl⟩) (by rw [← e]; exact OnePoint.coe_ne_infty z)
    have : z = z' := OnePoint.coe_injective (e.trans e')
    rw [mem_closedBall_iff_norm, sub_neg_eq_add] at hz
    exact ⟨z, e.symm, hz, this ▸ h0⟩
  have hv : ∀ t ∈ Icc (0:ℝ) 1, L.run t = pt (value (L.run t)) ∧ ‖value (L.run t) + c'‖ ≤ ε' ∧ 0 ≤ (value (L.run t)).im := fun t ht => by
    obtain ⟨z, e, h1, h2⟩ := hin t ht
    have e' : value (L.run t) = z := by rw [e]; rfl
    rw [e']; exact ⟨e, h1, h2⟩
  have hlive : ∀ t ∈ Ico (0:ℝ) 1, ‖value (L.run t) + c'‖ < ε' := fun t ht => by
    obtain ⟨z, hz, e⟩ := hL.live t ht
    rw [← e]; exact hz.2
  have hb : ∀ t ∈ Icc (0:ℝ) 1, bk Ψ x₁ δ (value (L.run t)) ∈ ball (x₁ : ℂ) δ ∧ Ψ (bk Ψ x₁ δ (value (L.run t))) = value (L.run t) ∧
      ContinuousAt (bk Ψ x₁ δ) (value (L.run t)) := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := bk_spec h hcov (ζ := value (L.run t)) (by linarith [(hv t ht).2.1])
    exact ⟨h1, h2, h3.continuousAt⟩
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e0 : value (L.run 0) = ((-y : ℝ) : ℂ) := by rw [hL.start]; rfl
  set g := bk Ψ x₁ δ (value (L.run 0)) with hg
  have g0 : g.im = 0 := good_real h (hb 0 m0).1 (by rw [(hb 0 m0).2.1, e0]; exact ofReal_im _)
  have gr : g = ((g.re : ℝ) : ℂ) := Complex.ext rfl (by simp [g0])
  have gb : |g.re - x₁| < δ := real_mem.1 (gr ▸ (hb 0 m0).1)
  have gΨ : Ψ ((g.re : ℝ) : ℂ) = ((-y : ℝ) : ℂ) := by rw [← gr, (hb 0 m0).2.1, e0]
  have hYv : bk Ψ x₁ δ (value (L.run τ)) = Y := by rw [hit]; exact bk_left h (real_mem.2 hY)
  refine ⟨g.re, gb, gΨ, ⟨fun t ht => ?_, fun s hs t ht e => ?_, fun t ht => ?_, hτ, gr, hYv, ?_⟩⟩
  · refine (ContinuousAt.comp (f := fun t => value (L.run t)) (hb t ht).2.2 ?_).continuousWithinAt
    exact (N59_2Fin.continuousAt_value' (by rw [(hv t ht).1]; exact OnePoint.coe_ne_infty _)).comp (N17_2Window.continuous_run L).continuousAt
  · refine hL.simple hs ht ?_
    rw [(hv s hs).1, (hv t ht).1, ← (hb s hs).2.1, ← (hb t ht).2.1]
    exact congrArg (fun z => pt (Ψ z)) e
  · by_contra hc
    have h1 := N79_1FedCon.low h.cht (hb t ht).1 (not_le.1 hc)
    rw [(hb t ht).2.1] at h1
    linarith [(hv t ht).2.2]
  · refine far_chart h hε (hb 1 m1).1 (by rw [(hb 1 m1).2.1]; exact hend _ (hv 1 m1).1) (fun t ht => ?_) gb hY ?_ ?_
    · have mt : t ∈ Ico (0:ℝ) 1 := ⟨ht.1, ht.2.trans_lt hτ.2⟩
      exact ⟨(hb t ⟨mt.1, mt.2.le⟩).1, by rw [(hb t ⟨mt.1, mt.2.le⟩).2.1]; exact hlive t mt⟩
    · rw [gΨ, ← e0]; exact hlive 0 ⟨le_rfl, one_pos⟩
    · have := hlive τ ⟨hτ.1.le, hτ.2⟩
      rw [hit] at this; exact this

/-- **A line which goes to the pole ends on the half circle.** -/
theorem line_end {A : Curve} (h1 : A.run 1 = pole) (hh : A.trace ⊆ closure half) (hnear : (A.through (halfD c' ε')ᶜ).trace ⊆ pt '' closedBall (-(c' : ℂ)) ε')
    {z : ℂ} (hz : (A.through (halfD c' ε')ᶜ).run 1 = pt z) : ‖z + c'‖ = ε' := by
  have mT := N37_3.firstTime_mem A (halfD c' ε')ᶜ
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hrun : (A.through (halfD c' ε')ᶜ).run 1 = A.run (A.firstTime (halfD c' ε')ᶜ) := by
    have := N1_1.part_run A mT m1
    rwa [mul_one] at this
  set T := A.firstTime (halfD c' ε')ᶜ with hT
  have hle : ‖z + c'‖ ≤ ε' := by
    obtain ⟨w, hw, e⟩ := hnear ⟨1, m1, hz⟩
    rw [mem_closedBall_iff_norm, sub_neg_eq_add] at hw
    rwa [← OnePoint.coe_injective e]
  refine hle.eq_of_not_lt fun hlt => ?_
  have e1 : A.run T = pt z := hrun.symm.trans hz
  have hT1 : T < 1 := mT.2.lt_of_ne fun e => by
    rw [e, h1] at e1; exact OnePoint.coe_ne_infty z e1.symm
  have hop : IsOpen (pt '' ball (-(c' : ℂ)) ε') := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hev : ∀ᶠ t in 𝓝 T, A.run t ∈ pt '' ball (-(c' : ℂ)) ε' :=
    (N17_2Window.continuous_run A).continuousAt.eventually_mem (hop.mem_nhds (by
      rw [e1]; exact ⟨z, by rw [mem_ball_iff_norm, sub_neg_eq_add]; exact hlt, rfl⟩))
  obtain ⟨η, η0, hη⟩ := Metric.eventually_nhds_iff.1 hev
  have hge : min 1 (T + η) ≤ T := by
    refine le_csInf ⟨1, mem_insert _ _⟩ ?_
    rintro t (rfl | ⟨ht, hS⟩)
    · exact min_le_left _ _
    · by_contra hc
      have h2 : T ≤ t := csInf_le ⟨0, by rintro s (rfl | hs); exacts [zero_le_one, hs.1.1]⟩ (Or.inr ⟨ht, hS⟩)
      have h3 := (not_le.1 hc).trans_le (min_le_right _ _)
      obtain ⟨w, hw, e⟩ := hη (y := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      obtain ⟨w', e', h0⟩ := half_mem (hh ⟨t, ht, rfl⟩) (by rw [← e]; exact OnePoint.coe_ne_infty w)
      have ew : w = w' := OnePoint.coe_injective (e.trans e')
      rw [mem_ball_iff_norm, sub_neg_eq_add] at hw
      exact hS ⟨w, ⟨ew ▸ h0, hw⟩, e⟩
  rcases min_le_iff.1 hge with h | h <;> linarith

end IGBlueprint.Lib.N79_1FedPta
