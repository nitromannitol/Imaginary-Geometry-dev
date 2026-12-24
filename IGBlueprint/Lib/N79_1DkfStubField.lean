import IGBlueprint.Lib.N79_1DkfStubRep
import IGBlueprint.Lib.N79_1DkfStubLine
import IGBlueprint.Lib.N29_1C
import IGBlueprint.Lib.N29_1Fresh
import IGBlueprint.Lib.N21_2FinPull
import IGBlueprint.Lib.N22_1FinPost
import IGBlueprint.Lib.N27_5TravelFixed
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N35_1Local
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N4_1CorrH

/-! Taken over from the other group: `IGBlueprint/Lib/N79_1StubField.lean`, branch `group-a/open-pieces`, commit a7d34a9e, text and names unchanged. -/


/-!
# 79.1, piece (b): `PartField`

Near a point of the line the disk field of the piece, with the angular term of the line, is the regular field of the plane
pulled back by `ζ ↦ R ζ`, plus `-A Im log` and the constant of the sheet on which the line is.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.QLines

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N21_3 RadSew
open IGBlueprint.Lib.N29_1 (TipProps cutExteriorField)

noncomputable section

theorem im_of_exp_pos {w : ℂ} {c : ℝ} (hc : 0 < c) (h : Complex.exp w = (c : ℂ)) : ∃ n : ℤ, w.im = n * (2 * π) := by
  have h' : Complex.exp w = Complex.exp (Real.log c : ℂ) := by
    rw [h, ← Complex.ofReal_exp, Real.exp_log hc]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h'
  refine ⟨n, ?_⟩
  rw [hn]
  simp [Complex.mul_im]

/-- a continuous function on a preconnected set with values in `2πℤ` is constant -/
theorem const_of_int {S : Set ℂ} (hS : IsPreconnected S) {h : ℂ → ℝ} (hc : ContinuousOn h S)
    (hi : ∀ v ∈ S, ∃ n : ℤ, h v = n * (2 * π)) : ∀ v ∈ S, ∀ v' ∈ S, h v = h v' := by
  have key : ∀ v ∈ S, ∀ v' ∈ S, ¬ h v < h v' := by
    intro v hv v' hv' hlt
    obtain ⟨n, hn⟩ := hi v hv
    obtain ⟨n', hn'⟩ := hi v' hv'
    have hnn : n < n' := by
      have h1 : (n : ℝ) < n' := by
        rw [hn, hn'] at hlt
        exact lt_of_mul_lt_mul_right hlt Real.two_pi_pos.le
      exact_mod_cast h1
    have hmid : h v + π ∈ Icc (h v) (h v') := by
      refine ⟨by linarith [Real.pi_pos], ?_⟩
      have h1 : (n : ℝ) + 1 ≤ n' := by exact_mod_cast hnn
      have h2 := mul_le_mul_of_nonneg_right h1 Real.two_pi_pos.le
      rw [hn, hn']
      linarith [Real.pi_pos]
    obtain ⟨z, hz, hzv⟩ := hS.intermediate_value hv hv' hc hmid
    obtain ⟨m, hm⟩ := hi z hz
    have h2 : (2 * (m - n) : ℝ) = 1 := by
      have h3 : (m : ℝ) * (2 * π) = n * (2 * π) + π := by rw [← hm, ← hn]; exact hzv
      have h4 : (2 * (m - n) - 1 : ℝ) * π = 0 := by linear_combination h3
      rcases mul_eq_zero.1 h4 with h5 | h5
      · linarith
      · exact absurd h5 Real.pi_ne_zero
    have h6 : 2 * (m - n) = 1 := by exact_mod_cast h2
    omega
  intro v hv v' hv'
  exact le_antisymm (not_lt.1 (key v' hv' v hv)) (not_lt.1 (key v hv v' hv'))

/-- the regular logarithm at the centre is the logarithm of the disk map -/
theorem extQ_eq_logAt {e : PlaneRay} (hg : e.generated) (s : ℝ) :
    EqOn (extQ e s) (logAt D (N29_1.diskB s (e.inv s)) 0 0) D := by
  have hf : reciprocalDisk (e.trace s) s (e.inv s) := (((hg s).2.2.2 s le_rfl).2.1).1
  have hK : (0 : ℂ) ∈ e.trace s := mem_insert _ _
  obtain ⟨hld, hl0, hle⟩ := N29_1.logAt_diskB hf hK
  have hQ := extLog_Q_spec hf
  have hd : DifferentiableOn ℂ (extQ e s) D := differentiableOn_extDisc hf hQ.1 hQ.2.1
  refine eq_of_exp_eq_on_D hd.continuousOn hld.continuousOn (fun w hw => ?_) ?_
  · rw [hle w hw]
    by_cases hw0 : w = 0
    · subst hw0
      rw [show extQ e s 0 = 0 from extDisc_zero _, Complex.exp_zero]
      simp [N29_1.diskB]
    have hwp : w ∈ (puncDisc : Set ℂ) := ⟨hw, hw0⟩
    have hx := chart_mem_exterior hf hwp
    have h1 := hQ.2.2 _ hx
    rw [jCoord_chart hf hwp] at h1
    rw [show extQ e s w = _ from extDisc_of_ne _ hw0, h1]
    unfold N29_1.diskB
    rw [if_neg hw0, Real.exp_neg, Complex.ofReal_inv]
    change chart (e.inv s) w * w / (Real.exp s : ℂ) = (Real.exp s : ℂ)⁻¹ * w * chart (e.inv s) w
    rw [div_eq_mul_inv]; ring
  · rw [hl0]; exact extDisc_zero _

/-- the value of the regular logarithm of the plane at the tip of the inward line, against the lifted tip of the disk -/
theorem tip_identity {e : PlaneRay} (hg : e.generated) (t : ℝ≥0) (hW : Continuous (e.inward 1).W)
    (hgen : diskGenerated (e.inward 1).W t) (htip : radialTip (e.inward 1).W t ∈ D) (N : ℤ)
    (hN : e.U 1 - fracTurn (e.U 1) = N * fullTurn) :
    (extQ e 1 (radialTip (e.inward 1).W t)).im - (radialCoverTip (e.inward 1).W t).re =
      (e.tipLog (1 + (t : ℝ))).im - N * (2 * π) := by
  set W := (e.inward 1).W with hWdef
  have hWt : W t = -fracTurn (e.U 1) - (e.U (1 + (t : ℝ)) - e.U 1) := rfl
  set ξ := cis (W t) with hξ
  have hξU : cis (-e.U (1 + (t : ℝ))) = ξ := by
    have h : W t = -e.U (1 + (t : ℝ)) + (N : ℝ) * (2 * π) := by
      unfold fullTurn at hN
      rw [hWt]; linarith
    rw [hξ, h]
    unfold cis
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    have h1 : Complex.exp ((((N : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [show (((N : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I = (N : ℂ) * (2 * π * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I N
    rw [h1, mul_one]
  have hξn : ‖ξ‖ = 1 := by
    rw [hξ]; unfold cis; exact Complex.norm_exp_ofReal_mul_I _
  have hξc : ξ ∈ closure D := by
    change ξ ∈ closure (Metric.ball (0 : ℂ) 1)
    rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff, hξn]
  have : (𝓝[D] ξ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hξc
  have hWi : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (t : ℝ)) :=
    (hW.comp continuous_real_toNNReal).continuousOn
  have hcov := radialCoverLog_spec hW hgen
  have hrat := logRatio_radialInv hWi
  have heq : EqOn (logRatio D (radialInv W t) (-(t : ℝ))) (radialCoverLog W t) D := by
    refine eq_of_exp_eq_on_D hrat.1.continuousOn (hcov.1.mono subset_closure) (fun w hw => ?_) ?_
    · rw [hrat.2.2 w hw, hcov.2.2 w (subset_closure hw)]
    · rw [hrat.2.1, hcov.2.1]; push_cast; ring
  have hGc : ContinuousOn (radialInv W t) (closure D) := hgen.1
  have hG : Tendsto (radialInv W t) (𝓝[D] ξ) (𝓝 (radialTip W t)) :=
    (hGc ξ hξc).mono_left (nhdsWithin_mono _ subset_closure)
  have hf1 : reciprocalDisk (e.trace 1) 1 (e.inv 1) := (((hg 1).2.2.2 1 le_rfl).2.1).1
  have hQ1 : ContinuousOn (extQ e 1) D :=
    (differentiableOn_extDisc hf1 (extLog_Q_spec hf1).1 (extLog_Q_spec hf1).2.1).continuousOn
  have hDo : IsOpen D := Metric.isOpen_ball
  have h1 : Tendsto (fun w => extQ e 1 (radialInv W t w)) (𝓝[D] ξ) (𝓝 (extQ e 1 (radialTip W t))) :=
    Tendsto.comp (hQ1.continuousAt (hDo.mem_nhds htip)) hG
  have h2 : Tendsto (logRatio D (radialInv W t) (-(t : ℝ))) (𝓝[D] ξ) (𝓝 (radialCoverLog W t ξ)) := by
    refine ((hcov.1 ξ hξc).mono_left (nhdsWithin_mono _ subset_closure)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (heq hw).symm
  have h3 : Tendsto (logAt D (N29_1.diskB (1 + (t : ℝ)) (e.inv (1 + (t : ℝ)))) 0 0) (𝓝[D] ξ)
      (𝓝 (extQ e 1 (radialTip W t) - radialCoverLog W t ξ - (t : ℂ))) := by
    refine ((h1.sub h2).sub_const (t : ℂ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hstep := (N21_2Fin.extLogs_step hg 1 t w hw).1
    rw [← extQ_eq_logAt hg (1 + (t : ℝ)) hw]
    exact hstep.symm
  have h4 := N29_1.tipLog_eq e (1 + (t : ℝ))
  rw [hξU, h3.limUnder_eq] at h4
  have h5 : radialCoverTip W t = (W t : ℂ) - Complex.I * radialCoverLog W t ξ := by
    unfold radialCoverTip radialCoverInv
    rw [show Complex.exp (Complex.I * (W t : ℂ)) = ξ by rw [hξ]; unfold cis; rw [mul_comm]]
  have h6 : (radialCoverTip W t).re = W t + (radialCoverLog W t ξ).im := by
    rw [h5]; simp [Complex.mul_re]
  have h7 : (e.tipLog (1 + (t : ℝ))).im =
      (extQ e 1 (radialTip W t)).im - (radialCoverLog W t ξ).im + e.U (1 + (t : ℝ)) := by
    rw [h4]; simp [Complex.add_im, Complex.sub_im, Complex.mul_im]
  unfold fullTurn at hN
  rw [h6, h7, hWt]; linarith

/-- the image of an open part of the disc under an injective chart with nonzero derivative is open -/
theorem isOpen_image_chart {G : ℂ → ℂ} {B S : Set ℂ} (hB : IsOpen B) (hd : DifferentiableOn ℂ G B)
    (hne : ∀ u ∈ B, deriv G u ≠ 0) (hS : IsOpen S) (hSB : S ⊆ B) : IsOpen (G '' S) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u, hu, rfl⟩
  have h := (hd.analyticAt (hB.mem_nhds (hSB hu))).hasStrictDerivAt
  rw [← h.map_nhds_eq (hne u (hSB hu))]
  exact image_mem_map (hS.mem_nhds hu)

theorem hasDerivAt_invOn {G : ℂ → ℂ} {B : Set ℂ} (hB : IsOpen B) (hd : DifferentiableOn ℂ G B)
    (hne : ∀ u ∈ B, deriv G u ≠ 0) (hi : InjOn G B) :
    ∀ v ∈ G '' B, HasDerivAt (Function.invFunOn G B) (deriv G (Function.invFunOn G B v))⁻¹ v := by
  rintro _ ⟨u, hu, rfl⟩
  have hinv : Function.invFunOn G B (G u) = u := hi.leftInvOn_invFunOn hu
  have h := (hd.analyticAt (hB.mem_nhds hu)).hasStrictDerivAt
  have hc : ContinuousAt (Function.invFunOn G B) (G u) := by
    rw [ContinuousAt, hinv, ← h.map_nhds_eq (hne u hu), tendsto_map'_iff]
    refine tendsto_id.congr' ?_
    filter_upwards [hB.mem_nhds hu] with y hy
    exact (hi.leftInvOn_invFunOn hy).symm
  have hr : ∀ᶠ y in 𝓝 (G u), G (Function.invFunOn G B y) = y := by
    filter_upwards [(isOpen_image_chart hB hd hne hB Subset.rfl).mem_nhds (mem_image_of_mem G hu)] with y hy
    exact Function.invFunOn_eq hy
  rw [hinv]
  exact HasDerivAt.of_local_left_inverse hc (by rw [hinv]; exact h.hasDerivAt) (hne u hu) hr

theorem represents_zero_of_restrict {U : Window} (E : Fld U) (A : Set ℂ) (hA : IsOpen A) (hAU : win A ≤ U)
    (h : restrictField (win A) E = 0) : Represents E A (fun _ => 0) := by
  intro φ hφ
  have hpts : points (win A) = A := hA.interior_eq
  have hsub : tsupport (φ : ℂ → ℝ) ⊆ ((win A : Window) : Set ℂ) := by
    change tsupport (φ : ℂ → ℝ) ⊆ points (win A)
    rw [hpts]; exact hφ
  let ψ : Test (win A) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hsub⟩
  have hex : ∃ φ' : Test U, ∀ z, φ' z = ψ z := ⟨φ, fun _ => rfl⟩
  have has : asTest U ψ = φ := DFunLike.ext _ _ fun z => (Classical.epsilon_spec hex z).trans rfl
  have h1 := N2_3R.restrictField_apply hAU E ψ
  rw [h, has] at h1
  rw [← h1]
  simp

theorem partField (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L)
    (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (hℓ : LiftRead p L ℓ) : PartField p ℓ := by
  have hgood : (planeSeed p).good := ⟨hp.1.1, neg_two_lt_rho hp⟩
  have hq : (planeSeed p).q < 4 := hp.1.2
  have hrpos := N21_2.seed_r_pos hgood
  have hcan : ∀ᵐ x ∂entrance (planeSeed p), x.1.canonical := (Classical.epsilon_spec (n21_2 _ hgood).2).2.2.1
  have hlog : ∀ᵐ x ∂entrance (planeSeed p), N29_1.LogProps x.1 :=
    ae_of_ae_map (p := fun a : PlaneRay => N29_1.LogProps a) measurable_fst.aemeasurable
      (by rw [N24_5.Closed.map_fst_entrance hgood]; exact N29_1.ae_logProps hgood hq)
  filter_upwards [hcan, hlog, partLine p hp, fieldRep p hp L hL ℓ hℓ, N28_4Fin.ae_entrance_aligned hgood]
    with x hx hlp hline hrep hal
  intro P hok φ' hrel t ht htB
  obtain ⟨hinj, hcar, hA⟩ := hline
  obtain ⟨hR, -, hcl, hlt, hd1, hd2, hexp, hder⟩ := hok
  obtain ⟨f, hf⟩ : ∃ f, f = sChart p x := ⟨_, rfl⟩
  rw [← hf] at hinj hcar hlt hexp hder hrel ⊢
  have hg : x.1.generated := fun T => (hx.2 T).1
  have hWc : Continuous (x.1.inward 1).W := hA.cont
  have hshift : shiftW (x.1.inward 1).W 0 = (x.1.inward 1).W := by
    funext s; simp [shiftW]
  have hgen : diskGenerated (x.1.inward 1).W t := by
    have h := hA.gen 0 t
    rwa [hshift] at h
  have hT : TipProps x.1 := hlp.toTipProps
  have hf1 : reciprocalDisk (x.1.trace 1) 1 (x.1.inv 1) := (((hg 1).2.2.2 1 le_rfl).2.1).1
  have htr : recTrace (x.1.record p.ρ 1) = x.1.trace 1 := by
    change insert 0 ((fun s => x.1.η (min s 1)) '' Iic 1) = insert 0 (x.1.η '' Iic 1)
    congr 1
    refine image_congr fun s hs => ?_
    rw [min_eq_left hs]
  have hchart : ∀ u ∈ D \ {0}, f u = chart (x.1.inv 1) u := by
    intro u hu
    rw [hf]
    change (D \ {0}).indicator (localCoord (exteriorInverse (recTrace (x.1.record p.ρ 1)) 1)) u = _
    rw [indicator_of_mem hu, htr]
    rfl
  have hpd : (puncDisc : Set ℂ) = D \ {0} := rfl
  have hBo : IsOpen P.B := Metric.isOpen_ball
  have hBD : P.B ⊆ D \ {0} := Metric.ball_subset_closedBall.trans hcl
  have hR0 : (P.R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hRpos : (0 : ℝ) < P.R := by exact_mod_cast hR
  have hRn : ‖(P.R : ℂ)‖ = P.R := Complex.norm_natCast _
  obtain ⟨G, hGdef⟩ : ∃ G, G = P.G f := ⟨_, rfl⟩
  have hGf : ∀ u, G u = f u / (P.R : ℂ) := fun u => by rw [hGdef]; rfl
  have hRG : ∀ u, (P.R : ℂ) * G u = f u := fun u => by rw [hGf]; field_simp
  rw [← hGdef] at hexp hder
  have hchd : DifferentiableOn ℂ (chart (x.1.inv 1)) (puncDisc : Set ℂ) := (isConformalBijection_chart hf1).1
  have hfd : DifferentiableOn ℂ f P.B :=
    (hchd.mono (hpd ▸ hBD)).congr fun u hu => hchart u (hBD hu)
  have hGd : DifferentiableOn ℂ G P.B := by
    have e : G = fun u => f u / (P.R : ℂ) := funext hGf
    rw [e]; exact hfd.div_const _
  have hGne : ∀ u ∈ P.B, deriv G u ≠ 0 := fun u hu => by rw [hder u hu]; exact Complex.exp_ne_zero _
  have hGi : InjOn G P.B := by
    intro a ha b hb h
    rw [hGf, hGf] at h
    exact hinj (hBD ha) (hBD hb) ((div_left_inj' hR0).1 h)
  have hG0 : ∀ u ∈ P.B, G u ≠ 0 := by
    intro u hu h0
    have h := hexp u hu
    rw [h0, div_zero] at h
    exact Complex.exp_ne_zero _ h
  have hGD : MapsTo G P.B (D \ {0}) := by
    intro u hu
    refine ⟨?_, hG0 u hu⟩
    change G u ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, hGf, norm_div, hRn, div_lt_one hRpos]
    exact hlt u (Metric.ball_subset_closedBall hu)
  obtain ⟨g, hgdef⟩ : ∃ g, g = Function.invFunOn G P.B := ⟨_, rfl⟩
  have hgd : ∀ v ∈ G '' P.B, HasDerivAt g (deriv G (g v))⁻¹ v := by
    rw [hgdef]; exact hasDerivAt_invOn hBo hGd hGne hGi
  have hgB : ∀ v ∈ G '' P.B, g v ∈ P.B := fun v hv => by rw [hgdef]; exact Function.invFunOn_mem hv
  have hGg : ∀ v ∈ G '' P.B, G (g v) = v := fun v hv => by rw [hgdef]; exact Function.invFunOn_eq hv
  have hgG : ∀ u ∈ P.B, g (G u) = u := fun u hu => by rw [hgdef]; exact hGi.leftInvOn_invFunOn hu
  have hopen : IsOpen (G '' P.B) := isOpen_image_chart hBo hGd hGne hBo Subset.rfl
  -- the point of the line
  set u0 := radialTip (x.1.inward 1).W t with hu0
  set a0 := G u0 with ha0def
  have ha0B : a0 ∈ G '' P.B := mem_image_of_mem G htB
  have ha0D : a0 ∈ D \ {0} := hGD htB
  have ha0n : 0 < ‖a0‖ := norm_pos_iff.2 ha0D.2
  obtain ⟨ρ1, hρ1, hball1⟩ := Metric.isOpen_iff.1 hopen a0 ha0B
  set ρ0 := min (ρ1 / 2) (‖a0‖ / 8) with hρ0def
  have hρ0 : 0 < ρ0 := lt_min (half_pos hρ1) (by positivity)
  have hρ0a : ρ0 ≤ ‖a0‖ / 8 := min_le_right _ _
  have hcb : Metric.closedBall a0 ρ0 ⊆ G '' P.B :=
    (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hρ1))).trans hball1
  have hbsubG : Metric.ball a0 ρ0 ⊆ G '' P.B := Metric.ball_subset_closedBall.trans hcb
  have hGBD : G '' P.B ⊆ D \ {0} := hGD.image_subset
  have ha0mem : a0 ∈ Metric.ball a0 ρ0 := Metric.mem_ball_self hρ0
  -- the angle
  set θ := P.angle (x.1.inward 1) t with hθdef
  have hθ : θ = (radialCoverTip (x.1.inward 1).W t).re - (P.ℓ1 u0).im := rfl
  have hu00 : u0 ≠ 0 := (hBD htB).2
  have hcover : Complex.exp (Complex.I * radialCoverTip (x.1.inward 1).W t) = u0 := radialCoverTip_exp hWc hgen
  have hpol : a0 = (‖a0‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    have h1 := hexp u0 htB
    rw [← ha0def] at h1
    have h2 : a0 = Complex.exp (Complex.I * radialCoverTip (x.1.inward 1).W t - P.ℓ1 u0) := by
      rw [Complex.exp_sub, hcover, h1]
      have := ha0D.2
      field_simp
    obtain ⟨z, hz⟩ : ∃ z, z = Complex.I * radialCoverTip (x.1.inward 1).W t - P.ℓ1 u0 := ⟨_, rfl⟩
    rw [← hz] at h2
    have hzi : z.im = θ := by
      rw [hz, hθ]; simp [Complex.mul_im]
    have hzn : ‖a0‖ = Real.exp z.re := by rw [h2, Complex.norm_exp]
    rw [hzn, Complex.ofReal_exp, ← hzi, ← Complex.exp_add, Complex.re_add_im]
    exact h2
  have hhalf : ∀ v ∈ Metric.ball a0 ρ0, 0 < (v * Complex.exp (-(θ : ℂ) * Complex.I)).re := by
    intro v hv
    rw [Metric.mem_ball, dist_eq_norm] at hv
    exact half_of_near ha0n hpol (by linarith) (by simp)
  obtain ⟨α, hα⟩ : ∃ α : ℂ → ℝ, α = fun v => (P.ℓ1 (g v)).im + θ + Complex.arg (v * Complex.exp (-(θ : ℂ) * Complex.I)) :=
    ⟨_, rfl⟩
  have hgv0 : ∀ v ∈ G '' P.B, g v ≠ 0 := fun v hv => (hBD (hgB v hv)).2
  have hv0 : ∀ v ∈ G '' P.B, v ≠ 0 := fun v hv => (hGBD hv).2
  have hαe : ∀ v ∈ G '' P.B, Complex.exp ((α v : ℂ) * Complex.I) = g v / (‖g v‖ : ℂ) := by
    intro v hv
    have h1 := hexp (g v) (hgB v hv)
    rw [hGg v hv] at h1
    have h2 : g v = v * Complex.exp (P.ℓ1 (g v)) := by
      have := hv0 v hv
      rw [h1]; field_simp
    obtain ⟨w, hw⟩ : ∃ w, w = v * Complex.exp (-(θ : ℂ) * Complex.I) := ⟨_, rfl⟩
    have h3 : v = (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.norm_mul_exp_arg_mul_I, hw, mul_assoc, ← Complex.exp_add,
        show -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 by ring, Complex.exp_zero, mul_one]
    have h4 : Complex.exp (P.ℓ1 (g v)) =
        (Real.exp (P.ℓ1 (g v)).re : ℂ) * Complex.exp (((P.ℓ1 (g v)).im : ℂ) * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    have h5 : g v = ((‖w‖ * Real.exp (P.ℓ1 (g v)).re : ℝ) : ℂ) * Complex.exp ((α v : ℂ) * Complex.I) := by
      have hαv : (α v : ℂ) * Complex.I = (Complex.arg w : ℂ) * Complex.I + (θ : ℂ) * Complex.I +
          ((P.ℓ1 (g v)).im : ℂ) * Complex.I := by
        rw [hα, hw]; push_cast; ring
      rw [hαv, Complex.exp_add, Complex.exp_add]
      conv_lhs => rw [h2, h4]
      conv_lhs => arg 1; rw [h3]
      push_cast; ring
    have h6 : ‖g v‖ = ‖w‖ * Real.exp (P.ℓ1 (g v)).re := by
      conv_lhs => rw [h5]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg]
      positivity
    have h7 : (‖g v‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 (hgv0 v hv)).ne'
    rw [eq_div_iff h7, h6, mul_comm]
    exact h5.symm
  -- the plane data at the point
  have hcar' : f u0 = x.1.η (1 + (t : ℝ)) := hcar t ht (hBD htB)
  obtain ⟨η0, hη0⟩ : ∃ η0, η0 = x.1.η (1 + (t : ℝ)) := ⟨_, rfl⟩
  have hηa : η0 = (P.R : ℂ) * a0 := by rw [ha0def, hRG, hcar', hη0]
  have hη00 : η0 ≠ 0 := by rw [hηa]; exact mul_ne_zero hR0 ha0D.2
  obtain ⟨L0, hL0⟩ : ∃ L0, L0 = x.1.tipLog (1 + (t : ℝ)) := ⟨_, rfl⟩
  have hexpL0 : Complex.exp L0 = η0 := by
    rw [hL0, hη0]
    exact N29_1.exp_tipLog (((hg (1 + (t : ℝ))).2.2.2 _ le_rfl).2.1) (by rw [← hη0]; exact hη00)
  obtain ⟨lg, hlg⟩ : ∃ lg : ℂ → ℂ, lg = fun z => L0 + Complex.log (z / η0) := ⟨_, rfl⟩
  have hηn : ‖η0‖ = P.R * ‖a0‖ := by rw [hηa, norm_mul, hRn]
  have hslit : ∀ z, ‖z - (P.R : ℂ) * a0‖ ≤ P.R * ρ0 → z / η0 ∈ Complex.slitPlane := by
    intro z hz
    refine Or.inl ?_
    have h1 : ‖z / η0 - 1‖ ≤ 1 / 8 := by
      have e : z / η0 - 1 = (z - η0) / η0 := by field_simp
      rw [e, norm_div, div_le_iff₀ (norm_pos_iff.2 hη00), hηn]
      rw [← hηa] at hz
      have := mul_le_mul_of_nonneg_left hρ0a hRpos.le
      linarith
    have h2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h1)).1
    rw [Complex.sub_re, Complex.one_re] at h2
    linarith
  have hslit' : ∀ z ∈ Metric.ball ((P.R : ℂ) * a0) (P.R * ρ0), z / η0 ∈ Complex.slitPlane := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    exact hslit z hz.le
  have hlgd : DifferentiableOn ℂ lg (Metric.ball ((P.R : ℂ) * a0) (P.R * ρ0)) := by
    intro z hz
    rw [hlg]
    exact ((differentiableAt_const _).add
      ((differentiableAt_id.div_const η0).clog (hslit' z hz))).differentiableWithinAt
  have hlge : ∀ z ∈ Metric.ball ((P.R : ℂ) * a0) (P.R * ρ0), Complex.exp (lg z) = z := by
    intro z hz
    have h0 : z / η0 ≠ 0 := Complex.slitPlane_ne_zero (hslit' z hz)
    rw [hlg]
    change Complex.exp (L0 + Complex.log (z / η0)) = z
    rw [Complex.exp_add, hexpL0, Complex.exp_log h0]
    field_simp
  have hlgη : lg η0 = L0 := by
    rw [hlg]
    change L0 + Complex.log (η0 / η0) = L0
    rw [div_self hη00, Complex.log_one, add_zero]
  obtain ⟨N, hN0⟩ := N22_1Fin.exists_turn (x.1.U 1)
  have hN : x.1.U 1 - fracTurn (x.1.U 1) = N * fullTurn := by linarith
  obtain ⟨i, hi⟩ := hal
  have hmaps : ∀ v ∈ Metric.ball a0 ρ0, (P.R : ℂ) * v ∈ Metric.ball ((P.R : ℂ) * a0) (P.R * ρ0) := by
    intro v hv
    rw [Metric.mem_ball, dist_eq_norm] at hv ⊢
    rw [← mul_sub, norm_mul, hRn]
    exact mul_lt_mul_of_pos_left hv hRpos
  -- the chart at the time one, along the image
  have hx1 : ∀ v ∈ G '' P.B, chart (x.1.inv 1) (g v) = (P.R : ℂ) * v := by
    intro v hv
    rw [← hchart _ (hBD (hgB v hv)), ← hRG, hGg v hv]
  have hext : ∀ v ∈ G '' P.B, (P.R : ℂ) * v ∈ x.1.exterior 1 := by
    intro v hv
    rw [← hx1 v hv]
    exact chart_mem_exterior hf1 (hpd ▸ hBD (hgB v hv))
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = x.1.extLog 1 (fun y => y * x.1.jCoord 1 y / Real.exp 1) := ⟨_, rfl⟩
  obtain ⟨Lq, hLq⟩ : ∃ Lq, Lq = x.1.extLog 1 (fun y => -y ^ 2 * deriv (x.1.jCoord 1) y / Real.exp 1) := ⟨_, rfl⟩
  have hQspec := extLog_Q_spec hf1
  have hLspec := extLog_L_spec hf1
  simp only at hQspec hLspec
  rw [← hQ] at hQspec
  rw [← hLq] at hLspec
  have hj : ∀ v ∈ G '' P.B, x.1.jCoord 1 ((P.R : ℂ) * v) = g v := by
    intro v hv
    rw [← hx1 v hv]
    exact jCoord_chart hf1 (hpd ▸ hBD (hgB v hv))
  have hQe : ∀ v ∈ G '' P.B, Complex.exp (Q ((P.R : ℂ) * v)) = (P.R : ℂ) * v * g v / (Real.exp 1 : ℂ) := by
    intro v hv
    rw [hQspec.2.2 _ (hext v hv), hj v hv]
  have hder' : ∀ v ∈ G '' P.B, deriv (chart (x.1.inv 1)) (g v) =
      (P.R : ℂ) * Complex.exp (-(P.ℓ2 (g v))) := by
    intro v hv
    have hgvB := hgB v hv
    have h1 : HasDerivAt G (Complex.exp (-(P.ℓ2 (g v)))) (g v) := by
      rw [← hder _ hgvB]
      exact (hGd.differentiableAt (hBo.mem_nhds hgvB)).hasDerivAt
    have h2 : chart (x.1.inv 1) =ᶠ[𝓝 (g v)] fun u => (P.R : ℂ) * G u := by
      filter_upwards [hBo.mem_nhds hgvB] with u hu
      rw [hRG, hchart u (hBD hu)]
    exact ((h1.const_mul (P.R : ℂ)).congr_of_eventuallyEq h2).deriv
  have hLe : ∀ v ∈ G '' P.B, Complex.exp (Lq ((P.R : ℂ) * v)) =
      -((P.R : ℂ) * v) ^ 2 * ((P.R : ℂ) * Complex.exp (-(P.ℓ2 (g v))))⁻¹ / (Real.exp 1 : ℂ) := by
    intro v hv
    rw [hLspec.2.2 _ (hext v hv), (hasDerivAt_jCoord hf1 (hext v hv)).deriv, hj v hv, hder' v hv]
  -- continuity
  have hgc : ContinuousOn g (G '' P.B) := fun v hv => (hgd v hv).continuousAt.continuousWithinAt
  have hℓ1c : ContinuousOn (fun v => (P.ℓ1 (g v)).im) (Metric.ball a0 ρ0) :=
    Complex.continuous_im.comp_continuousOn (hd1.continuousOn.comp (hgc.mono hbsubG) fun v hv => hgB v (hbsubG hv))
  have hℓ2c : ContinuousOn (fun v => (P.ℓ2 (g v)).im) (Metric.ball a0 ρ0) :=
    Complex.continuous_im.comp_continuousOn (hd2.continuousOn.comp (hgc.mono hbsubG) fun v hv => hgB v (hbsubG hv))
  have hargc : ContinuousOn (fun v : ℂ => Complex.arg (v * Complex.exp (-(θ : ℂ) * Complex.I))) (Metric.ball a0 ρ0) := by
    intro v hv
    have h1 : ContinuousAt Complex.arg (v * Complex.exp (-(θ : ℂ) * Complex.I)) :=
      Complex.continuousAt_arg (Or.inl (hhalf v hv))
    exact (ContinuousAt.comp (g := Complex.arg) (f := fun v : ℂ => v * Complex.exp (-(θ : ℂ) * Complex.I)) h1
      (continuousAt_id.mul continuousAt_const)).continuousWithinAt
  have hαc : ContinuousOn α (Metric.ball a0 ρ0) := by
    rw [hα]; exact (hℓ1c.add continuousOn_const).add hargc
  have hRc : ContinuousOn (fun v : ℂ => (P.R : ℂ) * v) (Metric.ball a0 ρ0) := (continuous_const.mul continuous_id).continuousOn
  have hRext : MapsTo (fun v : ℂ => (P.R : ℂ) * v) (Metric.ball a0 ρ0) (x.1.exterior 1) :=
    fun v hv => hext v (hbsubG hv)
  have hQc : ContinuousOn (fun v => (Q ((P.R : ℂ) * v)).im) (Metric.ball a0 ρ0) :=
    Complex.continuous_im.comp_continuousOn (hQspec.1.continuousOn.comp hRc hRext)
  have hLc : ContinuousOn (fun v => (Lq ((P.R : ℂ) * v)).im) (Metric.ball a0 ρ0) :=
    Complex.continuous_im.comp_continuousOn (hLspec.1.continuousOn.comp hRc hRext)
  have hlgc : ContinuousOn (fun v => (lg ((P.R : ℂ) * v)).im) (Metric.ball a0 ρ0) :=
    Complex.continuous_im.comp_continuousOn (hlgd.continuousOn.comp hRc hmaps)
  have hpre : IsPreconnected (Metric.ball a0 ρ0) := (convex_ball a0 ρ0).isPreconnected
  -- the bracket of the chart term is a constant multiple of `2π`
  obtain ⟨β, hβ⟩ : ∃ β : ℂ → ℝ, β = fun v => -2 * (Q ((P.R : ℂ) * v)).im + 2 * α v + (Lq ((P.R : ℂ) * v)).im + π -
      (P.ℓ2 (g v)).im := ⟨_, rfl⟩
  have hβc : ContinuousOn β (Metric.ball a0 ρ0) := by
    rw [hβ]
    exact ((((continuousOn_const.mul hQc).add (continuousOn_const.mul hαc)).add hLc).add continuousOn_const).sub hℓ2c
  have hβi : ∀ v ∈ Metric.ball a0 ρ0, ∃ n : ℤ, β v = n * (2 * π) := by
    intro v hv
    have hvG := hbsubG hv
    have hgvn : (‖g v‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 (hgv0 v hvG)).ne'
    obtain ⟨W, hWdef⟩ : ∃ W : ℂ, W = -(2 : ℂ) * Q ((P.R : ℂ) * v) + Lq ((P.R : ℂ) * v) + (π : ℂ) * Complex.I -
        P.ℓ2 (g v) + 2 * ((α v : ℂ) * Complex.I) := ⟨_, rfl⟩
    have hWe : Complex.exp W = ((Real.exp 1 / (P.R * ‖g v‖ ^ 2) : ℝ) : ℂ) := by
      have h2 : Complex.exp (-(2 : ℂ) * Q ((P.R : ℂ) * v)) = (Complex.exp (Q ((P.R : ℂ) * v)) ^ 2)⁻¹ := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring
      have h3 : Complex.exp (2 * ((α v : ℂ) * Complex.I)) = Complex.exp ((α v : ℂ) * Complex.I) ^ 2 := by
        rw [← Complex.exp_nat_mul]; norm_num
      rw [hWdef, Complex.exp_add, Complex.exp_sub, Complex.exp_add, Complex.exp_add, h2, h3, Complex.exp_pi_mul_I,
        hQe v hvG, hLe v hvG, hαe v hvG, Complex.exp_neg]
      have he1 : (Real.exp 1 : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos 1).ne'
      have := hv0 v hvG
      have := hgv0 v hvG
      have := Complex.exp_ne_zero (P.ℓ2 (g v))
      push_cast
      field_simp
    have hpos : 0 < Real.exp 1 / (P.R * ‖g v‖ ^ 2) := by
      have := norm_pos_iff.2 (hgv0 v hvG)
      positivity
    obtain ⟨n, hn⟩ := im_of_exp_pos hpos hWe
    refine ⟨n, ?_⟩
    rw [← hn, hWdef, hβ]
    simp [Complex.mul_im, Complex.mul_re]
    ring
  obtain ⟨n, hn⟩ := hβi a0 ha0mem
  have hβn : ∀ v ∈ Metric.ball a0 ρ0, β v = n * (2 * π) := fun v hv => by
    rw [const_of_int hpre hβc hβi v hv a0 ha0mem, hn]
  -- the argument of the mean against the logarithm of the plane
  obtain ⟨γ, hγ⟩ : ∃ γ : ℂ → ℝ, γ = fun v => (Q ((P.R : ℂ) * v)).im - α v - (lg ((P.R : ℂ) * v)).im := ⟨_, rfl⟩
  have hγc : ContinuousOn γ (Metric.ball a0 ρ0) := by
    rw [hγ]; exact (hQc.sub hαc).sub hlgc
  have hγi : ∀ v ∈ Metric.ball a0 ρ0, ∃ n : ℤ, γ v = n * (2 * π) := by
    intro v hv
    have hvG := hbsubG hv
    have hgvn : (‖g v‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 (hgv0 v hvG)).ne'
    have hWe : Complex.exp (Q ((P.R : ℂ) * v) - lg ((P.R : ℂ) * v) - (α v : ℂ) * Complex.I) =
        ((‖g v‖ / Real.exp 1 : ℝ) : ℂ) := by
      rw [Complex.exp_sub, Complex.exp_sub, hQe v hvG, hlge _ (hmaps v hv), hαe v hvG]
      have he1 : (Real.exp 1 : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos 1).ne'
      have := hv0 v hvG
      have := hgv0 v hvG
      push_cast
      field_simp
    have hpos : 0 < ‖g v‖ / Real.exp 1 := div_pos (norm_pos_iff.2 (hgv0 v hvG)) (Real.exp_pos 1)
    obtain ⟨m, hm⟩ := im_of_exp_pos hpos hWe
    refine ⟨m, ?_⟩
    rw [← hm, hγ]
    simp [Complex.mul_im]
    ring
  have hγa : γ a0 = -((N : ℝ) * (2 * π)) := by
    have hg0 : g a0 = u0 := hgG u0 htB
    have h1 : Complex.arg (a0 * Complex.exp (-(θ : ℂ) * Complex.I)) = 0 := by
      have e : a0 * Complex.exp (-(θ : ℂ) * Complex.I) = (‖a0‖ : ℂ) := by
        conv_lhs => arg 1; rw [hpol]
        rw [mul_assoc, ← Complex.exp_add, show (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 by ring,
          Complex.exp_zero, mul_one]
      rw [e, Complex.arg_ofReal_of_nonneg (norm_nonneg _)]
    have h2 : α a0 = (radialCoverTip (x.1.inward 1).W t).re := by
      rw [hα]
      change (P.ℓ1 (g a0)).im + θ + Complex.arg (a0 * Complex.exp (-(θ : ℂ) * Complex.I)) = _
      rw [h1, hg0, hθ]; ring
    have h3 : Q ((P.R : ℂ) * a0) = extQ x.1 1 u0 := by
      rw [show extQ x.1 1 u0 = _ from extDisc_of_ne _ hu00, ← hchart u0 (hBD htB), ← hRG, hQ]
    have h4 : lg ((P.R : ℂ) * a0) = L0 := by rw [← hηa, hlgη]
    have h5 := tip_identity hg t hWc hgen (hBD htB).1 N hN
    rw [hγ]
    change (Q ((P.R : ℂ) * a0)).im - α a0 - (lg ((P.R : ℂ) * a0)).im = _
    rw [h2, h3, h4, hL0, h5]; ring
  have hγn : ∀ v ∈ Metric.ball a0 ρ0, γ v = -((N : ℝ) * (2 * π)) := fun v hv => by
    rw [const_of_int hpre hγc hγi v hv a0 ha0mem, hγa]
  -- the field
  obtain ⟨proj, hproj⟩ : ∃ proj : ℂ → ℂ, proj = fun ζ => a0 + (ρ0 / max ρ0 ‖ζ - a0‖) • (ζ - a0) := ⟨_, rfl⟩
  have hmax : ∀ ζ : ℂ, 0 < max ρ0 ‖ζ - a0‖ := fun ζ => hρ0.trans_le (le_max_left _ _)
  have hprojc : Continuous proj := by
    rw [hproj]
    have h0 : Continuous fun ζ : ℂ => ζ - a0 := continuous_id.sub continuous_const
    have h1 : Continuous fun ζ : ℂ => ρ0 / max ρ0 ‖ζ - a0‖ :=
      continuous_const.div (continuous_const.max h0.norm) fun ζ => (hmax ζ).ne'
    exact continuous_const.add (h1.smul h0)
  have hprojb : ∀ ζ, ‖proj ζ - a0‖ ≤ ρ0 := by
    intro ζ
    rw [hproj]
    change ‖a0 + (ρ0 / max ρ0 ‖ζ - a0‖) • (ζ - a0) - a0‖ ≤ ρ0
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hρ0.le (hmax ζ).le), div_mul_eq_mul_div,
      div_le_iff₀ (hmax ζ)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hρ0.le
  have hprojid : ∀ ζ ∈ Metric.ball a0 ρ0, proj ζ = ζ := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_eq_norm] at hζ
    rw [hproj]
    change a0 + (ρ0 / max ρ0 ‖ζ - a0‖) • (ζ - a0) = ζ
    rw [max_eq_left hζ.le, div_self hρ0.ne', one_smul, add_sub_cancel]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = -i := ⟨_, rfl⟩
  obtain ⟨j, hjn⟩ : ∃ j : ℤ, j = n - N := ⟨_, rfl⟩
  obtain ⟨at', hat⟩ : ∃ at' : ℂ → ℝ, at' = fun ζ => -(planeSeed p).A * (lg ((P.R : ℂ) * proj ζ)).im +
      m * (planeSeed p).r + j * (Seed.flow p.q 0 0).r := ⟨_, rfl⟩
  have hatc : Continuous at' := by
    have h1 : Continuous fun ζ => lg ((P.R : ℂ) * proj ζ) := by
      rw [hlg]
      refine continuous_const.add (Continuous.clog ((continuous_const.mul hprojc).div_const _) fun ζ => ?_)
      refine hslit _ ?_
      rw [← mul_sub, norm_mul, hRn]
      exact mul_le_mul_of_nonneg_left (hprojb ζ) hRpos.le
    rw [hat]
    exact ((continuous_const.mul (Complex.continuous_im.comp h1)).add continuous_const).add continuous_const
  have hDo : IsOpen D := Metric.isOpen_ball
  have hdw : points dWin = D := hDo.interior_eq
  have hpw : points punctured = D \ {0} := (hDo.sdiff isClosed_singleton).interior_eq
  have hRd : ∀ S : Set ℂ, DifferentiableOn ℂ (fun ζ : ℂ => (P.R : ℂ) * ζ) S :=
    fun S => (differentiable_id.const_mul _).differentiableOn
  have hRi : ∀ S : Set ℂ, InjOn (fun ζ : ℂ => (P.R : ℂ) * ζ) S := fun S a _ b _ h => mul_left_cancel₀ hR0 h
  have htop : ∀ (S : Set ℂ) (h : ℂ → ℂ), MapsTo h S (points (⊤ : Window)) := fun _ _ _ _ => trivial
  obtain ⟨ψ, hψ⟩ : ∃ ψ : DiskField, ψ = pullAdd dWin (fun ζ => (P.R : ℂ) * ζ) at' x.2.rep := ⟨_, rfl⟩
  have hres : (x.1.record p.ρ 1).2.2.strength p.q = (planeSeed p).a := by
    have htot : (x.1.record p.ρ 1).2.2.total = p.ρ := PlaneTurn.total_reciprocal _ _ _
    unfold CircleWord.strength
    rw [htot]
    change chi p.q + (2 + p.ρ) / (2 * Real.sqrt p.q) =
      2 * chi p.q + ((p.ρ + 2) * lam p.q / fullTurn - chi p.q)
    have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
    unfold lam InteractingSLE.sleLambda fullTurn
    field_simp
    ring
  refine ⟨a0, ρ0, lg, m, j, ψ, hρ0, ?_, hbsubG.trans (by rw [hGdef]), hbsubG.trans hGBD, hlgd, hlge, ?_, ?_⟩
  · change P.G f u0 ∈ Metric.ball a0 ρ0
    rw [← hGdef]; exact ha0mem
  · intro i' hi'
    have hii : i' = i := by
      have h1 := N29_2.selectedBankRead_limit_of_aligned hgood (⟨x.1, hg⟩, x.2.rep) i' hi'
      have h2 := N29_2.selectedBankRead_limit_of_aligned hgood (⟨x.1, hg⟩, x.2.rep) i hi
      have h3 := tendsto_nhds_unique h1 h2
      exact_mod_cast mul_right_cancel₀ hrpos.ne' h3
    subst hii
    change lg (Ray.atPoint ⊤ 0 (x.1.addIndex i').sequence (1 + (t : ℝ))) =
      deck m (Ray.logPath (around ⊤ 0) (x.1.addIndex i').sequence (1 + (t : ℝ)))
    rw [N29_1.atPoint_sequence hT, N29_1.around_top_zero, N29_1.logPath_sequence hT, N29_1.deck_deck, hm,
      add_neg_cancel, ← hη0, hlgη, hL0]
    simp [deck]
  intro c ρ hb
  have hbo : IsOpen (Metric.ball c ρ) := Metric.isOpen_ball
  have hbG : Metric.ball c ρ ⊆ G '' P.B := hb.trans hbsubG
  have hbD : Metric.ball c ρ ⊆ D \ {0} := hbG.trans hGBD
  have hpb : points (win (Metric.ball c ρ)) = Metric.ball c ρ := hbo.interior_eq
  have hbd : win (Metric.ball c ρ) ≤ dWin := by
    change interior (Metric.ball c ρ) ⊆ interior D
    exact interior_mono (hbD.trans sdiff_subset)
  have hψb : restrictField (win (Metric.ball c ρ)) ψ =
      pullAdd (win (Metric.ball c ρ)) (fun ζ => (P.R : ℂ) * ζ) at' x.2.rep := by
    rw [hψ]
    exact N21_2.restrictField_pullAdd hbd (hRd _) (hRi _) (htop _ _) hatc.continuousOn _
  have hat_on : EqOn at' (fun ζ => -(planeSeed p).A * (lg ((P.R : ℂ) * ζ)).im + m * (planeSeed p).r +
      j * (Seed.flow p.q 0 0).r) (points (win (Metric.ball c ρ))) := by
    intro ζ hζ
    rw [hpb] at hζ
    rw [hat]
    change -(planeSeed p).A * (lg ((P.R : ℂ) * proj ζ)).im + _ + _ = _
    rw [hprojid ζ (hb hζ)]
  refine ⟨hψb.trans (N4_6FieldRead.pullAdd_congr_on _ (fun _ _ => rfl) hat_on), ?_⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : DiskField,
      φ = stubField p ℓ (x.1.record p.ρ 1) (x.1.rechart (planeSeed p) 1 x.2) := ⟨_, rfl⟩
  rw [← hφ] at hrel
  obtain ⟨s, hs⟩ : ∃ s, s = (x.1.record p.ρ 1).2.2.strength p.q := ⟨_, rfl⟩
  rw [← hs] at hrel hres ⊢
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ → ℝ, κ = fun u => chi p.q * (P.ℓ2 u).im - s * (P.ℓ1 u).im := ⟨_, rfl⟩
  have hκc : ContinuousOn κ P.B := by
    rw [hκ]
    exact (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hd2.continuousOn)).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hd1.continuousOn))
  -- the local inverse on parts of the image
  have hgd' : ∀ S : Set ℂ, S ⊆ G '' P.B → DifferentiableOn ℂ g S :=
    fun S hS v hv => (hgd v (hS hv)).differentiableAt.differentiableWithinAt
  have hgi' : ∀ S : Set ℂ, S ⊆ G '' P.B → InjOn g S := by
    intro S hS a ha b hb' h
    rw [← hGg a (hS ha), ← hGg b (hS hb'), h]
  have hκg : ∀ S : Set ℂ, S ⊆ G '' P.B → ContinuousOn (fun v => -κ (g v)) S :=
    fun S hS => (hκc.comp (hgc.mono hS) fun v hv => hgB v (hS hv)).neg
  have hgdisk : ∀ S : Set ℂ, S ⊆ G '' P.B → MapsTo g S (points dWin) := fun S hS v hv => by
    rw [hdw]; exact (hBD (hgB v (hS hv))).1
  have hgpunc : ∀ S : Set ℂ, S ⊆ G '' P.B → MapsTo g S (points punctured) := fun S hS v hv => by
    rw [hpw]; exact hBD (hgB v (hS hv))
  have hA' : restrictField (win (Metric.ball c ρ)) φ' =
      pullAdd (win (Metric.ball c ρ)) g (fun v => -κ (g v)) φ := by
    have hD0 : ∀ χ : Test (win (Metric.ball c ρ)), (restrictField (win (Metric.ball c ρ)) φ' -
        pullAdd (win (Metric.ball c ρ)) g (fun v => -κ (g v)) φ) χ = 0 := by
      intro χ
      refine N35_1.fld_eq_zero_of_balls _ (fun p' hp' => ?_) χ
      rw [hpb] at hp'
      have hp'G := hbG hp'
      have hu1 := hgB p' hp'G
      obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 hBo (g p') hu1
      have himg : IsOpen (G '' Metric.ball (g p') ε) :=
        isOpen_image_chart hBo hGd hGne Metric.isOpen_ball hεB
      have hp'i : p' ∈ G '' Metric.ball (g p') ε := ⟨g p', Metric.mem_ball_self hε, hGg p' hp'G⟩
      obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 (himg.inter hbo) p' ⟨hp'i, hp'⟩
      refine ⟨r, hr, ?_⟩
      have hSb : win (Metric.ball p' r) ≤ win (Metric.ball c ρ) := by
        change interior (Metric.ball p' r) ⊆ interior (Metric.ball c ρ)
        exact interior_mono (hrs.trans inter_subset_right)
      refine represents_zero_of_restrict _ _ Metric.isOpen_ball hSb ?_
      have hSd : win (Metric.ball p' r) ≤ dWin := hSb.trans hbd
      have hps : points (win (Metric.ball p' r)) = Metric.ball p' r := Metric.isOpen_ball.interior_eq
      have hpe : points (win (Metric.ball (g p') ε)) = Metric.ball (g p') ε := Metric.isOpen_ball.interior_eq
      have hEd : win (Metric.ball (g p') ε) ≤ dWin := by
        change interior (Metric.ball (g p') ε) ⊆ interior D
        exact interior_mono (hεB.trans (hBD.trans sdiff_subset))
      have hSG : points (win (Metric.ball p' r)) ⊆ G '' P.B := by
        rw [hps]; exact hrs.trans (inter_subset_right.trans hbG)
      have hgE : MapsTo g (points (win (Metric.ball p' r))) (points (win (Metric.ball (g p') ε))) := by
        intro v hv
        rw [hps] at hv
        rw [hpe]
        obtain ⟨u, hu, huv⟩ := (hrs hv).1
        rw [← huv, hgG u (hεB hu)]; exact hu
      have hE := hrel (g p') ε hεB
      rw [← hGdef, ← hκ] at hE
      have hGE : DifferentiableOn ℂ G (points (win (Metric.ball (g p') ε))) := by rw [hpe]; exact hGd.mono hεB
      have hGiE : InjOn G (points (win (Metric.ball (g p') ε))) := by rw [hpe]; exact hGi.mono hεB
      have hGmE : MapsTo G (points (win (Metric.ball (g p') ε))) (points dWin) := by
        intro u hu; rw [hpe] at hu; rw [hdw]; exact (hGD (hεB hu)).1
      have hκE : ContinuousOn κ (points (win (Metric.ball (g p') ε))) := by rw [hpe]; exact hκc.mono hεB
      have hR1 : restrictField (win (Metric.ball p' r)) (restrictField (win (Metric.ball c ρ)) φ') =
          restrictField (win (Metric.ball p' r)) φ' := by
        rw [← N27_5.pullAdd_id_gen hbd (fun _ => (0 : ℝ)) (fun _ => rfl) φ',
          N21_2.restrictField_pullAdd (U := dWin) (f := fun z : ℂ => z) hSb differentiableOn_id (injOn_id _)
            (fun v hv => by rw [hdw]; rw [hpb] at hv; exact (hbD hv).1) continuousOn_const]
        exact N27_5.pullAdd_id_gen hSd (fun _ => (0 : ℝ)) (fun _ => rfl) φ'
      have hR2 : restrictField (win (Metric.ball p' r)) (pullAdd (win (Metric.ball c ρ)) g (fun v => -κ (g v)) φ) =
          restrictField (win (Metric.ball p' r)) φ' := by
        have hbG' : points (win (Metric.ball c ρ)) ⊆ G '' P.B := by rw [hpb]; exact hbG
        rw [N21_2.restrictField_pullAdd hSb (hgd' _ hbG') (hgi' _ hbG') (hgdisk _ hbG') (hκg _ hbG'),
          ← N27_5.pullAdd_restrict_left hEd (hgd' _ hSG) (hgi' _ hSG) hgE (hκg _ hSG), hE,
          N4_6FieldCompose.pullAdd_comp hGE hGiE hGmE hκE (hgd' _ hSG) (hgi' _ hSG) hgE (hκg _ hSG),
          ← N27_5.pullAdd_id_gen hSd (fun _ => (0 : ℝ)) (fun _ => rfl) φ']
        refine N4_6FieldRead.pullAdd_congr_on _ (fun v hv => ?_) (fun v hv => ?_)
        · exact hGg v (hSG hv)
        · change κ (g v) + -κ (g v) = 0
          ring
      rw [N4_1.restrictField_sub hSb, hR1, hR2, sub_self]
    exact sub_eq_zero.1 (ContinuousLinearMap.ext fun χ => by exact hD0 χ)
  -- the angular term
  obtain ⟨ang, hang⟩ : ∃ ang : ℂ → ℝ, ang = fun ζ => s * (θ + Complex.arg (ζ * Complex.exp (-(θ : ℂ) * Complex.I))) :=
    ⟨_, rfl⟩
  have hangc : ContinuousOn ang (points (win (Metric.ball c ρ))) := by
    rw [hang, hpb]
    exact continuousOn_const.mul (continuousOn_const.add (hargc.mono hb))
  have hbid : MapsTo (id : ℂ → ℂ) (points (win (Metric.ball c ρ))) (points (win (Metric.ball c ρ))) := fun _ h => h
  have hbG' : points (win (Metric.ball c ρ)) ⊆ G '' P.B := by rw [hpb]; exact hbG
  have h1 : diskAngular s θ (win (Metric.ball c ρ)) φ' =
      pullAdd (win (Metric.ball c ρ)) g (fun v => -κ (g v) + ang v) φ := by
    unfold diskAngular
    rw [← hang, ← N27_5.pullAdd_restrict_left hbd differentiableOn_id (injOn_id _) hbid hangc, hA',
      N4_6FieldCompose.pullAdd_comp (hgd' _ hbG') (hgi' _ hbG') (hgdisk _ hbG') (hκg _ hbG') differentiableOn_id
        (injOn_id _) hbid hangc]
    exact N4_6FieldRead.pullAdd_congr_on _ (fun _ _ => rfl) (fun _ _ => rfl)
  -- through the plane field
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = -(((i + N : ℤ) : ℝ) * (planeSeed p).r) := ⟨_, rfl⟩
  have hφrep : restrictField punctured φ = shift (cutExteriorField (planeSeed p) x.1 1 x.2.rep) c0 := by
    rw [hφ, hc0]; exact hrep i N hi hN
  have hpd1 : punctured ≤ dWin := by
    change interior (D \ {0}) ⊆ interior D
    exact interior_mono sdiff_subset
  have hcd : DifferentiableOn ℂ (localCoord (x.1.inv 1)) (points punctured) := by
    rw [hpw]; exact hpd ▸ hchd
  have hci : InjOn (localCoord (x.1.inv 1)) (points punctured) := by
    rw [hpw]; exact hpd ▸ (isConformalBijection_chart hf1).2.injOn
  have hcm : ContinuousOn (fun z => -x.1.chartTerm (planeSeed p) 1 (localCoord (x.1.inv 1) z)) (points punctured) := by
    refine ((N21_2Fin.continuousOn_chartTerm hf1 (planeSeed p)).comp hcd.continuousOn fun u hu => ?_).neg
    rw [hpw] at hu
    exact chart_mem_exterior hf1 (hpd ▸ hu)
  have hsum : ContinuousOn (fun v => -κ (g v) + ang v) (points (win (Metric.ball c ρ))) :=
    (hκg _ hbG').add hangc
  obtain ⟨E1, hE1⟩ : ∃ E1 : ℂ → ℝ, E1 = fun z => -x.1.chartTerm (planeSeed p) 1 (localCoord (x.1.inv 1) (g z)) +
      (-κ (g z) + ang z) := ⟨_, rfl⟩
  have hE1c : ContinuousOn E1 (points (win (Metric.ball c ρ))) := by
    rw [hE1]
    exact (hcm.comp ((hgd' _ hbG').continuousOn) (hgpunc _ hbG')).add hsum
  have h2 : diskAngular s θ (win (Metric.ball c ρ)) φ' =
      shift (pullAdd (win (Metric.ball c ρ)) (fun ζ => (P.R : ℂ) * ζ) E1 x.2.rep) c0 := by
    rw [h1, ← N27_5.pullAdd_restrict_left hpd1 (hgd' _ hbG') (hgi' _ hbG') (hgpunc _ hbG') hsum, hφrep,
      N21_2.pullAdd_shift_window (hgd' _ hbG') (hgi' _ hbG') (hgpunc _ hbG') hsum]
    unfold cutExteriorField
    rw [N4_6FieldCompose.pullAdd_comp hcd hci (htop _ _) hcm (hgd' _ hbG') (hgi' _ hbG') (hgpunc _ hbG') hsum]
    congr 1
    rw [hE1]
    refine N4_6FieldRead.pullAdd_congr_on _ (fun v hv => ?_) (fun _ _ => rfl)
    exact hx1 v (hbG' hv)
  have hsz : ∀ (F : Fld (win (Metric.ball c ρ))), shift F 0 = F := fun F =>
    ContinuousLinearMap.ext fun χ => (N21_2Fin.shift_apply _ 0 χ).trans (by rw [zero_mul]; exact add_zero _)
  have h3 : shift (pullAdd (win (Metric.ball c ρ)) (fun ζ => (P.R : ℂ) * ζ) E1 x.2.rep) c0 =
      pullAdd (win (Metric.ball c ρ)) (fun ζ => (P.R : ℂ) * ζ) (fun z => E1 z + c0) x.2.rep := by
    have h := N21_2Fin.pullAdd_shift (f := fun ζ : ℂ => (P.R : ℂ) * ζ) (V := win (Metric.ball c ρ)) (U := ⊤)
      (hRd _) (hRi _) (htop _ _) hE1c 0 (-c0) (g' := fun z => E1 z + c0) (fun z _ => by ring) x.2.rep
    have e0 : shift x.2.rep 0 = x.2.rep := ContinuousLinearMap.ext fun χ => (N21_2Fin.shift_apply _ 0 χ).trans (by rw [zero_mul]; exact add_zero _)
    rw [e0, show (0 : ℝ) - -c0 = c0 by ring] at h
    exact h.symm
  rw [h2, h3, hψb]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun _ _ => rfl) (fun v hv => ?_)
  have hvb : v ∈ Metric.ball c ρ := by rwa [hpb] at hv
  have hv0' := hb hvb
  have hvG := hbsubG hv0'
  rw [hE1, hat]
  change -x.1.chartTerm (planeSeed p) 1 (chart (x.1.inv 1) (g v)) + (-κ (g v) + ang v) + c0 =
    -(planeSeed p).A * (lg ((P.R : ℂ) * proj v)).im + m * (planeSeed p).r + j * (Seed.flow p.q 0 0).r
  rw [hx1 v hvG, hprojid v hv0']
  have hct : x.1.chartTerm (planeSeed p) 1 ((P.R : ℂ) * v) =
      (planeSeed p).a * (Q ((P.R : ℂ) * v)).im - chi p.q * (Lq ((P.R : ℂ) * v)).im - π * chi p.q := by
    unfold PlaneRay.chartTerm
    rw [hQ, hLq]
    change _ * _ - _ * _ + 0 * _ + 0 * _ - _ = _
    change (planeSeed p).a * _ - chi p.q * _ + 0 * _ + 0 * _ - π * chi p.q = _
    ring
  have hangv : ang v = s * (θ + Complex.arg (v * Complex.exp (-(θ : ℂ) * Complex.I))) := by rw [hang]
  have hκv : κ (g v) = chi p.q * (P.ℓ2 (g v)).im - s * (P.ℓ1 (g v)).im := by rw [hκ]
  have hαv : α v = (P.ℓ1 (g v)).im + θ + Complex.arg (v * Complex.exp (-(θ : ℂ) * Complex.I)) := by rw [hα]
  have hβv : -2 * (Q ((P.R : ℂ) * v)).im + 2 * α v + (Lq ((P.R : ℂ) * v)).im + π - (P.ℓ2 (g v)).im =
      n * (2 * π) := by
    have h := hβn v hv0'
    rw [hβ] at h
    exact h
  have hγv : (Q ((P.R : ℂ) * v)).im - α v - (lg ((P.R : ℂ) * v)).im = -((N : ℝ) * (2 * π)) := by
    have h := hγn v hv0'
    rw [hγ] at h
    exact h
  have hA2 : (planeSeed p).A * (2 * π) = (planeSeed p).r - chi p.q * (2 * π) := by
    have e : (planeSeed p).A = (planeSeed p).r / (2 * π) - chi p.q := rfl
    rw [e]
    field_simp
  have hae : (planeSeed p).a = 2 * chi p.q + (planeSeed p).A := rfl
  have hflow : (Seed.flow p.q 0 0).r = chi p.q * (2 * π) := by
    have hsq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
    have hsq2 : Real.sqrt p.q ^ 2 = p.q := Real.sq_sqrt hp.1.1.le
    unfold Seed.flow Seed.r lam chi InteractingSLE.sleLambda QuantumZipper.chiC fullTurn
    simp only [mul_zero, zero_div, add_zero]
    field_simp
    rw [hsq2]
    ring
  rw [hct, hangv, hκv, hc0, hflow, hres, hm, hjn]
  push_cast
  rw [hae]
  have hq1 : (Q ((P.R : ℂ) * v)).im = (lg ((P.R : ℂ) * v)).im + α v - (N : ℝ) * (2 * π) := by linarith
  have hl1 : (Lq ((P.R : ℂ) * v)).im =
      n * (2 * π) + 2 * (Q ((P.R : ℂ) * v)).im - 2 * α v - π + (P.ℓ2 (g v)).im := by linarith
  rw [hl1, hq1, hαv]
  linear_combination (N : ℝ) * hA2


end

end IGBlueprint.QLines
