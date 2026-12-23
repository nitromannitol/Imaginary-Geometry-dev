import IGBlueprint.Lib.N72_0FinVse
import IGBlueprint.Lib.N29_8PlaneImg
import IGBlueprint.Lib.N72_0FinArc
import IGBlueprint.Lib.N34_5FinRadB

/-!
# Node 72.0: the chart at a late time

`Fs W T`: the inverse chart of the disk at the time `T`. `norm_inv`: it is normalized. `rech_eq`: the rechart of 24.1 is the reading of `Vis.tm` in this chart.
`dom_image`: the datum of this chart brings minus the later field to minus the field. `bk_carry`: it brings the later banks to the banks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_0Fin.Ltc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N57_2Fin (liftC Is wp wp_inj wp_ne Ph ph lc)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N72_0Fin.Vis
open IGBlueprint.Lib.N72_0Fin.Car
open IGBlueprint.Lib.N72_0Fin.Loc
open IGBlueprint.Lib.N72_0Fin.Cov (Twist cor)
open IGBlueprint.Lib.N24_3Fin

variable {W : Angle} {T : ℝ≥0} {r r' : Radial} {Z Z' : BankPair} {p : Seed} {K : ℝ} {m : ℂ → ℝ}

/-- The inverse chart as a map of the sphere. -/
def Fs (W : Angle) (T : ℝ≥0) : SphereMap := atInfinity (radialInv W T)

/-- The domain at the time `T`. -/
def Us (W : Angle) (T : ℝ≥0) : Window := win (radialDomain W T)

theorem coord_Fs : localCoord (Fs W T) = radialInv W T := rfl

theorem dom_open (hA : AllGen W) : IsOpen (radialDomain W T) := by
  obtain ⟨-, h2, h3, -⟩ := hA.gen0 T
  rw [← h3.image_eq]
  exact QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball h2 h3.injOn

theorem pts_Us (hA : AllGen W) : points (Us W T) = radialDomain W T := (dom_open hA).interior_eq

theorem dom_sub (hA : AllGen W) : radialDomain W T ⊆ D := by
  rw [(hA.gen0 T).2.2.2.2.2]
  exact (connectedComponentIn_subset _ _).trans sdiff_subset

theorem cont_on (hA : AllGen W) : ContinuousOn (fun s : ℝ => W s.toNNReal) (Icc 0 (T : ℝ)) := (hA.cont.comp continuous_real_toNNReal).continuousOn

/-- **The chart is normalized.** -/
theorem norm_inv (hA : AllGen W) : normalizedDisk (Us W T) T (Fs W T) := by
  have hg := hA.gen0 T
  have hd := radialInv_hasDerivAt_zero (cont_on (T := T) hA)
  have h1 : deriv (radialInv W T) 0 = ((Real.exp (-(T:ℝ)) : ℝ) : ℂ) := by rw [hd.deriv]; push_cast; rfl
  have hn : N34_5Fin.Nm (points (Us W T)) (radialInv W T) := by
    refine ⟨⟨hg.2.1, by rw [pts_Us hA]; exact hg.2.2.1⟩, radialInv_zero (cont_on (T := T) hA), ?_⟩
    rw [h1, Complex.zero_lt_real]; exact Real.exp_pos _
  have h2 := hn.chart
  have h3 : -Real.log ‖deriv (radialInv W T) 0‖ = (T : ℝ) := by
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp, neg_neg]
  rw [h3] at h2; exact h2

/-- Two continuous logarithms of one function. -/
theorem logs_eq {f g : ℂ → ℂ} (hf : ContinuousOn f D) (hg : ContinuousOn g D) (h0 : f 0 = g 0) (h : ∀ z ∈ D, Complex.exp (f z) = Complex.exp (g z)) :
    EqOn f g D := by
  intro z hz
  have hm : ∀ t : ℝ, ((min (max t 0) 1 : ℝ) : ℂ) * z ∈ D := fun t => by
    have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    show _ ∈ ball (0:ℂ) 1
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_min (le_max_right _ _) zero_le_one)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _)) h1
  have hc : Continuous fun t : ℝ => ((min (max t 0) 1 : ℝ) : ℂ) * z := by fun_prop
  have h1 := N29_8Plane.log_unique (hf.comp_continuous hc hm) (hg.comp_continuous hc hm) (fun t => h _ (hm t)) (by simpa using h0) 1
  simpa using h1

theorem ratio_eq (hA : AllGen W) : EqOn (logRatio D (localCoord (Fs W T)) (-(T:ℝ))) (radialCoverLog W T) D := by
  obtain ⟨⟨k1, k2, k3⟩, -⟩ := logs (norm_inv (T := T) hA)
  obtain ⟨c1, c2, c3⟩ := radialCoverLog_spec hA.cont (hA.gen0 T)
  have hcl : D ⊆ closure D := subset_closure
  refine logs_eq k1.continuousOn (c1.mono hcl) (by rw [k2, c2]; push_cast; rfl) fun z hz => ?_
  rw [c3 z (hcl hz)]
  by_cases h0 : z = 0
  · rw [ite_eq_left h0, h0, k2, (radialInv_hasDerivAt_zero (cont_on (T := T) hA)).deriv]; push_cast; rfl
  · rw [ite_eq_right h0, eq_div_iff h0, mul_comm]; exact k3 z hz

/-- The map of the logarithms. -/
theorem E_eq (hA : AllGen W) {v : ℂ} (hv : v.re < 0) : (dat (Us W T) T (Fs W T) m).E v = Complex.I * radialCoverInv W T (-Complex.I * v) := by
  have hvD : Complex.exp v ∈ D := by
    show _ ∈ ball (0:ℂ) 1
    rw [mem_ball_zero_iff, Complex.norm_exp]; exact (Real.exp_lt_exp.2 hv).trans_eq Real.exp_zero
  show v + logRatio D (localCoord (Fs W T)) (-(T:ℝ)) (Complex.exp v) = _
  rw [ratio_eq hA hvD]
  unfold radialCoverInv
  rw [show Complex.I * (-Complex.I * v) = v by rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]]
  linear_combination (radialCoverLog W T (Complex.exp v) + v) * Complex.I_sq

/-- **The rechart is a reading in this chart.** -/
theorem rech_eq (hp : p.sector K) (hr : r.W = W) {a : CircleWord} (ha : a.total = (p.exteriorSeed K).ρ) (k : DiskField) :
    r.rechart (a.strength K) (chi K) p.b T k = pullAdd dWin (localCoord (Fs W T)) (tm p (Fs W T) T) k := by
  subst hr
  have hK : 0 < K := by linarith [hp.1]
  have hs : Real.sqrt K ≠ 0 := (Real.sqrt_pos.2 hK).ne'
  have hc := (ext_const hp).2
  have hc' : (p.exteriorSeed K).σ = chi K := rfl
  have h1 : (p.exteriorSeed K).r = p.r := N46_3Fin.ext_r hp
  have h2 : (p.exteriorSeed K).r = ((p.exteriorSeed K).ρ + 2) * (π / Real.sqrt K) := rfl
  have hA : p.A = p.r / fullTurn - p.σ := rfl
  have e1 : a.strength K = p.A := by
    unfold CircleWord.strength
    rw [ha, hA, ← h1, h2, ← hc', hc]
    unfold fullTurn
    have := Real.pi_ne_zero
    field_simp; ring
  unfold Radial.rechart
  congr 1
  funext z
  show a.strength K * _ - chi K * _ + p.b * _ = _
  rw [e1, ← hc', hc]
  unfold tm
  show _ = p.A * (logRatio D (radialInv r.W T) _ z).im + p.b * _ + p.σ * _
  rw [show r.inv T = radialInv r.W T from rfl, coord_Fs]; ring

/-- **The datum brings minus the field of the chart to minus the field.** -/
theorem dom_image {U : Window} {s : ℝ} {F : SphereMap} (h : normalizedDisk U s F) (hU : U ≤ dWin) (k : DiskField) :
    (dat U s F m).image p (-(pullAdd dWin (localCoord F) (tm p F s) k)) = restrictField U (-k) := by
  obtain ⟨⟨k1, k2, k3⟩, l1, l2, l3⟩ := logs h
  have hc : ContinuousOn (tm p F s) D :=
    ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn k1.continuousOn)).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn k1.continuousOn))).add
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn l1.continuousOn))
  have hc' : ContinuousOn (fun z => -tm p F s z) (points dWin) := by rw [pD]; exact hc.neg
  have d1 : DifferentiableOn ℂ (localCoord F) (points dWin) := by rw [pD]; exact N34_5Fin.chart_diff h
  have i1 : InjOn (localCoord F) (points dWin) := by rw [pD]; exact N34_5Fin.chart_inj h
  have f1 : MapsTo (localCoord F) (points dWin) (points dWin) := fun z hz => hU ((bij h).mapsTo (by rwa [pD] at hz))
  have g1 : MapsTo (iv F) (points U) (points dWin) := by rw [pD]; exact iv_maps h
  have g2 : InjOn (iv F) (points U) := fun z hz w hw e => by rw [← (ivs h).2 hz, ← (ivs h).2 hw, e]
  have hcor : ContinuousOn (fun z => -1 * cor p (fun w => -(logDeriv D (localCoord F) (-s) (iv F w)).im) (logRatio D (localCoord F) (-s)) (iv F) z) (points U) := by
    have c1 := k1.continuousOn.comp (iv_diff h).continuousOn (iv_maps h)
    have c2 := l1.continuousOn.comp (iv_diff h).continuousOn (iv_maps h)
    exact continuousOn_const.mul (((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn c2).neg).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn c1))).sub (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn c1)))
  have hneg' : -(pullAdd dWin (localCoord F) (tm p F s) k) = pullAdd dWin (localCoord F) (fun z => -tm p F s z) (-k) := by
    have h1 := N34_5FinDsk.pull_neg d1 i1 f1 (b := fun z => -tm p F s z) hc' k
    simp only [neg_neg] at h1
    exact h1.symm
  rw [hneg']
  show pullAdd U (iv F) (fun z => -1 * cor p (fun w => -(logDeriv D (localCoord F) (-s) (iv F w)).im) (logRatio D (localCoord F) (-s)) (iv F) z) (pullAdd dWin (localCoord F) (fun z => -tm p F s z) (-k)) = _
  rw [N4_6FieldCompose.pullAdd_comp d1 i1 f1 hc' (iv_diff h) g2 g1 hcor, ← N21_2.pullAdd_id_restrict hU]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun w hw => (ivs h).2 hw) fun w hw => ?_
  show -tm p F s (iv F w) + -1 * (p.σ * -(logDeriv D (localCoord F) (-s) (iv F w)).im - p.A * (logRatio D (localCoord F) (-s) (iv F w)).im -
    p.b * (logRatio D (localCoord F) (-s) (iv F w)).re) = 0
  unfold tm; ring

/-- **The banks are the images of the later banks**, in the logarithms. -/
theorem bk_carry (hw : Whole r) (hA : AllGen r.W) (hr : r'.W = fun t => r.W (T + t)) (S : Aft r T r' Z') (hZ : Is Z (liftC r)) (s : Side) :
    Same (bk r Z s) ((dat (Us r.W T) T (Fs r.W T) m).E '' (bk r' Z' s ∩ {v | v.re < 0})) := by
  obtain ⟨N, hN, hc⟩ := carry hw hA S hZ
  have hW0 : r'.W 0 = r.W T := by rw [hr]; show r.W (T + 0) = _; rw [add_zero]
  -- far to the left the points are in the neighbourhood
  have hfar : ∃ R : ℝ, ∀ v : ℂ, v.re < R → wp (-Complex.I * v - r.W 0) ∈ N := by
    have h1 : exchange ⁻¹' N ∈ 𝓝 pole := N17_2Rev.continuous_exchange.continuousAt (by rw [N33_1Fin.exchange_pole]; exact hN)
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z : ℂ, M < ‖z‖ → pt z ∈ exchange ⁻¹' N := by
      have h2 : pt ⁻¹' (exchange ⁻¹' N) ∈ cocompact ℂ := by
        rw [← coclosedCompact_eq_cocompact]
        exact OnePoint.tendsto_coe_infty h1
      obtain ⟨M, -, hM⟩ := (hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.1 (by rwa [cobounded_eq_cocompact])
      exact ⟨M, fun z hz => hM (by rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hz)⟩
    refine ⟨-|M|, fun v hv => hM _ ?_⟩
    have h2 := Complex.abs_im_le_norm (-Complex.I * v - r.W 0)
    have h3 : (-Complex.I * v - r.W 0).im = -v.re := by simp
    rw [h3] at h2
    linarith [le_abs_self M, le_abs_self (-v.re)]
  obtain ⟨R, hR⟩ := hfar
  -- the images of real points stay bounded to the left
  obtain ⟨c1, -, -⟩ := radialCoverLog_spec hA.cont (hA.gen0 T)
  have hcp : IsCompact (closure D) := (isBounded_ball).isCompact_closure
  obtain ⟨B, hB⟩ := (hcp.image_of_continuousOn c1.norm).bddAbove
  have hB' : ∀ v : ℂ, v.re ≤ 0 → ‖radialCoverLog r.W T (Complex.exp v)‖ ≤ B := fun v hv => hB ⟨_, by
    rw [show closure D = closedBall (0:ℂ) 1 from closure_ball _ one_ne_zero, mem_closedBall_zero_iff, Complex.norm_exp]
    exact (Real.exp_le_exp.2 hv).trans_eq Real.exp_zero, rfl⟩
  have hkey : ∀ v : ℂ, ph r.W T (-Complex.I * v - r'.W 0) = -Complex.I * (Complex.I * radialCoverInv r.W T (-Complex.I * v)) - r.W 0 := fun v => by
    unfold ph
    rw [hW0, sub_add_cancel]
    linear_combination (radialCoverInv r.W T (-Complex.I * v)) * Complex.I_sq
  have hPh : ∀ v : ℂ, Ph r.W T (wp (-Complex.I * v - r'.W 0)) = wp (-Complex.I * (Complex.I * radialCoverInv r.W T (-Complex.I * v)) - r.W 0) := fun v => by
    unfold Ph; rw [ite_eq_right (wp_ne _), N57_2Fin.wc_wp, hkey]
  refine ⟨min R (-B), fun v hv => ?_⟩
  have hv1 := hv.trans_le (min_le_left _ _)
  have hv2 := hv.trans_le (min_le_right _ _)
  have hset : ∀ x ∈ N, x ∈ (Z s).trace ↔ x ∈ Ph r.W T '' (Z' s).trace := fun x hx =>
    ⟨fun h => ((hc s).subset ⟨h, hx⟩).1, fun h => ((hc s).superset ⟨h, hx⟩).1⟩
  show wp (-Complex.I * v - r.W 0) ∈ (Z s).trace ↔ _
  rw [hset _ (hR v hv1)]
  constructor
  · rintro ⟨y, hy, e⟩
    have hy0 : y ≠ pt 0 := fun h => by rw [h, N57_2Fin.Ph_ne.2 rfl] at e; exact wp_ne _ e.symm
    set u := Complex.I * (wc y + r'.W 0) with hu
    have hyu : y = wp (-Complex.I * u - r'.W 0) := by
      rw [hu, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, add_sub_cancel_right, N57_2Fin.wp_wc hy0]
    have hyc : y ∈ closure half := lift_half S.whole S.gen ((N47_2Fin.pre_of_ordered S.is.ord).back s |>.1 hy)
    have hure : u.re = -(wc y).im := by rw [hu]; simp
    have hu0 : u.re ≤ 0 := by rw [hure]; linarith [N57_2Fin.wc_im hy0 hyc]
    rw [hyu, hPh] at e
    have e1 := wp_inj e
    have e2 : v = Complex.I * radialCoverInv r.W T (-Complex.I * u) := by
      have := sub_left_injective e1
      have h2 := mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) this
      exact h2.symm
    have e3 : Complex.I * radialCoverInv r.W T (-Complex.I * u) = u + radialCoverLog r.W T (Complex.exp u) := by
      unfold radialCoverInv
      rw [show Complex.I * (-Complex.I * u) = u by rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]]
      linear_combination (-(radialCoverLog r.W T (Complex.exp u) + u)) * Complex.I_sq
    have hult : u.re < 0 := by
      by_contra hn
      have h3 := hB' u hu0
      have h4 := Complex.abs_re_le_norm (radialCoverLog r.W T (Complex.exp u))
      have h5 : v.re = u.re + (radialCoverLog r.W T (Complex.exp u)).re := by rw [e2, e3, Complex.add_re]
      linarith [neg_abs_le (radialCoverLog r.W T (Complex.exp u)).re, not_lt.1 hn]
    exact ⟨u, ⟨by show wp (-Complex.I * u - r'.W 0) ∈ (Z' s).trace; rw [← hyu]; exact hy, hult⟩, by rw [E_eq hA hult, ← e2]⟩
  · rintro ⟨u, ⟨hu, hu0⟩, e⟩
    refine ⟨_, hu, ?_⟩
    rw [hPh, ← E_eq (m := m) hA hu0, e]

end IGBlueprint.Lib.N72_0Fin.Ltc
