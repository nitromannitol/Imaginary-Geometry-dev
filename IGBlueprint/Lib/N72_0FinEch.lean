import IGBlueprint.Lib.N72_3FinRooExa

/-!
# Node 72.0: the lifted chart of a domain which can be unbounded

`N72_3Fin.Roo.exists_ex` is for bounded domains. In the range without fusion the domains of the past are unbounded, and the chart has a point over
infinity. `Ey`: the facts which are used, off the set `P` of the points over infinity. `exists_ey`: they hold for every inward path with its driver.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Wls

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverTip_im_nonneg radialCoverTip_exp)
open IGBlueprint.Lib.N45_1Fin (drv chart spast drives_pre exp_cl)
open IGBlueprint.Lib.N56_4Fin (Dr)
open IGBlueprint.Lib.N72_3Fin.Roo

/-- The chart `E` of the domain at time `τ`, off the points `P` over infinity, and the later path `y`. -/
structure Ey (d : InwardLift) (τ : ℝ) (E : ℂ → ℂ) (y : ℝ≥0 → ℂ) (P : Set ℂ) : Prop where
  cE : ContinuousOn E (Hc \ P)
  hol : DifferentiableOn ℂ E H
  inj : ∀ z ∈ H, ∀ w ∈ Hc \ P, E z = E w → z = w
  per : ∀ (z : ℂ) (n : ℤ), E (z + n) = deck n (E z)
  yH : ∀ t, y t ∈ Hc \ P
  tim : ∀ t, E (y t) = d.L (τ + t)
  out : ∀ z ∈ H, ∀ (j : ℤ), ∀ t ≤ τ, E z ≠ deck j (d.L t)
  high : ∀ M, ∃ R, ∀ z ∈ Hc \ P, (E z).re < R → M < z.im
  dis : ∀ z ∈ H, z ∉ P
  pol : ∀ z ∈ P, Tendsto (fun v => (E v).re) (𝓝[Hc \ P] z) atTop
  perP : ∀ (z : ℂ) (n : ℤ), z + n ∈ P ↔ z ∈ P

theorem Ey.sub {d : InwardLift} {τ : ℝ} {E : ℂ → ℂ} {y : ℝ≥0 → ℂ} {P : Set ℂ} (h : Ey d τ E y P) {z : ℂ} (hz : z ∈ H) : z ∈ Hc \ P := ⟨H_sub hz, h.dis z hz⟩

/-- The points over infinity. -/
def Pl (d : InwardLift) (w : ℝ → ℝ) (τ : ℝ) : Set ℂ := {z | z ∈ Hc ∧ d.f τ (pt (An (w τ) z)) = pole}

variable {d : InwardLift} {w : ℝ → ℝ} (R : Dr d w) (τ : ℝ)
include R

omit R in
theorem im_nn {z : ℂ} (hz : z ∈ Hc) : 0 ≤ (w τ + 2 * π * z : ℂ).im := by
  have : 0 ≤ z.im := hz
  have := Real.two_pi_pos
  simp; positivity

theorem ey_exp {z : ℂ} (hz : z ∈ Hc \ Pl d w τ) : pt (Complex.exp (Ec d w τ z)) = d.f τ (pt (An (w τ) z)) :=
  (chart R.drv.1 τ).lift_exp (im_nn τ hz.1) fun h => hz.2 ⟨hz.1, h⟩

theorem ey_cont : ContinuousOn (Ec d w τ) (Hc \ Pl d w τ) :=
  (chart R.drv.1 τ).lift_cont.comp (by fun_prop) fun _ hz => ⟨im_nn τ hz.1, fun h => hz.2 ⟨hz.1, h⟩⟩

theorem ey_dis {z : ℂ} (hz : z ∈ H) : z ∉ Pl d w τ := fun h => by
  have h1 := N34_5Fin.chart_val (chart R.drv.1 τ).norm ((an_D (θ := w τ)).2 hz)
  rw [h.2] at h1
  exact OnePoint.coe_ne_infty _ h1.2.symm

theorem ey_exp_val {z : ℂ} (hz : z ∈ Hc \ Pl d w τ) : ‖localCoord (d.f τ) (An (w τ) z)‖ = Real.exp (Ec d w τ z).re := by
  have h4 : localCoord (d.f τ) (An (w τ) z) = Complex.exp (Ec d w τ z) := by
    show value (d.f τ (pt _)) = _; rw [← ey_exp R τ hz]; rfl
  rw [h4, Complex.norm_exp]

theorem ey_inj {z z' : ℂ} (hz : z ∈ H) (hz' : z' ∈ Hc \ Pl d w τ) (h : Ec d w τ z = Ec d w τ z') : z = z' := by
  have C := chart R.drv.1 τ
  have h1 := ey_exp R τ ⟨H_sub hz, ey_dis R τ hz⟩
  have h2 := ey_exp R τ hz'
  have h3 : An (w τ) z' ∈ D := (C.in_iff (an_cl.2 hz'.1) h2.symm).1 (h ▸ (C.in_iff (an_cl.2 (H_sub hz)) h1.symm).2 (an_D.2 hz))
  have h4 : An (w τ) z = An (w τ) z' := N34_5Fin.chart_inj C.norm (an_D.2 hz) h3 (by
    show value (d.f τ (pt _)) = value (d.f τ (pt _)); rw [← h1, ← h2, h])
  obtain ⟨n, hn⟩ := an_inj h4
  rw [hn, ec_per] at h
  have h5 : ((fullTurn : ℝ) : ℂ) * n * Complex.I = 0 := by
    unfold deck at h; linear_combination h
  have h6 : n = 0 := by
    have : ((fullTurn : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by unfold fullTurn; positivity)
    simpa [this] using h5
  rw [hn, h6]; simp

/-- **The chart of the domain of the past.** -/
theorem exists_ey {r : Radial} {n : ℤ} (hr : r.W = fun t => drv w τ t + fullTurn * n) : Ey d τ (Ec d w τ) (cv r) (Pl d w τ) := by
  have C := chart R.drv.1 τ
  have hP := drives_pre R.drv
  have hA := hP.allGen τ
  have hp := Real.two_pi_pos
  have hft : ((fullTurn : ℝ) : ℂ) = 2 * π := by unfold fullTurn; push_cast; ring
  have h3 : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hy : ∀ t, w τ + 2 * π * cv r t = radialCoverTip (N45_1Fin.drv w τ) t := fun t => by
    unfold cv
    rw [hr, tip_turn _ _ hA.cont _ (hA.gen0 t), hft]
    show (w τ : ℂ) + 2 * π * ((_ - ((w (τ + (0:ℝ≥0)) + fullTurn * n : ℝ) : ℂ)) / _) = _
    rw [NNReal.coe_zero, add_zero]
    push_cast; rw [hft]; field_simp; ring
  have hyi : ∀ t, (cv r t).im = (radialCoverTip (N45_1Fin.drv w τ) t).im / (2 * π) := fun t => by
    have hyc : cv r t = (radialCoverTip (N45_1Fin.drv w τ) t - w τ) / (2 * π) := by rw [← hy t]; field_simp; ring
    rw [hyc, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]; simp
  have hyH : ∀ t, cv r t ∈ Hc := fun t => by
    show 0 ≤ (cv r t).im
    rw [hyi]; exact div_nonneg (radialCoverTip_im_nonneg hA.cont (hA.gen0 t)) hp.le
  have htim : ∀ t : ℝ≥0, Ec d w τ (cv r t) = d.L (τ + t) := fun t => by
    show N45_1Fin.lift _ _ _ = _
    rw [hy, ← hP.lift_tip R.drv.1 τ t]
    have h1 := (R.drv.2.2 (τ + t)).2.1
    rw [N45_1Fin.impression_eq] at h1
    rw [h1]; show d.L _ = _; rw [R.phys]
  refine ⟨ey_cont R τ, ec_diff R τ, fun z hz z' hz' h => ey_inj R τ hz hz' h, ec_per τ, fun t => ⟨hyH t, fun h => ?_⟩, htim, ?_, ?_, fun z hz => ey_dis R τ hz, ?_, ?_⟩
  · -- the tip is finite
    have h1 : An (w τ) (cv r t) = radialTip (N45_1Fin.drv w τ) t := by
      unfold An; rw [hy, radialCoverTip_exp hA.cont (hA.gen0 t)]
    have h2 := hP.read τ t (cis (w (τ + t))) (N45_1Fin.mem_cl_D.2 (by simp [cis]))
    have h5 := h.2
    rw [h1] at h5
    rw [show radialInv (N45_1Fin.drv w τ) t (cis (w (τ + t))) = radialTip (N45_1Fin.drv w τ) t from rfl, h5] at h2
    exact OnePoint.coe_ne_infty _ ((hP.tip (τ + t)).symm.trans h2)
  · intro z hz j t ht h
    have h1 := (mem_spast τ R.val ht h)
    rw [ey_exp R τ ⟨H_sub hz, ey_dis R τ hz⟩] at h1
    obtain ⟨x, -, e⟩ := ec_dom R τ
    have h2 : d.f τ (pt (An (w τ) z)) ∈ onSphere (win (d.regionAt τ)) := C.ext.1.2.2.1.mapsTo ⟨_, an_D.2 hz, rfl⟩
    rw [e] at h2
    exact connectedComponentIn_subset _ _ h2 h1
  · intro M
    -- away from the center the chart is away from zero
    set S : Set ℂ := {v | v ∈ closure D ∧ Real.exp (-(2 * π * M)) ≤ ‖v‖}
    have hS : IsCompact S := by
      have : S = closure D ∩ {v | Real.exp (-(2 * π * M)) ≤ ‖v‖} := rfl
      rw [this]
      refine IsCompact.inter_right ?_ (isClosed_le continuous_const continuous_norm)
      rw [N74_1Full.closure_D]; exact isCompact_closedBall _ _
    have hI : IsCompact ((fun v => d.f τ (pt v)) '' S) := hS.image_of_continuousOn (C.cont_pt.mono fun _ h => h.1)
    have h0 : pt 0 ∉ (fun v => d.f τ (pt v)) '' S := by
      rintro ⟨v, hv, e⟩
      have h2 : v ∈ D := (C.in_iff hv.1 e).1 C.zero_mem
      have h4 : v = 0 := N34_5Fin.chart_inj C.norm h2 N45_1Fin.zero_D (by
        rw [C.at_zero]; show value (d.f τ (pt v)) = 0; rw [show d.f τ (pt v) = pt 0 from e]; rfl)
      have h5 := hv.2; rw [h4, norm_zero] at h5
      exact absurd h5 (not_le.2 (Real.exp_pos _))
    have h1 : ∀ᶠ u : ℂ in 𝓝 0, pt u ∈ ((fun v => d.f τ (pt v)) '' S)ᶜ :=
      (OnePoint.continuous_coe.tendsto (0:ℂ)).eventually (hI.isClosed.isOpen_compl.mem_nhds h0)
    obtain ⟨c, hc0, hc1⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨Real.log c, fun z hz h => ?_⟩
    by_contra hn
    push Not at hn
    have h2 : An (w τ) z ∈ S := ⟨an_cl.2 hz.1, by rw [an_norm]; exact Real.exp_le_exp.2 (by nlinarith)⟩
    refine hc1 (y := Complex.exp (Ec d w τ z)) ?_ ⟨_, h2, (ey_exp R τ hz).symm⟩
    rw [dist_zero_right, Complex.norm_exp]
    exact (Real.lt_log_iff_exp_lt hc0).1 h
  · intro z hz
    refine tendsto_atTop.2 fun M => ?_
    have h1 : Tendsto (fun v => d.f τ (pt (An (w τ) v))) (𝓝[Hc \ Pl d w τ] z) (𝓝 pole) := by
      have h2 := C.cont_pt _ ((an_cl (θ := w τ)).2 hz.1)
      rw [ContinuousWithinAt, show d.f τ (pt (An (w τ) z)) = pole from hz.2] at h2
      exact h2.comp (tendsto_nhdsWithin_iff.2 ⟨((an_cont (w τ)).tendsto z).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun v hv => an_cl.2 hv.1⟩)
    have h3 : (pt '' closedBall 0 (Real.exp M))ᶜ ∈ 𝓝 pole :=
      (((isCompact_closedBall (0:ℂ) _).image OnePoint.continuous_coe).isClosed.isOpen_compl).mem_nhds fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h
    filter_upwards [h1.eventually h3, self_mem_nhdsWithin] with v h4 hv
    by_contra h5
    refine h4 ⟨_, ?_, ey_exp R τ hv⟩
    rw [mem_closedBall_zero_iff, Complex.norm_exp]
    exact Real.exp_le_exp.2 (not_le.1 h5).le
  · intro z n
    have h1 : An (w τ) (z + n) = An (w τ) z := by
      unfold An
      rw [show Complex.I * (w τ + 2 * π * (z + n)) = Complex.I * (w τ + 2 * π * z) + (n : ℂ) * (2 * π * Complex.I) by ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    show (0 ≤ (z + n).im ∧ _) ↔ _
    rw [h1, add_int_im]; rfl

end IGBlueprint.Lib.N72_0Fin.Wls
