import IGBlueprint.Lib.N24_5I
import IGBlueprint.Lib.N21_3Had

/-!
# Node 24.5, step 6: the trace of a generated ray determines its driver

IG.tex 10240 ("equality of paths and their capacity codes"). Two generated rays with the same `η`
have the same traces, hence the same exterior maps `inv s`. The `step` clause makes the radial
maps of the inward chains `(e.inward s).inv t` agree on `D` (`radialInv_eq`), hence the radial
flows agree on their common domain, and the radial Loewner field at time `0` determines
`cis (-(e.inward s).W 0) = cis (e.U s)` (`cis_U_eq`). A continuous normalized lift is unique
(`U_eq_of_eta`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N24_5

open IGBlueprint IGBlueprint.Lib

theorem inv_congr {e e' : PlaneRay} (h : e.η = e'.η) (s : ℝ) : e.inv s = e'.inv s := by
  unfold PlaneRay.inv PlaneRay.trace
  rw [h]

theorem step_of_generated {e : PlaneRay} (hg : e.generated) (s : ℝ) (t : ℝ≥0) : e.step s t :=
  ((hg (s + t)).2.2.2 s (le_add_of_nonneg_right t.2)).2.2.2 t le_rfl

theorem mem_D_of_radialDomain {W : Angle} {t : ℝ≥0} {z : ℂ} (hz : z ∈ radialDomain W t) :
    z ∈ D := by
  obtain ⟨y, hy⟩ := hz
  have := hy.2.1 ⟨le_rfl, t.2⟩
  rwa [hy.1] at this

/-- The radial maps of the inward chains agree. -/
theorem radialInv_eq {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated) (h : e.η = e'.η)
    (s : ℝ) (t : ℝ≥0) {z : ℂ} (hz : z ∈ D) :
    radialInv (e.inward s).W t z = radialInv (e'.inward s).W t z := by
  have h1 := (step_of_generated hg s t).2.2 z (subset_closure hz)
  have h2 := (step_of_generated hg' s t).2.2 z (subset_closure hz)
  have hd1 := (step_of_generated hg s t).1
  have hd2 := (step_of_generated hg' s t).1
  rw [inv_congr h s, inv_congr h (s + t)] at h1
  have hinj : InjOn (e'.inv s) disc := (N74_1Scale.inv_spec hg' s).1.1.1.2.2.1.injOn
  have hm1 : radialInv (e.inward s).W t z ∈ D :=
    mem_D_of_radialDomain (hd1.2.2.1.mapsTo hz)
  have hm2 : radialInv (e'.inward s).W t z ∈ D :=
    mem_D_of_radialDomain (hd2.2.2.1.mapsTo hz)
  have := hinj (mem_image_of_mem pt hm1) (mem_image_of_mem pt hm2) (h1.symm.trans h2)
  exact OnePoint.coe_injective this

/-- Equal radial maps on `D` give equal domains and equal flows. -/
theorem radialMap_eq_of_inv {W W' : Angle} {t : ℝ≥0} (hW : diskGenerated W t)
    (hW' : diskGenerated W' t) (h : EqOn (radialInv W t) (radialInv W' t) D) {y : ℂ}
    (hy : y ∈ radialDomain W t) :
    y ∈ radialDomain W' t ∧ radialMap W t y = radialMap W' t y := by
  obtain ⟨x, hx, hxy⟩ := hW.2.2.1.surjOn hy
  have hy' : y ∈ radialDomain W' t := by
    rw [← hxy, h hx]; exact hW'.2.2.1.mapsTo hx
  refine ⟨hy', ?_⟩
  have e1 : radialMap W t y = x := by rw [← hxy]; exact hW.2.2.2.1.1 hx
  have e2 : radialMap W' t y = x := by rw [← hxy, h hx]; exact hW'.2.2.2.1.1 hx
  rw [e1, e2]

theorem radQ_inj {a b : ℂ} (ha : a ≠ 1) (hb : b ≠ 1) (h : radQ a = radQ b) : a = b := by
  unfold radQ at h
  have ha' : (1 : ℂ) - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  have hb' : (1 : ℂ) - b ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
  rw [div_eq_div_iff ha' hb'] at h
  linear_combination h / 2

theorem ne_one_of_mem_D {a : ℂ} (ha : ‖a‖ < 1) : a ≠ 1 := fun h => by
  rw [h, norm_one] at ha; exact lt_irrefl _ ha

/-- **Two radial chains with the same maps have the same driver at time `0`.** -/
theorem cis_eq_of_radialInv {W W' : Angle} (hW : ∀ t, diskGenerated W t)
    (hW' : ∀ t, diskGenerated W' t) (h : ∀ t, EqOn (radialInv W t) (radialInv W' t) D) :
    cis (-W 0) = cis (-W' 0) := by
  -- a nonzero point of the domain at time `1`
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ radialDomain W 1, z ≠ 0 := by
    have hinj := (hW 1).2.2.1.injOn
    have h0 : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
    have h2 : (1/2 : ℂ) ∈ D := by
      show (1/2 : ℂ) ∈ Metric.ball (0 : ℂ) 1
      rw [Metric.mem_ball, dist_zero_right]; norm_num
    by_cases hc : radialInv W 1 0 = 0
    · refine ⟨radialInv W 1 (1/2), (hW 1).2.2.1.mapsTo h2, fun h' => ?_⟩
      have := hinj h2 h0 (h'.trans hc.symm)
      norm_num at this
    · exact ⟨radialInv W 1 0, (hW 1).2.2.1.mapsTo h0, hc⟩
  obtain ⟨y, hy⟩ := hz
  have hz' := (radialMap_eq_of_inv (hW 1) (hW' 1) (h 1) ⟨y, hy⟩).1
  obtain ⟨y', hy'⟩ := hz'
  -- the two solutions agree on `[0,1]`
  have hyy : EqOn y y' (Icc 0 ((1 : ℝ≥0) : ℝ)) := by
    intro u hu
    set t : ℝ≥0 := ⟨u, hu.1⟩
    have ht : t ≤ 1 := by show u ≤ ((1 : ℝ≥0) : ℝ); exact hu.2
    have h1 := N21_3.radialMap_eq_of_le hy ht
    have h2 := N21_3.radialMap_eq_of_le hy' ht
    have hd := (radialMap_eq_of_inv (hW t) (hW' t) (h t)
      ⟨y, N21_3.diskSol_restrict hy ht⟩).2
    rw [h1, h2] at hd
    exact hd
  have hmem : (0 : ℝ) ∈ Icc 0 ((1 : ℝ≥0) : ℝ) := ⟨le_rfl, zero_le_one⟩
  have d1 := hy.2.2 0 hmem
  have d2 := (hy'.2.2 0 hmem).congr hyy (hyy hmem)
  have huniq : UniqueDiffWithinAt ℝ (Icc 0 ((1 : ℝ≥0) : ℝ)) 0 :=
    uniqueDiffOn_Icc (show (0 : ℝ) < ((1 : ℝ≥0) : ℝ) by norm_num) 0 hmem
  have heq := huniq.eq_deriv _ d1 d2
  rw [← hyy hmem, hy.1, Real.toNNReal_zero] at heq
  have hq := mul_left_cancel₀ hz0 heq
  have hzD : ‖z‖ < 1 := by
    have : z ∈ Metric.ball (0 : ℂ) 1 := mem_D_of_radialDomain (W := W) (t := 1) ⟨y, hy⟩
    rwa [Metric.mem_ball, dist_zero_right] at this
  have hc1 : ‖z * cis (-W 0)‖ < 1 := by rw [norm_mul, norm_cis, mul_one]; exact hzD
  have hc2 : ‖z * cis (-W' 0)‖ < 1 := by rw [norm_mul, norm_cis, mul_one]; exact hzD
  exact mul_left_cancel₀ hz0 (radQ_inj (ne_one_of_mem_D hc1) (ne_one_of_mem_D hc2) hq)

theorem inward_W_zero (e : PlaneRay) (s : ℝ) : (e.inward s).W 0 = e.w s := by
  show e.w s - (e.U (s + ((0 : ℝ≥0) : ℝ)) - e.U s) = e.w s
  simp

theorem cis_neg_w (e : PlaneRay) (s : ℝ) : cis (-e.w s) = cis (e.U s) := by
  show cis (- -fracTurn (e.U s)) = cis (e.U s)
  rw [neg_neg, N74_1Scale.cis_fracTurn]

/-- **Equal traces give equal `cis U`.** -/
theorem cis_U_eq {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated) (h : e.η = e'.η)
    (s : ℝ) : cis (e.U s) = cis (e'.U s) := by
  have := cis_eq_of_radialInv (W := (e.inward s).W) (W' := (e'.inward s).W)
    (fun t => (step_of_generated hg s t).1) (fun t => (step_of_generated hg' s t).1)
    (fun t z hz => radialInv_eq hg hg' h s t hz)
  rwa [inward_W_zero, inward_W_zero, cis_neg_w, cis_neg_w] at this

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis; push_cast; rw [add_mul, Complex.exp_add]

theorem cis_ne_zero (a : ℝ) : cis a ≠ 0 := Complex.exp_ne_zero _

theorem eq_of_cis_eq_one {a : ℝ} (h : cis a = 1) : ∃ n : ℤ, a = n * (2 * Real.pi) := by
  unfold cis at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa [Complex.mul_im] using this

theorem cis_pi : cis Real.pi = -1 := by unfold cis; exact Complex.exp_pi_mul_I

theorem cis_neg_pi : cis (-Real.pi) = -1 := by
  unfold cis; push_cast
  rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

/-- A continuous lift of a circle valued map is unique given one value. -/
theorem eq_of_cis_comp {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, cis (f x) = cis (g x)) (h0 : f 0 = g 0) : f = g := by
  set d := fun x => f x - g x with hd
  have hdc : Continuous d := hf.sub hg
  have hd1 : ∀ x, cis (d x) = 1 := fun x => by
    have : cis (f x) = cis (d x) * cis (g x) := by
      rw [← cis_add]; congr 1; simp [hd]
    rw [h x] at this
    have := mul_right_cancel₀ (cis_ne_zero (g x)) (this.symm.trans (one_mul _).symm)
    exact this
  funext x
  by_contra hne
  have hx : d x ≠ 0 := fun h' => hne (by simp only [hd] at h'; linarith)
  obtain ⟨n, hn⟩ := eq_of_cis_eq_one (hd1 x)
  have hd0 : d 0 = 0 := by simp [hd, h0]
  have hn0 : n ≠ 0 := fun h' => hx (by rw [hn, h']; simp)
  have hivt := intermediate_value_uIcc (a := 0) (b := x) hdc.continuousOn
  rw [hd0] at hivt
  have hπ := Real.pi_pos
  rcases lt_or_gt_of_ne hn0 with hneg | hpos
  · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    have : -Real.pi ∈ uIcc 0 (d x) := by
      rw [uIcc_of_ge (by rw [hn]; nlinarith)]
      constructor <;> [rw [hn]; skip] <;> nlinarith
    obtain ⟨c, -, hc⟩ := hivt this
    have := hd1 c
    rw [hc, cis_neg_pi] at this
    norm_num at this
  · have hle : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    have : Real.pi ∈ uIcc 0 (d x) := by
      rw [uIcc_of_le (by rw [hn]; nlinarith)]
      constructor <;> [skip; rw [hn]] <;> nlinarith
    obtain ⟨c, -, hc⟩ := hivt this
    have := hd1 c
    rw [hc, cis_pi] at this
    norm_num at this

/-- **The trace determines the driver of a normalized generated ray.** -/
theorem U_eq_of_eta {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated)
    (hn : e.normalized) (hn' : e'.normalized) (h : e.η = e'.η) : e.U = e'.U := by
  have hc := cis_U_eq hg hg' h
  refine eq_of_cis_comp (continuous_U_of_generated hg) (continuous_U_of_generated hg') hc ?_
  have h0 : e.U 0 = fracTurn (e.U 0) := hn
  have h0' : e'.U 0 = fracTurn (e'.U 0) := hn'
  rw [h0, h0']
  exact N74_1Scale.fracTurn_congr (hc 0)

end IGBlueprint.Lib.N24_5
