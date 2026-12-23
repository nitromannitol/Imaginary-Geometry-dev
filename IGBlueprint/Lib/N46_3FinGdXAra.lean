import IGBlueprint.Lib.N46_3FinGdXScl
import IGBlueprint.Lib.N29_12FinExist

/-!
# Node 46.3, `GoodStep`: the ordinary rays at scale two

`Sl`: the ray of a plane field from `z / 2` at scale two is the ray from `z`, halved, with the clock moved. `Qd`: the good plane fields for both
scales; `ae_qd`. `half`: the disc of half the size; `fits_half`: what fits on a disc, fits at scale two on the disc of half the size.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {φ : ℝ} {w z : ℂ}

/-! ### Rays of a plane field -/

/-- The ray at scale two. -/
def Sl (F : WPField (sd k).r → PlaneRay) (φ : ℝ) (z : ℂ) (g : PlaneField) : Prop :=
  ∀ t, ln F φ (z / 2) (dil (sd k) g) t = ln F φ z g (t + Real.log 2) / 2

theorem sd_b (k : ℝ) : (sd k).b = 0 := rfl

theorem nf_dil (hk : flowing k) (z : ℂ) (c : ℝ) (g : PlaneField) : nf (sd k).r (z / 2) c (dil (sd k) g) = dyadicField (sd k) (nf (sd k).r z c g) := by
  have hr := N21_2.seed_r_pos (good hk)
  have h1 : moveField ⊤ (z / 2) c (dil (sd k) g) = dil (sd k) (moveField ⊤ z c g) := by
    refine N21_2.field_ext fun ξ => ?_
    rw [moveField_apply (maps_top _), dil_apply, dil_apply, moveField_apply (maps_top _), N24_5.mass_push, mass_bk]
    have h2 : N24_5.push two_ne_zero (bk (z / 2) (maps_top _) ξ) = bk z (maps_top _) (N24_5.push two_ne_zero ξ) := by
      refine TestFunction.ext fun u => ?_
      rw [N24_5.push_apply, bk_apply, bk_apply, N24_5.push_apply]
      congr 2; ring
    rw [h2]; ring
  rw [dy_eq]
  show reduceField (sd k).r (moveField ⊤ (z / 2) c (dil (sd k) g)) = reduceField (sd k).r (dil (sd k) (reduceField (sd k).r (moveField ⊤ z c g)).rep)
  rw [h1]
  have h3 := N29_2.rep_actual_shift (good hk) (moveField ⊤ z c g)
  conv_lhs => rw [← h3, dil_shift]
  exact (N25_2Pin.reduce_eq_iff.2 ⟨_, rfl⟩).symm

theorem ae_sl (hk : flowing k) (hF : PlaneVersion (sd k) F) (φ : ℝ) (z : ℂ) : ∀ᵐ g ∂plaw (sd k), Sl F φ z g := by
  have h1 := N29_2Closed.ae_planeVersion_dyadic (good hk) hF (IGBlueprint.n24_4 _ (good hk)).1
  rw [← law_nf (good hk) z (φ * (sd k).σ)] at h1
  filter_upwards [ae_of_ae_map (measurable_nf _ _ _).aemeasurable h1] with g hg t
  show (F (nf (sd k).r (z / 2) (φ * (sd k).σ) (dil (sd k) g))).η t + z / 2 = ((F (nf (sd k).r z (φ * (sd k).σ) g)).η (t + Real.log 2) + z) / 2
  rw [nf_dil hk, hg]
  show (Real.exp (-Real.log 2) : ℂ) * _ + _ = _
  rw [Real.exp_neg, Real.exp_log two_pos]
  push_cast; ring

/-- The properties of a good field are read modulo the period. -/
theorem gd_shift {hk : flowing k} {hG : PlaneGraph (sd k)} {g : PlaneField} (h : Gd hk hG F φ w g) (m : ℤ) :
    Gd hk hG F φ w (shift g (m * (sd k).r)) := by
  have h0 : ∀ z c, nf (sd k).r z c (shift g (m * (sd k).r)) = nf (sd k).r z c g := fun z c =>
    (fc_move (maps_top z) ⟨m, rfl⟩).symm
  have h1 : ∀ z, ln F φ z (shift g (m * (sd k).r)) = ln F φ z g := fun z => by unfold ln ray; rw [h0]
  refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · have := (h.rd i).nice; unfold ray at this ⊢; rwa [h0]
  · have := (h.rd i).read; unfold ray at this ⊢; simpa only [h0] using this
  · simpa only [h1] using h.cr
  · simpa only [h1] using h.cov

/-- Good at both scales. -/
structure Qd (hk : flowing k) (hG : PlaneGraph (sd k)) (F : WPField (sd k).r → PlaneRay) (φ : ℝ) (w : ℂ) (g : PlaneField) : Prop where
  one : Gd hk hG F φ w g
  two : Gd hk hG F φ (w / 2) (dil (sd k) g)
  sl : ∀ i, Sl F φ (sk w i) g

theorem ae_qd (h273 : Frozen27_3) (h27 : N28_4Fin.Frozen27_5) (h28 : Frozen28_2) (hk : flowing k)
    (hG : PlaneGraph (sd k)) (hF : PlaneVersion (sd k) F) (φ : ℝ) (w : ℂ) : ∀ᵐ g ∂plaw (sd k), Qd hk hG F φ w g := by
  have hp := good hk
  have hr := N21_2.seed_r_pos hp
  have h1 := ae_gd h273 h27 h28 hk hG hF φ (w / 2)
  have h2 : ∀ᵐ g ∂plaw (sd k), Gd hk hG F φ (w / 2) (dil (sd k) g) := by
    have hl : plaw (sd k) = (wpField (sd k).r).map ModField.rep := N28_3.plane_background_law hp
    rw [hl] at h1 ⊢
    have h3 := (dy_mp hp).quasiMeasurePreserving.ae (ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable h1)
    have h4 : ∀ᵐ y ∂wpField (sd k).r, Gd hk hG F φ (w / 2) (dil (sd k) y.rep) := h3.mono fun y hy => by
      rw [dy_rep hp]; exact gd_shift hy _
    have hR := N21_2.measurable_rep hr
    have h5 : ((wpField (sd k).r).map ModField.rep).map (reduceField (sd k).r) = wpField (sd k).r := by
      rw [Measure.map_map (N21_2.measurable_reduce _) hR]
      have : reduceField (sd k).r ∘ ModField.rep = id := funext fun y : WPField (sd k).r => (N25_2Pin.rep_spec N46_2Fin.top_ne hr y).1
      rw [this, Measure.map_id]
    rw [← h5] at h4
    filter_upwards [ae_of_ae_map (N21_2.measurable_reduce _).aemeasurable h4] with g hg
    have h6 := gd_shift hg ⌊g (unitTest ⊤) / (sd k).r⌋
    rwa [← dil_shift, N29_2.rep_actual_shift hp] at h6
  filter_upwards [ae_gd h273 h27 h28 hk hG hF φ w, h2, ae_all_iff.2 fun i => ae_sl hk hF φ (sk w i)] with g a b c using ⟨a, b, c⟩

/-! ### Half a disc -/

/-- The disc of half the size. -/
def hal (L : Lab) : Lab := ⟨(L.q.1 / 2, L.q.2 / 2), L.ρ / 2, L.N⟩

theorem hal_q (L : Lab) : ratC (hal L).q = ratC L.q / 2 := by
  apply Complex.ext
  · show ((L.q.1 / 2 : ℚ) : ℝ) = (ratC L.q / 2).re
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]; push_cast; rfl
  · show ((L.q.2 / 2 : ℚ) : ℝ) = (ratC L.q / 2).im
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]; push_cast; rfl

theorem hal_ρ (L : Lab) : ((hal L).ρ : ℝ) = L.ρ / 2 := by show ((L.ρ / 2 : ℚ) : ℝ) = _; push_cast; rfl

theorem dist_half (z q : ℂ) : dist z (q / 2) = dist (2 * z) q / 2 := by
  rw [dist_eq_norm, dist_eq_norm, show 2 * z - q = 2 * (z - q / 2) by ring, norm_mul]; norm_num

theorem hal_mem (L : Lab) {z : ℂ} : z ∈ points (hal L).win ↔ 2 * z ∈ points L.win := by
  rw [Lab.points_win, Lab.points_win, Metric.mem_ball, Metric.mem_ball, hal_q, hal_ρ, dist_half]
  constructor <;> intro h <;> linarith

theorem hal_ok {L : Lab} (h : L.ok ⊤) : (hal L).ok ⊤ := by
  refine ⟨by rw [hal_ρ]; linarith [h.1], fun z hz => ⟨trivial, fun h0 => ?_⟩⟩
  rw [mem_singleton_iff.1 h0, Metric.mem_closedBall, hal_q, hal_ρ, dist_half, mul_zero] at hz
  exact (h.2 (Metric.mem_closedBall.2 (by linarith))).2 rfl

theorem hal_log (L : Lab) (h : L.ok ⊤) (z : ℂ) : (hal L).sh.log z = L.sh.log (2 * z) - Real.log 2 := by
  have hq : ratC L.q ≠ 0 := fun h0 => h.notMem (h0 ▸ Metric.mem_ball_self h.1)
  show Complex.log (ratC (hal L).q - 0) + Complex.log ((z - 0) / (ratC (hal L).q - 0)) + _ =
    Complex.log (ratC L.q - 0) + Complex.log ((2 * z - 0) / (ratC L.q - 0)) + _ - _
  have h1 : Complex.log (ratC L.q / 2) = Complex.log (ratC L.q) - Real.log 2 := by
    have := Complex.log_ofReal_mul (r := (2 : ℝ)⁻¹) (by norm_num) hq
    rw [show ratC L.q / 2 = ((2 : ℝ)⁻¹ : ℝ) * ratC L.q by push_cast; ring, this, Real.log_inv]; push_cast; ring
  rw [hal_q, sub_zero, sub_zero, sub_zero, sub_zero, h1, show z / (ratC L.q / 2) = 2 * z / ratC L.q by field_simp]
  show _ + fullTurn * L.N * Complex.I = _ + fullTurn * L.N * Complex.I - _
  ring

/-- A test function of the small disc, seen on the disc. -/
def up2 (L : Lab) (ξ : Test (hal L).win) : Test L.win where
  toFun u := ξ (u / 2) / 4
  contDiff' := (ξ.contDiff.comp (contDiff_id.div_const _)).div_const _
  hasCompactSupport' := by
    have h := ξ.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ (2⁻¹ : ℂ) (by norm_num))
    refine h.mono' (subset_trans (fun u hu => ?_) (subset_tsupport _))
    intro h0; apply hu
    show ξ (u / 2) / 4 = 0
    have h1 : ξ (2⁻¹ * u) = 0 := h0
    rw [show u / 2 = 2⁻¹ * u by ring, h1, zero_div]
  tsupport_subset' := by
    have h1 : tsupport (fun u : ℂ => ξ (u / 2) / 4) ⊆ (fun u => u / 2) ⁻¹' tsupport ξ :=
      closure_minimal (fun u hu => subset_tsupport _ (fun h0 => hu (by show ξ (u / 2) / 4 = 0; rw [h0, zero_div])))
        ((isClosed_tsupport ξ).preimage (by fun_prop))
    intro u hu
    have h2 := (hal_mem L).1 (ξ.tsupport_subset (h1 hu))
    rwa [mul_div_cancel₀ u two_ne_zero] at h2

theorem up2_apply (L : Lab) (ξ : Test (hal L).win) (u : ℂ) : up2 L ξ u = ξ (u / 2) / 4 := rfl

theorem int_half (f : ℂ → ℝ) : (∫ u, f (u / 2) / 4) = ∫ u, f u := by
  have h4 := Measure.integral_comp_smul (volume : Measure ℂ) f (2⁻¹ : ℝ)
  have h5 : ∀ z : ℂ, (2⁻¹ : ℝ) • z = z / 2 := fun z => by rw [Complex.real_smul]; push_cast; ring
  simp only [h5, Complex.finrank_real_complex] at h4
  rw [integral_div, h4]; norm_num

/-- The field at scale two on the small disc. -/
theorem dil_restrict (p : Seed) (L : Lab) (h : PlaneField) (ξ : Test (hal L).win) :
    restrictField (hal L).win (dil p h) ξ = restrictField L.win h (up2 L ξ) - p.b * Real.log 2 * mass ξ := by
  rw [N25_2.restrictField_eq le_top, N25_2.restrictField_eq le_top, InteractingSLE.GFF.restrictDist_apply, InteractingSLE.GFF.restrictDist_apply, dil_apply]
  have h1 : N24_5.push two_ne_zero (InteractingSLE.GFF.testIncl (hal L).win ⊤ ξ) = InteractingSLE.GFF.testIncl L.win ⊤ (up2 L ξ) := by
    refine TestFunction.ext fun u => ?_
    rw [N24_5.push_apply, InteractingSLE.GFF.coe_testIncl le_top, InteractingSLE.GFF.coe_testIncl le_top, up2_apply]; norm_num
  have h2 : mass (InteractingSLE.GFF.testIncl (hal L).win ⊤ ξ) = mass ξ := by
    unfold mass; rw [InteractingSLE.GFF.coe_testIncl le_top]
  rw [h1, h2]; ring

theorem fits_half {p : Seed} {L : Lab} (hL : L.ok ⊤) {h g : PlaneField} (H : Fits k p h L g) : Fits k p (dil p h) (hal L) (dil (sd k) g) := by
  obtain ⟨j, hj⟩ := H
  refine ⟨j, N25_2.fld_ext fun ξ => ?_⟩
  have h1 := congrArg (fun T : Fld L.win => T (up2 L ξ)) hj
  have hc : ContinuousOn (L.sh.insertion p) (points L.win) := by
    have := hL.over.1.continuousOn
    exact (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn this)).sub (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn this))
  have hc' : ContinuousOn ((hal L).sh.insertion p) (points (hal L).win) := by
    have := (hal_ok hL).over.1.continuousOn
    exact (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn this)).sub (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn this))
  have hm : mass (up2 L ξ) = mass ξ := int_half fun u => ξ u
  simp only [N25_2Pin.shift_apply, hm] at h1 ⊢
  rw [dil_restrict, h1, sd_b, zero_mul, zero_mul, sub_zero]
  show restrictField L.win h (up2 L ξ) + regular L.win _ (up2 L ξ) + _ = restrictField (hal L).win (dil p h) ξ + regular (hal L).win _ ξ + _
  rw [dil_restrict, N25_2.regular_apply (hc.locallyIntegrableOn L.win.isOpen.measurableSet), N25_2.regular_apply (hc'.locallyIntegrableOn (hal L).win.isOpen.measurableSet)]
  have h2 : (∫ u, L.sh.insertion p u * up2 L ξ u) = ∫ u, (hal L).sh.insertion p u * ξ u - p.b * Real.log 2 * ξ u := by
    rw [← int_half (fun u => (hal L).sh.insertion p u * ξ u - p.b * Real.log 2 * ξ u)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    show L.sh.insertion p u * (ξ (u / 2) / 4) = ((hal L).sh.insertion p (u / 2) * ξ (u / 2) - _ * ξ (u / 2)) / 4
    unfold Sheet.insertion
    rw [hal_log L hL, mul_div_cancel₀ u two_ne_zero, Complex.sub_im, Complex.sub_re, Complex.ofReal_im, Complex.ofReal_re]
    ring
  have hi1 : Integrable fun u => (hal L).sh.insertion p u * ξ u :=
    ((hc'.mul ξ.continuous.continuousOn).mono ξ.tsupport_subset |>.integrableOn_compact ξ.hasCompactSupport).integrable_of_forall_notMem_eq_zero
      fun u hu => by rw [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hu, mul_zero]
  rw [h2, integral_sub hi1 ((ξ.continuous.integrable_of_hasCompactSupport ξ.hasCompactSupport).const_mul _), integral_const_mul]
  unfold mass; ring

end IGBlueprint.Lib.N46_3Fin
