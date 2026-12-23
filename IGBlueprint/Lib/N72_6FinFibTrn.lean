import IGBlueprint.Lib.N72_6FinFibLaw
import IGBlueprint.Lib.N21_2FinLevel
import InteractingSLE.Spec.Restart.ChartGauss

/-!
# Node 72.6, `FibreStep`: from the disc to the half-plane

The field of the disc is moved to the half-plane by `toH` (the fixed map `cy` and a sign). `toH_char`, `toH_harm`, `toH_value`: a field with Gaussian characters
around `T` off the projected banks becomes one around `toH T` on `opn Z`. `outC_eq`: the outward field in the chart of a cell is the moved field in the
chart `gch d`, with the added function `corr p d`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin.Fib

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_3Fin (cy cb cy_bij cb_bij cy_cb cb_cy dpts toH meas_toH)
open IGBlueprint.Lib.N21_2Fin (IsPush isPush_confPushTest)
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

variable {p : ConeProfile} {x : DiskPair} {Z : BankPair} {C : Chamber} {d : RoundCell} {T : DiskField}

/-- The push of a test to the disc. -/
def pdc (φ : HTest) : DiskTest := confPushTest cy_bij φ

theorem cy_maps : MapsTo cy (points hWin) (points dWin) := cy_bij.2.mapsTo

theorem toH_apply (T : DiskField) (φ : HTest) : toH T φ = T (-pdc φ) := by
  have h1 := (isPush_confPushTest cy_bij φ).apply cy_bij.1 cy_bij.2.injOn cy_maps (g := fun _ => 0) continuousOn_const (-T)
  refine h1.trans ?_
  simp only [zero_mul, integral_zero, add_zero]
  rw [map_neg]; rfl

theorem pdc_supp {φ : HTest} (hφ : tsupport φ ⊆ opn Z) : tsupport (pdc φ : ℂ → ℝ) ⊆ D \ ctr Z :=
  (InteractingSLE.WangWu.tsupport_confPushTest_subset cy_bij φ).trans (by rintro _ ⟨z, hz, rfl⟩; exact cy_opn (hφ hz))

/-- **The characters of the moved field.** -/
theorem toH_char (h : shape p x Z) {J : Measure DiskPair}
    (hc : ∀ φ : DiskTest, ∫ x, cis (x.2 φ) ∂J = charGaussian (T φ) (greenCov (D \ ctr Z) φ φ)) (φ : HTest) :
    ∫ g : HField, cis (g φ) ∂J.map (fun x => toH x.2) = charGaussian (toH T φ) (greenCov (opn Z) φ φ) := by
  refine (integral_map (meas_toH.comp measurable_snd).aemeasurable
    ((show Continuous cis by unfold cis; fun_prop).measurable.comp (LQGMetric.measurable_distOn_apply φ)).aestronglyMeasurable).trans ?_
  show ∫ y : DiskPair, cis (toH y.2 φ) ∂J = _
  simp only [toH_apply]
  rw [hc]
  congr 1
  have e0 : ((-pdc φ : DiskTest) : ℂ → ℝ) = -(pdc φ : ℂ → ℝ) := rfl
  rw [e0, N21_2Fin.greenCov_neg]
  have h1 := N24_3Fin.green_push (U := dWin) (V := hWin) (g := cy) cy_bij.1 cy_bij.2 (K := ctr Z) (K' := (opn Z)ᶜ) (ctr_closed h)
    (opn_open h).isClosed_compl (fun z hz => ⟨fun h1 h2 => h2.2 h1, fun h1 => by by_contra h2; exact h1 ⟨hz, h2⟩⟩)
    (isPush_confPushTest cy_bij φ) (isPush_confPushTest cy_bij φ)
  rw [dpts] at h1
  have e1 : points hWin \ (opn Z)ᶜ = opn Z := by rw [sdiff_compl]; exact inter_eq_self_of_subset_right opn_sub
  rw [e1] at h1
  exact h1

/-- A mean which is harmonic off the banks is there the function of its values. -/
theorem harm_val (h : shape p x Z) (hT : HarmonicDist T (D \ ctr Z)) : Harmonic (D \ ctr Z) (hvalue T) ∧ Represents T (D \ ctr Z) (hvalue T) := by
  obtain ⟨g, h1, h2⟩ := hT
  have hA := ctr_open h
  have e : ∀ w ∈ D \ ctr Z, hvalue T w = g w := fun w hw => N26_2.hvalue_eq (U := dWin) hA (by rw [dpts]; exact sdiff_subset) h1 h2 hw
  refine ⟨fun w hw => ?_, fun φ hφ => ?_⟩
  · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (h1 w hw)
    filter_upwards [hA.mem_nhds hw] with v hv using e v hv
  · rw [h2 φ hφ]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    show g w * φ w = hvalue T w * φ w
    by_cases hw : w ∈ D \ ctr Z
    · rw [e w hw]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hw (hφ h), mul_zero, mul_zero]

theorem toH_rep (h : shape p x Z) (hT : HarmonicDist T (D \ ctr Z)) :
    Harmonic (opn Z) (fun z => -hvalue T (cy z)) ∧ Represents (toH T) (opn Z) (fun z => -hvalue T (cy z)) := by
  obtain ⟨h1, h2⟩ := harm_val h hT
  refine ⟨fun z hz => ?_, fun φ hφ => ?_⟩
  · have h3 : InnerProductSpace.HarmonicAt (fun z => hvalue T (cy z)) z :=
      N4_1.harmonicAt_comp (h1 _ (cy_opn hz)) (cy_bij.1.analyticAt (QuantumZipper.isOpen_H.mem_nhds hz.1))
    exact h3.neg
  · have h4 : tsupport ((-pdc φ : DiskTest) : ℂ → ℝ) ⊆ D \ ctr Z := by
      have e0 : ((-pdc φ : DiskTest) : ℂ → ℝ) = -(pdc φ : ℂ → ℝ) := rfl
      rw [e0, tsupport_neg]; exact pdc_supp hφ
    rw [toH_apply, h2 _ h4]
    have h5 := (isPush_confPushTest cy_bij φ).integral cy_bij.1 cy_bij.2.injOn cy_maps fun w => -hvalue T w
    rw [← h5]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    show hvalue T w * -(pdc φ w) = -hvalue T w * pdc φ w
    ring

theorem toH_harm (h : shape p x Z) (hT : HarmonicDist T (D \ ctr Z)) : HarmonicDist (toH T) (opn Z) := ⟨_, toH_rep h hT⟩

theorem toH_value (h : shape p x Z) (hT : HarmonicDist T (D \ ctr Z)) {z : ℂ} (hz : z ∈ opn Z) : hvalue (toH T) z = -hvalue T (cy z) :=
  N26_2.hvalue_eq (U := hWin) (opn_open h) opn_sub (toH_rep h hT).1 (toH_rep h hT).2 hz

/-! ### The outward field of a cell -/

/-- The sign goes through a chart. -/
theorem neg_pull {U V : Window} {F : ℂ → ℂ} {f : ℂ → ℝ} (hd : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hm : MapsTo F (points V) (points U)) (hf : ContinuousOn f (points V)) (S : Fld U) : -pullAdd V F f S = pullAdd V F (fun z => -f z) (-S) := by
  obtain ⟨Q, -, -, hQ⟩ := PlaneTurn.pullAdd_formula_with_testValues hd hi hm
  refine N25_2.fld_ext fun φ => ?_
  rw [hQ (fun z => -f z) hf.neg]
  show -(pullAdd V F f S φ) = -(S (Q φ)) + _
  rw [hQ f hf]
  simp only [neg_mul, integral_neg]
  ring

/-- The added function of the field of a cell. -/
def cadd (p : ConeProfile) (d : RoundCell) (y : ℂ) : ℝ :=
  let z := localCoord (d.f ∘ exchange) y
  let L := coverTurn z;
  -chi p.K*(d.arg (localCoord exchange y) + L.im + π/2 - 2*z.arg - 2*y.arg) + p.circular.strength p.K*L.im - p.b*L.re

theorem cellField_eq (p : ConeProfile) (d : RoundCell) (x : DiskPair) :
    cellField p d x = pullAdd hWin (localCoord (coneProjection ∘ d.f ∘ exchange)) (cadd p d) x.2 := rfl

theorem exch_pt {y : ℂ} (hy : y ∈ H) : exchange (pt y) = pt (-y⁻¹) := by
  rw [N17_2Raw.exchange_pt (ne0 hy)]; push_cast; rw [neg_one_mul]

theorem nn (z : ℂ) : -(-z⁻¹)⁻¹ = z := by rw [inv_neg, neg_neg, inv_inv]

theorem ex_ech (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) {y : ℂ} (hy : y ∈ H) :
    localCoord (coneProjection ∘ d.f ∘ exchange) y = ech d (-y⁻¹) := by
  show value (coneProjection (d.f (exchange (pt y)))) = _
  rw [exch_pt hy, ech_pt h hC hf (N47_2FinLaw.conf_neginv.maps hy)]; rfl

/-- The added function in the outward coordinate. -/
theorem cadd_corr {z : ℂ} (hz : z ∈ H) : -cadd p d (-z⁻¹) + chi (dual p.K)*(2*z.arg - π) = corr p d z := by
  have hy := N47_2FinLaw.conf_neginv.maps hz
  have e1 : localCoord (d.f ∘ exchange) (-z⁻¹) = localCoord d.f z := by
    show value (d.f (exchange (pt (-z⁻¹)))) = _
    rw [exch_pt hy, nn]; rfl
  have e2 : localCoord exchange (-z⁻¹) = z := by
    show value (exchange (pt (-z⁻¹))) = _
    rw [exch_pt hy, nn]; rfl
  simp only [cadd, corr, e1, e2]
  ring

theorem corr_cont (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hg : Lift H (localCoord d.f) d.arg) : ContinuousOn (corr p d) H :=
  harm_cont (corr_harm h hC hf hg)

theorem cadd_cont (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hg : Lift H (localCoord d.f) d.arg) : ContinuousOn (cadd p d) H := by
  have hn := N47_2FinLaw.conf_neginv
  have h1 : ContinuousOn (fun y : ℂ => -(corr p d (-y⁻¹) - chi (dual p.K)*(2*(-y⁻¹).arg - π))) H :=
    (((corr_cont h hC hf hg).comp hn.hol.continuousOn hn.maps).sub (continuousOn_const.mul ((continuousOn_const.mul
      (N57_2Fin.arg_contH.comp hn.hol.continuousOn hn.maps)).sub continuousOn_const))).neg
  refine h1.congr fun y hy => ?_
  have h2 := cadd_corr (p := p) (d := d) (hn.maps hy)
  rw [nn] at h2
  show _ = -(corr p d (-y⁻¹) - _)
  rw [← h2]; ring

/-- **The outward field of a cell is the moved field in the chart of the half-plane.** -/
theorem outC_eq (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hg : Lift H (localCoord d.f) d.arg) (x' : DiskPair) :
    outC p d x' = pullAdd hWin (gch d) (corr p d) (toH x'.2) := by
  have hn := N47_2FinLaw.conf_neginv
  have hG := gch_conf h hC hf
  set F0 := localCoord (coneProjection ∘ d.f ∘ exchange) with hF0
  have e0 : ∀ y ∈ H, F0 y = ech d (-y⁻¹) := fun y hy => ex_ech h hC hf hy
  have hd : DifferentiableOn ℂ F0 (points hWin) := ((ech_diff h hC hf).comp hn.hol hn.maps).congr e0
  have hi : InjOn F0 (points hWin) := fun y hy z hz e => by
    rw [e0 y hy, e0 z hz] at e
    exact hn.inj hy hz (ech_inj h hC hf (hn.maps hy) (hn.maps hz) e)
  have hm : MapsTo F0 (points hWin) (points dWin) := fun y hy => by rw [dpts, e0 y hy]; exact ech_D h hC hf (hn.maps hy)
  have hac : ContinuousOn (fun z : ℂ => chi (dual p.K)*(2*z.arg - π)) (points hWin) :=
    continuousOn_const.mul ((continuousOn_const.mul N57_2Fin.arg_contH).sub continuousOn_const)
  show pullAdd hWin (fun z => -z⁻¹) (fun z => chi (dual p.K)*(2*z.arg - π)) (-cellField p d x') = _
  rw [cellField_eq, neg_pull hd hi hm (cadd_cont h hC hf hg),
    N4_6FieldCompose.pullAdd_comp (a := fun z => -cadd p d z) hd hi hm (cadd_cont h hC hf hg).neg hn.hol hn.inj hn.maps hac, toH,
    N4_6FieldCompose.pullAdd_comp cy_bij.1 cy_bij.2.injOn cy_maps continuousOn_const hG.hol hG.inj hG.maps (corr_cont h hC hf hg)]
  refine N21_2Fin.pullAdd_congr_window _ (fun z hz => ?_) fun z hz => ?_
  · show F0 (-z⁻¹) = cy (gch d z)
    rw [e0 _ (hn.maps hz), nn, cy_gch h hC hf hz]
  · show -cadd p d (-z⁻¹) + _ = 0 + corr p d z
    rw [zero_add]; exact cadd_corr hz

end IGBlueprint.Lib.N72_6Fin.Fib
