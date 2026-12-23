import IGBlueprint.Lib.N24_1FinPath
import IGBlueprint.Lib.N4_1FieldCov
import IGBlueprint.Lib.N37_3Pull
import IGBlueprint.Lib.N29_1BankPush
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.Lib.N21_1DiskKilled
import IGBlueprint.Lib.BankTest

/-!
# Node 24.1: the disk field read on the whole half-plane

`XF` is the pullback of the regular disk field by the opening chart, with the change of mean `cH`.
Its restriction to the cap of radius `2R` is the local field of the opening (`localField_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW
open QuantumZipper (fwdMap fwdHull)
open InteractingSLE.Sec7.PocketTraversal (geomLW geomRW)
open InteractingSLE.Restart.DomainMarkov (bheProc)
open InteractingSLE.Sec5.Aux61Win (meanF)

variable {o : Opening}

theorem confPush_gen {U V : Window} {f : ℂ → ℂ} (hf : IsConformalBijection f U V) (ψ : Test U)
    {z : ℂ} (hz : z ∈ points U) : confPushTest hf ψ (f z) * ‖deriv f z‖ ^ 2 = ψ z := by
  have hinv : ∀ z ∈ points U, Function.invFunOn f (points U) (f z) = z :=
    fun z hz => hf.2.injOn.leftInvOn_invFunOn hz
  have hd0 : deriv f z ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn U.isOpen hf.1 hf.2.injOn hz
  have hderiv : deriv (Function.invFunOn f (points U)) (f z) = (deriv f z)⁻¹ := by
    have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv U.isOpen hf.1 hf.2.injOn hinv ⟨z, hz, rfl⟩
    rw [hinv z hz] at h
    exact h.deriv
  change ((V : Set ℂ)).indicator (fun y => ‖deriv (Function.invFunOn f (points U))
    y‖ ^ 2 * ψ (Function.invFunOn f (points U) y)) (f z) * _ = _
  rw [indicator_of_mem (hf.2.mapsTo hz), hderiv, hinv z hz, norm_inv]
  have hn : ‖deriv f z‖ ≠ 0 := norm_ne_zero_iff.2 hd0
  field_simp

theorem confPush_congr {U V V' : Window} (e : V = V') {f : ℂ → ℂ} (hf : IsConformalBijection f U V)
    (hf' : IsConformalBijection f U V') (ψ : Test U) :
    (confPushTest hf ψ : ℂ → ℝ) = (confPushTest hf' ψ : ℂ → ℝ) := by
  subst e; rfl

theorem coe_dWin : (dWin : Set ℂ) = D := N21_1Pair.points_diskWin

/-- The opening chart maps the half-plane conformally onto the disk. -/
theorem fbij (hz : 0 < o.z.im) : IsConformalBijection o.f hWin dWin := by
  have hden : ∀ w : ℂ, 0 < w.im → w - star o.z ≠ 0 := fun w hw h0 => by
    have := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at this
    linarith
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw v hv he => ?_, fun v hv => ?_⟩
  · unfold Opening.f
    have h1 : DifferentiableAt ℂ (fun w : ℂ => w - star o.z) w := differentiableAt_fun_id.sub_const _
    have h2 : DifferentiableAt ℂ (fun w : ℂ => o.poleImage * (w - o.z)) w :=
      (differentiableAt_const _).mul (differentiableAt_fun_id.sub_const _)
    exact (h2.div h1 (hden w hw)).differentiableWithinAt
  · rw [coe_dWin]; exact f_mem_D hz hw
  · have := congrArg o.inv he
    rwa [inv_f hz (le_of_lt (show 0 < w.im from hw)), inv_f hz (le_of_lt (show 0 < v.im from hv))] at this
  · rw [coe_dWin] at hv
    have hn : ‖v‖ < 1 := by simpa [D] using hv
    have hne : v ≠ o.poleImage := fun h => by rw [h, norm_pole hz] at hn; exact lt_irrefl _ hn
    refine ⟨o.inv v, ?_, f_inv hz hne⟩
    show 0 < (o.inv v).im
    rw [inv_eq o hne]
    exact im_mob_pos hz (norm_pole hz) hn

/-- The push of a test by the opening chart. -/
def pushD (hz : 0 < o.z.im) : HTest →L[ℝ] DiskTest := confPushTest (fbij hz)

theorem integral_pushD (hz : 0 < o.z.im) (u : ℂ → ℝ) (ψ : HTest) :
    ∫ y, u y * pushD hz ψ y = ∫ x, u (o.f x) * ψ x :=
  integral_mul_confPushTest (fbij hz) ψ u

theorem tsupport_pushD (hz : 0 < o.z.im) (ψ : HTest) :
    tsupport (pushD hz ψ : ℂ → ℝ) ⊆ o.f '' tsupport (ψ : ℂ → ℝ) :=
  N29_1.confPush_support_image (fbij hz) ψ

theorem continuousOn_cH (g : Geo o) (q b C : ℝ) : ContinuousOn (cH g q b C) QuantumZipper.H := by
  have h1 : ContinuousOn (o.word.mean q) QuantumZipper.H := fun z hz =>
    (((N37_3.mean_spec q o.word).1 z hz).1.continuousAt).continuousWithinAt
  have h2 : ContinuousOn (o.a.harmonic q C) D := fun z hz =>
    (((N21_1.harmonic_harmonic o.a q C) z hz).1.continuousAt).continuousWithinAt
  have h3 : ContinuousOn (fun w => o.a.harmonic q C (o.f w)) QuantumZipper.H :=
    h2.comp (fbij g.z_pos).1.continuousOn fun w hw => f_mem_D g.z_pos hw
  exact (h1.add (Fo g q b).smooth.continuous.continuousOn).sub h3

/-- The disk field on the half-plane, with the change of mean. -/
def XF (g : Geo o) (q b C : ℝ) (h : DiskField) : HField :=
  distPullback (fbij g.z_pos) h + regular hWin (cH g q b C)

theorem XF_apply (g : Geo o) (q b C : ℝ) (h : DiskField) (ψ : HTest) :
    XF g q b C h ψ = h (pushD g.z_pos ψ) + ∫ z, cH g q b C z * ψ z := by
  have h1 : regular hWin (cH g q b C) ψ = ∫ z, cH g q b C z * ψ z :=
    N25_2.regular_apply ((continuousOn_cH g q b C).locallyIntegrableOn hWin.isOpen.measurableSet) ψ
  rw [← h1]; rfl

theorem measurable_XF (g : Geo o) (q b C : ℝ) : Measurable (XF g q b C) := by
  refine N25_2.measurable_fld_iff.2 fun ψ => ?_
  simp only [XF_apply]
  exact (N25_2.measurable_eval _).add_const _

theorem hCap_le (r : ℝ) : hCap r ≤ hWin := fun z hz => by
  have : z ∈ points (hCap r) := hz
  rw [BankTest.points_hCap] at this
  exact this.1

theorem mem_hCap {R : ℝ} {z : ℂ} : z ∈ points (hCap R) ↔ 0 < z.im ∧ ‖z‖ < R := by
  rw [BankTest.points_hCap]
  exact ⟨fun h => ⟨h.1, by simpa using h.2⟩, fun h => ⟨h.1, by simpa using h.2⟩⟩

/-- **The local field of the opening is the restriction of the half-plane field.** -/
theorem localField_eq (hv : o.valid) (q b C : ℝ) (h : DiskField) :
    o.localField q b C h = restrictField (hCap (2 * o.R)) (XF (geo_of_valid hv) q b C h) := by
  set g := geo_of_valid hv
  have hz := g.z_pos
  have hR := g.R_pos
  set V := hCap (2 * o.R)
  have hVH : V ≤ hWin := hCap_le _
  have hf := fbij hz
  have hd0 : ∀ z ∈ points V, deriv o.f z ≠ 0 := fun z hz' =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn hWin.isOpen hf.1 hf.2.injOn (hVH hz')
  have hP : PullAdd o.f (fun z => o.correction q b z - o.calibration q b C) h
      (restrictField V (XF g q b C h)) := by
    intro φ
    refine ⟨pushD hz (asTest hWin φ), ?_, fun z hz' => ?_, ?_⟩
    · refine (tsupport_pushD hz _).trans (image_mono ?_)
      rw [N2_3.coe_asTest φ (φ.tsupport_subset.trans hVH)]
      exact φ.tsupport_subset
    · have := confPush_gen hf (asTest hWin φ) (hVH hz')
      rw [N2_3.coe_asTest φ (φ.tsupport_subset.trans hVH)] at this
      exact this
    · rw [N2_3R.restrictField_apply hVH, XF_apply, N2_3.coe_asTest φ (φ.tsupport_subset.trans hVH)]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show cH g q b C z * φ z = (o.correction q b z - o.calibration q b C) * φ z
      by_cases hzV : z ∈ points V
      · have h2 := mem_hCap.1 hzV
        rw [cH_eq hv q b C (by linarith [h2.2]) h2.1]
      · rw [φ.zero_on_compl hzV, Pi.zero_apply, mul_zero, mul_zero]
  exact N4_1.pullAdd_unique hd0
    (Classical.epsilon_spec (p := PullAdd o.f (fun z => o.correction q b z - o.calibration q b C) h)
      ⟨_, hP⟩) hP

theorem continuous_mul_of_tsupport {u v : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (hu : ContinuousOn u U)
    (hv : Continuous v) (hs : tsupport v ⊆ U) : Continuous fun y => u y * v y :=
  (hu.mul hv.continuousOn).continuous_of_tsupport_subset hU
    ((closure_mono (Function.support_mul_subset_right _ _)).trans hs)

section Kernel

variable {r : Radial} (h : Reg o r) (g : Geo o)
include h g

theorem dom_eq {t : ℝ≥0} (ht : t ≤ o.time r) :
    r.dom t = o.f '' (QuantumZipper.H \ fwdHull (Do o r) (Uo o r.W t)) := by
  have hw := h.win g
  have hz0 := g.z_pos
  have hmob : ∀ w : ℂ, 0 < w.im →
      mob (Ao o r.W 0) (Co o r.W 0) (cis (Θo o r.W 0)) (o.f w) = w := fun w hw => by
    rw [Ao_zero g.z_big g.R_pos h.cont h.zero, Co_zero g.z_big g.R_pos h.cont h.zero,
      cis_Θo_zero g.z_big g.R_pos h.cont h.zero, ← inv_eq o (f_ne_pole hz0 hw.le), inv_f hz0 hw.le]
  ext v
  constructor
  · intro hv
    have hvD : v ∈ D := by
      have h1 := (h.gen t).2.2.2.2.2
      have h2 : v ∈ radialDomain r.W t := hv
      rw [h1] at h2
      exact (connectedComponentIn_subset _ _ h2).1
    obtain ⟨w, hwH, rfl⟩ := (fbij hz0).2.surjOn (by rw [coe_dWin]; exact hvD : v ∈ (dWin : Set ℂ))
    refine ⟨w, ⟨hwH, ?_⟩, rfl⟩
    have := (hw.mem_radialDomain_iff (t := t) ht (f_mem_D hz0 hwH)).1 hv
    rwa [hmob w hwH] at this
  · rintro ⟨w, hwm, rfl⟩
    refine (hw.mem_radialDomain_iff (t := t) ht (f_mem_D hz0 hwm.1)).2 ?_
    rw [hmob w hwm.1]
    exact hwm.2

/-- The covariance on the survivor is the Green energy of the chordal driver. -/
theorem cov_eq {t : ℝ≥0} (ht : t ≤ o.time r) (ψ : HTest)
    (hd : Disjoint (tsupport (ψ : ℂ → ℝ)) (fwdHull (Do o r) (Uo o r.W t))) :
    greenCov (r.dom t) (pushD g.z_pos ψ) (pushD g.z_pos ψ) =
      InteractingSLE.loewnerGreenEnergy (Do o r) (Uo o r.W t) ψ := by
  have hu := (h.u_mem g (s := t) ⟨t.coe_nonneg, ht⟩).1
  have hW := Do_cont h g.z_big g.R_pos
  have hW0 := Do_zero h g.z_big g.R_pos
  have hf := fbij g.z_pos
  set R : Window := ⟨QuantumZipper.H \ fwdHull (Do o r) (Uo o r.W t), (h.isHull g hu).2.2.1⟩ with hRdef
  have hdomR : ((N37_3.lchart (Do o r) (Uo o r.W t)).dom : Set ℂ) =
      QuantumZipper.H \ fwdHull (Do o r) (Uo o r.W t) := by
    rw [N37_3.lchart, (InteractingSLE.Chart.isConformal_id.loewner hW hW0 hu).coe_dom]
    exact QuantumZipper.RS.image_fwdMapInv_H hW hW0 hu
  have h1 := N4_1Field.cov_push (f := o.f) (m := hWin) (R := R) hf.1 hf.2.injOn
    (fun z hz => hz.1) ψ
  have hψR : tsupport (ψ : ℂ → ℝ) ⊆ QuantumZipper.H \ fwdHull (Do o r) (Uo o r.W t) := fun z hz =>
    ⟨ψ.tsupport_subset hz, disjoint_left.1 hd hz⟩
  have h2 := N37_3.cov_dom_eq_energy hW hW0 hu ψ (by rw [hdomR]; exact hψR)
  have h3 : (pushD g.z_pos ψ : ℂ → ℝ) =
      (confPushTest (N4_1Field.conf_image hWin hf.1 hf.2.injOn) ψ : ℂ → ℝ) := by
    exact confPush_congr (SetLike.coe_injective hf.2.image_eq.symm) hf _ ψ
  rw [dom_eq h g ht, ← h2, hdomR, h3]
  exact h1

/-- **The conditional mean of the half-plane field.** -/
theorem against_eq {q μ : ℝ} (b C : ℝ) {B : Angle} (hs : r.solves q μ o.a B) {S : Type*}
    {W : ℝ≥0 → S → ℝ} {x : S} (hW : ∀ v : ℝ≥0, W v x = Do o r v) (hWc : ∀ ω, Continuous (W · ω))
    {t : ℝ≥0} (ht : t ≤ o.time r) (ψ : HTest)
    (hd : Disjoint (tsupport (ψ : ℂ → ℝ)) (fwdHull (Do o r) (Uo o r.W t))) :
    against (r.survivorMean o.a q b C t) (pushD g.z_pos ψ) + ∫ z, cH g q b C z * ψ z =
      ∫ y, meanF q (bheProc q o.word.ρL o.word.ρR W (geomLW W fun _ => o.word.xL)
        (geomRW W fun _ => o.word.xR) x (Uo o r.W t).toNNReal) (Fo g q b).f (Fo g q b)
        (Do o r) (Uo o r.W t) y * ψ y := by
  have hz0 := g.z_pos
  have hWt := h.cont
  set U : Set ℂ := QuantumZipper.H \ fwdHull (Do o r) (Uo o r.W t) with hU
  have hUo : IsOpen U := (h.isHull g (h.u_mem g (s := t) ⟨t.coe_nonneg, ht⟩).1).2.2.1
  have hψU : tsupport (ψ : ℂ → ℝ) ⊆ U := fun z hz => ⟨ψ.tsupport_subset hz, disjoint_left.1 hd hz⟩
  have hSc : ContinuousOn (fun y => r.survivorMean o.a q b C t (o.f y)) U := by
    have h1 : ContinuousOn (r.survivorMean o.a q b C t) (r.dom t) := fun z hz' =>
      (((N21_1Pair.survivorMean_harmonic r h.cont o.a q b C t) z hz').1.continuousAt).continuousWithinAt
    refine h1.comp ((fbij hz0).1.continuousOn.mono fun w hw => hw.1) fun w hw => ?_
    rw [dom_eq h g ht]
    exact ⟨w, hw, rfl⟩
  have hcc : ContinuousOn (cH g q b C) U := (continuousOn_cH g q b C).mono fun w hw => hw.1
  have hint : ∀ {u : ℂ → ℝ}, ContinuousOn u U → Integrable (fun y => u y * ψ y) := fun {u} hu =>
    (continuous_mul_of_tsupport hUo hu ψ.contDiff.continuous hψU).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.mul_left
  have e1 : against (r.survivorMean o.a q b C t) (pushD hz0 ψ) =
      ∫ y, r.survivorMean o.a q b C t (o.f y) * ψ y := integral_pushD hz0 _ ψ
  rw [e1, ← integral_add (hint hSc) (hint hcc)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show r.survivorMean o.a q b C t (o.f y) * ψ y + cH g q b C y * ψ y =
    meanF q (bheProc q o.word.ρL o.word.ρR W (geomLW W fun _ => o.word.xL)
        (geomRW W fun _ => o.word.xR) x (Uo o r.W t).toNNReal) (Fo g q b).f (Fo g q b)
        (Do o r) (Uo o r.W t) y * ψ y
  by_cases hy : y ∈ tsupport (ψ : ℂ → ℝ)
  · rw [← add_mul, h.mean_path g b C hs hW hWc ht
      ⟨ψ.tsupport_subset hy, disjoint_left.1 hd hy⟩]
  · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero, mul_zero, add_zero]

end Kernel

end IGBlueprint.Lib.N24_1Fin
