import IGBlueprint.Lib.N72_6FinGraH
import IGBlueprint.Lib.N72_6FinLcl
import IGBlueprint.Lib.N66_3FinKrb

/-!
# Node 72.6, `PastStep`: the field of the disc, turned by `π`, in the half-plane

`Eh` under tests (`eh_val`), covariances (`eh_cov`) and harmonic means (`eh_harm`). `eh_gff`: the field of the cone is a free field in the half-plane with a
bounded harmonic mean, for every good `p` with `-2 < p.c`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Gra.Pst
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N51_1Fin (dt tcs hd_conf)
open IGBlueprint.Lib.N33_1Fin (hd dh trn trn_harm)
open IGBlueprint.Lib.N66_3Fin (Ed)
open IGBlueprint.Lib.N36_2Fin.Rad (rot rt rot_apply bij_turn turn_mem cis_mul_neg cis_neg_mul meas_rot)
open IGBlueprint.Lib.N43_5Fin (Mean)
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

/-- The part `A` of the disc, turned by `π`. -/
def Tu (A : Set ℂ) : Set ℂ := D ∩ {z | cis π * z ∈ A}

theorem tu_open {A : Set ℂ} (hA : IsOpen A) : IsOpen (Tu A) :=
  Metric.isOpen_ball.inter (hA.preimage (continuous_const.mul continuous_id))

/-- The test in the disc which `Eh` reads. -/
def Te (φ : HTest) : DiskTest := rt π (dt I_H φ)

theorem eh_val (K : ℝ) (x : DiskField) (φ : HTest) : Eh K x φ = x (Te φ) + -tcs K (dt I_H φ) := by
  unfold Eh Te
  rw [N66_3Fin.ed_val, rot_apply, zero_mul, add_zero]

theorem eh_meas' (K : ℝ) : Measurable (Eh K) := (N66_3Fin.ed_meas I_H).comp (meas_rot π 0)

theorem rt_cov {A : Set ℂ} (hA : IsOpen A) (hAD : A ⊆ D) (φ : DiskTest) : greenCov A (rt π φ) (rt π φ) = greenCov (Tu A) φ φ := by
  let O : TopologicalSpace.Opens ℂ := ⟨Tu A, tu_open hA⟩
  let Q : TopologicalSpace.Opens ℂ := ⟨A, hA⟩
  have hb : IsConformalBijection (fun w => cis π * w) O Q := by
    refine ⟨by fun_prop, fun z hz => hz.2, fun w _ w' _ h => mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (cis_mul_neg π)) h, fun z hz => ?_⟩
    have e : cis π * (cis (-π) * z) = z := by rw [← mul_assoc, cis_mul_neg, one_mul]
    exact ⟨cis (-π) * z, ⟨turn_mem _ (hAD hz), by show cis π * _ ∈ A; rw [e]; exact hz⟩, e⟩
  exact N21_1Pair.covariance_conformal_subdomain (bij_turn π) (O := O) (Q := Q) (by show _ ⊆ points dWin; rw [N36_2Fin.Rad.points_dWin]; exact inter_subset_left) hb φ φ

/-- **The Green form.** -/
theorem eh_cov {A : Set ℂ} (hA : IsOpen A) (hAD : A ⊆ D) (φ : HTest) : greenCov A (Te φ) (Te φ) = greenCov (dh Complex.I '' Tu A) φ φ :=
  (rt_cov hA hAD _).trans (N66_3Fin.ed_cov I_H (tu_open hA) inter_subset_left φ)

theorem rot_harm {A : Set ℂ} {x : DiskField} (h : HarmonicDist x A) : HarmonicDist (rot π 0 x) (Tu A) := by
  obtain ⟨g, a1, a2⟩ := h
  refine ⟨fun z => g (cis π * z), fun z hz => N4_1.harmonicAt_comp (a1 _ hz.2) (by fun_prop), fun φ hφ => ?_⟩
  have hs : tsupport (rt π φ : ℂ → ℝ) ⊆ A := by
    refine (InteractingSLE.WangWu.tsupport_confPushTest_subset (bij_turn π) φ).trans ?_
    rintro _ ⟨z, hz, rfl⟩; exact (hφ hz).2
  rw [rot_apply, zero_mul, add_zero, a2 _ hs]
  exact SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest (bij_turn π) φ g

/-- **Harmonic means.** -/
theorem eh_harm (K : ℝ) {A : Set ℂ} (hA : IsOpen A) {x : DiskField} (h : HarmonicDist x A) : HarmonicDist (Eh K x) (dh Complex.I '' Tu A) :=
  (N66_3Fin.ed_harm I_H (tu_open hA) inter_subset_left (rot_harm h)).1

/-! ### The free field -/

variable {p : ConeProfile}

/-- The mean in the half-plane. -/
def mh (p : ConeProfile) (z : ℂ) : ℝ := Lcl.mn p (cis π * hd Complex.I z) + chi p.K * trn (hd Complex.I z)

theorem hd_mem {z : ℂ} (hz : z ∈ H) : hd Complex.I z ∈ D := N33_1Fin.mem_D.2 (N51_1Fin.hd_lt I_H hz)

theorem hd_an {z : ℂ} (hz : z ∈ H) : AnalyticAt ℂ (hd Complex.I) z :=
  (N66_3Fin.hd_diff I_H).analyticAt (QuantumZipper.isOpen_H.mem_nhds hz)

theorem mh_harm1 (p : ConeProfile) : Harmonic H fun z => Lcl.mn p (cis π * hd Complex.I z) := fun z hz => by
  have h1 := Lcl.mn_harm p
  rw [N36_2Fin.Rad.points_dWin] at h1
  exact N4_1.harmonicAt_comp (f := fun z => cis π * hd Complex.I z) (h1 _ (turn_mem π (hd_mem hz))) (analyticAt_const.mul (hd_an hz))

theorem mh_harm2 (p : ConeProfile) : Harmonic H fun z => chi p.K * trn (hd Complex.I z) :=
  InteractingSLE.Impl.harmonicOnNhd_const_mul (chi p.K) fun _ hz => N4_1.harmonicAt_comp (trn_harm _ (hd_mem hz)) (hd_an hz)

theorem trn_bdd (z : ℂ) : |trn z| ≤ π / 2 + 2 * π := by
  unfold trn
  refine (abs_sub _ _).trans (add_le_add (abs_of_pos (by positivity)).le ?_)
  rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) zero_le_two

theorem mh_mean (p : ConeProfile) : Mean (mh p) := by
  refine ⟨(mh_harm1 p).add (mh_harm2 p), ?_⟩
  obtain ⟨B, hB⟩ := Lcl.mn_bdd p
  rw [N36_2Fin.Rad.points_dWin] at hB
  refine ⟨B + |chi p.K| * (π / 2 + 2 * π), fun z hz => (abs_add_le _ _).trans (add_le_add (hB _ (turn_mem π (hd_mem hz))) ?_)⟩
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (trn_bdd _) (abs_nonneg _)

theorem loc_h {f : ℂ → ℝ} (hf : Harmonic H f) : LocallyIntegrableOn f (points hWin) := by
  have h : ContinuousOn f (points hWin) := fun z hz => (hf z hz).1.continuousAt.continuousWithinAt
  exact h.locallyIntegrableOn hWin.isOpen.measurableSet

/-- **The field of the cone in the half-plane is a free field.** -/
theorem eh_gff {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DiskField} (hG : GFF P h (Lcl.mn p)) :
    GFF P (fun ω => Eh p.K (h ω)) (mh p) := by
  have := hG.1
  refine N26_1Fin.gff_of_char N7_1F.hWin_adm (loc_h (mh_mean p).1) ((eh_meas' p.K).comp hG.2.1) fun φ => ?_
  have e1 : (fun ω => cis (Eh p.K (h ω) φ)) = fun ω => cis (-tcs p.K (dt I_H φ)) * cis (h ω (Te φ)) := funext fun ω => by
    rw [eh_val, N66_3Fin.cis_two]
  rw [e1, integral_const_mul, N26_1Fin.gff_char N31_1Fin.dwin_adm hG (Te φ)]
  have hc : greenCov (points dWin) (Te φ) (Te φ) = greenCov (points hWin) φ φ := by
    rw [N36_2Fin.Rad.points_dWin]
    refine (N36_2Fin.Rad.green_rt π _).trans ?_
    have h1 := N21_1Pair.covariance_conformal_subdomain (O := hWin) (Q := dWin) (hd_conf I_H) subset_rfl (hd_conf I_H) φ φ
    rw [N36_2Fin.Rad.points_dWin] at h1
    exact h1
  have i1 : ∫ z, Lcl.mn p z * Te φ z = ∫ z, Lcl.mn p (cis π * hd Complex.I z) * φ z :=
    (SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest (bij_turn π) (dt I_H φ) (Lcl.mn p)).trans
      (SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest (hd_conf I_H) φ fun z => Lcl.mn p (cis π * z))
  have j1 := N66_3Fin.int_on QuantumZipper.isOpen_H (φ := φ) φ.tsupport_subset fun z hz => ((mh_harm1 p) z hz).1.continuousAt.continuousWithinAt
  have j2 := N66_3Fin.int_on QuantumZipper.isOpen_H (φ := φ) φ.tsupport_subset fun z hz => ((mh_harm2 p) z hz).1.continuousAt.continuousWithinAt
  have i2 : ∫ z, mh p z * φ z = (∫ z, Lcl.mn p z * Te φ z) + -tcs p.K (dt I_H φ) := by
    rw [i1, N66_3Fin.tcs_push I_H, ← integral_neg, ← integral_add j1 (j2.congr (ae_of_all _ fun z => by
      show chi p.K * trn (hd Complex.I z) * φ z = -(-(chi p.K * trn (hd Complex.I z)) * φ z); ring))]
    exact integral_congr_ae (ae_of_all _ fun z => by unfold mh; ring)
  rw [hc, i2]
  unfold charGaussian cis
  rw [← Complex.exp_add]; congr 1; push_cast; ring

end IGBlueprint.Lib.N72_6Fin.Gra.Pst
