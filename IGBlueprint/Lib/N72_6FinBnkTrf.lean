import IGBlueprint.Lib.N72_6FinGraH
import IGBlueprint.Lib.N72_6FinLcl

/-!
# Node 72.6, `BankStep`: from the disc to the half-plane

`Eh` turns the field of the disc by `π` and reads it in the half-plane. `eh_val`: on a test. `eh_cov`: the Green form. `eh_harm`: harmonic means. `eh_gff`: the
law of the field of the cone, a free field with a bounded harmonic mean. No condition `p.c < avoid p.K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Bnk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_6Fin.Gra
open IGBlueprint.Lib.N36_2Fin.Rad (rot rt rot_apply bij_turn against_rt meas_rot)
open IGBlueprint.Lib.N51_1Fin (dt tcs hd_conf)
open IGBlueprint.Lib.N33_1Fin (hd dh dh_hd hd_dh dh_mem trn trn_harm)
open IGBlueprint.Lib.N66_3Fin (Ed ed_val ed_meas ed_cov ed_harm tcs_push)
open IGBlueprint.Lib.N43_5Fin (Mean)
open SupercriticalConformalCovariance (IsConformalBijection)

variable {K : ℝ}

theorem cis_pi : cis π = -1 := by unfold cis; exact Complex.exp_pi_mul_I

theorem neg_D {z : ℂ} : -z ∈ D ↔ z ∈ D := by simp [D]

theorem dh_D : dh Complex.I '' D = H := by
  ext z; constructor
  · rintro ⟨v, hv, rfl⟩; exact dh_mem I_H hv
  · exact fun hz => ⟨_, N33_1Fin.mem_D.2 (N51_1Fin.hd_lt I_H hz), dh_hd I_H (N51_1Fin.sub_star I_H hz)⟩

theorem eh_val (x : DiskField) (φ : HTest) : Eh K x φ = x (rt π (dt I_H φ)) + -tcs K (dt I_H φ) := by
  show Ed K I_H (rot π 0 x) φ = _
  rw [ed_val, rot_apply, zero_mul, add_zero]

theorem eh_meas : Measurable (Eh K) := (ed_meas I_H).comp (meas_rot _ _)

/-- The field of the disc from the field of the half-plane. -/
def Ih (K : ℝ) (g : HField) : DiskField := rot (-π) 0 (diskTargetField K Complex.I g)

theorem ih_meas : Measurable (Ih K) :=
  (meas_rot _ _).comp (N9_5Fin.meas_pull (N51_1Fin.dh_conf I_H) (by rw [N33_1Fin.points_dWin]; exact continuousOn_const.mul N33_1Fin.continuousOn_turn))

theorem ih_eh (x : DiskField) : Ih K (Eh K x) = x := by
  have h1 : diskTargetField K Complex.I (Eh K x) = rot π 0 x := by
    refine N25_2.fld_ext fun ψ => ?_
    rw [N51_1Fin.read_disk K I_H]
    show Ed K I_H (rot π 0 x) _ + _ = _
    rw [ed_val, N51_1Fin.dt_ht]; ring
  have h2 := N36_2Fin.Rad.rot_rot (-π) 0 x
  rw [neg_neg, neg_zero] at h2
  rw [Ih, h1]; exact h2

/-- **The Green form.** -/
theorem eh_cov {A : Set ℂ} (hA : IsOpen A) (hAD : A ⊆ D) (φ : HTest) :
    greenCov A (rt π (dt I_H φ)) (rt π (dt I_H φ)) = greenCov (dh Complex.I '' ((fun z => -z) ⁻¹' A)) φ φ := by
  have ho : IsOpen ((fun z : ℂ => -z) ⁻¹' A) := hA.preimage continuous_neg
  have hD : ((fun z : ℂ => -z) ⁻¹' A) ⊆ D := fun z hz => neg_D.1 (hAD hz)
  rw [← ed_cov I_H ho hD φ]
  let O : TopologicalSpace.Opens ℂ := ⟨_, ho⟩
  let Q : TopologicalSpace.Opens ℂ := ⟨A, hA⟩
  have e : ∀ z : ℂ, cis π * z = -z := fun z => by rw [cis_pi, neg_one_mul]
  have hb : IsConformalBijection (fun w => cis π * w) O Q := by
    refine ⟨by fun_prop, fun z hz => ?_, fun z _ w _ h => ?_, fun z hz => ⟨-z, ?_, ?_⟩⟩
    · show cis π * z ∈ A; rw [e]; exact hz
    · dsimp only at h; rw [e, e] at h; exact neg_injective h
    · show - -z ∈ A; rw [neg_neg]; exact hz
    · show cis π * -z = z; rw [e, neg_neg]
  exact N21_1Pair.covariance_conformal_subdomain (bij_turn π) (O := O) (Q := Q) (hD.trans pts_disc.symm.subset) hb _ _

/-- A field with a harmonic part, turned by `π`. -/
theorem rot_rep {x : DiskField} {A : Set ℂ} {g : ℂ → ℝ} (hg : Harmonic A g) (hx : Represents x A g) :
    Harmonic ((fun z => -z) ⁻¹' A) (fun z => g (-z)) ∧ Represents (rot π 0 x) ((fun z => -z) ⁻¹' A) fun z => g (-z) := by
  refine ⟨fun z hz => N4_1.harmonicAt_comp (f := fun z => -z) (hg _ hz) (by fun_prop), fun φ hφ => ?_⟩
  have hs : tsupport (rt π φ : ℂ → ℝ) ⊆ A := by
    refine (InteractingSLE.WangWu.tsupport_confPushTest_subset (bij_turn π) φ).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    show cis π * z ∈ A
    rw [cis_pi, neg_one_mul]; exact hφ hz
  rw [rot_apply, zero_mul, add_zero, hx _ hs]
  have h := against_rt π g φ
  unfold against at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show g (cis π * z) * φ z = g (-z) * φ z
  rw [cis_pi, neg_one_mul]

/-- **Harmonic means.** -/
theorem eh_harm {A : Set ℂ} (hA : IsOpen A) (hAD : A ⊆ D) {x : DiskField} (h : HarmonicDist x A) : HarmonicDist (Eh K x) (dh Complex.I '' ((fun z => -z) ⁻¹' A)) := by
  obtain ⟨g, g1, g2⟩ := h
  obtain ⟨h1, h2⟩ := rot_rep g1 g2
  exact (ed_harm I_H (hA.preimage continuous_neg) (fun z hz => neg_D.1 (hAD hz)) ⟨_, h1, h2⟩).1

/-- The mean of the field in the half-plane. -/
def mh (p : ConeProfile) (z : ℂ) : ℝ := Lcl.mn p (-hd Complex.I z) + chi p.K * trn (hd Complex.I z)

theorem hd_D {z : ℂ} (hz : z ∈ H) : hd Complex.I z ∈ D := N33_1Fin.mem_D.2 (N51_1Fin.hd_lt I_H hz)

theorem hd_an {z : ℂ} (hz : z ∈ H) : AnalyticAt ℂ (hd Complex.I) z := (hd_conf I_H).1.analyticAt (QuantumZipper.isOpen_H.mem_nhds hz)

theorem mh_1 (p : ConeProfile) : Harmonic H fun z => Lcl.mn p (-hd Complex.I z) := fun z hz =>
  N4_1.harmonicAt_comp (f := fun z => -hd Complex.I z) (Lcl.mn_harm p _ (by rw [pts_disc]; exact neg_D.2 (hd_D hz))) (hd_an hz).neg

theorem mh_2 (p : ConeProfile) : Harmonic H fun z => chi p.K * trn (hd Complex.I z) :=
  InteractingSLE.Impl.harmonicOnNhd_const_mul (chi p.K) fun _ hz => N4_1.harmonicAt_comp (trn_harm _ (hd_D hz)) (hd_an hz)

theorem mh_mean (p : ConeProfile) : Mean (mh p) := by
  refine ⟨(mh_1 p).add (mh_2 p), ?_⟩
  obtain ⟨B, hB⟩ := Lcl.mn_bdd p
  refine ⟨B + |chi p.K| * (π / 2 + 2 * π), fun z hz => (abs_add_le _ _).trans (add_le_add (hB _ (by rw [pts_disc]; exact neg_D.2 (hd_D hz))) ?_)⟩
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  unfold trn
  have h1 := Complex.abs_arg_le_pi (1 - hd Complex.I z)
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2, Real.pi_pos]

/-- **The field of the cone in the half-plane.** -/
theorem eh_gff {p : ConeProfile} (hp : p.good) (hc : -2 < p.c) : GFF (Pc p) (fun y : Cp => Eh p.K y.2) (mh p) := by
  have hG := Lcl.fld_gff hp hc
  have hP : IsProbabilityMeasure (markedLaw p) := hG.1
  have hpc := N24_2Fin.measurable_pc
  have hP' : IsProbabilityMeasure (Pc p) := (Measure.isProbabilityMeasure_map_iff hpc.aemeasurable).2 hP
  have hm : Measurable fun y : Cp => Eh p.K y.2 := eh_meas.comp measurable_snd
  refine N26_1Fin.gff_of_char N29_8Fin.adm (N37_3Cy.locInt_harmH (mh_mean p).1) hm fun φ => ?_
  have hcm : Measurable fun x : HField => cis (x φ) := N27_1Fin.cis_cont.measurable.comp (LQGMetric.measurable_distOn_apply φ)
  have e1 : ∫ y, cis (Eh p.K y.2 φ) ∂Pc p = ∫ x, cis (Eh p.K x.2 φ) ∂markedLaw p := integral_map hpc.aemeasurable (hcm.comp hm).aestronglyMeasurable
  have e2 : ∀ x : DiskPair, cis (Eh p.K x.2 φ) = cis (x.2 (rt π (dt I_H φ))) * cis (-tcs p.K (dt I_H φ)) := fun x => by
    rw [eh_val]; unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e1]
  simp only [e2]
  rw [integral_mul_const, N26_1Fin.gff_char N31_1Fin.dwin_adm hG]
  have c1 : greenCov (points dWin) (rt π (dt I_H φ)) (rt π (dt I_H φ)) = greenCov (points hWin) φ φ := by
    rw [pts_disc, eh_cov (A := D) Metric.isOpen_ball Subset.rfl, show (fun z : ℂ => -z) ⁻¹' D = D from ext fun z => neg_D, dh_D]
    rfl
  have hsub : tsupport (φ : ℂ → ℝ) ⊆ H := by have := φ.tsupport_subset; exact this
  have i1 := N66_3Fin.int_on QuantumZipper.isOpen_H hsub fun z hz => ((mh_1 p) z hz).1.continuousAt.continuousWithinAt
  have i2 := N66_3Fin.int_on QuantumZipper.isOpen_H hsub fun z hz => ((mh_2 p) z hz).1.continuousAt.continuousWithinAt
  have c2 : (∫ z, Lcl.mn p z * rt π (dt I_H φ) z) + -tcs p.K (dt I_H φ) = ∫ z, mh p z * φ z := by
    have h1 := against_rt π (Lcl.mn p) (dt I_H φ)
    unfold against at h1
    have h2 := SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest (hd_conf I_H) φ fun w => Lcl.mn p (cis π * w)
    rw [h1, tcs_push I_H, ← integral_neg]
    refine (congrArg₂ (· + ·) h2 rfl).trans ?_
    have e3 : ∀ z, Lcl.mn p (cis π * hd Complex.I z) * φ z = Lcl.mn p (-hd Complex.I z) * φ z := fun z => by rw [cis_pi, neg_one_mul]
    have e4 : ∀ z, -(-(chi p.K * trn (hd Complex.I z)) * φ z) = chi p.K * trn (hd Complex.I z) * φ z := fun z => by ring
    simp only [e3, e4]
    rw [← integral_add i1 i2]
    exact integral_congr_ae (ae_of_all _ fun z => by show _ = (_ + _) * φ z; ring)
  rw [c1, ← c2]
  unfold charGaussian cis
  rw [← Complex.exp_add]; congr 1; push_cast; ring

end IGBlueprint.Lib.N72_6Fin.Bnk
