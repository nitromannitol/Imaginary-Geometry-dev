import IGBlueprint.Lib.N46_1NoiCov
import IGBlueprint.Lib.N28_3ChartTransport
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N62_1FinRdg

/-!
# Node 46.1, `arc_noise`: one event for all arc charts

`exists_arc_event`: a Borel set of disk fields, of full measure for every zero boundary free field, on which the bank tests vanish in all arc charts at
once. The set reads the field only in the two fixed charts of `N28_3.boundaryAtlas`; near each boundary point one of them has its pole elsewhere, and
there the arc chart is this fixed chart after a real holomorphic map.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N46_1Noise

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N28_3 (boundaryAtlas boundaryAtlas_conformal boundaryAtlas_pole_zero boundaryAtlas_pole_one)
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

theorem pole_norm (i : Fin 2) : ‖(boundaryAtlas i).poleImage‖ = 1 := by
  fin_cases i
  · exact (congrArg norm boundaryAtlas_pole_zero).trans (by simp)
  · exact (congrArg norm boundaryAtlas_pole_one).trans (by simp)

/-- The inverse of the fixed chart. -/
theorem atlas_inv (i : Fin 2) (v : ℂ) :
    (boundaryAtlas i).inv v = -Complex.I * (v + (boundaryAtlas i).poleImage) / (v - (boundaryAtlas i).poleImage) := by
  show (v * star Complex.I - (boundaryAtlas i).poleImage * Complex.I) / (v - (boundaryAtlas i).poleImage) = _
  congr 1
  rw [show star Complex.I = -Complex.I from Complex.conj_I]
  ring

theorem atlas_inv_real {i : Fin 2} {v : ℂ} (hv : ‖v‖ = 1) (h : v ≠ (boundaryAtlas i).poleImage) : ((boundaryAtlas i).inv v).im = 0 := by
  rw [atlas_inv]
  have hP := pole_norm i
  set P := (boundaryAtlas i).poleImage
  have h1 : v - P ≠ 0 := sub_ne_zero.2 h
  have h2 : (starRingEnd ℂ) v = v⁻¹ := by rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hv]; simp
  have h3 : (starRingEnd ℂ) P = P⁻¹ := by rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hP]; simp
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv]; norm_num)
  have hP0 : P ≠ 0 := norm_ne_zero_iff.1 (by rw [hP]; norm_num)
  refine Complex.conj_eq_iff_im.1 ?_
  rw [map_div₀, map_mul, map_neg, Complex.conj_I, map_add, map_sub, h2, h3]
  have h4 : v⁻¹ - P⁻¹ ≠ 0 := sub_ne_zero.2 fun e => h (inv_injective e)
  rw [div_eq_div_iff h4 h1]
  field_simp
  ring

theorem atlas_inv_inj {i : Fin 2} : InjOn (boundaryAtlas i).inv {v | v ≠ (boundaryAtlas i).poleImage} := by
  intro v hv w hw e
  rw [atlas_inv, atlas_inv] at e
  have hP0 : (boundaryAtlas i).poleImage ≠ 0 := norm_ne_zero_iff.1 (by rw [pole_norm i]; norm_num)
  have hv : v ≠ (boundaryAtlas i).poleImage := hv
  have hw : w ≠ (boundaryAtlas i).poleImage := hw
  rw [div_eq_div_iff (sub_ne_zero.2 hv) (sub_ne_zero.2 hw)] at e
  have h1 : (2 * Complex.I * (boundaryAtlas i).poleImage) * (v - w) = 0 := by linear_combination e
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd h2 (by simp [hP0])
  · exact sub_eq_zero.1 h2

theorem atlas_inv_diff {i : Fin 2} {v : ℂ} (h : v ≠ (boundaryAtlas i).poleImage) : DifferentiableAt ℂ (boundaryAtlas i).inv v := by
  rw [show (boundaryAtlas i).inv = _ from funext (atlas_inv i)]
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.2 h)

theorem dpts : points dWin = D := N21_1Pair.points_diskWin

theorem atlas_f_inv {i : Fin 2} {v : ℂ} (hv : v ∈ D) : (boundaryAtlas i).inv v ∈ H ∧ (boundaryAtlas i).f ((boundaryAtlas i).inv v) = v := by
  obtain ⟨u, hu, rfl⟩ := (boundaryAtlas_conformal i).2.surjOn (show v ∈ (dWin : Set ℂ) from dpts.ge hv)
  have h1 := (N28_3.opening_inv_f_inside (boundaryAtlas i) (by simp [boundaryAtlas, PlaneTurn.before]) (show 0 < u.im from hu)).2
  rw [h1]; exact ⟨hu, rfl⟩

/-- The field in a fixed chart. -/
def inAtlas (i : Fin 2) (g : DiskField) : HField := pullAdd hWin (boundaryAtlas i).f (fun _ => 0) g

theorem inAtlas_eq (i : Fin 2) (g : DiskField) : inAtlas i g = distPullback (boundaryAtlas_conformal i) g := by
  refine N25_2.fld_ext fun φ => ?_
  unfold inAtlas
  rw [N9_5Fin.pull_eq (boundaryAtlas_conformal i) continuousOn_const, distPullback_apply]
  simp

/-- A good field has the boundary value zero everywhere. -/
theorem bv_good {g : HField} (hg : N62_1Fin.Good g) : boundaryValue g univ 0 := by
  intro K hK hKH _ Φ hΦ hc
  refine ⟨Eventually.of_forall fun n => N62_1Fin.thin_sub hK hKH (hΦ n) n, ?_⟩
  simpa using N62_1Fin.bv_zero hg hK hKH hΦ hc

/-- **Bank tests in one arc chart**, from the boundary values in the two fixed charts. -/
theorem vanish_arc {g : DiskField} (hg : ∀ i, boundaryValue (inAtlas i g) univ 0) {r : ℚ} {φ : ℂ → ℂ} (hr : 0 < r) (hφ : ArcChart r φ)
    {χ : ℝ → ℝ} (h : Sm (Ioo (-(r : ℝ)) r) χ) : Vanish (pullAdd (hCap r) φ (fun _ => 0) g) χ := by
  obtain ⟨ρ, hrρ, hd, hi, hre, hup⟩ := hφ
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hcap : points (hCap (r : ℝ)) = halfDisk r := N62_8Fin.cap_pts _
  have hbr : ball (0 : ℂ) r ⊆ ball 0 ρ := ball_subset_ball hrρ.le
  have hmD : ∀ w ∈ halfDisk (r : ℝ), φ w ∈ D := fun w hw => mem_ball_zero_iff.2 (hup w (hbr hw.2) hw.1)
  have hdc : DifferentiableOn ℂ φ (points (hCap (r : ℝ))) := by rw [hcap]; exact hd.mono (inter_subset_right.trans hbr)
  have hic : InjOn φ (points (hCap (r : ℝ))) := by rw [hcap]; exact hi.mono (inter_subset_right.trans hbr)
  have hmc : MapsTo φ (points (hCap (r : ℝ))) (points dWin) := by rw [hcap, dpts]; exact hmD
  refine vanish_of_local hr' (fun x hx => ?_) h
  have hx0 : (x : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx
  -- one of the two poles is elsewhere
  obtain ⟨i, hP⟩ : ∃ i, φ x ≠ (boundaryAtlas i).poleImage := by
    by_contra hc
    push Not at hc
    have h1 := (hc 0).symm.trans (hc 1)
    rw [boundaryAtlas_pole_zero, boundaryAtlas_pole_one] at h1
    norm_num at h1
  have hcx : ContinuousAt φ x := hd.continuousOn.continuousAt (isOpen_ball.mem_nhds (hbr hx0))
  obtain ⟨s, hs, hsb⟩ := Metric.eventually_nhds_iff_ball.1 ((hcx.eventually_ne hP).and (isOpen_ball.mem_nhds hx0))
  set f := (boundaryAtlas i).f with hf
  set B : ℂ → ℂ := fun z => (boundaryAtlas i).inv (φ z) with hB
  obtain ⟨p, r', hxp, hsub, hbv⟩ := bv_through (B := B) hs
    (fun z hz => ((atlas_inv_diff (hsb z hz).1).comp z
      (hd.differentiableAt (isOpen_ball.mem_nhds (hbr (hsb z hz).2)))).differentiableWithinAt)
    (fun z hz w hw e => hi (hbr (hsb z hz).2) (hbr (hsb w hw).2) (atlas_inv_inj (hsb z hz).1 (hsb w hw).1 e))
    (fun z hz h0 => atlas_inv_real (hre z (hbr (hsb z hz).2) h0) (hsb z hz).1)
    (fun z hz h0 => (atlas_f_inv (mem_ball_zero_iff.2 (hup z (hbr (hsb z hz).2) h0))).1) (hg i)
  refine ⟨Ioo p (p + r'), isOpen_Ioo, hxp, fun χ' h' => ?_⟩
  set U := win (ball (p : ℂ) r' ∩ H)
  have hU : points U = ball (p : ℂ) r' ∩ H := N59_2Fin.points_half p r'
  have hUr : points U ⊆ halfDisk r := fun z hz => by rw [hU] at hz; exact ⟨hz.2, (hsb z (hsub hz.1)).2⟩
  have hUle : U ≤ hCap r := fun z hz => by
    show z ∈ points (hCap (r : ℝ))
    rw [hcap]; exact hUr hz
  have hBH : MapsTo B (points U) (points hWin) := fun z hz => (atlas_f_inv (hmD z (hUr hz))).1
  have hBd : DifferentiableOn ℂ B (points U) := fun z hz => by
    have hz' := hsb z (hsub (hU ▸ hz).1)
    exact ((atlas_inv_diff hz'.1).comp z (hd.differentiableAt (isOpen_ball.mem_nhds (hbr hz'.2)))).differentiableWithinAt
  have hBi : InjOn B (points U) := fun z hz w hw e => by
    have hz' := hsb z (hsub (hU ▸ hz).1)
    have hw' := hsb w (hsub (hU ▸ hw).1)
    exact hi (hbr hz'.2) (hbr hw'.2) (atlas_inv_inj hz'.1 hw'.1 e)
  have hfc := boundaryAtlas_conformal i
  have key : restrictField U (pullAdd (hCap r) φ (fun _ => 0) g) = pullAdd U B (fun _ => 0) (inAtlas i g) := by
    rw [N21_2.restrictField_pullAdd hUle hdc hic hmc continuousOn_const g]
    unfold inAtlas
    rw [N4_6FieldCompose.pullAdd_comp hfc.1 hfc.2.injOn hfc.2.mapsTo continuousOn_const hBd hBi hBH continuousOn_const]
    exact N14_1.pullAdd_congrOn (fun z hz => (atlas_f_inv (hmD z (hUr hz))).2.symm) (fun z _ => (add_zero (0 : ℝ)).symm) g
  refine vanish_of_bv hUle (I := Ioo p (p + r')) ?_ (h'.mono inter_subset_right)
  rw [key]; exact hbv

/-- **One event for all arc charts.** -/
theorem exists_arc_event :
    ∃ E : Set DiskField, MeasurableSet E ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {g : Ω → DiskField}, IsZeroBoundaryGFF dWin g P → ∀ᵐ sample ∂P, g sample ∈ E) ∧
      ∀ g ∈ E, ∀ (r : ℚ) (φ : ℂ → ℂ), 0 < r → ArcChart r φ → ∀ χ, Sm (Ioo (-(r : ℝ)) r) χ →
        Vanish (pullAdd (hCap r) φ (fun _ => 0) g) χ := by
  obtain ⟨E, hEm, hEae, hEgood⟩ := N28_3.exists_boundary_good_set
  refine ⟨{g | ∀ i : Fin 2, distPullback (boundaryAtlas_conformal i) g ∈ E}, ?_, ?_, ?_⟩
  · exact measurableSet_setOfPred.2 (Measurable.forall fun i => measurableSet_setOfPred.1
      (measurable_distPullback (boundaryAtlas_conformal i) hEm))
  · intro Ω _ P _ g hg
    exact ae_all_iff.2 fun i => hEae (isZeroBoundaryGFF_distPullback (boundaryAtlas_conformal i) hg)
  · intro g hg r φ hr hφ χ hχ
    refine vanish_arc (fun i => ?_) hr hφ hχ
    rw [inAtlas_eq]
    exact bv_good (hEgood _ (hg i))

end IGBlueprint.Lib.N46_1Noise
