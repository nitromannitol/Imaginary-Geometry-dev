import IGBlueprint.Lib.N21_3CenterBr
import IGBlueprint.Lib.N21_3Mixed

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint QuantumZipper.CA.Koebe

def centerCrossDens (trg : ℝ→ℝ) (C : ℝ) (e : PlaneRay) (u : ℝ) : ℝ :=
  Real.exp u*trg ((e.inward 0).W u.toNNReal)*C

theorem centerCrossDens_abs {trg : ℝ→ℝ} (htrg : ∀ y,|trg y|≤1)
    (C : ℝ) (e : PlaneRay) {u T : ℝ} (hu : u≤T) :
    |centerCrossDens trg C e u|≤Real.exp T*|C| := by
  unfold centerCrossDens
  rw [abs_mul,abs_mul,abs_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc Real.exp u*|trg _|≤Real.exp u*1 := mul_le_mul_of_nonneg_left (htrg _) (Real.exp_pos _).le
     _ ≤ _ := by rw [mul_one];exact Real.exp_le_exp.2 hu

theorem continuousOn_centerCrossDens {trg : ℝ→ℝ} (htc : Continuous trg) (C : ℝ)
    {e : PlaneRay} (he : e.admissible) {T : ℝ} (hT : 0≤T) :
    ContinuousOn (fun u=>centerCrossDens trg C e u) (Icc 0 T) := by
  obtain ⟨_,_,hW⟩ := flow_of_geometricTo (he.2 T).1 (s:=0) (t:=T.toNNReal)
    (by rw [Real.coe_toNNReal _ hT,zero_add])
  rw [Real.coe_toNNReal _ hT] at hW
  exact (Real.continuous_exp.continuousOn.mul (htc.comp_continuousOn hW)).mul continuousOn_const

theorem planeCross_center_sub_eq_re {e : PlaneRay} (he : e.admissible) {s T δ : ℝ} (hs0 : 0 ≤ s)
    (hsT : s ≤ T) (hδ0 : 0 ≤ δ) (hδ : δ < koebeCovConst * Real.exp (-T)) {b : ℂ → ℝ}
    (hbc : Continuous b) (hsupp : ∀ x, δ < ‖x‖ → b x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), b (c * y) = b y) (f ψ : LQGMetric.TestOn puncPlane)
    (hf : ∀ z, f z = b z * z.re) (hψ1 : ∫ z,ψ z=1)
    (hψs : ∀ x,δ<‖x‖→ψ x=0) (hψr : ∀ (c : Circle) (y : ℂ),ψ (c*y)=ψ y) :
    planeCross e 0 f ψ - planeCross e s f ψ =
      ∫ u in (0 : ℝ)..s, centerCrossDens Real.cos (∫ z, b z * ‖z‖ ^ 2) e u := by
  set τ : ℝ≥0 := s.toNNReal with hτ
  have hτt : (0 : ℝ) + (τ : ℝ) = s := by rw [hτ, Real.coe_toNNReal _ hs0, zero_add]
  obtain ⟨hs, hgen, hW⟩ := flow_of_geometricTo (he.2 T).1 (s := 0) (t := τ)
    (by rw [hτt]; exact hsT)
  have hB : closedBall 0 δ ⊆ recipChart (e.inv (0 + τ)) '' Metric.ball 0 1 :=
    closedBall_subset_of_le he hδ (by rw [hτt]; exact hsT)
  have h := planeCross_mode_sub_re hs hgen hW (isClosed_trace_of_admissible he 0)
    (isClosed_trace_of_admissible he (0 + τ)) hδ0 hB hbc hsupp hrad ψ.continuous hψs hψr f ψ hf (fun _=>rfl)
  rw [hψ1] at h
  unfold centerCrossDens
  rw [← hτt,h]
  simp only [zero_add,mul_one]

theorem planeCross_center_sub_eq_im {e : PlaneRay} (he : e.admissible) {s T δ : ℝ} (hs0 : 0 ≤ s)
    (hsT : s ≤ T) (hδ0 : 0 ≤ δ) (hδ : δ < koebeCovConst * Real.exp (-T)) {b : ℂ → ℝ}
    (hbc : Continuous b) (hsupp : ∀ x, δ < ‖x‖ → b x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), b (c * y) = b y) (f ψ : LQGMetric.TestOn puncPlane)
    (hf : ∀ z, f z = b z * z.im) (hψ1 : ∫ z,ψ z=1)
    (hψs : ∀ x,δ<‖x‖→ψ x=0) (hψr : ∀ (c : Circle) (y : ℂ),ψ (c*y)=ψ y) :
    planeCross e 0 f ψ - planeCross e s f ψ =
      ∫ u in (0 : ℝ)..s, centerCrossDens Real.sin (∫ z, b z * ‖z‖ ^ 2) e u := by
  set τ : ℝ≥0 := s.toNNReal with hτ
  have hτt : (0 : ℝ) + (τ : ℝ) = s := by rw [hτ, Real.coe_toNNReal _ hs0, zero_add]
  obtain ⟨hs, hgen, hW⟩ := flow_of_geometricTo (he.2 T).1 (s := 0) (t := τ)
    (by rw [hτt]; exact hsT)
  have hB : closedBall 0 δ ⊆ recipChart (e.inv (0 + τ)) '' Metric.ball 0 1 :=
    closedBall_subset_of_le he hδ (by rw [hτt]; exact hsT)
  have h := planeCross_mode_sub_im hs hgen hW (isClosed_trace_of_admissible he 0)
    (isClosed_trace_of_admissible he (0 + τ)) hδ0 hB hbc hsupp hrad ψ.continuous hψs hψr f ψ hf (fun _=>rfl)
  rw [hψ1] at h
  unfold centerCrossDens
  rw [← hτt,h]
  simp only [zero_add,mul_one]

end IGBlueprint.Lib.N21_3
