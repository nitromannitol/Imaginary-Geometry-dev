import IGBlueprint.Lib.N27_1Pieces2
import IGBlueprint.Lib.N27_1_ExteriorLog
import IGBlueprint.Lib.N21_3Kern
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N25_6
open IGBlueprint.Lib.N21_3
namespace Items

variable {s : ℝ} {b : PlaneRay}

open N4_2

/-- IG 27.1 piece 2.03: the exterior logarithm at a live tip. -/
theorem outerAtTip (ht : b.atTip s) (hn : b.η s ≠ 0)
    (he : Complex.exp (b.tipLog s) = b.η s) :
    ∃ ψ, OuterLog b s ψ := by
  have hf : reciprocalDisk (b.trace s) s (b.inv s) := ht.1
  obtain ⟨ψ, hψ⟩ := exteriorLog_of_disk hf
  obtain ⟨hfα, hfd, hfre⟩ := exteriorLog_far_of_disk hf hψ (u := 0) (by simp)
  simp only [zero_add] at hfα hfd hfre
  have hψ' := hψ
  obtain ⟨hd, hinj, -, hin, hbd, hψ0⟩ := hψ'
  have hopen : IsOpen rightHP := isOpen_lt continuous_const Complex.continuous_re
  have hz0 : diskLogPt b s 0 = b.η s := by
    have htip : b.inv s (cpt (b.w s)) = pt (b.η s) := ht.2
    have harg : cis (cis (b.U s)).arg = cis (b.U s) := by
      have h3 := Complex.norm_mul_exp_arg_mul_I (cis (b.U s))
      rw [show ‖cis (b.U s)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, Complex.ofReal_one,
        one_mul] at h3
      exact h3
    have key : ∀ u : ℝ, cis (-u) = (cis u)⁻¹ := fun u => by simp [cis, ← Complex.exp_neg]
    have h2 : cpt (b.w s) = pt (Complex.exp (-(b.U s : ℂ)*I-0)) := by
      show pt (cis (-(cis (b.U s)).arg)) = _
      rw [key, harg, ← key]
      congr 1
      simp [cis]
    show value (b.inv s (pt (Complex.exp (-(b.U s : ℂ)*I-0)))) = b.η s
    rw [← h2, htip]
    rfl
  have hbd0 := hbd 0 (by rw [hz0]; exact hn) (by simp)
  have hc : ContinuousOn ψ (insert (0:ℂ) rightHP) := by
    rintro w (rfl | hw)
    · exact hbd0.1
    · exact ((hd w hw).differentiableAt (hopen.mem_nhds hw)).continuousAt.continuousWithinAt
  have hηt : b.η s ∈ b.trace s := mem_insert_of_mem _ ⟨s, le_refl s, rfl⟩
  have hne0 : ∀ w ∈ rightHP, ψ w ≠ ψ 0 := by
    intro w hw hww
    have h1 := congrArg Complex.exp hww
    rw [(hin w hw).1, hbd0.2, hz0] at h1
    have h2 : pt (diskLogPt b s w) ∈ unboundedComp (b.trace s) := (hin w hw).2.1
    rw [h1] at h2
    exact unboundedComp_subset _ h2 ⟨_, hηt, rfl⟩
  have hi : InjOn ψ (insert (0:ℂ) rightHP) := by
    have h0 : (0:ℂ) ∉ rightHP := by
      show ¬ 0 < (0:ℂ).re
      simp
    refine (injOn_insert h0).2 ⟨hinj, ?_⟩
    rintro ⟨w, hw, hww⟩
    exact hne0 w hw hww
  have hd0 : ∀ w : ℂ, 0 < w.re → deriv ψ w ≠ 0 := by
    intro w hw
    rw [(hin w hw).2.2]
    exact Complex.exp_ne_zero _
  have hQs : DifferentiableOn ℂ (qLog b s) (b.exterior s) ∧
      Tendsto (qLog b s) (cocompact ℂ) (𝓝 0) ∧
      ∀ z ∈ b.exterior s, Complex.exp (qLog b s z) = z * b.jCoord s z / Real.exp s :=
    extLog_Q_spec hf
  have hLs : DifferentiableOn ℂ (lLog b s) (b.exterior s) ∧
      Tendsto (lLog b s) (cocompact ℂ) (𝓝 0) ∧
      ∀ z ∈ b.exterior s,
        Complex.exp (lLog b s z) = -z ^ 2 * deriv (b.jCoord s) z / Real.exp s :=
    extLog_L_spec hf
  have hzcont : ContinuousOn (diskLogPt b s) rightHP := by
    have h1 : ContinuousOn (fun w => Complex.exp (ψ w)) rightHP :=
      Complex.continuous_exp.comp_continuousOn hd.continuousOn
    exact h1.congr fun w hw => ((hin w hw).1).symm
  have hmaps : MapsTo (diskLogPt b s) rightHP (b.exterior s) := fun w hw => (hin w hw).2.1
  have hαc : ContinuousOn (alpha b s) rightHP :=
    Complex.continuous_im.comp_continuousOn
      ((hQs.1.continuousOn.comp hzcont hmaps).sub (hLs.1.continuousOn.comp hzcont hmaps))
  have hLift : Lift rightHP ψ (alpha b s) := by
    refine ⟨hαc, fun z hz => ⟨hd0 z hz, ?_⟩⟩
    rw [(hin z hz).2.2, Complex.norm_exp]
    show _ = (Real.exp _ : ℂ) * Complex.exp ((alpha b s z : ℂ) * I)
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    exact (Complex.re_add_im _).symm
  exact ⟨ψ, hψ, hc, hi, hd0, hLift, hfre, hfd, hfα⟩

end Items
end IGBlueprint.Lib.N27_1.Q025
