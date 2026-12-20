import IGBlueprint.Lib.N21_3ModeRad
import IGBlueprint.Lib.N21_1DiskSewResidual
import IGBlueprint.Lib.N21_1DiskWindowSew
import IGBlueprint.Lib.N2_2PTest
import LQGMetric.Field.HarmLocA
import LQGMetric.Field.MarkovWeyl3

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory InnerProductSpace Laplacian
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RadSew QuantumZipper LQGMetric MarkovZB MarkovHarm

/-- The frozen cut Poisson factor is harmonic on the whole residual,
with zero harmonic function on each sealed component. -/
theorem radial_poisson_harmonic_residual {r : Radial} (hc : Continuous r.W) (hv : r.valid)
    {t : ℝ≥0} (ht : (t:ℝ≥0∞)<r.life) : Harmonic (r.residual t) (r.poisson t) := by
  have hW := contW hc t
  have hU := RadGen.isOpen_radialDomain hW
  have hg := (radialMap_conformal hW).1
  have hP := (radial_residual_open hv ht).2.1
  intro z hz
  by_cases h : z∈r.dom t
  · let f (w : ℂ) := radQ (r.g t w*cis (-r.W t))
    have hfd : DifferentiableOn ℂ f (r.dom t) := by
      intro w hw
      have hn : ‖r.g t w*cis (-r.W t)‖<1 := by
        rw [norm_mul,norm_cis,mul_one]
        exact mem_ball_zero_iff.1 (radialMap_mem hw)
      exact (IGBlueprint.Lib.N21_3.differentiableAt_radQ hn).comp_differentiableWithinAt w ((hg w hw).mul_const _)
    refine (harmonicAt_congr_nhds ?_).2 ((hfd.analyticOnNhd hU z h).harmonicAt_re)
    filter_upwards [hU.mem_nhds h] with w hw
    exact if_pos hw
  · refine (harmonicAt_congr_nhds ?_).2 (harmonicAt_const (0:ℝ))
    filter_upwards [hP.mem_nhds ⟨hz,h⟩] with w hw
    exact if_neg hw.2

/-- The frozen Dirichlet test on the disk is represented by the actual
normalized negative Laplacian. Its support stays inside that of the
original test. -/
theorem disk_dirTest_spec (φ : DiskTest) :
    (∀ z,dirTest φ z=negLap φ z) ∧ tsupport (dirTest φ)⊆tsupport φ := by
  have hφ : (φ:ℂ → ℝ)∈zeroSpace (dWin:Set ℂ) := ⟨φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset⟩
  let ψ := cmTestOn (⟨φ,hφ⟩ : zsSub dWin)
  have hψ (z : ℂ) : ψ z=negLap φ z := by
    rw [IGBlueprint.Lib.N2_2Integrand.negLap_eq (φ.contDiff.of_le (by simp))]
    rfl
  have hspec : ∀ z,dirTest φ z=negLap φ z := Classical.epsilon_spec (p := fun ψ : DiskTest => ∀ z,ψ z=negLap φ z) ⟨ψ,hψ⟩
  have he : dirTest φ=ψ := TestFunction.ext fun z => (hspec z).trans (hψ z).symm
  exact ⟨hspec,by rw [he];exact tsupport_cmTest_subset hφ⟩

/-- A compactly supported test inside the residual has zero pairing
of its negative Laplacian with the Poisson kernel at that time. -/
theorem radial_poisson_dirTest_zero {r : Radial} (hc : Continuous r.W) (hv : r.valid)
    {t : ℝ≥0} (ht : (t:ℝ≥0∞)<r.life) (φ : DiskTest) (hφ : tsupport φ⊆r.residual t) :
    against (r.poisson t) (dirTest φ)=0 := by
  have hφ' : (φ:ℂ → ℝ)∈zeroSpace (r.residual t) := ⟨φ.contDiff,φ.hasCompactSupport,hφ⟩
  have h := HarmLoc.integral_mul_cmTest_of_harmonic (radial_residual_open hv ht).1
    (radial_poisson_harmonic_residual hc hv ht) (zsTest hφ') hφ
  unfold against
  simp_rw [(disk_dirTest_spec φ).1,IGBlueprint.Lib.N2_2Integrand.negLap_eq (φ.contDiff.of_le (by simp))]
  exact h

/-- Support in a later residual ensures the weak harmonicity pairing
vanishes at every earlier time as well. -/
theorem radial_poisson_dirTest_zero_before {r : Radial} (hc : Continuous r.W) (hv : r.valid)
    {s t : ℝ≥0} (hst : s≤t) (ht : (t:ℝ≥0∞)<r.life) (φ : DiskTest) (hφ : tsupport φ⊆r.residual t) :
    against (r.poisson s) (dirTest φ)=0 := by
  have hs : (s:ℝ≥0∞)<r.life := (ENNReal.coe_le_coe.2 hst).trans_lt ht
  have hsub : r.residual t⊆r.residual s := fun _ hz => ⟨hz.1,fun h => hz.2 (image_mono (Icc_subset_Icc_right hst) h)⟩
  exact radial_poisson_dirTest_zero hc hv hs φ (hφ.trans hsub)

/-- Tests on a previously sealed component have zero future stochastic
integrand, pathwise and at every later time. -/
theorem radial_poisson_sealed_zero {r : Radial} {s t : ℝ≥0} (hst : s≤t)
    (φ : DiskTest) (hφ : tsupport φ⊆r.residual s\r.dom s) :
    against (r.poisson t) φ=0 := by
  unfold against
  apply integral_eq_zero_of_ae
  exact ae_of_all _ fun z => by
    change r.poisson t z*φ z=0
    by_cases hz : z∈tsupport φ
    · have he : t=s+(t-s) := (add_tsub_cancel_of_le hst).symm
      rw [he,radial_poisson_sew_zero (hφ hz).2,zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]

/-- Weyl's lemma on every residual disk subdomain, stated in the
frozen ambient HarmonicDist interface. -/
theorem disk_harmonicDist_of_weak {M : DiskField} {O : Set ℂ} (hO : IsOpen O) (hOD : O⊆D)
    (hM : ∀ φ : DiskTest,tsupport φ⊆O → M (dirTest φ)=0) : HarmonicDist M O := by
  let U : Window := ⟨O,hO⟩
  have hU : U≤dWin := by change O⊆points dWin;rw [points_diskWin];exact hOD
  let inc : Test U →L[ℝ] DiskTest := TestFunction.monoCLM ℝ
  have hinc (φ : Test U) : (inc φ : ℂ → ℝ)=φ := by
    unfold inc
    rw [TestFunction.monoCLM_apply,if_pos ⟨le_rfl,hU⟩]
  let T : Fld U := M.comp inc
  have hWeak (f : zsSub U) : T (cmTestOn f)=0 := by
    let fU : Test U := ⟨f.1,f.2.1,f.2.2.1,f.2.2.2⟩
    let φ : DiskTest := inc fU
    have hφ : tsupport φ⊆O := by change tsupport (inc fU)⊆O;rw [hinc];exact fU.tsupport_subset
    have he : inc (cmTestOn f)=dirTest φ := by
      apply TestFunction.ext
      intro z
      rw [show inc (cmTestOn f) z=cmTestOn f z from congrFun (hinc _) z,(disk_dirTest_spec φ).1,
        IGBlueprint.Lib.N2_2Integrand.negLap_eq (φ.contDiff.of_le (by simp))]
      change -(2*Real.pi)⁻¹*Δ f.1 z=-(2*Real.pi)⁻¹*Δ (⇑(inc fU)) z
      rw [hinc]
      rfl
    change M (inc (cmTestOn f))=0
    rw [he]
    exact hM φ hφ
  obtain ⟨g,hg,hrep⟩ := MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero T hWeak
  refine ⟨g,hg,fun φ hφ => ?_⟩
  let φU : Test U := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
  have he : inc φU=φ := TestFunction.ext fun z => congrFun (hinc φU) z
  have hh := hrep φU
  change M (inc φU)=∫ z,g z*φ z at hh
  rwa [he] at hh

end IGBlueprint.Lib.N21_1Pair
