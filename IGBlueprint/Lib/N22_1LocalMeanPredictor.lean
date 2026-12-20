import IGBlueprint.Lib.N22_1HarmonicPredictor
import IGBlueprint.Lib.N22_1AmbientLaplacian
import IGBlueprint.Lib.N22_1CutCore

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyDistribution N30_2CompletedMultiplier

/-- A locally smooth function on `W` agrees on `V` with a function in `C_c^∞(W)`. -/
theorem exists_smooth_cutoff {V W : Window} (hVc : IsCompact (closure (points V)))
    (hVW : closure (points V) ⊆ points W) {g : ℂ → ℝ} (hg : ∀ x∈points W, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g x) :
    ∃ f : ℂ → ℝ, f ∈ QuantumZipper.zeroSpace (points W) ∧ ∀ z ∈ points V, f z = g z := by
  obtain ⟨O, hO, hVO, hOW, hOc⟩ :=
    exists_open_between_and_isCompact_closure hVc W.isOpen hVW
  obtain ⟨χ, hχ, -, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) hO isClosed_closure hVO
  have hcs : HasCompactSupport χ := by
    rw [HasCompactSupport, tsupport, hχs]
    exact hOc
  refine ⟨fun z => χ z * g z, ⟨?_, hcs.mul_right, ?_⟩, fun z hz => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ points W
    · exact hχ.contDiffAt.mul (hg x hx)
    · have hxO : x ∉ closure O := fun h => hx (hOW h)
      have hev : (fun z => χ z * g z) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxO] with z hz
        have hz0 : χ z = 0 := by
          by_contra h
          have hzO : z ∈ O := hχs ▸ Function.mem_support.2 h
          exact hz (subset_closure hzO)
        rw [hz0, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · refine (tsupport_mul_subset_left (f := χ) (g := g)).trans ?_
    rw [tsupport, hχs]
    exact hOW
  · have h1 : χ z = 1 := (hχ1 z).1 (subset_closure hz)
    simp only [h1, one_mul]

/-- A proper harmonic mean has the same predictor limit as its test
value whenever the residual energy stays inside the open harmonic region. -/
theorem local_harmonic_predictor_limit {U O : Window} (hU : ZBAdmissible U)
    (hUne : (points U).Nonempty) (hOU : insideCompactly O U)
    {m : ℂ→ℝ} (hm : ∀ x∈points U,ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m x)
    {N B : Set ℂ} (hN : IsOpen N) (hH : Harmonic N m)
    (hBO : B⊆points O∩N)
    (φ : Test U) (hφ : tsupport φ⊆points O)
    (χ : ℕ→Test U) (hχO : ∀ n,tsupport (χ n)⊆points O)
    {w : gradClosure U (zeroSpace U)} (hw : w∈supportedEnergy U B)
    (hχ : Tendsto (fun n=>ambientVector U (χ n)) atTop (𝓝 (ambientVector U φ-w))) :
    Tendsto (fun n=>against m (χ n)) atTop (𝓝 (against m φ)) := by
  obtain ⟨f,hf,hfm⟩ := exists_smooth_cutoff hOU.1 hOU.2 hm
  let F : zsSub U := ⟨f,hf⟩
  let S := cmTestOn F
  have hS : (S:ℂ→ℝ)=negLap f := by
    funext z
    rw [cmTestOn_apply,cmTest_apply,N2_2Integrand.negLap_eq (F.2.1.of_le (by simp))]
    rfl
  have hSzero : Disjoint (tsupport S) B := by
    apply Set.disjoint_left.2
    intro z hz hzb
    obtain ⟨y,hy,hys⟩ := mem_closure_iff_nhds.1 hz _ ((O.isOpen.inter hN).mem_nhds (hBO hzb))
    apply hys
    have hNear : ∀ᶠ v in 𝓝 y,v∈points O := O.isOpen.mem_nhds hy.1
    have he : f=ᶠ[𝓝 y] m := hNear.mono (fun v hv=>hfm v hv)
    have hH := (InnerProductSpace.harmonicAt_congr_nhds he).2 (hH y hy.2)
    rw [show S y=negLap f y from congrFun hS y,negLap_eq_at hH.1,hH.2.eq_of_nhds]
    simp
  have hG := grounded_predictor_limit hU (le_rfl : U≤U) hUne S φ hSzero χ hw hχ
  have he (ψ : Test U) (hψ : tsupport ψ⊆points O) : greenCov (points U) S ψ=against m ψ := by
    rw [hS,show f=F.1 from rfl,ambient_green_laplacian hU le_rfl F ψ]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by
      change f z*ψ z=m z*ψ z
      by_cases hz : z∈points O
      · rw [hfm z hz]
      · rw [image_eq_zero_of_notMem_tsupport (fun h=>hz (hψ h)),mul_zero,mul_zero]
  rw [he φ hφ] at hG
  exact hG.congr' (Eventually.of_forall fun n=>he (χ n) (hχO n))

end IGBlueprint.Lib.N22_1
