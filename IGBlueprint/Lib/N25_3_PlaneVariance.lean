import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3_PlaneRange
import IGBlueprint.Lib.N22_1PlanePredictorPin

/-! 25.3: the limiting variance of the approximating tests. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem PlaneVariance {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → Fld ⊤} (hf : IsNormalizedWPGFF f P) {O : Window} (ho : (points O).Nonempty) {X : Lp ℝ 2 P}
    (hx : X ∈ gaussSpace (pairProc f) (memLp_pair hf.1))
    (horth : ∀ u ∈ germSpan hf.1 (points O), ⟪u, X⟫ = (0 : ℝ)) {A : Window} (ha : ZBAdmissible A)
    (hc : (Set.univ : Set ℂ) ⊆ points A ∪ points O) {ξ : ℕ → TestC0}
    (ht : Tendsto (fun n => (memLp_pair hf.1 (ξ n)).toLp (pairProc f (ξ n))) atTop (𝓝 X))
    {θ : PlaneTest} (hs : tsupport θ ⊆ points O) (t : ℝ) :
    Tendsto (fun n => greenCov (points A) (t • (ξ n).1 + θ) (t • (ξ n).1 + θ))
      atTop (𝓝 (t ^ 2 * ‖X‖ ^ 2 + greenCov (points A) θ θ)) := by
  obtain ⟨w, hw, ho'⟩ := PlaneRange hf ho hx horth ha hc
  by_cases hne : (points A).Nonempty
  swap
  · have hX : X = 0 := by rw [← hw, eq_zero_of_empty_window hne w, map_zero]
    have hg : ∀ φ : PlaneTest, greenCov (points A) φ φ = 0 := fun φ => by
      rw [plane_ambient_cov_eq_inner ha, eq_zero_of_empty_window hne (ambientVector A φ),
        inner_zero_left]
    have e : (fun n => greenCov (points A) (t • (ξ n).1 + θ) (t • (ξ n).1 + θ)) =
        fun _ => (0 : ℝ) := funext fun n => hg (t • (ξ n).1 + θ)
    have e2 : t ^ 2 * ‖X‖ ^ 2 + greenCov (points A) θ θ = 0 := by
      rw [hg, hX, norm_zero]; ring
    rw [e, e2]
    exact tendsto_const_nhds
  set J := (cmIso hf.1 A).toContinuousLinearMap with hJ
  have hadj : ∀ φ : TestC0, J.adjoint ((memLp_pair hf.1 φ).toLp (pairProc f φ)) =
      ambientVector A φ.1 := fun φ => plane_pair_adjoint hf.1 ha hne φ
  have hJX : J.adjoint X = w := by
    refine ext_inner_right ℝ fun z => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ← hw]
    exact (cmIso hf.1 A).inner_map_map w z
  have hconv : Tendsto (fun n => ambientVector A (ξ n).1) atTop (𝓝 w) := by
    have h1 := (J.adjoint.continuous.tendsto X).comp ht
    rw [hJX] at h1
    exact h1.congr fun n => hadj (ξ n)
  have hlin : ∀ n, ambientVector A (t • (ξ n).1 + θ) =
      t • ambientVector A (ξ n).1 + ambientVector A θ := by
    intro n
    change plane_ambientVectorLin ha hne (t • (ξ n).1 + θ) = _
    rw [map_add, map_smul]
    rfl
  have hlim : Tendsto (fun n => t • ambientVector A (ξ n).1 + ambientVector A θ) atTop
      (𝓝 (t • w + ambientVector A θ)) := (hconv.const_smul t).add_const _
  have hval : ⟪t • w + ambientVector A θ, t • w + ambientVector A θ⟫ =
      t ^ 2 * ‖X‖ ^ 2 + greenCov (points A) θ θ := by
    have h1 : ⟪t • w, ambientVector A θ⟫ = (0 : ℝ) := by
      have e := real_inner_smul_left w (ambientVector A θ) t
      refine e.trans ?_
      rw [real_inner_comm, ho' θ hs, mul_zero]
    rw [real_inner_self_eq_norm_sq, norm_add_sq_real, h1, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, ← hw, (cmIso hf.1 A).norm_map, plane_ambient_cov_eq_inner ha,
      real_inner_self_eq_norm_sq]
    ring
  rw [← hval]
  refine (hlim.inner hlim).congr fun n => ?_
  have h := plane_ambient_cov_eq_inner ha (t • (ξ n).1 + θ) (t • (ξ n).1 + θ)
  rw [hlin] at h
  exact h.symm

end IGBlueprint.Lib.N25_3
