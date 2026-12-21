import IGBlueprint.Lib.N22_1GroundCutoff
import IGBlueprint.Lib.N22_1GroundedPredictor
import IGBlueprint.Lib.N22_1AmbientLaplacian
import IGBlueprint.Lib.N22_1CutCore
import IGBlueprint.Lib.N25_2TestIntegrable

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 N30_2EnergyDistribution N30_2CompletedMultiplier

/-- For the outer comparison of proper fields, both the compact
prescribed-mean change and its Green source are orthogonal to the
residual in the untouched outer region. Use a second cutoff vanishing
on every tested window, so the mean change is smooth even at the trace. -/
theorem proper_outer_mean_predictor {e : PlaneRay} {U V O : Window}
    (p : Seed) (s : ℝ) (hU : ZBAdmissible U)
    (hVU : V≤U) (hV : points V=points U\e.trace s) (hVne : (points V).Nonempty)
    (hOV : O≤V) (hK : IsClosed (e.trace s)) (hKU : e.trace s⊆points U)
    {m ψ θ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hψ : plateau (e.trace s) U ψ 1) (hθ : plateau (e.trace s) U θ 1)
    (hθO : Disjoint (tsupport θ) (points O))
    {B : Set ℂ} (hψB : Disjoint (tsupport ψ) B) (hθB : Disjoint (tsupport θ) B)
    (S : Test U) (hS : Disjoint (tsupport S) B)
    (hSource : (S:ℂ→ℝ)=e.sourceTerm p s m ψ)
    {M : Fld U} (hM : e.grounded p m s M)
    (φ : Test U) (hφ : tsupport φ⊆points O) (χ : ℕ→Test U)
    (hχO : ∀ n,tsupport (χ n)⊆points O)
    {w : gradClosure V (zeroSpace V)} (hw : w∈supportedEnergy V B)
    (hLim : Tendsto (fun n=>ambientVector V (χ n)) atTop (𝓝 (ambientVector V φ-w))) :
    Tendsto (fun n=>M (χ n)-against m (χ n)) atTop (𝓝 (M φ-against m φ)) := by
  let f (z : ℂ) := (ψ z-θ z)*(e.mean p s z-m z)
  have hf : f∈zeroSpace V := by
    change f∈zeroSpace (points V)
    rw [hV]
    exact plateau_difference_test p s hm hb hK hKU hψ hθ
  let F : zsSub V := ⟨f,hf⟩
  let T := testIncl V U (cmTestOn F)
  have hT : (T:ℂ→ℝ)=negLap f := by
    funext z
    rw [coe_testIncl hVU,cmTestOn_apply,cmTest_apply,N2_2Integrand.negLap_eq (hf.1.of_le (by simp))]
    rfl
  have hfB : Disjoint (tsupport f) B := by
    apply (hψB.union_left hθB).mono_left
    exact tsupport_mul_subset_left.trans (tsupport_sub _ _)
  have hTB : Disjoint (tsupport T) B := by
    apply Set.disjoint_left.2
    intro z hz hzB
    have hz' : z∉tsupport f := fun h=>Set.disjoint_left.1 hfB h hzB
    have he : (T:ℂ→ℝ)=ᶠ[𝓝 z] 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hz'] with y hy
      rw [hT]
      have he : f=ᶠ[𝓝 y] (fun _=>0) := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hy] with v hv
        exact image_eq_zero_of_notMem_tsupport hv
      have hH : InnerProductSpace.HarmonicAt f y := (InnerProductSpace.harmonicAt_congr_nhds he).2 (InnerProductSpace.harmonicAt_const 0)
      rw [negLap_eq_at (hf.1.contDiffAt.of_le (by simp)),hH.2.eq_of_nhds]
      simp
    exact (notMem_tsupport_iff_eventuallyEq.2 he) hz
  have hTlim := grounded_predictor_limit hU hVU hVne T φ hTB χ hw hLim
  have hSlim := grounded_predictor_limit hU hVU hVne S φ hS χ hw hLim
  have he (ξ : Test U) (hξ : tsupport ξ⊆points O) :
      M ξ-against m ξ=greenCov (points V) T ξ+greenCov (points V) S ξ := by
    have hξV := hξ.trans hOV
    have hξK : tsupport ξ⊆points U\e.trace s := hV ▸ hξV
    rw [hM.2 ψ hψ ξ hξK,←hSource,←hV,hT,show f=F.1 from rfl,
      ambient_green_laplacian hU hVU F ξ]
    have hm' : Integrable (fun z=>m z*ξ z) :=
      integrable_mul_test (continuousOn_of_harmonic hm) ξ
    have hf' : Integrable (fun z=>f z*ξ z) := (hf.1.continuous.mul ξ.continuous).integrable_of_hasCompactSupport ξ.hasCompactSupport.mul_left
    have hEq : (fun z=>(m z+ψ z*(e.mean p s z-m z))*ξ z)=
        (fun z=>m z*ξ z+f z*ξ z) := by
      funext z
      by_cases hz : z∈tsupport ξ
      · have hzθ : θ z=0 := image_eq_zero_of_notMem_tsupport
          (fun ht=>Set.disjoint_left.1 hθO ht (hξ hz))
        simp [f,hzθ]
        ring
      · rw [image_eq_zero_of_notMem_tsupport hz]
        ring
    unfold against
    rw [show (fun z=>(m+ψ*(e.mean p s-m)) z*ξ z)=_ from hEq,integral_add hm' hf']
    ring
  have h := hTlim.add hSlim
  rw [←he φ hφ] at h
  exact h.congr fun n=>(he (χ n) (hχO n)).symm

end IGBlueprint.Lib.N22_1
