import IGBlueprint.Lib.N22_1GroundedCorrection
import IGBlueprint.Lib.N22_1CompactMeanPredictor
import IGBlueprint.Lib.N22_1LocalMeanPredictor

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2CompletedMultiplier

/-- The correction between the two bank means has the common collar
prediction limit even for tests crossing the removed trace. The
compactly supported representative is identically zero near it. -/
theorem grounded_correction_predictor_limit {e : PlaneRay} {U O : Window} (p : Seed) (s : ℝ)
    (hU : ZBAdmissible U) (hOU : insideCompactly O U)
    (hK : IsClosed (e.trace s)) (hKO : e.trace s⊆points O)
    {m ψ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hψ : plateau (e.trace s) U ψ 1)
    (V : Window) (hV : points V=points U\e.trace s) (hVne : (points V).Nonempty)
    {B N : Set ℂ} (hN : IsOpen N) (hBN : B⊆points O∩N)
    (hH : Harmonic N (fun z=>(1-ψ z)*(m z-e.mean p s z)))
    (φ : Test U) (hφ : tsupport φ⊆points O)
    (χ : ℕ→Test U) (hχO : ∀ n,tsupport (χ n)⊆points O)
    {w : gradClosure V (zeroSpace V)} (hw : w∈supportedEnergy V B)
    (hχ : Tendsto (fun n=>ambientVector V (χ n)) atTop (𝓝 (ambientVector V φ-w))) :
    Tendsto (fun n=>against (fun z=>(1-ψ z)*(m z-e.mean p s z)) (χ n)) atTop
      (𝓝 (against (fun z=>(1-ψ z)*(m z-e.mean p s z)) φ)) := by
  let d (z : ℂ) := (1-ψ z)*(m z-e.mean p s z)
  obtain ⟨f,hf,hfd⟩ := exists_smooth_cutoff hOU.1 hOU.2
    (g:=d) (grounded_correction_smooth p s hm hb hψ)
  have hVU : V≤U := by change points V⊆points U;rw [hV];exact sdiff_subset
  have hfV : f∈zeroSpace V := by
    refine ⟨hf.1,hf.2.1,?_⟩
    change tsupport f⊆points V
    rw [hV]
    intro x hx
    refine ⟨hf.2.2 hx,?_⟩
    intro hxK
    obtain ⟨A,hA,hKA,hOne⟩ := hψ.2.2.2
    have hh : f=ᶠ[𝓝 x] 0 := by
      filter_upwards [(hA.inter O.isOpen).mem_nhds ⟨hKA hxK,hKO hxK⟩] with y hy
      rw [hfd y hy.2]
      simp [d,hOne hy.1]
    exact (notMem_tsupport_iff_eventuallyEq.2 hh) hx
  have hHf : Harmonic (points O∩N) f := by
    intro z hz
    have hNear : ∀ᶠ y in 𝓝 z,y∈points O := O.isOpen.mem_nhds hz.1
    have he : f=ᶠ[𝓝 z] d := hNear.mono fun y hy=>hfd y hy
    exact (InnerProductSpace.harmonicAt_congr_nhds he).2 (hH z hz.2)
  exact compact_mean_predictor_limit hU hVU hVne hfV hfd (O.isOpen.inter hN) hHf hBN φ hφ χ hχO hw hχ

end IGBlueprint.Lib.N22_1
