import IGBlueprint.Lib.N42_1CanonRun
import IGBlueprint.Lib.N42_1RealFresh

/-! One actual sampled ordinary strand has the integrated force path,
closed simple geometry, vertex exclusion and physical freshness all
on a single event of the turned field law. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1SampleGeometry

open N42_1RayProfile N42_1Allowed N42_1StrandGeometry N42_1RealFresh
open N42_1CanonRun InteractingSLE

/-- The actual local strand, including its positive or infinite
lifetime and the original integrated force path. -/
def FlowGood (k : ℝ) (c : SwitchState) (θ : ℝ) (a : Stage) : Prop :=
  let w := c.turn k θ
  N2_3.Regular w a ∧ 0<a.life ∧
  (∃ β : ℝ≥0→ℝ,IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
    (fun i=>a.toDrive.left w i) (fun j=>a.toDrive.right w j) β a.life) ∧
  IGBlueprint.SimpleStage a ∧
  InjOn a.η {t : ℝ≥0 | (t:ℝ≥0∞)≤a.life} ∧
  (∀ t : ℝ≥0,0<t→(t:ℝ≥0∞)≤a.life→(a.η t).im=0→∃ s,N2_8.NewRecord a s t) ∧
  (∀ t : ℝ≥0,0<t→(t:ℝ≥0∞)≤a.life→a.η t∉Complex.ofReal '' w.marks) ∧
  ∀ t : ℝ≥0,0<t→(t:ℝ≥0∞)≤a.life→∀ x : ℝ,a.η t=(x:ℂ)→
    c.chart (realPt x)∉c.past.trace

theorem ae_sample_geometry {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan}
    (hperm : b.permits k u) {c : Outward} {i : BoundaryTurn} (hi : i∈u)
    (hprofile : N42_1RayProfile.Profile c.state.toCursor) (hheight : c.heights k b u)
    (hw : c.state.w.ordered) (hready : (c.state.turn k i.θ).ready) :
    ∀ᵐ g∂(c.state.turn k i.θ).field k,
      FlowGood k c.state i.θ (sampleStage (k,c.state.turn k i.θ,g)) := by
  let w := c.state.turn k i.θ
  apply ae_sample_of_runs (show ordinary k from ⟨hk.1,hk.2.le⟩) hready (FlowGood k c.state i.θ)
  intro e X hR
  have hgeom := N42_1StrandGeometry.ae_closed_geometry hk hready
    (fun s r hr=>cum_gt_crit hk hperm hi hprofile hheight hw s hr) hR
  have hfree := ae_real_fresh hk hperm hi hprofile hheight hw hready hR
  have hSimple := N2_8.ae_simpleStage_of_inj hR (hgeom.mono fun _ h=>h.1)
  obtain ⟨-,⟨F,B,hP,hE⟩,hfg⟩ := hR
  filter_upwards [hfg,hE.2.2.2.2,hgeom,hfree,hSimple] with ω hf hp hg hfr hs
  have hreg : N2_3.Regular w (X ω) :=
    ⟨hf.1,hf.2,hp.isForcePath.w_zero,hp.isForcePath.vL_zero,hp.isForcePath.vR_zero⟩
  have hpos : 0<(X ω).life := pos_iff_ne_zero.2 fun h=>hready.2 (hp.isForcePath.threshold_of_eq_zero h)
  exact ⟨hreg,hpos,⟨fun t=>B t ω,hp⟩,hs,hg.1,hg.2.1,hg.2.2,hfr⟩

end IGBlueprint.Lib.N42_1SampleGeometry

#print axioms IGBlueprint.Lib.N42_1SampleGeometry.FlowGood
#print axioms IGBlueprint.Lib.N42_1SampleGeometry.ae_sample_geometry
