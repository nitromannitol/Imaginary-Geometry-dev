import IGBlueprint.Lib.N21_2ChartTermStep
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N21_1DiskKilled

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3 N21_1Pair

/-- The physical field transported from either end of a radial step
is the same distribution on every common surviving window. -/
theorem exterior_pull_step {e : PlaneRay} (he : e.generated) (p : Seed)
    (s : ℝ) (T : ℝ≥0) (V : Window)
    (hV : points V⊆e.exterior (s+T)) (g : DiskField) :
    pullAdd V (e.jCoord (s+T)) (e.chartTerm p (s+T))
      ((e.inward s).rechart p.a p.σ p.b T g) =
    pullAdd V (e.jCoord s) (e.chartTerm p s) g := by
  let r := e.inward s
  let a (z : ℂ) := p.a*(logRatio D (r.inv T) (-(T:ℝ)) z).im-p.σ*(logDeriv D (r.inv T) (-(T:ℝ)) z).im+
    p.b*(logRatio D (r.inv T) (-(T:ℝ)) z).re
  have hU := (N20_0.continuous_of_generated he).1
  have hW : Continuous r.W := continuous_const.sub ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  have hW' : ContinuousOn (fun u : ℝ=>r.W u.toNNReal) (Icc 0 (T:ℝ)) := (hW.comp continuous_real_toNNReal).continuousOn
  have hf := ((he s).2.2.2 s le_rfl).2.1.1
  have hf' := ((he (s+T)).2.2.2 (s+T) le_rfl).2.1.1
  have hstep := ((he (s+T)).2.2.2 s (by linarith [T.2])).2.2.2 T le_rfl
  have hm : MapsTo (e.jCoord (s+T)) (points V) D := fun z hz=>(jCoord_mem hf' (hV hz)).1
  have hi : InjOn (e.jCoord (s+T)) (points V) := by
    intro x hx y hy h
    rw [← chart_jCoord hf' (hV hx),← chart_jCoord hf' (hV hy),h]
  have hd := (differentiableOn_jCoord hf').mono hV
  have hQ := ((extLog_Q_spec hf').1.continuousOn).mono hV
  have hL := ((extLog_L_spec hf').1.continuousOn).mono hV
  have hb : ContinuousOn (e.chartTerm p (s+T)) (points V) := by
    unfold PlaneRay.chartTerm
    exact ((((Complex.continuous_im.comp_continuousOn hQ).const_mul p.a).sub ((Complex.continuous_im.comp_continuousOn hL).const_mul p.σ)).add
      ((Complex.continuous_re.comp_continuousOn hQ).const_mul p.b)).add_const _ |>.sub continuousOn_const
  have hl := (logRatio_radialInv hW').1.continuousOn
  have hlogd := (radialInv_logDeriv_spec hW').1.continuousOn
  have ha : ContinuousOn a D :=
    (((Complex.continuous_im.comp_continuousOn hl).const_mul p.a).sub ((Complex.continuous_im.comp_continuousOn hlogd).const_mul p.σ)).add
      ((Complex.continuous_re.comp_continuousOn hl).const_mul p.b)
  have hpoints : points dWin=D := points_diskWin
  have hfm : MapsTo (r.inv T) D D := by
    intro z hz
    exact (recipChart_radialMap hstep ((RadGen.bijOn_radialInv hW').mapsTo hz)).1
  change pullAdd V (e.jCoord (s+T)) (e.chartTerm p (s+T)) (pullAdd dWin (r.inv T) a g)=_
  rw [N4_6FieldCompose.pullAdd_comp (U:=dWin) (V:=dWin) (W:=V)
    (hpoints.symm ▸ radialInv_differentiableOn hW') (hpoints.symm ▸ RadGen.injOn_radialInv hW')
    (by simpa only [hpoints] using hfm) (hpoints.symm ▸ ha) hd hi (hpoints.symm ▸ hm) hb]
  apply N4_6FieldRead.pullAdd_congr_on
  · intro z hz
    let w := e.jCoord (s+T) z
    have hw := jCoord_mem hf' (hV hz)
    have hwr : r.inv T w∈(puncDisc:Set ℂ) :=
      ⟨hfm hw.1,radialInv_ne_zero hW' hw.1 hw.2⟩
    have hchart : chart (e.inv s) (r.inv T w)=z := by
      have hc := hstep.2.2 w (subset_closure hw.1)
      rw [chart_spec hf hwr,chart_spec hf' hw,chart_jCoord hf' (hV hz)] at hc
      exact pt_injective hc.symm
    change r.inv T w=e.jCoord s z
    rw [← hchart,jCoord_chart hf hwr]
  · intro z hz
    have hw := jCoord_mem hf' (hV hz)
    have ht := chartTerm_inverse_step he p s T hw
    rw [chart_jCoord hf' (hV hz)] at ht
    have hwr : r.inv T (e.jCoord (s+T) z)∈(puncDisc:Set ℂ) :=
      ⟨hfm hw.1,radialInv_ne_zero hW' hw.1 hw.2⟩
    have hchart : chart (e.inv s) (r.inv T (e.jCoord (s+T) z))=z := by
      have hc := hstep.2.2 (e.jCoord (s+T) z) (subset_closure hw.1)
      rw [chart_spec hf hwr,chart_spec hf' hw,chart_jCoord hf' (hV hz)] at hc
      exact pt_injective hc.symm
    dsimp only at ht
    rw [hchart] at ht
    change a (e.jCoord (s+T) z)+e.chartTerm p (s+T) z=e.chartTerm p s z
    change e.chartTerm p (s+T) z=e.chartTerm p s z-a (e.jCoord (s+T) z) at ht
    linarith

end IGBlueprint.Lib.N21_2
