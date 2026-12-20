import IGBlueprint.Lib.N21_2PlaneResidual
import IGBlueprint.Lib.N21_1DiskMeanSew

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3

/-- The plane continuous angle lift and the normalized original radial
word differ by one fixed integer turn throughout the continuation. -/
theorem lifted_atCut_harmonic_turn (p : Seed) (hp : p.good) (e : PlaneRay) (s : ℝ) :
    ∃ k : ℤ,e.U s-fracTurn (e.U s)=2*π*(k:ℝ) ∧ ∀ (T : ℝ≥0) (z : ℂ),(e.lifted p.ρ (s+T)).harmonic p.q p.C z=
      ((e.inward s).atCut (e.initial p.ρ s) T).harmonic p.q p.C z+(k:ℝ)*p.r := by
  have hc := N21_3.cis_fracTurn' (e.U s)
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hc
  have h := congrArg Complex.im hn
  norm_num [Complex.mul_re,Complex.mul_im] at h
  have he : fracTurn (e.U s)=e.U s+2*π*n := by linarith
  refine ⟨-n,by push_cast;linarith,fun T z=>?_⟩
  let r := e.inward s
  have hw : -e.U (s+T)=r.W T+2*π*n := by
    change -e.U (s+T)=-fracTurn (e.U s)-(e.U (s+T)-e.U s)+2*π*n
    rw [he];ring
  have hv : -e.V (s+T)=r.V 0 T+2*π*n := by
    change -(e.U (s+T)+e.X (s+T))=r.W T-e.X (s+T)+2*π*n
    linarith [hw]
  have hword : r.atCut (e.initial p.ρ s) T=CircleWord.reciprocal (r.W T) (r.V 0 T) p.ρ := by
    unfold PlaneRay.initial
    rw [reciprocal_eq,atCut_sw,← reciprocal_eq]
  rw [hword]
  unfold PlaneRay.lifted
  rw [hw,hv,reciprocal_harmonic_turn p hp]
  push_cast
  ring

/-- The physical exterior mean over a continuation agrees pointwise
with the original radial survivor mean and its original correction,
up to the single fixed lift determined at the initial cut. -/
theorem plane_survivor_mean_transport_turn (p : Seed) (hp : p.good) {e : PlaneRay} (he : e.generated) (s : ℝ) :
    ∃ k : ℤ,e.U s-fracTurn (e.U s)=2*π*(k:ℝ) ∧ ∀ (T : ℝ≥0) {z : ℂ},z∈e.exterior (s+T) →
      e.extMean p (s+T) z=(e.inward s).survivorMean (e.initial p.ρ s) p.q p.b p.C T (e.jCoord s z)+
        e.chartTerm p s z+(k:ℝ)*p.r := by
  obtain ⟨k,hturn,hk⟩ := lifted_atCut_harmonic_turn p hp e s
  refine ⟨k,hturn,fun T z hz=>?_⟩
  let r := e.inward s
  let a := e.initial p.ρ s
  let v := e.jCoord (s+T) z
  have hs := ((he s).2.2.2 s le_rfl).2.1.1
  have ht := ((he (s+T)).2.2.2 (s+T) le_rfl).2.1.1
  have hstep := ((he (s+T)).2.2.2 s (by linarith [T.2])).2.2.2 T le_rfl
  have hv := jCoord_mem ht hz
  have hW := RadSew.contW (inward_continuous_W he s) T
  have hv' := (RadGen.bijOn_radialInv hW).mapsTo hv.1
  have hv0 : r.inv T v∈(puncDisc:Set ℂ) := ⟨(recipChart_radialMap hstep hv').1,radialInv_ne_zero hW hv.1 hv.2⟩
  have hz' := plane_exterior_antitone e (show s ≤ s+T by linarith [T.2]) hz
  have hchart := hstep.2.2 v (subset_closure hv.1)
  rw [chart_spec ht hv,chart_spec hs hv0,chart_jCoord ht hz] at hchart
  have hcz : chart (e.inv s) (r.inv T v)=z := pt_injective hchart.symm
  have hj : r.inv T v=e.jCoord s z := by rw [← hcz,jCoord_chart hs hv0]
  have hterm := chartTerm_inverse_step he p s T hv
  dsimp only at hterm
  change e.chartTerm p (s+T) (chart (e.inv (s+T)) v)=e.chartTerm p s (chart (e.inv s) (r.inv T v))-_ at hterm
  rw [chart_jCoord ht hz,hcz] at hterm
  have hm := radial_rechart_mean (inward_continuous_W he s) a p.q p.b p.C T hv.1
  have hstr : a.strength p.q=p.a := reciprocal_strength p _ _
  rw [hstr,hj] at hm
  change r.survivorMean a p.q p.b p.C T (e.jCoord s z)+p.a*(logRatio D (r.inv T) (-(T:ℝ)) v).im-
    p.σ*(logDeriv D (r.inv T) (-(T:ℝ)) v).im+p.b*(logRatio D (r.inv T) (-(T:ℝ)) v).re = (r.atCut a T).harmonic p.q p.C v at hm
  unfold PlaneRay.extMean
  rw [hk T v,hterm]
  change _=r.survivorMean a p.q p.b p.C T (e.jCoord s z)+e.chartTerm p s z+(k:ℝ)*p.r
  linarith

theorem lifted_atCut_harmonic (p : Seed) (hp : p.good) (e : PlaneRay) (s : ℝ) :
    ∃ k : ℤ,∀ (T : ℝ≥0) (z : ℂ),(e.lifted p.ρ (s+T)).harmonic p.q p.C z=
      ((e.inward s).atCut (e.initial p.ρ s) T).harmonic p.q p.C z+(k:ℝ)*p.r := by
  obtain ⟨k,_,hk⟩ := lifted_atCut_harmonic_turn p hp e s
  exact ⟨k,hk⟩

theorem plane_survivor_mean_transport (p : Seed) (hp : p.good) {e : PlaneRay} (he : e.generated) (s : ℝ) :
    ∃ k : ℤ,∀ (T : ℝ≥0) {z : ℂ},z∈e.exterior (s+T) →
      e.extMean p (s+T) z=(e.inward s).survivorMean (e.initial p.ρ s) p.q p.b p.C T (e.jCoord s z)+
        e.chartTerm p s z+(k:ℝ)*p.r := by
  obtain ⟨k,_,hk⟩ := plane_survivor_mean_transport_turn p hp he s
  exact ⟨k,hk⟩

end IGBlueprint.Lib.N21_2
