import IGBlueprint.Lib.N24_3ActualLossClock
import IGBlueprint.Lib.N24_3PocketLoss

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3 N20_0 SphereTopology

/-- All source reciprocal positions of a point lost at a genuine
capacity approach the circle when the time approaches that loss
from the left. -/
theorem actual_loss_reciprocal_positions {e : PlaneRay} {T : ℝ}
    (he : e.geometricTo T) {w : ℂ} (hw : w≠0) (hout : w∉e.exterior T)
    {s : ℕ→ℝ} (hs : ∀ n,s n< e.loss w) (hlim : Tendsto s atTop (𝓝 (e.loss w)))
    {z : ℕ→ℂ} (hz : ∀ n,z n∈(puncDisc:Set ℂ))
    (hchart : ∀ n,chart (e.inv (s n)) (z n)=w) :
    Tendsto (fun n=>‖z n‖) atTop (𝓝 1) := by
  have hL := (actual_loss_interval he hw hout).1
  have hrec (n : ℕ) := ((he.2.2.2 (s n) ((hs n).le.trans hL)).2.1).1
  have hrec₀ := ((he.2.2.2 (e.loss w) hL).2.1).1
  have hK := compact_trace_of_continuous_prefix he.1 he.2.2.1 hL
  have hH := trace_HConv_of_continuous_cut he.2.2.1 hL (fun n=>(hs n).le.trans hL) hlim
  have hF := tendstoLocallyUniformlyOn_recipChart hrec hrec₀
    (fun n=>zero_mem_trace e (s n)) (zero_mem_trace e (e.loss w)) hK hH
  have hvalue (n : ℕ) : recipChart (e.inv (s n)) (z n)=w⁻¹ := by
    rw [recipChart_eq (hrec n) (hz n),hchart n]
  have hout' : w⁻¹∉recipChart (e.inv (e.loss w)) '' D := by
    rw [show (D:Set ℂ)=ball 0 1 from rfl,image_recipChart hrec₀ (zero_mem_trace e (e.loss w))]
    intro hh
    change invert (pt w⁻¹)∈unboundedComp (e.trace (e.loss w)) at hh
    rw [invert_pt_of_ne (inv_ne_zero hw),inv_inv] at hh
    exact absent_at_actual_loss he hw hout hh
  exact reciprocal_coordinates_approach_circle hF
    (differentiableOn_recipChart hrec₀ (zero_mem_trace e (e.loss w))).continuousOn
    (fun n=>(hz n).1) (by simp_rw [hvalue];exact tendsto_const_nhds) hout'

/-- The actual corrected exterior mean difference vanishes at the
left approach to any physical point's corresponding loss clocks. -/
theorem actual_loss_mean_difference {e y : PlaneRay} {T : ℝ} {σ : ℝ≃oℝ}
    (he : e.geometricTo T) (hy : y.geometricTo (σ T))
    (hec : e∈planeCont) (hyc : y∈planeCont)
    {c : InteriorChart} (hc : c.good) (W : ℂ≃ₜℂ) (hW0 : W 0=0)
    {O : Set ℂ} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOconn : IsPreconnected (pt '' O)ᶜ) (hOU : O⊆points c.U) (hWF : EqOn W c.f O)
    (hKO : ∀ s≤T,e.trace s⊆O) (htrace : ∀ s≤T,W '' e.trace s=y.trace (σ s))
    {A C : ℝ→ℂ→ℂ} (hAC : PhysicalChartHistory e y T σ W c O A C)
    (hMarks : ∀ s≤T,(y.U (σ s),y.X (σ s))=
      imageMark (fun x=>x+closedArgument
        (relativeArgument e y s (σ s) W (totalChartArgument c) (A s)) (cis x)) (e.U s) (e.X s))
    {k : ℝ} (hk : 0< k) {w : ℂ} (hw : w≠0) (hwO : w∈O) (hout : w∉e.exterior T) :
    Tendsto (fun v=>y.extMean (Seed.flow k 0 0) v (W w)-
      e.extMean (Seed.flow k 0 0) (σ.symm v) w+chi k*c.a (W w))
      (𝓝[<] (y.loss (W w))) (𝓝 0) := by
  let p := Seed.flow k 0 0
  obtain ⟨hClock,hyout⟩ := actual_loss_clock he hy W hW0 htrace hw hout
  obtain ⟨hL,hbefore,-⟩ := actual_loss_interval he hw hout
  have hWw : W w≠0 := fun h=>hw (W.injective (h.trans hW0.symm))
  have hwV : W w∈points c.V := by rw [hWF hwO];exact (chart_bijections hc).1.2.mapsTo (hOU hwO)
  rw [Filter.tendsto_iff_seq_tendsto]
  intro v hv
  have hvlim := (tendsto_nhdsWithin_iff.1 hv).1
  have hvlt := (tendsto_nhdsWithin_iff.1 hv).2
  obtain ⟨N,hN⟩ := eventually_atTop.1 hvlt
  let s (n : ℕ) := σ.symm (v (n+N))
  have hs (n : ℕ) : s n< e.loss w := by
    change σ.symm (v (n+N))< e.loss w
    rw [←σ.symm_apply_apply (e.loss w)]
    exact σ.symm.strictMono (by rw [←hClock];exact hN _ (Nat.le_add_left _ _))
  have hshift := tendsto_add_atTop_nat N
  have hslim : Tendsto s atTop (𝓝 (e.loss w)) := by
    have h := σ.symm.continuous.continuousAt.tendsto.comp (hvlim.comp hshift)
    rw [hClock,σ.symm_apply_apply] at h
    exact h
  have hrec (n : ℕ) := ((he.2.2.2 (s n) ((hs n).le.trans hL)).2.1).1
  have hrec' (n : ℕ) := ((hy.2.2.2 (σ (s n)) (σ.monotone ((hs n).le.trans hL))).2.1).1
  have hsurj (n : ℕ) : ∃ z∈(puncDisc:Set ℂ),chart (e.inv (s n)) z=w :=
    (isConformalBijection_chart (hrec n)).2.surjOn (hbefore _ (hs n))
  choose z hz hchart using hsurj
  have hnorm := actual_loss_reciprocal_positions he hw hout hs hslim hz hchart
  have hA (n : ℕ) : A (s n) (z n)∈(puncDisc:Set ℂ) := by
    refine ⟨(hAC.bijA _ ((hs n).le.trans hL)).mapsTo (hz n).1,?_⟩
    intro heq
    have hh := hAC.chart _ ((hs n).le.trans hL) _ (hz n).1
    rw [heq,(hrec' n).2.1,chart_spec (hrec n) (hz n),hchart n] at hh
    exact OnePoint.coe_ne_infty (W w) hh.symm
  have hchart' (n : ℕ) : chart (y.inv (σ (s n))) (A (s n) (z n))=W w := by
    apply OnePoint.coe_injective
    change pt (chart (y.inv (σ (s n))) (A (s n) (z n)))=pt (W w)
    rw [←chart_spec (hrec' n) (hA n),hAC.chart (s n) ((hs n).le.trans hL) _ (hz n).1,
      chart_spec (hrec n) (hz n),hchart n]
    rfl
  have hbank (n : ℕ) :
      y.extMean p (v (n+N)) (W w)-e.extMean p (σ.symm (v (n+N))) w+chi k*c.a (W w)=
        meanDisc y p (σ (s n)) (A (s n) (z n))-meanDisc e p (s n) (z n)+
          chi k*totalChartArgument c (W (chart (e.inv (s n)) (z n))) := by
    rw [meanDisc_eq (hrec' n) p (hA n),meanDisc_eq (hrec n) p (hz n),hchart' n,hchart n,
      totalChartArgument_eq c hwV]
    simp [s]
  apply (tendsto_add_atTop_iff_nat N).1
  have hEq : (fun n=>y.extMean p (v (n+N)) (W w)-e.extMean p (σ.symm (v (n+N))) w+chi k*c.a (W w)) =
      (fun n=>meanDisc y p (σ (s n)) (A (s n) (z n))-meanDisc e p (s n) (z n)+
        chi k*totalChartArgument c (W (chart (e.inv (s n)) (z n)))) := funext hbank
  change Tendsto (fun n=>y.extMean p (v (n+N)) (W w)-e.extMean p (σ.symm (v (n+N))) w+chi k*c.a (W w))
    atTop (𝓝 0)
  rw [hEq]
  apply Metric.tendsto_nhds.2
  intro ε hε
  by_contra hn
  have hfreq : ∃ᶠ n in atTop,ε≤ dist
      (meanDisc y p (σ (s n)) (A (s n) (z n))-meanDisc e p (s n) (z n)+
        chi k*totalChartArgument c (W (chart (e.inv (s n)) (z n)))) 0 :=
    (Filter.not_eventually.1 hn).mono fun n h=>not_lt.1 h
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨q,hq,ψ,hψ,hqLim⟩ := (isCompact_closedBall (0:ℂ) 1).tendsto_subseq
    (fun n=>ball_subset_closedBall (hz (φ n)).1)
  have hφψ := (hφ.comp hψ).tendsto_atTop
  have hqn : ‖q‖=1 := tendsto_nhds_unique
    (continuous_norm.continuousAt.tendsto.comp hqLim) (hnorm.comp hφψ)
  have hx : cis q.arg=q := N74_1Full.cis_arg hqn
  have hlim := actual_ordinary_bank_limit he hy hec hyc hc W hO hOc hOconn hOU hWF hKO htrace hAC hMarks hk
    (fun n=>(hs (φ (ψ n))).le.trans hL) hL (hslim.comp hφψ) (fun n=>(hz (φ (ψ n))).1)
    (by rw [hx];exact hqLim)
  have hbad' := ge_of_tendsto ((continuous_id.dist continuous_const).continuousAt.tendsto.comp hlim)
    (Eventually.of_forall fun n=>hbad (ψ n))
  simp only [id_eq,dist_self] at hbad'
  exact hε.not_ge hbad'

end IGBlueprint.Lib.N24_3
