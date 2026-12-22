import IGBlueprint.Lib.N24_3PhysicalSurvival
import IGBlueprint.Lib.N24_3PhysicalLocalEnergy
import IGBlueprint.Lib.N24_3DiskCutoffSupport

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace
namespace IGBlueprint.Lib.N24_3
open scoped Classical
open IGBlueprint IGBlueprint.Lib N21_3 N20_0 InteractingSLE
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

/-- The actual ordinary corrected regular cutoff difference lies in
the target surviving domain's zero-boundary energy. The proof uses
the true compact physical plateau, harmonic local circle extensions,
and the exact equality on all corresponding swallowed pockets. -/
theorem actual_grounded_difference_energy {e y : PlaneRay} {T : ℝ} {σ : ℝ≃oℝ}
    (he : e.geometricTo T) (hy : y.geometricTo (σ T)) (hec : e∈planeCont) (hyc : y∈planeCont)
    {c : InteriorChart} (hc : c.good) (W : ℂ≃ₜℂ) (hW0 : W 0=0)
    {O : Set ℂ} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOconn : IsPreconnected (pt '' O)ᶜ) (hOU : O⊆points c.U) (hWF : EqOn W c.f O)
    (hKO : ∀ s≤T,e.trace s⊆O) (htrace : ∀ s≤T,W '' e.trace s=y.trace (σ s))
    {A C : ℝ→ℂ→ℂ} (hAC : PhysicalChartHistory e y T σ W c O A C)
    (hMarks : ∀ s≤T,(y.U (σ s),y.X (σ s))=
      imageMark (fun x=>x+closedArgument
        (relativeArgument e y s (σ s) W (totalChartArgument c) (A s)) (cis x)) (e.U s) (e.X s))
    {k : ℝ} (hk : 0< k) (heB : e.hasBanks (Seed.flow k 0 0) T)
    {ψ ψ' : ℂ→ℝ} (hψ : plateau (e.trace T) c.U ψ 1)
    (hψ' : plateau (y.trace (σ T)) c.V ψ' 1)
    (hψEq : ∀ z∈points c.V,ψ (c.g z)=ψ' z)
    {D₀ : Window} (hD₀ : points D₀=points c.V\y.trace (σ T))
    (hD : ZBAdmissible D₀) (hDne : (points D₀).Nonempty) :
    ∃ v : gradClosure D₀ (zeroSpace D₀),N30_2EnergyTesting.EnergyRep v
      (fun z=>ψ' z*(e.mean (Seed.flow k 0 0) T (c.g z)-y.mean (Seed.flow k 0 0) (σ T) z-chi k*c.a z)) := by
  let p := Seed.flow k 0 0
  let t := σ T
  obtain ⟨hyB,hPocket⟩ := actual_transported_banks he hy hec hyc hc W hW0 hO hOc hOconn hOU hWF
    hKO htrace hAC hMarks hk heB
  have hrec := ((he.2.2.2 T le_rfl).2.1).1
  have hrec' := ((hy.2.2.2 t le_rfl).2.1).1
  have hB := isConformalBijection_chart hrec
  let F := chart (e.inv T)
  let I := Function.invFunOn F (puncDisc:Set ℂ)
  have hI := isConformalBijection_invFunOn isOpen_puncDisc hB
  have hE₁ : IsOpen (e.exterior T) := hrec.1.1.2.1.1.preimage OnePoint.continuous_coe
  have hE₂ : IsOpen (y.exterior t) := hrec'.1.1.2.1.1.preimage OnePoint.continuous_coe
  let H (w : ℂ) := e.mean p T w-y.mean p t (c.f w)-chi k*c.a (c.f w)
  have hExterior (w : ℂ) (hw : w∈points c.U) :=
    actual_chart_exterior_iff hc W hOU hOconn hWF (hKO T le_rfl) (htrace T le_rfl) hw
  have hSurvive (w : ℂ) (hw : w∈points c.U) :=
    actual_chart_survival_iff hc W hOU hWF (hKO T le_rfl) (htrace T le_rfl) hw
  have hH (w : ℂ) (hw : w∈points c.U∩e.exterior T) :
      ContDiffAt ℝ ((⊤:ℕ∞):WithTop ℕ∞) H w := by
    have hU := c.U.isOpen.mem_nhds hw.1
    have hfc : ContDiffAt ℝ ((⊤:ℕ∞):WithTop ℕ∞) c.f w :=
      (((chart_bijections hc).1.1.analyticAt hU).contDiffAt (n := ((⊤:ℕ∞):WithTop ℕ∞))).restrict_scalars ℝ
    have hV := (chart_bijections hc).1.2.mapsTo hw.1
    have hwo : w∈e.outside T := planePart_subset_compl hrec.1.1.2.1.1 hw.2
    have hfo : c.f w∈y.outside t := (hSurvive w hw.1).1 hwo
    have ha := N4_1.harmonicOnNhd_lift c.V.isOpen (chart_bijections hc).2.1 hc.2.2.2.2.2.2
      (c.f w) hV
    exact ((_root_.HarmonicAt.analyticAt (heB.1 w hwo)).contDiffAt.sub
      ((_root_.HarmonicAt.analyticAt (hyB.1 (c.f w) hfo)).contDiffAt.comp w hfc)).sub
      (contDiffAt_const.mul ((_root_.HarmonicAt.analyticAt ha).contDiffAt.comp w hfc))
  let V := {z : ℂ|z∈(puncDisc:Set ℂ) ∧ F z∈points c.U}
  let G (z : ℂ) := if z∈V then ψ (F z)*H (F z) else 0
  obtain ⟨hV,hGs,K,hK,hKV,hSupp⟩ := reciprocal_cutoff_support hrec hψ hH
  let V₀ : Window := ⟨V,hV⟩
  let E : Window := ⟨points c.V∩y.exterior t,c.V.isOpen.inter hE₂⟩
  let J (z : ℂ) := I (c.g z)
  have hED : E≤D₀ := by
    change points c.V∩y.exterior t⊆points D₀
    rw [hD₀]
    exact fun z hz=>⟨hz.1,planePart_subset_compl hrec'.1.1.2.1.1 hz.2⟩
  have hMap (z : ℂ) (hz : z∈points E) : c.g z∈points c.U∩e.exterior T := by
    have hw := (chart_bijections hc).2.2.mapsTo hz.1
    exact ⟨hw,(hExterior _ hw).2 (by simpa [hc.2.2.2.2.2.1.2 hz.1] using hz.2)⟩
  have hJ : IsConformalBijection J (points E) (points V₀) := by
    refine ⟨hI.1.comp ((chart_bijections hc).2.1.mono inter_subset_left) (fun z hz=>(hMap z hz).2),?_,?_,?_⟩
    · intro z hz
      have hh := hMap z hz
      exact ⟨hI.2.mapsTo hh.2,by simpa [J,F,I,hB.2.surjOn.rightInvOn_invFunOn hh.2] using hh.1⟩
    · intro z hz w hw heq
      exact (chart_bijections hc).2.2.injOn hz.1 hw.1 (hI.2.injOn (hMap z hz).2 (hMap w hw).2 heq)
    · intro z hz
      have hzE := hB.2.mapsTo hz.1
      refine ⟨c.f (F z),⟨(chart_bijections hc).1.2.mapsTo hz.2,(hExterior _ hz.2).1 hzE⟩,?_⟩
      dsimp [J]
      rw [hc.2.2.2.2.2.1.1 hz.2]
      exact hB.2.injOn.leftInvOn_invFunOn hz.1
  have hLocal (q : ℂ) (hq : q∈closedBall (0:ℂ) 1) :
      ∃ R>0,∃ g : ℂ→ℝ,ContDiffOn ℝ ((⊤:ℕ∞):WithTop ℕ∞) g (ball q R) ∧
        EqOn g G (closedBall (0:ℂ) 1∩ball q R) := by
    by_cases hqD : q∈D
    · obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.1 (isOpen_ball.mem_nhds hqD)
      exact ⟨R,hR,G,fun z hz=>(hGs z (hsub hz)).contDiffWithinAt,fun _ _=>rfl⟩
    have hqn : ‖q‖=1 := le_antisymm (mem_closedBall_zero_iff.1 hq)
      (le_of_not_gt fun h=>hqD (mem_ball_zero_iff.2 h))
    obtain ⟨R₁,hR₁,g,hg,hg0,hge⟩ := actual_bank_local_extension he hy hec hyc hc W hO hOc hOconn
      hOU hWF hKO htrace hAC hMarks hk le_rfl hqn
    obtain ⟨N,hN,hKN,hOne⟩ := hψ.2.2.2
    have hFC : ContinuousOn (fun z : ℂ=>e.inv T (pt z)) (closedBall 0 1) := by
      apply hrec.1.2.comp OnePoint.continuous_coe.continuousOn
      intro z hz
      rw [N20_0.closure_disc_eq_image,show (D:Set ℂ)=Metric.ball 0 1 from rfl,closure_ball 0 one_ne_zero]
      exact mem_image_of_mem pt hz
    have hN' : IsOpen (pt '' (N∩O)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (hN.inter hO)
    have hqF : e.inv T (pt q)∈pt '' (N∩O) := by
      have h := exterior_frontier_subset_trace
        (compact_trace_of_continuous_prefix he.1 he.2.2.1 (show T≤T from le_rfl))
        (ArcNonconstancy.mapsTo_frontier hrec.1 ⟨q,mem_sphere_zero_iff_norm.2 hqn,rfl⟩)
      exact image_mono (subset_inter hKN (hKO T le_rfl)) h
    obtain ⟨R₂,hR₂,hNear⟩ := Metric.mem_nhdsWithin_iff.1 ((hFC q hq).preimage_mem_nhdsWithin
      (hN'.mem_nhds hqF))
    let R := min R₁ (min R₂ (1/2))
    have hR : 0<R := lt_min hR₁ (lt_min hR₂ (by norm_num))
    have hR1 : ball q R⊆ball q R₁ := ball_subset_ball (min_le_left R₁ (min R₂ (1/2)))
    have hR2 : ball q R⊆ball q R₂ := ball_subset_ball ((min_le_right R₁ (min R₂ (1/2))).trans (min_le_left R₂ (1/2)))
    have hEq (z : ℂ) (hz : z∈D∩ball q R) : -g z=G z := by
      have hz0 : z≠0 := by
        intro hh
        have hd := mem_ball.1 hz.2
        rw [hh,dist_zero_left,hqn] at hd
        change 1< min R₁ (min R₂ (1/2)) at hd
        linarith [min_le_right R₁ (min R₂ (1/2)),min_le_right R₂ (1/2)]
      have hzP : z∈(puncDisc:Set ℂ) := ⟨hz.1,hz0⟩
      obtain ⟨w,hw,hw'⟩ := hNear ⟨hR2 hz.2,ball_subset_closedBall hz.1⟩
      have hFz : F z∈N∩O := by
        beta_reduce at hw'
        rw [chart_spec hrec hzP] at hw'
        have h := OnePoint.coe_injective hw'
        change chart (e.inv T) z∈N∩O
        rw [←h]
        exact hw
      have hzV : z∈V := ⟨hzP,hOU hFz.2⟩
      have hzE := hB.2.mapsTo hzP
      have hzE' := (hExterior _ hzV.2).1 hzE
      have hA := (hAC.bijA T le_rfl).mapsTo hz.1
      have hA0 : A T z≠0 := by
        intro hn
        have hh := hAC.chart T le_rfl z hz.1
        rw [hn,hrec'.2.1,chart_spec hrec hzP] at hh
        exact OnePoint.coe_ne_infty (W (F z)) hh.symm
      have hA' : A T z∈(puncDisc:Set ℂ) := ⟨hA,hA0⟩
      have hY : chart (y.inv t) (A T z)=c.f (F z) := by
        apply OnePoint.coe_injective
        change pt (chart (y.inv t) (A T z))=pt (c.f (F z))
        rw [←chart_spec hrec' hA',hAC.chart T le_rfl z hz.1,chart_spec hrec hzP]
        exact congrArg pt (hWF hFz.2)
      have hg' := hge ⟨hz.1,hR1 hz.2⟩
      beta_reduce at hg'
      rw [meanDisc_eq hrec' p hA',meanDisc_eq hrec p hzP,hY,hWF hFz.2,
        totalChartArgument_eq c ((chart_bijections hc).1.2.mapsTo hzV.2)] at hg'
      simp [G,hzV,hOne hFz.1,H,PlaneRay.mean,hzE,hzE',hg']
      rw [if_pos (show F z∈e.exterior T from hzE),if_pos (show c.f (F z)∈y.exterior t from hzE')]
      rw [show chart (e.inv T) z=F z from rfl]
      ring
    refine ⟨R,hR,fun z=> -g z,fun z hz=>
      ((_root_.HarmonicAt.analyticAt (hg z (hR1 hz))).contDiffAt.neg).contDiffWithinAt,?_⟩
    intro z hz
    by_cases h : z∈D
    · exact hEq z ⟨h,hz.2⟩
    · -- At every circle access in the local ball, zero follows from
      -- the actual interior limit at that access.
      have hzn : ‖z‖=1 := le_antisymm (mem_closedBall_zero_iff.1 hz.1)
        (le_of_not_gt fun hh=>h (mem_ball_zero_iff.2 hh))
      have hSeq := N20_2.tendsto_rseq z
      have hNear' := hSeq.eventually (isOpen_ball.mem_nhds hz.2)
      have hlim := actual_ordinary_bank_limit he hy hec hyc hc W hO hOc hOconn hOU hWF
        hKO htrace hAC hMarks hk (fun _=>le_rfl) le_rfl (tendsto_const_nhds (x:=T))
        (N20_2.rseq_mem hzn) (by rw [N74_1Full.cis_arg hzn];exact hSeq)
      have hgz := (hg z (hR1 hz.2)).1.continuousAt.tendsto.comp hSeq
      have heq : (fun n=>g (N20_2.rseq z n))=ᶠ[atTop]
          fun n=>meanDisc y p t (A T (N20_2.rseq z n))-meanDisc e p T (N20_2.rseq z n)+
            chi k*totalChartArgument c (W (chart (e.inv T) (N20_2.rseq z n))) :=
        hNear'.mono fun n hn=>hge ⟨N20_2.rseq_mem hzn n,hR1 hn⟩
      have hgZero := tendsto_nhds_unique hgz (hlim.congr' heq.symm)
      have hzV : z∉V := fun hv=>h hv.1.1
      simp [G,hzV,hgZero]
  have hZero (z : ℂ) (hz : ‖z‖=1) : G z=0 := by
    have h : z∉D := by
      change z∉Metric.ball (0:ℂ) 1
      rw [mem_ball_zero_iff,hz]
      exact lt_irrefl _
    have hzV : z∉V := fun hv=>h hv.1.1
    simp [G,hzV]
  let δ (z : ℂ) := ψ' z*(e.mean p T (c.g z)-y.mean p t z-chi k*c.a z)
  have hδ (z : ℂ) (hz : z∈points E) : δ z=G (J z) := by
    have hh := hMap z hz
    have hzV : J z∈V := ⟨hI.2.mapsTo hh.2,by simpa [J,I,F,hB.2.surjOn.rightInvOn_invFunOn hh.2] using hh.1⟩
    rw [show G (J z)=ψ (F (J z))*H (F (J z)) by simp [G,hzV],
      show F (J z)=c.g z from hB.2.surjOn.rightInvOn_invFunOn hh.2,hψEq z hz.1]
    simp [H,δ,hc.2.2.2.2.2.1.2 hz.1]
  have hδzero (z : ℂ) (hz : z∈points D₀\points E) : δ z=0 := by
    have hz' : z∈points c.V\y.trace t := hD₀ ▸ hz.1
    have hP : z∈y.outside t\y.exterior t := ⟨hz'.2,fun hh=>hz.2 ⟨hz'.1,hh⟩⟩
    rw [show δ z=ψ' z*(e.mean p T (c.g z)-y.mean p t z-chi k*c.a z) from rfl,hPocket z hP]
    ring
  exact physical_local_collar_energyRep hED hD hDne hJ hLocal hZero (fun z hz=>hz.1.1)
    hK hKV hSupp hδ hδzero

end IGBlueprint.Lib.N24_3
