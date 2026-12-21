import IGBlueprint.Lib.N27_5ConicCalibration
import IGBlueprint.Lib.N29_1B
import IGBlueprint.Lib.N21_3CenterChart

/-! The normalized exterior logarithm is exactly the disk logarithm
used in the frozen log tip. A connected opening tube consequently
inherits the specified marked sheet by the genuine boundary limit. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_5ConicSheetLift
open N21_3 N29_1

/-- Both logarithms are defined on the full disk, have exponential
`diskB` there, and are zero at the center. This identifies the actual
normalized exterior logarithm, not just its phase. -/
theorem extQ_eq_logTipDisk {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    EqOn (extQ e s) (logAt D (diskB s (e.inv s)) 0 0) D := by
  let E := extQ e s
  let L := logAt D (diskB s (e.inv s)) 0 0
  have hK := zero_mem_trace e s
  obtain ⟨hLd,hL0,hLe⟩ := logAt_diskB hf hK
  have hQ := extLog_Q_spec hf
  have hEd : DifferentiableOn ℂ E D := differentiableOn_extDisc hf hQ.1 hQ.2.1
  have hE0 : E 0=0 := extDisc_zero _
  have hEe (w : ℂ) (hw : w∈D) : Complex.exp (E w)=diskB s (e.inv s) w := by
    by_cases hw0 : w=0
    · subst w
      rw [hE0,Complex.exp_zero]
      simp [diskB]
    · have hw' : w∈(puncDisc:Set ℂ) := ⟨hw,hw0⟩
      have hx : chart (e.inv s) w∈e.exterior s := by
        rw [←exterior_eq hf]
        exact mem_image_of_mem _ hw'
      change Complex.exp (extDisc e s _ w)=_
      rw [extDisc_of_ne _ hw0,hQ.2.2 _ hx,jCoord_chart hf hw',diskB_of_ne hw0]
      have he : localCoord (e.inv s) w=chart (e.inv s) w := by
        unfold localCoord
        rw [Function.comp_apply,Function.comp_apply,chart_spec hf hw',value_pt]
      rw [he,Real.exp_neg,Complex.ofReal_inv]
      ring
  have hc : ContinuousOn (E-L) D := hEd.continuousOn.sub hLd.continuousOn
  have hex (w : ℂ) (hw : w∈D) : Complex.exp ((E-L) w)=1 := by
    change Complex.exp (E w-L w)=1
    rw [Complex.exp_sub,hEe w hw,←hLe w hw,div_self (Complex.exp_ne_zero _)]
  have he := eqOn_of_exp_const (S:=D) (show IsPreconnected D from (convex_ball (0:ℂ) 1).isPreconnected)
    hc hex zero_mem_D
  intro w hw
  have h := he w hw
  change E w-L w=E 0-L 0 at h
  rw [hE0,hL0,sub_self] at h
  exact sub_eq_zero.1 h

/-- The exterior value at any surviving physical point is the same
normalized disk logarithm at its reciprocal coordinate. -/
theorem exteriorQ_eq_logTipDisk {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {z : ℂ} (hz : z∈e.exterior s) :
    e.extLog s (fun x=>x*e.jCoord s x/Real.exp s) z=
      logAt D (diskB s (e.inv s)) 0 0 (e.jCoord s z) := by
  have hw := jCoord_mem hf hz
  have he := extQ_eq_logTipDisk hf hw.1
  change extDisc e s _ (e.jCoord s z)=_ at he
  rwa [extDisc_of_ne _ hw.2,chart_jCoord hf hz] at he

/-- Equal continuous logarithms with the same limit at one accessible
boundary point agree on the whole connected observation. -/
theorem eqOn_logs_of_boundary_limit {S : Set ℂ} (hS : IsPreconnected S)
    {z₀ c : ℂ} (hcl : z₀∈closure S) {g L : ℂ→ℂ}
    (hg : ContinuousOn g S) (hL : ContinuousOn L S)
    (hExp : ∀ w∈S,Complex.exp (g w)=Complex.exp (L w))
    (hgt : Tendsto g (𝓝[S] z₀) (𝓝 c)) (hLt : Tendsto L (𝓝[S] z₀) (𝓝 c)) : EqOn g L S := by
  haveI : NeBot (𝓝[S] z₀) := mem_closure_iff_nhdsWithin_neBot.1 hcl
  intro w hw
  have he := eqOn_of_exp_const hS (hg.sub hL) (a:=1)
    (fun v hv=>by change Complex.exp (g v-L v)=1;rw [Complex.exp_sub,hExp v hv,div_self (Complex.exp_ne_zero _)]) hw
  have hlim := hgt.sub hLt
  rw [sub_self] at hlim
  have heq : (fun v=>g v-L v)=ᶠ[𝓝[S] z₀] fun _=>g w-L w :=
    self_mem_nhdsWithin.mono (fun v hv=>he v hv)
  have hconst := hlim.congr' heq
  exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds hconst)

/-- Actual marked-sheet continuation on a connected tube from its
accessible launch. The reciprocal disk coordinate and normalized
opening logarithm supply the limit of the true chart sheet. -/
theorem sheet_log_from_launch {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {O : Window} {l : Sheet} (hl : l.«over» O)
    (o : Opening) (F : ℂ→ℂ) {S : Set ℂ} (hS : IsPreconnected S) (h0 : (0:ℂ)∈closure S)
    (hFc : ContinuousOn F S) (hFO : MapsTo F S (points O)) (hF0 : F 0∈points O)
    (hFt : Tendsto F (𝓝[S] 0) (𝓝 (F 0)))
    (hE : MapsTo (fun w=>F w-l.z) S (e.exterior s))
    (hCoord : ∀ w∈S,e.jCoord s (F w-l.z)=o.f w)
    (hLc : ContinuousOn o.lift S) (hLe : ∀ w∈S,Complex.exp (o.lift w)=o.f w)
    (hLt : Tendsto o.lift (𝓝[S] 0) (𝓝 (((-e.U s:ℝ):ℂ)*Complex.I)))
    (hft : Tendsto o.f (𝓝[S] 0) (𝓝[D] (cis (-e.U s))))
    {v : ℂ} (hv : v≠0) (hInv : e.inv s (pt (cis (-e.U s)))=pt v)
    (hInvC : ContinuousWithinAt (e.inv s) (closure disc) (pt (cis (-e.U s))))
    (j : ℤ) (hMark : l.log (F 0)=deck j (e.tipLog s)) :
    ∀ w∈S,l.log (F w)=deck j ((s:ℂ)+
      e.extLog s (fun x=>x*e.jCoord s x/Real.exp s) (F w-l.z)-o.lift w) := by
  let Q := e.extLog s (fun x=>x*e.jCoord s x/Real.exp s)
  let G (w : ℂ) := deck j ((s:ℂ)+Q (F w-l.z)-o.lift w)
  have hGc : ContinuousOn G S := by
    unfold G deck
    exact ((continuousOn_const.add ((extLog_Q_spec hf).1.continuousOn.comp (hFc.sub_const _) hE)).sub hLc).add_const _
  have hgs : ContinuousOn (l.log∘F) S := hl.1.continuousOn.comp hFc hFO
  have hExp (w : ℂ) (hw : w∈S) : Complex.exp (l.log (F w))=Complex.exp (G w) := by
    rw [hl.2 _ (hFO hw)]
    unfold G
    rw [exp_deck,Complex.exp_sub,Complex.exp_add,(extLog_Q_spec hf).2.2 _ (hE hw),hLe w hw,←hCoord w hw,←Complex.ofReal_exp]
    have hcoord : e.jCoord s (F w-l.z)≠0 := (jCoord_mem hf (hE hw)).2
    field_simp [hcoord,Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne']
    <;> ring
  let ξ := cis (-e.U s)
  have hξ : ‖ξ‖=1 := Complex.norm_exp_ofReal_mul_I _
  have hξcl : ξ∈closure D := by
    change ξ∈closure (ball (0:ℂ) 1)
    rw [closure_ball _ one_ne_zero,mem_closedBall_zero_iff,hξ]
  haveI : NeBot (𝓝[D] ξ) := mem_closure_iff_nhdsWithin_neBot.1 hξcl
  obtain ⟨L,hL,hLexp⟩ := tendsto_logAt_diskB hf (zero_mem_trace e s) hξ hv hInv hInvC
  have hTip : e.tipLog s=(s:ℂ)+L+e.U s*Complex.I := by
    rw [tipLog_eq,hL.limUnder_eq]
  have hQlim : Tendsto (fun w=>Q (F w-l.z)) (𝓝[S] 0) (𝓝 L) := by
    refine (hL.comp hft).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s:=S) (a:=(0:ℂ))] with w hw
    change logAt D (diskB s (e.inv s)) 0 0 (o.f w)=Q (F w-l.z)
    rw [←hCoord w hw]
    exact (exteriorQ_eq_logTipDisk hf (hE hw)).symm
  have hGlim : Tendsto G (𝓝[S] 0) (𝓝 (l.log (F 0))) := by
    rw [hMark,hTip]
    have h := ((tendsto_const_nhds.add hQlim).sub hLt).add_const
      ((fullTurn:ℂ)*(j:ℂ)*Complex.I)
    convert h using 1
    · rfl
    · unfold deck
      push_cast
      ring
  have hgLim := ((hl.1.continuousOn (F 0) hF0).continuousAt (O.isOpen.mem_nhds hF0)).tendsto.comp hFt
  exact eqOn_logs_of_boundary_limit hS h0 hgs hGc hExp hgLim hGlim

end IGBlueprint.Lib.N27_5ConicSheetLift

#print axioms IGBlueprint.Lib.N27_5ConicSheetLift.extQ_eq_logTipDisk
#print axioms IGBlueprint.Lib.N27_5ConicSheetLift.exteriorQ_eq_logTipDisk
#print axioms IGBlueprint.Lib.N27_5ConicSheetLift.eqOn_logs_of_boundary_limit
#print axioms IGBlueprint.Lib.N27_5ConicSheetLift.sheet_log_from_launch
