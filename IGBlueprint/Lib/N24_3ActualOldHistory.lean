import IGBlueprint.Lib.N24_3ActualOldConjugacy
import IGBlueprint.Lib.N24_3PhysicalLiftHistory
import IGBlueprint.Lib.N24_3JointAbsoluteArgument

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3

/-- Actual forward cut-coordinate map: a full increasing circle lift
with the physical driver subtracted in the cut angle convention. -/
def physicalCutLift (e y : PlaneRay) (σ : ℝ≃oℝ) (W : ℂ≃ₜℂ)
    (c : InteriorChart) (A : ℝ→ℂ→ℂ) (s x : ℝ) : ℝ :=
  let ell := fun a=>a+closedArgument
    (relativeArgument e y s (σ s) W (totalChartArgument c) (A s)) (cis a)
  ell (x-e.U s)-ell (-e.U s)

set_option maxHeartbeats 1000000 in
/-- The actual physical image history transports all surviving old
points with the exact full real cut coordinates. -/
theorem actual_old_history_forward {e y : PlaneRay} {T : ℝ} {σ : ℝ≃oℝ}
    (he : e.geometricTo T) (hy : y.geometricTo (σ T))
    {c : InteriorChart} (hc : c.good) (W : ℂ≃ₜℂ)
    {O : Set ℂ} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOconn : IsPreconnected (pt '' O)ᶜ) (hOU : O⊆points c.U)
    (hWF : EqOn W c.f O) (hKO : ∀ s≤T,e.trace s⊆O)
    (htrace : ∀ s≤T,W '' e.trace s=y.trace (σ s))
    {A C : ℝ→ℂ→ℂ} (hAC : PhysicalChartHistory e y T σ W c O A C)
    (hMarks : ∀ s≤T,(y.U (σ s),y.X (σ s))=
      imageMark (fun x=>x+closedArgument
        (relativeArgument e y s (σ s) W (totalChartArgument c) (A s)) (cis x)) (e.U s) (e.X s)) :
    ∀ s t,s< t→ t≤T→∀ x z,e.oldPoint s t x z→
      y.oldPoint (σ s) (σ t) (physicalCutLift e y σ W c A s x) (physicalCutLift e y σ W c A t z) := by
  let b (u : ℝ) := relativeArgument e y u (σ u) W (totalChartArgument c) (A u)
  let ell (u : ℝ) (a : ℝ) := a+closedArgument (b u) (cis a)
  have hyrec (u : ℝ) (hu : u≤σ T) := ((hy.2.2.2 u hu).2.1).1
  have hLift := physical_chart_lift_history hc hO hOU hWF hAC he hyrec
  have hOV : W '' O⊆points c.V := by
    rintro z ⟨x,hx,rfl⟩
    rw [hWF hx]
    exact (chart_bijections hc).1.2.mapsTo (hOU hx)
  have ha := (hc.2.2.2.2.2.2.1.mono hOV).congr (fun z hz=>totalChartArgument_eq c (hOV hz))
  have hAcont : ContinuousOn (fun p : ℝ× ℂ=>A p.1 p.2) (Iic T×ˢclosure D) := by
    apply (actual_joint_closed_transition he hy.2.2.1 hy.1 hyrec σ.continuous.continuousOn
      (fun s hs=>σ.monotone hs) W htrace hO hOc hOconn hKO (hc.2.2.2.1.mono hOU) hWF
      (fun s hs=>(hAC.bijA s hs).mapsTo) hAC.chart).congr
    intro p hp
    exact (closedTransition_eq_self (hAC.contA p.1 hp.1) hp.2).symm
  have hbcont := actual_joint_absolute_argument he hy.2.2.1 hy.1 hyrec σ.continuous.continuousOn
    (fun s hs=>σ.monotone hs) W htrace hO hOc hOconn hKO (hc.2.2.2.1.mono hOU) hWF ha
    (fun x hx=>chart_argument_inverse_deriv hc (hOU hx))
    (fun s hs=>(hAC.bijA s hs).mapsTo) hAC.chart
  have hcis : Continuous cis := Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hell : ContinuousOn (fun p : ℝ×ℝ=>ell p.1 p.2) (Iic T×ˢuniv) :=
    continuous_snd.continuousOn.add (hbcont.comp
      (continuous_fst.prodMk (hcis.comp continuous_snd)).continuousOn
      (fun p hp=>⟨hp.1,mem_sphere_zero_iff_norm.2 (norm_cis _)⟩))
  intro s t hst ht x z hold
  let τ := ((OrderIso.addRight s).trans σ).trans (OrderIso.addRight (-σ s))
  have hτ (u : ℝ) : τ u=σ (s+u)-σ s := by simp [τ,add_comm,sub_eq_add_neg]
  have hτ₀ : τ 0=0 := by rw [hτ,add_zero,sub_self]
  have hτT : τ (t-s)=σ t-σ s := by rw [hτ,show s+(t-s)=t by ring]
  have htime (u : ℝ) (hu : u∈Icc (0:ℝ) (t-s)) : s+u≤T := (by linarith [hu.2] : s+u≤ t).trans ht
  have hτtime (u : ℝ) : σ s+τ u=σ (s+u) := by rw [hτ];ring
  have hMap : MapsTo (fun p : ℝ× ℂ=>(s+p.1,p.2)) (Icc (0:ℝ) (t-s)×ˢclosure D) (Iic T×ˢclosure D) :=
    fun p hp=>⟨htime p.1 hp.1,hp.2⟩
  have hMap' : MapsTo (fun p : ℝ×ℝ=>(s+p.1,p.2)) (Icc (0:ℝ) (t-s)×ˢuniv) (Iic T×ˢuniv) :=
    fun p hp=>⟨htime p.1 hp.1,hp.2⟩
  have h := actual_oldPoint_chart hst (σ.strictMono hst)
    (N30_1PastGeometry.geometricTo_mono he ht) (N30_1PastGeometry.geometricTo_mono hy (σ.monotone ht))
    τ hτ₀ hτT (A:=fun u=>A (s+u)) (F:=W.onePointCongr)
    (fun u hu=>(hAC.bijA _ (htime u hu)).mapsTo)
    (fun u hu v hv=>by rw [hτtime];exact hAC.chart _ (htime u hu) v hv)
    (hAcont.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn hMap)
    (fun u=>ell (s+u))
    (hell.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn hMap')
    (fun u hu=>(hLift _ (htime u hu)).2.2.2)
    (fun u hu=>(hLift _ (htime u hu)).2.2.1)
    (fun u hu a=>((hLift _ (htime u hu)).2.1 a).symm)
    (fun u hu=>by rw [hτtime];exact congrArg Prod.fst (hMarks _ (htime u hu))) hold
  simpa [physicalCutLift,ell,b,show s+(t-s)=t by ring] using h

/-- The same actual mark lift sends the separator's cut value to the
target cut value, including the endpoint cases. -/
theorem actual_cut_history {e y : PlaneRay} {T : ℝ} {σ : ℝ≃oℝ}
    {W : ℂ≃ₜℂ} {c : InteriorChart} {A : ℝ→ℂ→ℂ}
    (hLift : ∀ s≤T,∀ x,
      x+fullTurn+closedArgument (relativeArgument e y s (σ s) W (totalChartArgument c) (A s)) (cis (x+fullTurn))=
      x+closedArgument (relativeArgument e y s (σ s) W (totalChartArgument c) (A s)) (cis x)+fullTurn)
    (hMarks : ∀ s≤T,(y.U (σ s),y.X (σ s))=
      imageMark (fun x=>x+closedArgument
        (relativeArgument e y s (σ s) W (totalChartArgument c) (A s)) (cis x)) (e.U s) (e.X s)) :
    ∀ s≤T,y.cut (σ s)=physicalCutLift e y σ W c A s (e.cut s) := by
  intro s hs
  let ell := fun a=>a+closedArgument
    (relativeArgument e y s (σ s) W (totalChartArgument c) (A s)) (cis a)
  have hX := congrArg Prod.snd (hMarks s hs)
  change y.X (σ s)=ell (-e.U s)-ell (-e.U s-e.X s) at hX
  have hh : ell (-e.U s-e.X s+fullTurn)=ell (-e.U s-e.X s)+fullTurn := hLift s hs _
  change fullTurn-y.X (σ s)=ell (fullTurn-e.X s-e.U s)-ell (-e.U s)
  rw [show fullTurn-e.X s-e.U s= -e.U s-e.X s+fullTurn by ring,hh,hX]
  ring

end IGBlueprint.Lib.N24_3
