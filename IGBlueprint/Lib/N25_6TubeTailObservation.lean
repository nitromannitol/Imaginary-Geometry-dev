import IGBlueprint.Lib.N25_6TubeAngleRead
import IGBlueprint.Lib.N25_6TailArc
import IGBlueprint.Lib.N5_4BufferedEvents

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped unitInterval
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N5_4

/-- A genuine centered crossing of a fixed reciprocal tube, with the
actual physical time of the maximal sample retained. -/
structure TubeTail {e : PlaneRay} {s : ℝ} {z : ℂ} {x : ℝ}
    (T : TerminalTube e s z x) (U : Window) (γ : Ray) where
  η : ℝ→ℂ
  continuous : ContinuousOn η unitInterval
  injective : InjOn η unitInterval
  launch : η 0=e.η s
  receive : η 1+z=(x:ℂ)
  exterior : MapsTo η (Ioc 0 1) (e.exterior s)
  upper : ∀ u∈Ioo 0 1,-z.im<(η u).im
  launchLimit : Tendsto (e.jCoord s∘η) (𝓝[>] (0:ℝ)) (𝓝 (cis (-e.U s)))
  insideTube : ∀ u∈Ioo 0 1,e.jCoord s (η u)∈T.V
  actual : ∀ u∈Ico 0 1,η u=(Ray.atClock U γ (tailClock (Ray.endTime U γ) s u)).η
    (tailClock (Ray.endTime U γ) s u)

/-- The finite-coordinate path of the tube carries the literal
physical cursor at every proper time of the crosscut. -/
theorem tube_tail_path {e : PlaneRay} {s : ℝ} {z : ℂ} {x : ℝ}
    (he : reciprocalDisk (e.trace s) s (e.inv s))
    (hFront : ∀ w∈e.trace s,-z.im<w.im)
    {T : TerminalTube e s z x} {U : Window} {γ : Ray}
    (c : TubeTail T U γ) :
    ∃ path : ℝ→Sph,ContinuousOn path unitInterval∧InjOn path unitInterval∧
      path 0=pt 0∧path 1=realPt 1∧MapsTo path (Ioo 0 1) half∧
      ∀ u∈unitInterval,tubeFinitePhys T (value (path u))=c.η u := by
  obtain ⟨path,hPc,hPi,hP₀,hP₁,hPH,_,hPF⟩:=
    tube_finite_path he T c.continuous c.injective c.launch c.receive
      c.exterior c.upper hFront c.launchLimit c.insideTube
  refine ⟨path,hPc,hPi,hP₀,hP₁,hPH,?_⟩
  intro u hu
  have hFin : path u=pt (value (path u)) := by
    rcases hu.1.eq_or_lt with h0|h0
    · rw [←h0,hP₀];rfl
    rcases hu.2.eq_or_lt with h1|h1
    · rw [h1,hP₁];rfl
    obtain ⟨v,hv,heq⟩:=hPH ⟨h0,h1⟩
    rw [←heq];rfl
  have h := congrArg value (hPF u hu)
  rw [hFin] at h
  change localCoord (T.F∘ψ 1) (value (path u))=c.η u+z at h
  unfold tubeFinitePhys
  rw [h,add_sub_cancel_right]

/-- Every finite-coordinate simple crossing with the two genuine real
endpoints is confined in one countable buffered observation record. -/
theorem tube_path_record {r : ℝ} (hr : 0<r) (hsmall : r<1/2)
    {path : ℝ→Sph} (hc : ContinuousOn path unitInterval) (h0 : path 0=pt 0)
    (h1 : path 1=realPt 1) (hH : MapsTo path (Ioo 0 1) half) :
    let Iv:=Ioo (-r) r∪Ioo (1-r) (1+r)
    ∃ n,(0:ℂ)∈innerRecord Iv n∧(1:ℂ)∈innerRecord Iv n∧
      ∀ u∈unitInterval,value (path u)∈innerRecord Iv n := by
  intro Iv
  let p:=value∘path
  have hfin (u:ℝ) (hu:u∈unitInterval) : path u≠pole := by
    rcases hu.1.eq_or_lt with h0'|h0'
    · rw [←h0',h0];exact OnePoint.coe_ne_infty _
    rcases hu.2.eq_or_lt with h1'|h1'
    · rw [h1',h1];exact OnePoint.coe_ne_infty _
    exact fun h=>N17_2Comp.pole_not_mem_half (h ▸ hH ⟨h0',h1'⟩)
  have hpc : ContinuousOn p unitInterval := fun u hu=>
    (N4_5.continuousAt_value (hfin u hu)).comp_continuousWithinAt (hc u hu)
  have hp0 : p 0=0:=congrArg value h0
  have hp1 : p 1=1:=congrArg value h1
  have hpH (u:ℝ) (hu:u∈Ioo 0 1) : p u∈H := by
    obtain ⟨v,hv,heq⟩:=hH hu
    change value (path u)∈H
    rw [←heq];exact hv
  let K:=p '' unitInterval
  have hK : IsCompact K:=isCompact_Icc.image_of_continuousOn hpc
  have hKn : K.Nonempty:=⟨p 0,0,by norm_num,rfl⟩
  have hI : IsOpen Iv:=isOpen_Ioo.union isOpen_Ioo
  have hGap : (1/2:ℝ)∉Iv:=by rintro (h|h)<;>linarith [h.1,h.2]
  have hKfit : K⊆collarOpen Iv ∩ QuantumZipper.Hbar:=by
    rintro _ ⟨u,hu,rfl⟩
    rcases hu.1.eq_or_lt with h0|h0
    · rw [←h0,hp0]
      exact ⟨Or.inr (Or.inl ⟨by simpa using neg_lt_zero.2 hr,by simpa using hr⟩),by simp [QuantumZipper.Hbar]⟩
    rcases hu.2.eq_or_lt with h1|h1
    · rw [h1,hp1]
      exact ⟨Or.inr (Or.inr ⟨by simp;linarith,by simp;linarith⟩),by simp [QuantumZipper.Hbar]⟩
    exact ⟨Or.inl (hpH u ⟨h0,h1⟩),le_of_lt (show 0<(p u).im from hpH u ⟨h0,h1⟩)⟩
  obtain ⟨n,hn⟩:=exists_innerRecord hI ⟨1/2,hGap⟩ hK hKn
    (hKfit.trans inter_subset_left) (hKfit.trans inter_subset_right)
  exact ⟨n,hp0 ▸ hn ⟨0,by norm_num,rfl⟩,hp1 ▸ hn ⟨1,by norm_num,rfl⟩,
    fun u hu=>hn ⟨u,hu,rfl⟩⟩

end IGBlueprint.Lib.N25_6
