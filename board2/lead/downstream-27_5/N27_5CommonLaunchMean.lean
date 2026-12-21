import IGBlueprint.Lib.N27_5GateBound
import IGBlueprint.Lib.N27_5GateFlankTransfer
import IGBlueprint.Lib.N27_5GateRemoval
import IGBlueprint.Lib.N4_6PositiveReal

/-! Transport both calibrated flank limits to one full common launch
collar and remove its exceptional real point. The boundedness and
integer branch are inherited from the same individual opening. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical

namespace IGBlueprint.Lib.N27_5CommonLaunchMean
open N27_5GateBound N27_5GateFlankTransfer N27_5GateRemoval N4_6PositiveReal

/-- A reflected upper-half-plane chart with positive real derivative
transports both flank limits on an entire smaller target collar. -/
theorem exists_target_flanks {T : ℂ→ℂ} {g : ℂ→ℝ} {r x L R : ℝ} (hr : 0<r)
    (hT : DifferentiableOn ℂ T (ball (0:ℂ) r))
    (hReal : ∀ z∈ball (0:ℂ) r,z.im=0→(T z).im=0)
    (hMap : MapsTo T (halfDisk r) H) (hInj : InjOn T (halfDisk r)) (hx : T 0=(x:ℂ))
    (hSource : ∀ t∈Ioo (-r) r,t≠0→
      Tendsto (g∘T) (𝓝[H] (t:ℂ)) (𝓝 (if t<0 then L else R))) :
    ∃ ρ>0,∀ y∈Ioo (-ρ) ρ,y≠0→Tendsto g (𝓝[H] ((x+y:ℝ):ℂ))
      (𝓝 (if y<0 then L else R)) := by
  have hUpper : MapsTo T (ball (0:ℂ) r∩H) H := fun _ hz=>hMap ⟨hz.2,hz.1⟩
  have hUpperInj : InjOn T (ball (0:ℂ) r∩H) := hInj.mono fun _ hz=>⟨hz.2,hz.1⟩
  obtain ⟨δ,hδ,hδr,hMono⟩ := reflected_real_mono_near hr hT hReal hUpper hUpperInj
  let f (t : ℝ) := (T t).re
  have hBall (t : ℝ) (ht : t∈Icc (-δ) δ) : (t:ℂ)∈ball (0:ℂ) r := by
    rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs]
    exact (abs_le.2 ht).trans_lt hδr
  have hfc : ContinuousOn f (Icc (-δ) δ) :=
    continuous_re.comp_continuousOn (hT.continuousOn.comp (continuous_ofReal.continuousOn) hBall)
  have h0 : f 0=x := by simp [f,hx]
  have hLeft : f (-δ)<x := by rw [←h0];exact hMono ⟨le_rfl,by linarith⟩ ⟨by linarith,hδ.le⟩ (by linarith)
  have hRight : x<f δ := by rw [←h0];exact hMono ⟨by linarith,hδ.le⟩ ⟨by linarith,le_rfl⟩ hδ
  let ρ := min (x-f (-δ)) (f δ-x)/2
  have hρ : 0<ρ := half_pos (lt_min (sub_pos.2 hLeft) (sub_pos.2 hRight))
  have hρL : ρ<x-f (-δ) := (half_lt_self (lt_min (sub_pos.2 hLeft) (sub_pos.2 hRight))).trans_le (min_le_left _ _)
  have hρR : ρ<f δ-x := (half_lt_self (lt_min (sub_pos.2 hLeft) (sub_pos.2 hRight))).trans_le (min_le_right _ _)
  refine ⟨ρ,hρ,fun y hy hy0=>?_⟩
  have hy' : x+y∈Ioo (f (-δ)) (f δ) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show -δ≤δ by linarith) hfc (Ioo_subset_Icc_self hy')
  have ht' : t∈Ioo (-δ) δ := by
    constructor
    · exact lt_of_le_of_ne ht.1 (fun h=>hy'.1.ne (by rw [h,he]))
    · exact lt_of_le_of_ne ht.2 (fun h=>hy'.2.ne (by rw [←he,h]))
  have ht0 : t≠0 := fun h=>hy0 (by rw [h,h0] at he;linarith)
  have hSign : t<0 ↔ y<0 := by
    constructor
    · intro h
      have hm := hMono ht ⟨by linarith,hδ.le⟩ h
      rw [he,h0] at hm
      linarith
    · intro hyN
      by_contra! hn
      have hm := hMono.monotoneOn ⟨by linarith,hδ.le⟩ ht hn
      rw [he,h0] at hm
      linarith
  have htB := hBall t ht
  have hTy : T t=((x+y:ℝ):ℂ) := Complex.ext (by simpa [f] using he) (hReal _ htB (by simp))
  obtain ⟨ε,hε,hεB⟩ := Metric.isOpen_iff.1 isOpen_ball (t:ℂ) htB
  have hDiff := hT.mono hεB
  have hR : ∀ z∈ball (t:ℂ) ε,z.im=0→(T z).im=0 := fun z hz=>hReal z (hεB hz)
  have hM : MapsTo T (ball (t:ℂ) ε∩H) H := fun z hz=>hMap ⟨hz.2,hεB hz.1⟩
  have hI : InjOn T (ball (t:ℂ) ε∩H) := hInj.mono fun _ hz=>⟨hz.2,hεB hz.1⟩
  obtain ⟨d,hd,hD⟩ := reflected_deriv_positive hε hDiff hR hM hI
  have htR : t∈Ioo (-r) r := ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
  have hLim := tendsto_of_comp hε hDiff hR hM hTy hd hD (hSource t htR ht0)
  simpa only [hSign] using hLim

/-- The corrected common mean matches the reference step mean on a
full smaller launch interval, including its jump point. Both the
boundedness and the transported flank limits use the same reflected
coordinate and the same physical harmonic representative. -/
theorem exists_launch_match {T : ℂ→ℂ} {g : ℂ→ℝ} {r x L R ρ : ℝ} (hr : 0<r) (hρ : 0<ρ)
    (hg : Harmonic H g) (b : Steps) (hb : b.valid)
    (hT : DifferentiableOn ℂ T (ball (0:ℂ) r))
    (hReal : ∀ z∈ball (0:ℂ) r,z.im=0→(T z).im=0)
    (hMap : MapsTo T (halfDisk r) H) (hInj : InjOn T (halfDisk r)) (hx : T 0=(x:ℂ))
    (hSource : ∀ t∈Ioo (-r) r,t≠0→
      Tendsto (g∘T) (𝓝[H] (t:ℂ)) (𝓝 (if t<0 then L else R)))
    (hBound : ∃ C : ℝ,∀ z∈halfDisk r,|g (T z)|≤C)
    (hSteps : ∀ y∈Ioo (-ρ) ρ,y≠0→y+x∉b.changes ∧ b.value (y+x)=(if y<0 then L else R)) :
    ∃ R₀>0,∀ t∈Ioo (-R₀) R₀,Tendsto (fun z=>g (z+(x:ℂ))-b.mean (z+(x:ℂ)))
      (𝓝[H] (t:ℂ)) (𝓝 0) := by
  obtain ⟨d,hd,hD⟩ := reflected_deriv_positive (x:=0) (by simpa using hr) (by simpa using hT)
    (by simpa using hReal) (fun _ hz=>hMap ⟨hz.2,hz.1⟩) (hInj.mono fun _ hz=>⟨hz.2,hz.1⟩)
  obtain ⟨rB,hrB,C,hC⟩ := corrected_target_bound hr hT hReal hMap hx hd (by simpa using hD) hBound
  obtain ⟨rF,hrF,hF⟩ := exists_target_flanks hr hT hReal hMap hInj hx hSource
  let R₀ := min ρ (min rB rF)
  have hR₀ : 0<R₀ := lt_min hρ (lt_min hrB hrF)
  have hRρ : R₀≤ρ := min_le_left _ _
  have hRB : R₀≤rB := (min_le_right _ _).trans (min_le_left _ _)
  have hRF : R₀≤rF := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R₀,hR₀,launch_mean_matches hR₀ hg b hb ⟨C,fun z hz=>hC z ⟨hz.1,ball_subset_ball hRB hz.2⟩⟩
    (fun t ht hn=>(hSteps t ⟨by linarith [ht.1],by linarith [ht.2]⟩ hn).1) ?_⟩
  intro t ht hn
  have htF : t∈Ioo (-rF) rF := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have htρ : t∈Ioo (-ρ) ρ := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hLim := hF t htF hn
  have hShift : Tendsto (fun z : ℂ=>z+(x:ℂ)) (𝓝[H] (t:ℂ)) (𝓝[H] ((x+t:ℝ):ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · push_cast
      simpa [add_comm] using ((continuous_id.add_const (x:ℂ)).tendsto (t:ℂ)).mono_left nhdsWithin_le_nhds
    · exact self_mem_nhdsWithin.mono fun z hz=>by change 0<(z+(x:ℂ)).im;simpa using hz
  rw [(hSteps t htρ hn).2]
  exact hLim.comp hShift

end IGBlueprint.Lib.N27_5CommonLaunchMean

#print axioms IGBlueprint.Lib.N27_5CommonLaunchMean.exists_target_flanks
#print axioms IGBlueprint.Lib.N27_5CommonLaunchMean.exists_launch_match
