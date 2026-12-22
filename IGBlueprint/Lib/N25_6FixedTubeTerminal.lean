import IGBlueprint.Lib.N25_6PreparedTubeTerminal
import IGBlueprint.Lib.N25_6ReceivingStepMean

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped N25Bank
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N22_1 QuantumZipper N21_3

/-- A genuine fixed tube supplies the actual matched comparison
experiment, and the chart-independent read gives the exact receiving
angle on every successful crossing of that tube. -/
theorem fixed_tube_terminal {U A : Window} (hAU : A≤U)
    {e : PlaneRay} {s k : ℝ} {z : ℂ} {x : ℝ} (hk : flowing k)
    (he : reciprocalDisk (e.trace s) s (e.inv s)) (hX : e.X s∈Ioo 0 fullTurn)
    (hFront : ∀ w∈e.trace s,-z.im<w.im) (T : TerminalTube e s z x)
    (hU : Greenian U) (hA : Greenian A) (hRes : points A=points U\e.trace s)
    (hUphys : points U={w:ℂ|w+z∈H})
    (hK : IsCompact (e.trace s)) (hKU : e.trace s⊆points U)
    (hxExt : (x:ℂ)-z∈e.exterior s)
    {d : Steps} (hd : d.valid) {M : Fld U}
    (hM : e.grounded (Seed.flow k 0 0) (fun u=>d.mean (u+z)) s M)
    (hEx : Exhausts U (exhauster U)) {μ : Measure (MaxPair U)} [IsProbabilityMeasure μ] (n : ℕ)
    (hSupp : ∀ᵐ y∂μ,Ray.consistent (exhauster U) y.1∧
      (∀ j,(y.1 j).admissibleTo (Ray.endTime U y.1 j))∧
      (∀ j,y.1 j∈planeCont)∧
      ∀ i:ℕ,s<Ray.endTime U y.1 (n+i)∧(y.1 (n+i)).absolute s=e)
    (hTest : ∀ i:ℕ,cutTested (Seed.flow k 0 0) (exhauster U (n+i)) (s,e)
      (μ.map (maxLevelRead (n+i))))
    (hField : ∀ g : ℂ→ℝ,Harmonic (points A) g→Represents M (points A) g→
      (μ.map Prod.snd).map (restrictField A)=gffLaw A g)
    {aRead : MaxPair U→ℝ}
    (hRead : ∀ᵐ y∂μ,∀ c:TubeTail T U y.1,
      aRead y=terminalAngleRead (exteriorPhase e s ((x:ℂ)-z)) (-(e.U s))
        (fun t=>if t=0 then cis (-e.U s) else e.jCoord s (c.η t)) (fun t=>c.η t+z) x) :
    let hL:=limUnder (𝓝[<] x) d.value
    let hR:=limUnder (𝓝[>] x) d.value
    ∀ᵐ y∂μ,Nonempty (TubeTail T U y.1)→
      (hR-hL)/lam k≤-2∧
      avoid k≤ -(hR-chi k*(aRead y-fullTurn))/lam k-1∧
      avoid k≤ (hL-chi k*aRead y)/lam k-1 := by
  intro hL hR
  let f:=tubeFinitePhys T
  let g:=tubeFiniteDisk T
  let m (u:ℂ):=d.mean (u+z)
  have hm : Harmonic (points U) m := by
    have hD:MapsTo (fun u:ℂ=>u+z) (points U) H:=fun u hu=>by rw [hUphys] at hu;exact hu
    exact fun u hu=>N4_1.harmonicAt_comp ((N42_1WordField.steps_mean_spec hd).1 _ (hD hu))
      ((differentiable_id.add_const z).analyticAt _)
  obtain ⟨hf,hfi,hfm,hgd,hgi,hgm,hgc,hg0,hge,hf₀,hf₁,R₀,hR₀,hBoundary₀,hPcont,hPmap,hRound,hPhys,
    Gd,hGd,hGde,hGdr,hGd₀⟩:=tube_finite_geometry he T hRes hUphys hKU
  have hfmExt : MapsTo f H (e.exterior s) := by
    intro v hv
    change tubeFinitePhys T v∈e.exterior s
    rw [hPhys v (Or.inl hv)]
    exact chart_mem_exterior he (hgm hv)
  have hRound' : ∀ᶠ t:ℝ in 𝓝 (0:ℝ),‖g (t:ℂ)‖=1 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (show (0:ℝ)∈Ioo (-R₀) R₀ from ⟨by linarith,hR₀⟩)) hRound
  obtain ⟨α,β,δ,θ,hα,hOld,hβ,hβEq,hδ,hδarg,hθ,hFormula,hδ₀,hθ₀,r₀,hr₀,hLaunch⟩:=
    tube_calibrations hk he hX T hf hfmExt hgd hgi hgm hgc hge hg0 hRound'
  obtain ⟨a,_,_,hFinLim,R₁,hR₁,P,hP,hPe,hP₁,hPr,hPder⟩:=finite_tube_receiver T hα
  have hβ₁ : Tendsto β (𝓝[H] (1:ℂ)) (𝓝 a):=
    hFinLim.congr' ((eventually_mem_nhdsWithin (s:=H) (a:=(1:ℂ))).mono fun v hv=>(hβEq hv).symm)
  let F:=localCoord (T.F∘ψ 1)
  have hF : DifferentiableOn ℂ F H := (hf.add_const z).congr (fun _ _=>by dsimp [F,f,tubeFinitePhys];ring)
  have hFLift : Lift H F β := by
    refine ⟨hβ.1,fun v hv=>?_⟩
    have hDer : deriv f v=deriv F v:=by
      change deriv (fun u=>F u-z) v=deriv F v
      exact ((hF.differentiableAt (isOpen_H.mem_nhds hv)).hasDerivAt.sub_const z).deriv
    rw [←hDer]
    exact hβ.2 v hv
  obtain ⟨r₁,hr₁,hr₁R,hβbanks⟩:=receiving_bank_angle hR₁ hFLift hP
    (hPe.mono (inter_subset_inter_right _ (fun w (h:w∈H)=>le_of_lt (show 0<w.im from h)))) hPder hβ₁
  have hFH : MapsTo F H H := by
    intro v hv
    have hh:=hfm hv
    have hu : tubeFinitePhys T v∈points U := hAU hh
    rw [hUphys] at hu
    simpa [f,F,tubeFinitePhys] using hu
  have hPt (t:ℝ) (ht:t∈Ioo (1-r₁) (1+r₁)) : (t:ℂ)∈ball 1 R₁:=by
    rw [mem_ball,dist_eq_norm,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  have hFr (t:ℝ) (ht:t∈Ioo (1-r₁) (1+r₁)) : (F t).im=0 := by
    change (localCoord (T.F∘ψ 1) (t:ℂ)).im=0
    rw [←hPe ⟨hPt t ht,by simp [Hbar]⟩]
    exact hPr _ (hPt t ht) (by simp)
  have hFc (t:ℝ) (ht:t∈Ioo (1-r₁) (1+r₁)) :
      Tendsto F (𝓝[H] (t:ℂ)) (𝓝 (F t)) := by
    change Tendsto (localCoord (T.F∘ψ 1)) (𝓝[H] (t:ℂ)) (𝓝 (localCoord (T.F∘ψ 1) (t:ℂ)))
    rw [←hPe ⟨hPt t ht,by simp [Hbar]⟩]
    refine ((hP.continuousOn.continuousAt (isOpen_ball.mem_nhds (hPt t ht))).tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isOpen_ball.mem_nhds (hPt t ht))] with v hv hb
    exact hPe ⟨hb,le_of_lt (show 0<v.im from hv)⟩
  have hFreal : EqOn (fun t:ℝ=>(F t).re) (fun t:ℝ=>(P t).re) (Ioo (1-r₁) (1+r₁)):=
    fun t ht=>congrArg Complex.re (hPe ⟨hPt t ht,by simp [Hbar]⟩).symm
  have hPRealD (t:ℝ) (ht:t∈Ioo (1-r₁) (1+r₁)) :
      HasDerivAt (fun u:ℝ=>(P u).re) (deriv P t).re t :=
    ((hP.differentiableAt (isOpen_ball.mem_nhds (hPt t ht))).hasDerivAt).real_of_complex
  have hFmc : ContinuousOn (fun t:ℝ=>(F t).re) (Ioo (1-r₁) (1+r₁)) :=
    ContinuousOn.congr (f:=fun t:ℝ=>(P t).re)
      (fun t ht=>(hPRealD t ht).continuousAt.continuousWithinAt) hFreal
  have hFmono : StrictMonoOn (fun t:ℝ=>(F t).re) (Ioo (1-r₁) (1+r₁)) := by
    have h := strictMonoOn_of_deriv_pos (convex_Ioo (1-r₁) (1+r₁))
      (fun t ht=>(hPRealD t ht).continuousAt.continuousWithinAt)
      (fun t ht=>by rw [interior_Ioo] at ht;rw [(hPRealD t ht).deriv];exact (hPder _ (hPt t ht) (by simp)).1)
    exact h.congr hFreal.symm
  have hF₁ : F 1=(x:ℂ):=by
    change localCoord (T.F∘ψ 1) 1=(x:ℂ)
    rw [←hPe ⟨mem_ball_self hR₁,by simp [Hbar]⟩,hP₁]
  obtain ⟨r₂,hr₂,hr₂r,hRL,hRR,hBound₁⟩:=receiving_step_mean (k:=k) hd hr₁ hFH hFr hFc hFmc hFmono hF₁ hβbanks
  have hf₀' : f 0∈e.trace s:=by change tubeFinitePhys T 0∈e.trace s;rw [hf₀];exact Or.inr ⟨s,self_mem_Iic,rfl⟩
  have hf₁' : f 1∉points U:=by
    change tubeFinitePhys T 1∉points U
    rw [hUphys,hf₁]
    change ¬ ((x:ℂ)-z+z)∈H
    rw [sub_add_cancel]
    change ¬ 0<(x:ℂ).im
    simp
  have hBound₀ : ∃ B:ℝ,∀ᶠ v in 𝓝[H] (0:ℂ),|e.mean (Seed.flow k 0 0) s (f v)-chi k*β v|≤B := by
    simpa using (launch_corrected_bounded (z:=0) hk.1 (by simpa using hfmExt)
      (by simpa using hFormula) hδ₀ hθ₀)
  let r:=min (min R₀ r₀) r₂
  have hr : 0<r:=lt_min (lt_min hR₀ hr₀) hr₂
  have hr₀' : r≤R₀:=(min_le_left _ _).trans (min_le_left _ _)
  have hrr : r≤r₀:=(min_le_left _ _).trans (min_le_right _ _)
  have hr₂' : r≤r₂:=min_le_right _ _
  have hrr₁ : r≤r₁:=hr₂'.trans hr₂r
  have hBoundary₁ (t:ℝ) (ht:t∈Ioo (1-r) (1+r)) : f t∉points U∧Tendsto f (𝓝[H] (t:ℂ)) (𝓝 (f t)) := by
    have ht':t∈Ioo (1-r₁) (1+r₁):=⟨by linarith [ht.1],by linarith [ht.2]⟩
    refine ⟨?_,by
      change Tendsto (fun w=>localCoord (T.F∘ψ 1) w-z) (𝓝[H] (t:ℂ)) (𝓝 (localCoord (T.F∘ψ 1) (t:ℂ)-z))
      exact (hFc t ht').sub_const z⟩
    rw [hUphys]
    change ¬ (F t-z+z)∈H
    rw [sub_add_cancel]
    exact fun h=>by
      have h0:=hFr t ht'
      have h1 : 0<(F t).im:=h
      linarith
  have hLaunchL (t:ℝ) (ht:t∈Ioo (-r) 0) : Tendsto
      (fun v=>e.mean (Seed.flow k 0 0) s (f v)-chi k*β v) (𝓝[H] (t:ℂ)) (𝓝 (-lam k)) := by
    simpa [Side.sign] using hLaunch .left t (by simpa [Side.ray,Side.sign] using ht.2)
      (by rw [abs_of_neg ht.2];linarith [ht.1])
  have hLaunchR (t:ℝ) (ht:t∈Ioo 0 r) : Tendsto
      (fun v=>e.mean (Seed.flow k 0 0) s (f v)-chi k*β v) (𝓝[H] (t:ℂ)) (𝓝 (lam k)) := by
    simpa [Side.sign] using hLaunch .right t (by simpa [Side.ray,Side.sign] using ht.1)
      (by rw [abs_of_pos ht.1];linarith [ht.2])
  have hRecL (t:ℝ) (ht:t∈Ioo (1-r) 1) : Tendsto (fun v=>m (f v)-chi k*β v)
      (𝓝[H] (t:ℂ)) (𝓝 (hL-chi k*a)) := by
    simpa [m,f,tubeFinitePhys,F,hL] using hRL t ⟨by linarith [ht.1],ht.2⟩
  have hRecR (t:ℝ) (ht:t∈Ioo 1 (1+r)) : Tendsto (fun v=>m (f v)-chi k*β v)
      (𝓝[H] (t:ℂ)) (𝓝 (hR-chi k*a)) := by
    simpa [m,f,tubeFinitePhys,F,hR] using hRR t ⟨ht.1,by linarith [ht.2]⟩
  have hB₁ : ∃ B:ℝ,∀ᶠ v in 𝓝[H] (1:ℂ),|m (f v)-chi k*β v|≤B := by
    simpa [m,f,tubeFinitePhys,F] using hBound₁
  obtain ⟨O,hO,hOH,hO0,hO1,G,hG,hGe,hG₀,hG₁,hGA₀,hGA₁⟩:=
    tube_reciprocal_endpoint_extension he T hxExt hR₀ hGd hGde hGdr hGd₀
      hgd hgi hgm hge hR₁ hP hPe hP₁ (hPder 1 (mem_ball_self hR₁) (by simp)).1
  have hTerm := prepared_tube_terminal hAU hk he hX hFront T hU hA hRes hK hKU hm hM hEx n
    hSupp hTest hField hf hfi hfm hβ hf₀' hf₁' hr
    (fun t ht=>hBoundary₀ t ⟨by linarith [ht.1],ht.2.trans_le hr₀'⟩)
    hBoundary₁ hLaunchL hLaunchR hRecL hRecR hBound₀ hB₁
    hgd hgi hgm hgc hR₀ hGd hGde hGdr hGd₀ hPhys hPcont hPmap hδ hδarg hθ hδ₀ hθ₀ hFormula
  filter_upwards [hTerm,hRead] with y hy hyRead hS
  obtain ⟨c⟩:=hS
  have heq := tube_angle_read he T c.continuous c.injective c.launch c.receive c.exterior c.upper
    hFront c.launchLimit c.insideTube hβ₁ hδ hδarg hθ hδ₀ hθ₀ hFormula hO hOH hO0 hO1
    hG hGe hG₀ hG₁ hGA₀ hGA₁ hR₁ hP hPe
    (hPder 1 (mem_ball_self hR₁) (by simp)).1 (hPder 1 (mem_ball_self hR₁) (by simp)).2
  have haRead : aRead y=a:=(hyRead c).trans heq
  rw [haRead]
  exact hy ⟨c⟩

end IGBlueprint.Lib.N25_6
