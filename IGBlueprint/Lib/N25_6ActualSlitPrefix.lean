import IGBlueprint.Lib.N25_6AimedSlitArc
import IGBlueprint.Lib.N25_6MaxGeneratedSource
import IGBlueprint.Lib.N25_6SlitExterior
import IGBlueprint.Lib.N25_6TerminalFiberAssembly

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper N21_3 N22_1

/-- The bounded physical prefix from the earlier fresh cut to any
strictly later live record is the true simple slit arc in the
original Aimed coordinate. -/
theorem actual_slit_prefix {z : ℂ} {x s T : ℝ} {γ : Ray}
    (hEx : Exhausts (around hWin z) (exhauster (around hWin z)))
    (hC : Ray.consistent (exhauster (around hWin z)) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime (around hWin z) γ n))
    (hFresh : terminalFresh z s γ) (hst : s<T) (hT : Ray.live (around hWin z) γ T)
    {F : SphereMap} (hChord : ChordChart F (F '' half) (Ray.front hWin z γ s).finish (realPt x))
    (hUpper : F '' half⊆half)
    (hTail : ∀ u,s<u→Ray.live (around hWin z) γ u→pt (Ray.atPoint hWin z γ u)∈F '' half)
    (hLaunch : Tendsto (fun u=>InverseOn F half (pt (Ray.atPoint hWin z γ u)))
      (𝓝[>] s) (𝓝 (pt 0)))
    {e : PlaneRay} (he : e.generated)
    (hClock : ∀ u≤T,Ray.atClock (around hWin z) γ u=e.absolute u) :
    let A (v:ℝ):=if v=0 then 0 else Function.invFunOn (localCoord F) H (Ray.atPoint hWin z γ (s+v))
    ContinuousOn A (Icc 0 (T-s))∧InjOn A (Icc 0 (T-s))∧A 0=0∧
      MapsTo A (Ioc 0 (T-s)) H∧
      (∀ v∈Ioc 0 (T-s),localCoord F (A v)=Ray.atPoint hWin z γ (s+v))∧
      ∀ t∈Icc s T,e.trace t=e.trace s ∪
        (fun w=>localCoord F w-z) '' (A '' Ioc 0 (t-s)) := by
  intro A
  let η (v:ℝ):=Ray.atPoint hWin z γ (s+v)
  have hLive (u:ℝ) (hu:u≤T) : Ray.live (around hWin z) γ u := by
    obtain ⟨n,hn⟩:=hT
    exact ⟨n,hu.trans hn⟩
  have hη (u:ℝ) (hu:u≤T) : Ray.atPoint hWin z γ u=e.η u+z := by
    unfold Ray.atPoint
    rw [hClock u hu]
    simp [PlaneRay.absolute]
  have hηc : ContinuousOn η (Icc 0 (T-s)) := by
    have hg : Continuous (fun v:ℝ=>e.η (s+v)+z) :=
      ((N20_0.continuous_of_generated he).2.comp (continuous_const.add continuous_id)).add continuous_const
    refine hg.continuousOn.congr ?_
    intro v hv
    exact hη _ (by linarith [hv.2])
  have hηi : InjOn η (Icc 0 (T-s)) := by
    intro u hu v hv h
    have hu' : s+u≤T:=by linarith [hu.2]
    have hv' : s+v≤T:=by linarith [hv.2]
    exact add_left_cancel (hFresh.2.1 ⟨by linarith [hu.1],hLive _ hu'⟩
      ⟨by linarith [hv.1],hLive _ hv'⟩ h)
  have hTail' (u:ℝ) (hu:u∈Ioc 0 (T-s)) : pt (η u)∈F '' half :=
    hTail _ (by linarith [hu.1]) (hLive _ (by linarith [hu.2]))
  have hclock : Tendsto (fun v:ℝ=>s+v) (𝓝[>] (0:ℝ)) (𝓝[>] s) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,eventually_mem_nhdsWithin.mono fun v hv=>by
      have h0:0<v:=hv
      change s<s+v
      linarith⟩
    have h : Tendsto (fun v:ℝ=>s+v) (𝓝[>] (0:ℝ)) (𝓝 (s+0)) :=
      (Continuous.tendsto (f:=fun v:ℝ=>s+v) (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    rw [add_zero] at h
    exact h
  have hLaunch' := hLaunch.comp hclock
  obtain ⟨hAc,hAi,hA0,hAH,hAE⟩:=aimed_slit_arc (sub_pos.2 hst) hChord hUpper hηc hηi hTail' hLaunch'
  refine ⟨hAc,hAi,hA0,hAH,hAE,?_⟩
  intro t ht
  apply trace_union_slit ht.1
  ext w
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hv : u-s∈Ioc 0 (t-s):=⟨sub_pos.2 hu.1,sub_le_sub_right hu.2 _⟩
    refine ⟨A (u-s),⟨_,hv,rfl⟩,?_⟩
    beta_reduce
    rw [hAE _ ⟨hv.1,hv.2.trans (sub_le_sub_right ht.2 _)⟩]
    change Ray.atPoint hWin z γ (s+(u-s))-z=e.η u
    rw [show s+(u-s)=u by ring,hη _ (hu.2.trans ht.2),add_sub_cancel_right]
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    refine ⟨s+v,⟨by linarith [hv.1],by linarith [hv.2]⟩,?_⟩
    beta_reduce
    rw [hAE _ ⟨hv.1,hv.2.trans (sub_le_sub_right ht.2 _)⟩]
    change e.η (s+v)=Ray.atPoint hWin z γ (s+v)-z
    rw [hη _ (by linarith [hv.2,ht.2]),add_sub_cancel_right]

end IGBlueprint.Lib.N25_6
