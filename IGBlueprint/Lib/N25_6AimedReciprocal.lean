import IGBlueprint.Lib.N25_6AimedExterior
import IGBlueprint.Lib.N5_2P

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper N21_3

/-- Every old-bank collar of a genuine exterior chart reflects in
the reciprocal coordinate. At the launch the actual incoming
access determines its prescribed circle value. -/
theorem aimed_reciprocal_launch {e : PlaneRay} {s : ℝ} {z : ℂ} {F : SphereMap}
    (he : reciprocalDisk (e.trace s) s (e.inv s))
    (hFc : ContinuousOn F (closure half))
    (hfd : DifferentiableOn ℂ (localCoord F) H)
    (hfi : InjOn (localCoord F) H)
    (hExt : MapsTo (fun w=>localCoord F w-z) H (e.exterior s))
    (hFin : ∀ w∈H,F (pt w)≠pole)
    (hBank : ∀ᶠ u in 𝓝 (0:ℝ),F (realPt u)∈translate z '' (pt '' e.trace s))
    {L : Filter ℝ} [NeBot L] {v : ℝ→ℂ}
    (hv : Tendsto v L (𝓝[H] (0:ℂ)))
    (hTip : Tendsto (fun u=>e.jCoord s (localCoord F (v u)-z)) L (𝓝 (cis (-e.U s)))) :
    let g:=fun w=>e.jCoord s (localCoord F w-z)
    DifferentiableOn ℂ g H∧InjOn g H∧MapsTo g H puncDisc∧
      ∃ r>0,∃ G : ℂ→ℂ,DifferentiableOn ℂ G (ball 0 r)∧
        EqOn G g (ball 0 r∩H)∧
        (∀ w∈ball 0 r,w.im=0→‖G w‖=1)∧G 0=cis (-e.U s) := by
  intro g
  have hgd : DifferentiableOn ℂ g H := (differentiableOn_jCoord he).comp (hfd.sub_const z) hExt
  have hgi : InjOn g H := by
    intro w hw v hv h
    apply hfi hw hv
    refine (sub_left_inj (a:=z)).1 ?_
    have h1:=chart_jCoord he (hExt hw)
    have h2:=chart_jCoord he (hExt hv)
    beta_reduce at h1 h2
    rw [←h1,←h2]
    exact congrArg (chart (e.inv s)) h
  have hgm : MapsTo g H puncDisc := fun w hw=>jCoord_mem he (hExt hw)
  obtain ⟨r,hr,hR⟩ := Metric.eventually_nhds_iff.1 hBank
  have hNorm (u:ℝ) (hu:(u:ℂ)∈ball 0 r) :
      Tendsto (fun w=>‖g w‖) (𝓝[H] (u:ℂ)) (𝓝 1) := by
    have hu' : u∈ball (0:ℝ) r := by
      simpa [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs] using hu
    obtain ⟨q,⟨y,hy,rfl⟩,hF⟩ := hR hu'
    have hT : Tendsto (F∘pt) (𝓝[H] (u:ℂ)) (𝓝 (F (pt u))) :=
      (hFc _ (N1_1.pt_mem_cl (by simp [Hbar]))).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨OnePoint.continuous_coe.tendsto _ |>.mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun w hw=>subset_closure (N1_1.pt_mem_half_iff.2 hw)⟩)
    have hTf := (N5_2.continuous_translate (-z)).tendsto (F (pt u)) |>.comp hT
    have hVal : translate (-z) (F (pt u))=pt y := by
      change translate (-z) (F (realPt u))=pt y
      rw [←hF]
      change pt (y+z+(-z))=pt y
      congr 1
      ring
    rw [hVal] at hTf
    have hL : Tendsto (fun w=>pt (localCoord F w-z)) (𝓝[H] (u:ℂ)) (𝓝 (pt y)) := by
      refine hTf.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      change translate (-z) (F (pt w))=pt (localCoord F w-z)
      rw [←N4_5.pt_value' (hFin w hw)]
      rfl
    exact reciprocal_norm_limit he ⟨y,hy,rfl⟩ (eventually_mem_nhdsWithin.mono hExt) hL
  obtain ⟨G,hG,hGe,hGr,_,_,_⟩ := round_launch_reflection hr
    (hgd.mono inter_subset_right) (hgi.mono inter_subset_right)
    (fun w hw=>(hgm hw.2).1) (fun w hw=>(hgm hw.2).2) hNorm
  have hGlim : Tendsto g (𝓝[H] (0:ℂ)) (𝓝 (G 0)) := by
    refine ((hG.continuousOn.continuousAt (ball_mem_nhds _ hr)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds _ hr)] with w hw hB
    exact hGe ⟨hB,hw⟩
  exact ⟨hgd,hgi,hgm,r,hr,G,hG,hGe,hGr,tendsto_nhds_unique (hGlim.comp hv) hTip⟩

end IGBlueprint.Lib.N25_6
