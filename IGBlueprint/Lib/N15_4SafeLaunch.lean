import IGBlueprint.Lib.N15_4ForwardExtension
import IGBlueprint.Lib.N5_2MapCapGeometry
import IGBlueprint.Lib.N4_6LaunchGeometry
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N6_3Arg
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N4_1Meas
import InteractingSLE.Spec.Supplement.BHMeanReal

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4
open IGBlueprint InteractingSLE ConformalImage N4_1 N5_2 N5_2L
open QuantumZipper (H Hbar fwdMap fwdMapInv fwdHull logDerivFwd)

/-- Every physical nest in the active region together with the untouched
left bank admits the actual stopped forward launch, with the continuously
normalized Loewner argument and the prescribed boundary comparison. -/
theorem safe_launch {W : ℝ→ℝ} (hW : Continuous W) (hW0 : W 0=0) {t s x p k : ℝ}
    (ht : 0 ≤ t) (hs : 0<s) (hsx : s<x) (hclear : ∀ y≤ -s,(y:ℂ)∉closure (fwdHull W t))
    (hp : fwdMap W t ((-x:ℝ):ℂ)=(p:ℂ)) {N : Nest} (hN : N.valid) {w v : Word} (hv : v.ready)
    (hSafe : ∀ z∈closure (points N.outer.inside), z-(x:ℂ)∈(H\fwdHull W t)∪Complex.ofReal '' Iio (-s))
    (hread : ∀ y∈Ioo N.outer.l N.outer.r,
      (y∈w.marks ↔ (fwdMap W t ((y-x:ℝ):ℂ)).re-p∈v.marks) ∧
      (y∉w.marks → w.heights k y=v.heights k ((fwdMap W t ((y-x:ℝ):ℂ)).re-p))) :
    let R := fun z=>reflectMapOut (fun z=>fwdMap W t z+(W t:ℂ)) z-(W t:ℂ)
    let E := fun z : ℂ=>R (z-x)-p
    let A : Launch := ⟨v,atInfinity E,fun z=>(logDerivFwd W t (z-x)).im⟩
    A.valid N ∧ (⟨w,id,fun _=>0⟩ : Launch).matchesOn N k A := by
  intro R E A
  let D := (H\fwdHull W t)∪Complex.ofReal '' Iio (-s)
  obtain ⟨hRc,hRi,hReq,hRreal,hRmono⟩ := forward_extension hW hW0 ht hs hclear
  change ContinuousOn R D at hRc
  change InjOn R D at hRi
  change EqOn R (fwdMap W t) (H\fwdHull W t) at hReq
  change ∀ y< -s,R y=fwdMap W t y ∧ (R y).im=0 at hRreal
  change StrictMonoOn (fun y : ℝ=>(R y).re) (Iio (-s)) at hRmono
  let K := closure (points N.outer.inside)
  have hCl : closure (onSphere N.outer.inside)=pt '' K := closed_cap_image hN.2.2.1
  have hEcont : ContinuousOn E K := (hRc.comp (continuous_id.sub continuous_const).continuousOn hSafe).sub continuousOn_const
  have hEi : InjOn E K := by
    intro z hz y hy he
    have he' : R (z-x)=R (y-x) := by change R (z-x)-p=R (y-x)-p at he; linear_combination he
    have hh := hRi (hSafe z hz) (hSafe y hy) he'
    linear_combination hh
  have hE0 : E 0=0 := by
    change R (0-x)-p=0
    rw [zero_sub,←Complex.ofReal_neg,(hRreal (-x) (by linarith)).1,hp,sub_self]
  have hLive (z : ℂ) (hz : z∈points N.outer.inside) : z-(x:ℂ)∈H\fwdHull W t := by
    have hh := hSafe z (subset_closure hz)
    rcases hh with hh|⟨y,hy,he⟩
    · exact hh
    · have him : 0<z.im := inside_le_hWin hN.2.2.1 hz
      have h := congrArg Complex.im he
      simp at h
      linarith
  have hEeq (z : ℂ) (hz : z∈points N.outer.inside) : E z=fwdMap W t (z-x)-p := by rw [show E z=R (z-x)-p from rfl,hReq (hLive z hz)]
  have hgD : DifferentiableOn ℂ (fun z : ℂ=>fwdMap W t (z-x)-p) (points N.outer.inside) :=
    ((QuantumZipper.FwdHolo.differentiableOn_fwdMap hW ht).comp (differentiable_id.sub_const _).differentiableOn hLive).sub_const _
  have hEd : DifferentiableOn ℂ E (points N.outer.inside) := hgD.congr hEeq
  have hLcoord : localCoord A.embed=E := funext fun z=>rfl
  have hEreal (y : ℝ) (hy : y∈N.outer.flat) : y-x< -s ∧ E y=((fwdMap W t ((y-x:ℝ):ℂ)).re-p:ℝ) := by
    have hKmem : (y:ℂ)∈K := by
      have hh := realPt_mem_closure hN.2.2.1 hy
      rw [hCl] at hh
      obtain ⟨z,hz,he⟩ := hh
      exact (OnePoint.coe_injective he) ▸ hz
    have hS := hSafe _ hKmem
    rw [←Complex.ofReal_sub] at hS
    rcases hS with hh|⟨z,hz,he⟩
    · have him : 0<(((y-x:ℝ):ℂ)).im := hh.1
      simp at him
    · have hz' := Complex.ofReal_injective he
      have hy' : y-x< -s := hz' ▸ hz
      refine ⟨hy',?_⟩
      change R ((y:ℂ)-x)-p=_
      rw [←Complex.ofReal_sub,(hRreal (y-x) hy').1]
      apply Complex.ext
      · simp
      · have h := (hRreal (y-x) hy').2
        rw [(hRreal (y-x) hy').1] at h
        simp [h,←Complex.ofReal_sub]
  have hLift : Lift (points N.outer.inside) E A.arg := by
    have hlogc : ContinuousOn (logDerivFwd W t) (H\fwdHull W t) := fun z hz=>(N6_3Arg.continuousAt_logDerivFwd hW ht hz).continuousWithinAt
    refine ⟨Complex.continuous_im.comp_continuousOn (hlogc.comp
      (continuous_id.sub continuous_const).continuousOn hLive),?_⟩
    intro z hz
    have hF := QuantumZipper.FwdHolo.hasDerivAt_fwdMap hW ht (hLive z hz)
    have hD := (hF.comp z (hasDerivAt_id z |>.sub_const (x:ℂ))).sub_const (p:ℂ)
    have hev : E=ᶠ[𝓝 z] fun y=>fwdMap W t (y-x)-p := by
      filter_upwards [N.outer.inside.isOpen.mem_nhds hz] with y hy
      exact hEeq y hy
    have hD' : HasDerivAt (fun y : ℂ=>fwdMap W t (y-x)-p) _ z := hD
    rw [hev.deriv_eq,hD'.deriv,mul_one]
    exact N4_5X.argOf_exp _
  have hA : A.valid N := by
    refine ⟨hv,congrArg pt hE0,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [hCl]
      have hVc : ContinuousOn value (pt '' K) := fun z hz=>(N4_5.continuousAt_value (by obtain ⟨a,ha,rfl⟩ := hz; exact OnePoint.coe_ne_infty a)).continuousWithinAt
      have hVm : MapsTo value (pt '' K) K := by rintro _ ⟨z,hz,rfl⟩; exact hz
      exact (OnePoint.continuous_coe.continuousOn.comp (hEcont.comp hVc hVm) (mapsTo_univ _ _)).congr (by rintro _ ⟨z,hz,rfl⟩; rfl)
    · rw [hCl]
      rintro _ ⟨z,hz,rfl⟩ _ ⟨y,hy,rfl⟩ he
      exact congrArg pt (hEi hz hy (OnePoint.coe_injective he))
    · rintro _ ⟨z,hz,rfl⟩
      refine ⟨E z,?_,rfl⟩
      rw [hEeq z hz]
      change fwdMap W t (z-x)-p∈QuantumZipper.H
      simpa [sub_eq_add_neg] using add_real_mem (QuantumZipper.FwdHolo.mapsTo_fwdMap hW ht (hLive z hz)) (-p)
    · rw [hCl]
      rintro ⟨_,⟨z,hz,rfl⟩,he⟩
      exact OnePoint.coe_ne_infty (E z) he
    · rwa [hLcoord]
    · rwa [hLcoord]
    · intro y hy z hz hyz
      change (E y).re<(E z).re
      have hyE := congrArg Complex.re (hEreal y hy).2
      have hzE := congrArg Complex.re (hEreal z hz).2
      rw [hyE,hzE,Complex.ofReal_re,Complex.ofReal_re]
      have hh := hRmono (hEreal y hy).1 (hEreal z hz).1 (by linarith)
      change (R ((y-x:ℝ):ℂ)).re<(R ((z-x:ℝ):ℂ)).re at hh
      rw [(hRreal (y-x) (hEreal y hy).1).1,(hRreal (z-x) (hEreal z hz).1).1] at hh
      exact sub_lt_sub_right hh _
    · intro y hy
      change pt (E y)=pt (((E y).re:ℝ):ℂ)
      rw [(hEreal y hy).2,Complex.ofReal_re]
  refine ⟨hA,?_⟩
  intro y hy
  have hy' := Ioo_subset_Icc_self hy
  have he := hEreal y hy'
  have hY : ((y-x:ℝ):ℂ)∉closure (fwdHull W t) := hclear _ he.1.le
  have harg : Tendsto A.arg (𝓝[points N.outer.inside] (y:ℂ)) (𝓝 0) := by
    have ht := Supp8.BHMean.tendsto_im_logDerivFwd_of_notMem_closure hW hW0 ht (y := y-x) hY
    have hT : Tendsto (fun z : ℂ=>z-x) (𝓝[points N.outer.inside] (y:ℂ)) (𝓝[H] ((y-x:ℝ):ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨by push_cast; exact (continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun z hz=>(hLive z hz).1⟩
    exact ht.comp hT
  have hwall : A.wall y=(fwdMap W t ((y-x:ℝ):ℂ)).re-p := by change (E y).re=_; rw [he.2,Complex.ofReal_re]
  refine ⟨?_,⟨0,tendsto_const_nhds,harg⟩,?_⟩
  · change y∈w.marks ↔ A.wall y∈v.marks
    rw [hwall]; exact (hread y hy).1
  · change y∉w.marks → w.heights k y=v.heights k (A.wall y)
    rw [hwall]; exact (hread y hy).2

end IGBlueprint.Lib.N15_4
