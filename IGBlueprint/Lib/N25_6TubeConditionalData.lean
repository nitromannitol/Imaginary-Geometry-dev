import IGBlueprint.Lib.N25_6TubeProjection
import IGBlueprint.Lib.N25_6TubeMean
import IGBlueprint.Lib.N25_6TubeClockSpec

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real NNReal ENNReal
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N24_1 SW WinDet ChartPath GapPath ChartAC
open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
  InteractingSLE.Sec7.PhaseSelFull QuantumZipper InteractingSLE.ConformalImage

set_option maxHeartbeats 800000 in
/-- For every actual clipped chordal cut, the radial recorded domain
is the identical surviving half-plane domain, and the arbitrary-cap
tilt supplies its actual conditional mean and projection limits. -/
theorem tube_conditional_data {q b C : ℝ} (hq : 0<q) {o : Opening} {N : Nest} (hu : o.usable N)
    {L : ℂ→ℂ} {χ : ℂ→ℝ}
    (hLc : ContinuousOn L (closure (points N.outer.inside)))
    (hLd : DifferentiableOn ℂ L (points N.outer.inside))
    (hLe : ∀ z∈closure (points N.outer.inside),Complex.exp (L z)=I*(z-o.z))
    (hLreal : ∀ x∈N.outer.flat,L x=Complex.log (I*((x:ℂ)-o.z)))
    (hχ : smooth χ) (hχK : HasCompactSupport χ)
    (hPlateau : ∃ ε>0,EqOn χ 1 (thickening ε (closure (points N.middle.inside))))
    (hSupp : tsupport χ∩H⊆points N.outer.inside)
    (hLoc : LocallyIntegrableOn (fun z=>χ z*tubeTargetDiff (o.a.strength q) b o.z L z) H)
    {R δ M : ℝ} (hR : 0<R) (hδ : 0<δ) (hM : 0<M)
    (hKball : closure (points N.inner.inside)⊆closedBall (0:ℂ) R)
    (hKconn : IsPreconnected (H\closure (points N.inner.inside)))
    (hTarget : o.z∉closure (points N.inner.inside))
    (hBounds : ∀ (W : ℝ→ℝ) (s : ℝ),Continuous W→W 0=0→0≤ s→
      fwdHull W s⊆closure (points N.inner.inside)∩H→
      δ≤(fwdMap W s o.z).im∧‖fwdMap W s o.z‖≤M)
    (cfg : TubeClockConfig o) (hcfg : cfg.bound=(M+12*R)/δ+1)
    {r : Radial} (hVal : r.valid) (hLife : r.life=⊤)
    (hWc : Continuous r.W) (hVc : ∀ i,Continuous (r.V i)) (hW0 : r.W 0=o.a.w)
    (hV0 : ∀ i : o.a.Idx,r.V i.val 0=o.a.v i)
    (hGap : ∀ i : o.a.Idx,GapOn (fun s=>r.W s.toNNReal) (fun s=>r.gap o.a i s.toNNReal) (cfg.time r:ℝ))
    (hTrace : ∀ t≤ cfg.time r,o.inv (r.tip t)∈closure (points N.inner.inside))
    (s : ℝ≥0) :
    let t := tubeTauCh cfg s r
    let c := min s (tubeStopCap cfg r)
    let W := tubeDrvM cfg r
    let VL := fun j=>tubeVLm cfg j c r
    let VR := fun j=>tubeVRm cfg j c r
    let targetMean := couplingMean q W c (meanExt q o.word.ρL o.word.ρR (W c) VL VR)
    let A := H∩o.f ⁻¹' (r.dom t)
    let uShift := fun z=>χ z*tubeTargetDiff (o.a.strength q) b o.z L z
    A=H\fwdHull W c ∧ fwdHull W c⊆closedBall (0:ℂ) R ∧
      ∃ d : ℂ→ℝ,Harmonic A d∧ContinuousOn targetMean A∧
        (∀ z∈A,r.survivorMean o.a q b C t (o.f z)-o.a.harmonic q C (o.f z)-d z+
          o.word.mean q z=targetMean z)∧
        ∀ (ψ : HTest),tsupport (ψ : ℂ→ℝ)⊆A→∀ η : ℕ→HTest,
          (∀ n,tsupport (η n : ℂ→ℝ)⊆A)→
          Tendsto (fun n=>greenCov A (ψ-dirTest (η n)) (ψ-dirTest (η n))) atTop (𝓝 0)→
          Tendsto (fun n=>energy H (η n)) atTop (𝓝 (greenCov A ψ ψ))∧
          Tendsto (fun n=>∫ z,uShift z*dirTest (η n) z) atTop (𝓝 (∫ z,(uShift z+d z)*ψ z)) := by
  intro t c W VL VR targetMean A uShift
  have hz : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  let ε := tubeEps o ((M+12*R)/δ+1)
  let w : ℝ→ℝ := fun s=>r.W s.toNNReal
  let θ := θp (o.a.w+o.pivot) ε o.pivot w
  let A' := Ap o.z.im ε o.pivot w
  let C' := Cp o.z.im ε o.pivot w
  let u := up o.z.im ε o.pivot w
  let Wc := chordDriver A' C' θ r.W u (cfg.time r:ℝ)
  obtain ⟨hY,hWin,hWc0,hStep⟩ := tube_chordal_window hR hδ hM hz hKball hKconn hTarget
    hBounds hVal hLife hWc hW0 hTrace
  have ht : t≤ cfg.time r := tubeTauCh_le_time cfg s r
  obtain ⟨hHull,-,-,-,-⟩ := hStep t ht
  have hWcc : Continuous Wc := hWin.continuous_chordDriver
  have hc0 : 0≤u t := (hWin.u_mem ⟨t.2,NNReal.coe_le_coe.2 ht⟩).1
  have hsafe := tube_safe_raw_driver cfg r hWc hVc hW0 hz (by simpa [hcfg] using hY)
  have hClock : tubeClockM cfg r=u := by simpa [hcfg] using hsafe.1
  have hDriver : W=Wc := by simpa [W,hcfg] using hsafe.2
  have hCap : u t=(c:ℝ) := by
    rw [←hClock]
    exact tubeClockM_tauCh cfg hz r s
  have hChart := tube_fwdMap_chart hz hVal hLife hWc hW0 ht hWin
  have hA : A=H\fwdHull Wc (u t) := by
    ext z
    exact ⟨fun hz=>⟨hz.1,(hChart.1 z hz.1).1 hz.2⟩,
      fun hz=>⟨hz.1,(hChart.1 z hz.1).2 hz.2⟩⟩
  have hA' : A=H\fwdHull W c := by rw [hA,hDriver,hCap]
  have hHullR : fwdHull Wc (u t)⊆closedBall (0:ℂ) R := hHull.trans (inter_subset_left.trans hKball)
  refine ⟨hA',by rw [hDriver,←hCap];exact hHullR,?_⟩
  obtain ⟨d,T,hRT,hdH,hDFar,hProj⟩ := tube_projection_data hu q b hLc hLd hLe hLreal
    hχ hχK hPlateau hSupp hLoc hWcc hWc0 hc0 (hHull.trans inter_subset_left) hR hHullR
  have hTargetD : o.z∈H\fwdHull Wc (u t) := ⟨hz,fun hm=>hTarget ((hHull hm).1)⟩
  have hδ' := (hBounds Wc (u t) hWcc hWc0 hc0 hHull).1
  have hT : 0<T := hR.trans hRT
  obtain ⟨z₀,v,hv,hFar⟩ := exists_far_anchor hT (lt_min hδ hz)
  let O := ball z₀ v
  have hOloc : ∀ z∈O,0<z.im∧z.im<δ∧z.im<o.z.im∧R<‖z‖ :=
    fun z hzO=>⟨(hFar z hzO).1,(hFar z hzO).2.1.trans_le (min_le_left _ _),
      (hFar z hzO).2.1.trans_le (min_le_right _ _),hRT.trans (hFar z hzO).2.2⟩
  let k (z : ℂ) := fwdMap Wc (u t) z+Wc (u t)
  have hk : IsMapOut (fwdHull Wc (u t)) k := isMapOut_fwdMap hWcc hWc0 hc0
  have hDiff : EqOn d (fun z=>targetDiff (o.a.strength q) b (k o.z) (k z)-
      targetDiff (o.a.strength q) b o.z z) O := by
    intro z hzO
    have h := hOloc z hzO
    have hzD : z∈H\fwdHull Wc (u t) := ⟨h.1,fun hm=>(not_le_of_gt h.2.2.2) (mem_closedBall_zero_iff.1 (hHullR hm))⟩
    exact hDFar z hzD (hFar z hzO).2.2 h.2.2.1 ((hk.im_le (isHPHull_fwdHull hWcc hc0) hzD).trans_lt (by simpa [k] using h.2.1.trans_le hδ'))
  let u_t := meanExt q o.word.ρL o.word.ρR (Wc (u t))
    (fun j=>N6_1.limg Wc (o.word.xL j) (u t)) (fun j=>rightImg Wc (o.word.xR j) (u t))
  have hMean := tube_survivorMean_eq_couplingMean (b:=b) (C:=C) hq hu.1 hVal hLife hWc hW0 hV0
    hR hδ hM hKball hKconn hTarget hBounds hTrace isOpen_ball (convex_ball _ _).isPreconnected
    (mem_ball_self hv) hOloc hGap ht
    (u_t:=u_t) (isBoundedHarmonicExtension_meanExt q o.word.ρL o.word.ρR _ _ _) hdH hDiff
  have hMeanEq : targetMean=couplingMean q Wc (u t) u_t := by
    have hD' : tubeDrvM cfg r=Wc := hDriver
    unfold targetMean u_t VL VR tubeVLm tubeVRm W
    rw [hD',←hCap]
  have hMeanCont : ContinuousOn targetMean A := by
    rw [hMeanEq,hA]
    exact (InteractingSLE.Sec7.SideHeight.harmonicOnNhd_couplingMean hWcc hc0
      (isBoundedHarmonicExtension_meanExt q o.word.ρL o.word.ρR _ _ _).1).continuousOn
  refine ⟨d,hA.symm ▸ hdH,hMeanCont,?_,?_⟩
  · rw [hMeanEq,hA]
    exact hMean
  · rw [hA]
    exact hProj

end IGBlueprint.Lib.N25_6
