import IGBlueprint.Lib.N25_6Generic24_1
import IGBlueprint.Lib.N25_6TubeConditionalData
import IGBlueprint.Lib.N25_6TubeTilt
import IGBlueprint.Lib.N25_6TubeFiltrationStop
import IGBlueprint.Lib.N25_6UniformTubeTarget
import IGBlueprint.Lib.N25_6TubeTrace

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N24_1 ChartPath InteractingSLE InteractingSLE.MartChar
  InteractingSLE.MartChar.RealFlow InteractingSLE.Sec7.PhaseSelFull
open QuantumZipper

/-- The actual arbitrary inner-edge read under the whole-field tilt has
the stopped legal-word chordal evolution, the identical conditional
field character, and the original projection test in its marked
chordal-time filtration. -/
theorem exists_tube_evolution {q b C : ℝ} (hq : 0<q) {o : Opening} {N : Nest} (hu : o.usable N)
    {J : Measure DiskPair} (hDS : DiskSurvival q b C o.a J) :
    ∃ (Bnd : ℝ) (Q : Measure DiskPair) (_ : IsProbabilityMeasure Q)
      (F : DiskPair→HField),Equivalent Q J∧Measurable F∧Q.map F=o.word.field q∧
      (∀ x,restrictField N.middle.inside (F x)=(o.toWindow N q b C x).2)∧
      let cfg : TubeClockConfig o := ⟨Bnd,edgeClockM o N,measurable_edgeClockM o N⟩
      ∃ (hEquiv : Equivalent Q J),
      let 𝓕 := tubeFiltration cfg hq hu.1 hDS hEquiv
      let W : ℝ≥0→DiskPair→ℝ := fun s x=>tubeDrvM cfg x.1 s
      let VL : Fin o.word.left.length→ℝ≥0→DiskPair→ℝ := fun j s x=>tubeVLm cfg j s x.1
      let VR : Fin o.word.right.length→ℝ≥0→DiskPair→ℝ := fun j s x=>tubeVRm cfg j s x.1
      let V : DiskPair→ℝ≥0 := fun x=>tubeStopCap cfg x.1
      (∀ s : ℝ≥0,∀ᵐ x∂Q,H∩o.f ⁻¹' (x.1.dom (tubeTauCh cfg s x.1))=
        H\fwdHull (wpath W x) (min s (V x))) ∧
      (∀ᵐ x∂Q,0<cfg.time x.1∧cfg.time x.1=o.exitClock N x.1∧
        0<V x∧IsGeneratingTrace (fun s=>W s x) (V x:ℝ≥0∞) (tubeTrace cfg x.1)∧
        (∀ s<V x,pt (tubeTrace cfg x.1 s)∉N.inner.edge.trace)∧
        pt (tubeTrace cfg x.1 (V x))∈N.inner.edge.trace) ∧
      (∀ s : ℝ≥0,
        let A := fun x=>H\fwdHull (wpath W x) (min s (V x))
        ProjectionTest Q (𝓕 s) F (o.word.mean q) A ∧
        ∀ η : HTest,∀ᵐ x∂Q,tsupport (η : ℂ→ℝ)⊆A x→
          condExp (𝓕 s) Q (fun y=>cis (F y η)) x=
            charGaussian (∫ z,coupProc q o.word.ρL o.word.ρR W VL VR z (min s (V x)) x*η z)
              (greenCov (A x) η η)) ∧
      ∃ (Ω₀ : Type) (m₀ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₀)
        (𝓦 : Filtration ℝ≥0 m₀) (B : ℝ≥0→DiskPair×Ω₀→ℝ),
        Sec2.IsSLEEvolutionUpTo q o.word.xL o.word.xR o.word.ρL o.word.ρR
          (Q.prod P₀) (WholeField.prodFiltration 𝓕 𝓦)
          (fun s p=>W s p.1) (fun j s p=>VL j s p.1) (fun j s p=>VR j s p.1)
          B (fun p=>(V p.1:ℝ≥0∞)) := by
  let K := closure (points N.inner.inside)
  have hN := hu.2.1
  have hz : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  have hK : IsCompact K := N4_1.isCompact_closure_cap hN.1
  have hKouter : K⊆closure (points N.outer.inside) :=
    (closure_mono (N4_1.points_subset_of_onSphere hN.2.2.2.1.2.2.1)).trans
      (closure_mono (N4_1.middle_subset_outer hN))
  have hTarget : o.z∉K := fun h=>hu.2.2 (hKouter h)
  have hKconn : IsPreconnected (H\K) := by
    have he : H\fillH K=H\K := by rw [fill_closed_cap hN.1];ext z;simp;tauto
    rw [←he]
    exact HalfPlaneSep.isPreconnected_H_diff_fillH hK.isClosed hK.isBounded
  obtain ⟨R₀,hR₀⟩ := hK.isBounded.exists_norm_le
  let R := |R₀|+1
  have hR : 0<R := by dsimp [R];positivity
  have hKball : K⊆closedBall (0:ℂ) R := fun z hz=>
    mem_closedBall_zero_iff.2 ((hR₀ z hz).trans (by dsimp [R];linarith [le_abs_self R₀]))
  obtain ⟨δ,M,hδ,hM,hBounds⟩ := uniform_tube_target hN.1 hz hTarget
  let Bnd := (M+12*R)/δ+1
  let cfg : TubeClockConfig o := ⟨Bnd,edgeClockM o N,measurable_edgeClockM o N⟩
  obtain ⟨L,χ,hLc,hLd,hLe,hLreal,hχ,hχK,-,hPlateau,hSupp,hLoc,Q,hQP,hEquiv,hLaw,hRead,hCond⟩ :=
    exists_tube_tilt hq hu hDS
  letI := hQP
  let S := fun z=>χ z*tubeTargetDiff (o.a.strength q) b o.z L z
  let F := tiltedFieldOfShift o q C S hz
  have hF : Measurable F := measurable_tiltedFieldOfShift o q C S hz
  let 𝓕 := tubeFiltration cfg hq hu.1 hDS hEquiv
  let W : ℝ≥0→DiskPair→ℝ := fun s x=>tubeDrvM cfg x.1 s
  let VL : Fin o.word.left.length→ℝ≥0→DiskPair→ℝ := fun j s x=>tubeVLm cfg j s x.1
  let VR : Fin o.word.right.length→ℝ≥0→DiskPair→ℝ := fun j s x=>tubeVRm cfg j s x.1
  let V : DiskPair→ℝ≥0 := fun x=>tubeStopCap cfg x.1
  have hPath_J : ∀ᵐ x∂J,
      x.1.life=⊤ ∧ x.1.valid ∧ Continuous x.1.W ∧ (∀ i,Continuous (x.1.V i)) ∧
      x.1.W 0=o.a.w ∧ (∀ i : o.a.Idx,x.1.V i.val 0=o.a.v i) ∧
      (∀ i : o.a.Idx,GapOn (fun s=>x.1.W s.toNNReal) (fun s=>x.1.gap o.a i s.toNNReal)
        (cfg.time x.1:ℝ))∧
      ∀ t≤ cfg.time x.1,o.inv (x.1.tip t)∈K := by
    have hrad := ae_of_ae_map measurable_fst.aemeasurable
      (hDS.2.1.1.symm ▸ ae_radial_solves_all (μ:=b/Real.sqrt q) hq hu.1.1)
    have hp := ae_of_ae_map measurable_fst.aemeasurable (survivor_tube_paths hq hu hDS)
    filter_upwards [hDS.2.2.1,hrad,hp] with x hl hr hp
    obtain ⟨hc,hrm,hD,h0,hEsc⟩ := hp
    have hTime : cfg.time x.1=o.exitClock N x.1 := edgeClockM_eq_of_escape o N hu hc hrm hD h0 hEsc
    have hTrace := (opening_first_hit_of_escape o N hN hz hu.2.2 x.1 hc hD h0 hEsc).2.2.2
    exact ⟨hl,hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,
      fun i=>hr.2.2.2.2.2 i (cfg.time x.1) (by rw [hl];exact le_top),
      fun t ht=>(hTrace t (hTime ▸ ht)).1⟩
  have hPath_Q := Filter.Eventually.filter_mono hEquiv.1.ae_le hPath_J
  have hTrace_Q : ∀ᵐ x∂Q,0<cfg.time x.1∧cfg.time x.1=o.exitClock N x.1∧
      0<V x∧IsGeneratingTrace (fun s=>W s x) (V x:ℝ≥0∞) (tubeTrace cfg x.1)∧
      (∀ s<V x,pt (tubeTrace cfg x.1 s)∉N.inner.edge.trace)∧
      pt (tubeTrace cfg x.1 (V x))∈N.inner.edge.trace := by
    have hp := ae_of_ae_map measurable_fst.aemeasurable (survivor_tube_paths hq hu hDS)
    filter_upwards [hPath_Q,hEquiv.1.ae_le hp] with x hx hp
    obtain ⟨hc,hrm,hD,h0,hEsc⟩ := hp
    have hTime : cfg.time x.1=o.exitClock N x.1 := edgeClockM_eq_of_escape o N hu hc hrm hD h0 hEsc
    obtain ⟨hT,hHit,hBefore,hTrace⟩ :=
      opening_first_hit_of_escape o N hN hz hu.2.2 x.1 hc hD h0 hEsc
    have hT' : 0<cfg.time x.1 := hTime.symm ▸ hT
    have h := tube_generating_trace hu hR hδ hM hKball hKconn hTarget hBounds cfg rfl
      hx.2.1 hx.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hc h0 hT'
      (fun t ht=>hTrace t (hTime ▸ ht))
      (fun t ht=>hBefore t (hTime ▸ ht)) (hTime.symm ▸ hHit)
    exact ⟨hT',hTime,h⟩
  have hData (s : ℝ≥0) := hPath_Q.mono fun x hx=>
    tube_conditional_data (b:=b) (C:=C) hq hu hLc hLd hLe hLreal hχ hχK hPlateau hSupp hLoc hR hδ hM
      hKball hKconn hTarget hBounds cfg rfl hx.2.1 hx.1 hx.2.2.1 hx.2.2.2.1
      hx.2.2.2.2.1 hx.2.2.2.2.2.1 hx.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2 s
  have hDomains : ∀ s : ℝ≥0,∀ᵐ x∂Q,
      H∩o.f ⁻¹' (x.1.dom (tubeTauCh cfg s x.1))=H\fwdHull (wpath W x) (min s (V x)) := by
    intro s
    filter_upwards [hData s] with x hx
    rw [tube_wpath cfg hz x]
    exact hx.1
  have hHull : ∀ᵐ x∂Q,∀ s : ℝ≥0,s≤V x→fwdHull (wpath W x) s⊆closedBall (0:ℂ) R := by
    filter_upwards [hPath_Q] with x hx
    intro s hs
    have h := tube_conditional_data (b:=b) (C:=C) hq hu hLc hLd hLe hLreal hχ hχK hPlateau hSupp hLoc hR hδ hM
      hKball hKconn hTarget hBounds cfg rfl hx.2.1 hx.1 hx.2.2.1 hx.2.2.2.1
      hx.2.2.2.2.1 hx.2.2.2.2.2.1 hx.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2 s
    rw [tube_wpath cfg hz x]
    simpa [V,min_eq_left hs] using h.2.1
  have hCharProj : ∀ s : ℝ≥0,
      let A := fun x=>H\fwdHull (wpath W x) (min s (V x))
      ProjectionTest Q (𝓕 s) F (o.word.mean q) A ∧
      ∀ η : HTest,∀ᵐ x∂Q,tsupport (η : ℂ→ℝ)⊆A x→
        condExp (𝓕 s) Q (fun y=>cis (F y η)) x=
          charGaussian (∫ z,coupProc q o.word.ρL o.word.ρR W VL VR z (min s (V x)) x*η z)
            (greenCov (A x) η η) := by
    intro s A
    let τ := tubeTauCh cfg s
    have hτ := recordStop_tubeTauCh cfg hq hu.1 hDS (recordStop_edgeClockM hq hu hDS) s
    have hτ_le : ∀ᵐ x∂Q,τ x.1≤ cfg.time x.1 :=
      Filter.Eventually.of_forall fun x=>tubeTauCh_le_time cfg s x.1
    have hD := hDomains s
    let m := fun x z=>coupProc q o.word.ρL o.word.ρR W VL VR z (min s (V x)) x
    have hData' : ∀ᵐ x∂Q,
        let A' := H∩o.f ⁻¹' (x.1.dom (τ x.1))
        ∃ d : ℂ→ℝ,Harmonic A' d∧ContinuousOn (m x) A'∧
          (∀ z∈A',x.1.survivorMean o.a q b C (τ x.1) (o.f z)-o.a.harmonic q C (o.f z)-d z+
            o.word.mean q z=m x z)∧
          ∀ (ψ : HTest),tsupport (ψ : ℂ→ℝ)⊆A'→∀ η : ℕ→HTest,
            (∀ n,tsupport (η n : ℂ→ℝ)⊆A')→
            Tendsto (fun n=>greenCov A' (ψ-dirTest (η n)) (ψ-dirTest (η n))) atTop (𝓝 0)→
            Tendsto (fun n=>energy H (η n)) atTop (𝓝 (greenCov A' ψ ψ)) ∧
            Tendsto (fun n=>∫ z,S z*dirTest (η n) z) atTop (𝓝 (∫ z,(S z+d z)*ψ z)) := by
      filter_upwards [hData s] with x hx
      have hm : m x=couplingMean q (tubeDrvM cfg x.1) (min s (V x))
          (meanExt q o.word.ρL o.word.ρR (W (min s (V x)) x)
            (fun j=>VL j (min s (V x)) x) (fun j=>VR j (min s (V x)) x)) := by
        funext z
        unfold m coupProc
        rw [tube_wpath cfg hz x]
        simp only [NNReal.coe_min]
      rw [hm]
      exact hx.2.2
    have h := hCond τ hτ
    refine ⟨?_,?_⟩
    · intro n v hv u
      filter_upwards [h.1 n v hv u,hD] with x hx hd hs
      exact hx (fun i=>hd.symm ▸ hs i)
    · intro η
      have hc := condExp_tiltedField_of_projection hq hu.1 hDS hEquiv hτ cfg.time hτ_le S hLoc m hData' h.2 η
      filter_upwards [hc,hD] with x hc hd hη
      change _=charGaussian (∫ z,m x z*η z) _
      have hd' : H∩o.f ⁻¹' (x.1.dom (τ x.1))=A x := hd
      rw [←hd']
      exact hc (hd'.symm ▸ hη)
  have hW0 : ∀ x,W 0 x=0 := fun x=>tubeDrvM_zero cfg hz x.1
  have hWc : ∀ x,Continuous fun s=>W s x := fun x=>(continuous_tubeDrvM cfg hz x.1).comp NNReal.continuous_coe
  have hVLc : ∀ j x,Continuous fun s=>VL j s x := fun j x=>(N6_1.isForcePath_limg
    (continuous_tubeDrvM cfg hz x.1) (o.word.xL j)).1
  have hVRc : ∀ j x,Continuous fun s=>VR j s x := fun j x=>(InteractingSLE.MartChar.isForcePath_rightImg
    (continuous_tubeDrvM cfg hz x.1) (o.word.xR j)).1
  have hordL : ∀ x s j,VL j s x≤W s x := fun x s j=>by
    dsimp [VL,tubeVLm,W,N6_1.limg]
    have h := le_rightImg (continuous_tubeDrvM cfg hz x.1).neg (-o.word.xL j) s.2
    exact neg_le.mp h
  have hordR : ∀ x s j,W s x≤VR j s x := fun x s j=>
    le_rightImg (continuous_tubeDrvM cfg hz x.1) (o.word.xR j) s.2
  have hcomplete : ∀ A : Set DiskPair,MeasurableSet A→Q A=0→MeasurableSet[𝓕 0] A := by
    intro A hAm hAn
    refine MeasurableSpace.measurableSet_generateFrom ⟨hAm,∅,@MeasurableSet.empty _ (_),?_⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hAn] with x hx
    simp [hx]
  have hFar := far_martingales_of_conditional_chars 𝓕 hcomplete F hF hLaw R V W VL VR
    hWc hVLc hVRc hordL hordR hHull (fun s η hSupp=>by
      filter_upwards [(hCharProj s).2 η,hData s] with x hChar hx
      apply hChar
      rw [tube_wpath cfg hz x]
      exact hSupp.trans (fun z hz=>⟨hz.1,fun hm=>hz.2 (hx.2.1 hm)⟩))
  have hWa := adapted_tubeDrvM cfg hq hu.1 hDS hEquiv
  have hVLa := adapted_tubeVLm cfg hq hu.1 hDS hEquiv
  have hVRa := adapted_tubeVRm cfg hq hu.1 hDS hEquiv
  have hStop := tube_capacity_isStoppingTime hq hu hDS hEquiv Bnd
  exact ⟨Bnd,Q,hQP,F,hEquiv,hF,hLaw,hRead,hEquiv,hDomains,hTrace_Q,hCharProj,
    exists_isSLEEvolutionUpTo_of_far_martingales hq hu.1 𝓕 R hR.le
      (fun x=>tubeDrvM cfg x.1) V hW0 (fun x=>continuous_tubeDrvM cfg hz x.1)
      hWa hVLa hVRa hStop hFar⟩

end IGBlueprint.Lib.N25_6
