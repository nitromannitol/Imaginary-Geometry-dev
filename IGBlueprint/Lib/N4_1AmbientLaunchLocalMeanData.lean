import IGBlueprint.Lib.N4_1LaunchLocalComparison
import IGBlueprint.Lib.N4_1AmbientRecordControls
import IGBlueprint.Lib.N4_1AmbientRecordPrefixVersion
import IGBlueprint.Lib.N4_1AmbientStageVersion
import IGBlueprint.Lib.N4_1AmbientEquivFiltration
import IGBlueprint.Lib.N4_1AmbientLocalTestedMean
import IGBlueprint.Lib.N4_1AmbientPrefixStageLoss
import IGBlueprint.Lib.N4_1AmbientReferenceSuccessfulCap

/-! One bounded original comparison yields the genuine reference
stage, its tested mean relation, and the exact successful observation. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage Zhan.Retarget InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N4_1
open Sec2 Sec2.Assembly2 InteractingSLE.Ito InteractingSLE.Ito.GenCont N2_2Ito N2_2Adapt N2_2Integrand N4_1Cut

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] [F.IsRightContinuous]
    {β : ℝ≥0 → Ω → ℝ} {T τ : Ω → ℝ≥0} {X : Ω → Stage}

set_option maxHeartbeats 2100000 in
theorem ambient_launch_local_mean_full_data {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    (hl : A.wall L<0) (hr : 0<A.wall R)
    (hK : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    {q : ℝ} (hq : 0<q)
    {nL nR : ℕ} (eL : nL≤A.word.left.length) (eR : nR≤A.word.right.length)
    (hXL : ∀ i : Fin nL, A.word.xL (Fin.castLE eL i)∈Icc (A.wall L) 0)
    (hXR : ∀ i : Fin nR, A.word.xR (Fin.castLE eR i)∈Icc 0 (A.wall R))
    (hLo : ∀ i, i∉range (Fin.castLEEmb eL) → A.word.xL i≤A.wall L)
    (hRo : ∀ i, i∉range (Fin.castLEEmb eR) → A.wall R≤A.word.xR i)
    (hWord : (prefixWord A.word eL eR (initialRealChart (A.wall x)
      (mapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))))).ready)
    (hF : usualAugmentation F P=F) (hXm : Measurable X)
    (hX : ∀ ω, (X ω).generated ∧ (X ω).toDrive.frozen A.word ∧ (X ω).W 0=0 ∧ 0<(X ω).life)
    (hE : IsIntegratedSLEEvolution q A.word.xL A.word.xR A.word.ρL A.word.ρR P F
      (drvW X) (drvL A.word X) (drvR A.word X) β (drvζ X))
    (hpath : ∀ ω, IsIntegratedSLEPath q A.word.xL A.word.xR A.word.ρL A.word.ρR (X ω).W
      (fun i => (X ω).toDrive.left A.word i) (fun j => (X ω).toDrive.right A.word j) (β · ω) (X ω).life)
    (hT : ∀ ω, 0<T ω) (hTl : ∀ ω, (T ω:ℝ≥0∞)≤(X ω).life)
    (hbefore : ∀ ω t, t<T ω → pt ((X ω).η t)∉A.embed '' N.inner.edge.trace)
    (hterminal : ∀ ω, (T ω:ℝ≥0∞)=(X ω).life ∨ pt ((X ω).η (T ω))∈A.embed '' N.inner.edge.trace)
    (hβc : ∀ ω, Continuous (β · ω))
    (hτ : IsStoppingTime F (fun ω => (τ ω:WithTop ℝ≥0)))
    (hτpos : ∀ ω, 0<τ ω) (hτT : ∀ ω, τ ω≤T ω)
    (p : ∀ ω, ProtectedChartGeometry (fun t : ℝ => (X ω).W t.toNNReal) (τ ω)
      (A.wall x) (A.wall L) (A.wall R)
      (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))
      (mapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))))
    {B₀ : ℝ} (hB₀ : 1≤B₀) (hτB : ∀ ω, (τ ω:ℝ)≤B₀)
    (hbound : ∀ ω t, t≤τ ω →
      recordControlEnvelope q (A.wall x) (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))
        A.word.xL A.word.ρL A.word.xR A.word.ρR (Fin.castLEEmb eL) (Fin.castLEEmb eR)
        (X ω).W (τ ω) t≤B₀)
    {a₀ : ℂ → ℝ} (ξ ξ' : HTest) {M₀ : Ω → ℝ}
    (hOld : TendstoInMeasure P (predSum (stoppedProcess β (stopE τ)) (ambientTestedPoisson (drvW X) τ ξ))
      atTop (fun ω => against (A.word.mean q) ξ-M₀ ω)) :
    let K := H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
    let φ := mapOut K
    let u := prefixWord A.word eL eR (initialRealChart (A.wall x) φ)
    let J := H∩(Sec7.targetChange (A.wall x)) ⁻¹' Kᶜ
    let d₀ := recordImageValue (A.wall x) K (fun _ => 0) 0
    let ψ := fun z => φ (Sec7.targetChange (A.wall x) z)-(d₀:ℂ)
    MeasurableSet J → ContinuousOn ψ J → MapsTo ψ J H → ContinuousOn a₀ J →
    (∀ z∈J, ArgOf (a₀ z) (deriv (φ ∘ Sec7.targetChange (A.wall x)) z)) →
    Tendsto a₀ (𝓝[H] (A.wall L:ℂ)) (𝓝 0) → tsupport ξ⊆J →
    (∀ f, against f ξ'=against (f ∘ ψ) ξ) →
    ∃ Q : Measure Ω, MathFin.IsEquivProbMeasure P Q ∧
      ∃ (F' : Filtration ℝ≥0 mΩ) (Y : Ω → Stage) (B : ℝ≥0 → Ω → ℝ)
        (S : Ω → ℝ≥0) (Jref : Ω → ℝ),
      F'.IsRightContinuous ∧ usualAugmentation F' Q=F' ∧ Measurable Y ∧
      HasLawOn Q (Stage.path ∘ Y) (chordal q u) ∧ Evolves q u Q F' (Stage.toDrive ∘ Y) B ∧
      (∀ ω, Continuous (B · ω)) ∧
      (∀ ω, (Y ω).generated ∧ (Y ω).toDrive.frozen u ∧ (Y ω).W 0=0 ∧ 0<(Y ω).life) ∧
      IsStoppingTime F' (stopE S) ∧
      (∀ ω, 0<S ω ∧ (S ω:ℝ≥0∞)≤(Y ω).life ∧ (S ω:ℝ)≤B₀) ∧
      (∀ ω, (S ω:ℝ)=(p ω).s ((p ω).C (τ ω)) ∧
        ∀ t≤S ω, (Y ω).W t=(p ω).U t-d₀ ∧
          (∀ i : Fin u.left.length, (Y ω).toDrive.left u i t=
            chartImageForces (τ ω) ((p ω).s ∘ (p ω).C)
              (fun z => canonicalChart (A.wall x) K (X ω).W z.toNNReal)
              (fun z => retainedRecordForces A.word.xL A.word.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) (X ω).W z.toNNReal)
              t (.inl (Fin.cast (prefixWord_left_length (w:=A.word) (hL:=eL) (hR:=eR) (g:=initialRealChart (A.wall x) φ)) i))-d₀) ∧
          (∀ i : Fin u.right.length, (Y ω).toDrive.right u i t=
            chartImageForces (τ ω) ((p ω).s ∘ (p ω).C)
              (fun z => canonicalChart (A.wall x) K (X ω).W z.toNNReal)
              (fun z => retainedRecordForces A.word.xL A.word.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) (X ω).W z.toNNReal)
              t (.inr (Fin.cast (prefixWord_right_length (w:=A.word) (hL:=eL) (hR:=eR) (g:=initialRealChart (A.wall x) φ)) i))-d₀)) ∧
      (∀ ω t, |B (min t (S ω)) ω|≤B₀) ∧ MemLp Jref 2 Q ∧
      TendstoInMeasure Q (predSum (stoppedProcess B (stopE S)) (ambientTestedPoisson (drvW Y) S ξ')) atTop Jref ∧
      (∀ᵐ ω ∂Q, Integrable (fun z => ambientPointTarget q A.word u (drvW X) (drvW Y) (drvL A.word X) (drvR A.word X)
          (drvL u Y) (drvR u Y) τ S J ψ a₀ (ω,z)*ξ z)) ∧
      (M₀=ᵐ[Q] fun ω => against (u.mean q) ξ'-chi q*against a₀ ξ-Jref ω-
        against (fun z => ambientPointTarget q A.word u (drvW X) (drvW Y) (drvL A.word X) (drvR A.word X)
          (drvL u Y) (drvR u Y) τ S J ψ a₀ (ω,z)) ξ) ∧
      (∀ᵐ ω ∂Q, τ ω=T ω →
        let G := targetPhysicalChart A x φ
        referenceRecord N G (Y ω).path=A.segment N (X ω).path ∧
        (∀ t<S ω, pt ((Y ω).η t)∉G '' N.inner.edge.trace) ∧
        ((S ω:ℝ≥0∞)=(Y ω).life ∨ pt ((Y ω).η (S ω))∈G '' N.inner.edge.trace) ∧
        ((Y ω).path.through (G '' N.inner.edge.trace)).trace⊆G '' closure (onSphere N.inner.inside)) := by
  intro K φ u J d₀ ψ hJm hψc hψH ha₀c ha₀ ha₀lim hξ hpush
  let W := drvW X
  have hWc (ω : Ω) : Continuous (W · ω) := (hX ω).2.1.1
  have hW0 (ω : Ω) : W 0 ω=0 := (hX ω).2.2.1
  have hp (ω : Ω) : IsIntegratedSLEPath q A.word.xL A.word.xR A.word.ρL A.word.ρR (X ω).W
      (fun i => (X ω).toDrive.left A.word i) (fun j => (X ω).toDrive.right A.word j) (β · ω) (X ω).life := by
    exact hpath ω
  have hW : Adapted F W := ambient_frozen_adapted hF hE.2.1
    (fun t => (N4_1Stage.measurable_W_at t).comp hXm)
    (ae_of_all _ fun ω => ⟨(hX ω).2.2.2,hWc ω,fun t ht => ((hX ω).2.1.2.2.2 t ht).1⟩)
  let D := fun t ω => recordSlope (A.wall x) K (W · ω) (min t (τ ω))
  let G := fun t ω => recordImageInnovation q (A.wall x) K A.word.xL A.word.ρL A.word.xR A.word.ρR
    (Fin.castLEEmb eL) (Fin.castLEEmb eR) (W · ω) (min t (τ ω))
  let I := fun t ω => recordImageClock (A.wall x) K (W · ω) (min t (τ ω))
  let C := fun t ω => recordChartDrift q (A.wall x) K A.word.xL A.word.ρL A.word.xR A.word.ρR
    (Fin.castLEEmb eL) (Fin.castLEEmb eR) (W · ω) (min t (τ ω))
  let Jc := extendedRecordClock I τ
  have hφ : IsMapOut K φ := ConformalImage.isMapOut_mapOut hK
  obtain ⟨ha,_,hra,hC,hCH,hfill,_,hCU,hclear⟩ := launch_initial_chart_data hN hA hx hL hLi hRi hRx
  have hτl (ω : Ω) : (τ ω:ℝ≥0∞)≤(X ω).life := (ENNReal.coe_le_coe.2 (hτT ω)).trans (hTl ω)
  have hβe (ω : Ω) := record_innovation_of_stopped_driver hq (hp ω) (hWc ω) (hβc ω)
    (fun i => (hX ω).2.1.2.1 .left i) (fun j => (hX ω).2.1.2.1 .right j)
    (hτpos ω) (hτl ω) (hWc ω) (fun _ _ => rfl)
  obtain ⟨Q,hQ,M,hM,hMc,hMβ,hG,hG2,hcross,hsT,hsMon,B,hB,hBc,hBr,hSstop,hInv,Y,hYm,hYlaw,hYE,hYc,hYa,hYr⟩ :=
    launch_local_comparison_full_data (W:=W) hN hA hx hL hLi hRi hRx hl hr hK hq eL eR hXL hXR hLo hRo hWord.1
      (fun ω => ⟨(hX ω).1,(hX ω).2.1⟩) hp hT hTl hbefore hterminal hW hWc (fun _ _ _ => rfl)
      hE.1 hβc hτ hτpos hτT p hB₀ hτB hbound
  haveI := hQ.isProb
  obtain ⟨hDread,hGread,hIread,hCread,hIe,hBounds,hMK,hIB⟩ := ambient_record_controls hW hWc hW0 hτ ha hl hr hra hK hφ
    p q A.word.xL A.word.ρL A.word.xR A.word.ρR (Fin.castLEEmb eL) (Fin.castLEEmb eR) hXL hXR hLo hRo hB₀ hτB hbound hβe hMβ
  have hBpos : 0<B₀ := zero_lt_one.trans_le hB₀
  let U : ℝ≥0 := B₀.toNNReal
  have hNreal : (U:ℝ)=B₀ := Real.coe_toNNReal _ hBpos.le
  have hNτ (ω : Ω) : τ ω≤U := NNReal.coe_le_coe.1 (hNreal.symm ▸ hτB ω)
  have hNI (ω : Ω) : I (τ ω) ω≤U := hNreal.symm ▸ hIB ω
  have hspeed (ω : Ω) (t : ℝ≥0) (_ : t≤τ ω) : (B₀^2)⁻¹≤D t ω^2 ∧ D t ω^2≤B₀^2 :=
    ⟨(hBounds ω t).2.2.2.1,(hBounds ω t).2.2.2.2⟩
  have hε : 0<(B₀^2)⁻¹ := inv_pos.2 (sq_pos_of_pos hBpos)
  have hε1 : (B₀^2)⁻¹≤1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (B₀-1)])
  obtain ⟨hS',hSm,hs,hsc,hac,hInv₁,hInv₂,hs0,hsi,hsm,hSb,hSN,hF',hSstop',hSreal,hSampleInv⟩ :=
    ambient_canonical_clock_data hτ hDread hIread hIe hε hε1 (sq_nonneg B₀) hspeed hsT hsMon hNτ hNI
  let aS := invClockT Jc
  let s (t : ℝ≥0) (ω : Ω) := (Jc ω t).toNNReal
  let S (ω : Ω) := (I (τ ω) ω).toNNReal
  let F' := samplingFiltration hS' hSm
  have hSread (ω : Ω) : S ω=s (τ ω) ω := by
    apply NNReal.eq
    exact (hSreal ω).trans (hsi ω (τ ω) le_rfl).symm
  have hclock (ω : Ω) (t : ℝ≥0) (ht : t≤τ ω) : (s t ω:ℝ)=(p ω).s ((p ω).C t) := by
    rw [hsi ω t ht]
    change recordImageClock (A.wall x) K (W · ω) (min t (τ ω))=_
    rw [min_eq_left ht]
    exact ((p ω).record_image_reads (hWc ω) (hW0 ω) hl hr hra hK hφ
      A.word.xL A.word.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) t ht).1
  have hSpos (ω : Ω) : 0<S ω := by
    rw [hSread ω,←hs0 ω]
    exact hs ω (hτpos ω)
  haveI : F'.IsRightContinuous := ambient_sampling_right_continuous hS' hSm hs hInv₁
  have hnull : nullSets P≤F 0 := by rw [←hF]; exact Ito.nullSets_le_usualAugmentation F P 0
  have hFusual : usualAugmentation F' Q=F' := ambient_sampling_usual_eq hS' hSm hs hInv₁
    (ambient_nullSets_equiv hQ.ac hQ.ac' ▸ hnull)
  have hYE' : Evolves q u Q F' (Stage.toDrive ∘ Y) B := by
    rw [←hFusual]
    change Evolves q u Q (usualAugmentation (samplingFiltration hS' hSm) Q) (Stage.toDrive ∘ Y) B
    rw [hF']
    exact hYE
  have hGB (ω : Ω) (t : ℝ≥0) (ht : t≤τ ω) : G t ω=B (s t ω) ω := by
    have he : s t ω=(I t ω).toNNReal := by
      simpa only [Real.toNNReal_coe] using congrArg Real.toNNReal (hsi ω t ht)
    rw [he]
    exact (hBr ω t ht).symm
  have hη (ω : Ω) : IsGeneratingTrace (W · ω) (τ ω) (X ω).η :=
    (hX ω).1.1.mono_horizon (hτl ω)
  have htrace (ω : Ω) (t : ℝ≥0) (ht : t∈Icc 0 (τ ω)) : (X ω).η t∈launchClosedCap N A :=
    (actual_launch_record_stage hN hA (hX ω).1 (hWc ω) (hT ω) (hTl ω) (hbefore ω) (hterminal ω)).2.2.2 t
      ⟨ht.1,ht.2.trans (hτT ω)⟩
  obtain ⟨_,_,_,hSample⟩ := canonical_image_sampling hτ hDread.continuous hIread hIe hε hε1 (sq_nonneg B₀) hspeed hsT hsMon
  obtain ⟨Y₀,hY₀m,hY₀⟩ := ambient_record_prefix_version hW hWc hW0 hτ ha hl hr hra hK
    hC hCH hfill hCU hclear p hη htrace q A.word eL eR hXL hXR hLo hRo I (fun _ _ => rfl) hsT hsMon
    hSstop (fun ω => (NNReal.coe_pos.2 (hSpos ω)).trans_eq (hSreal ω)) hInv hSample
  let Lcast := Fin.cast (prefixWord_left_length (w:=A.word) (hL:=eL) (hR:=eR) (g:=initialRealChart (A.wall x) φ))
  let Rcast := Fin.cast (prefixWord_right_length (w:=A.word) (hL:=eL) (hR:=eR) (g:=initialRealChart (A.wall x) φ))
  let Xf (ω : Ω) (t : ℝ) := retainedRecordForces A.word.xL A.word.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR)
    (W · ω) t.toNNReal
  let Vmark (ω : Ω) := chartImageForces (τ ω) ((p ω).s ∘ (p ω).C)
    (fun z => canonicalChart (A.wall x) K (W · ω) z.toNNReal) (Xf ω)
  let Good (ω : Ω) (y : Stage) := y.generated ∧ y.toDrive.frozen u ∧ y.W 0=0 ∧
    (S ω:ℝ≥0∞)≤y.life ∧
    ∀ t≤S ω, y.W t=(p ω).U t-(p ω).U 0 ∧
      (∀ i : Fin u.left.length, y.toDrive.left u i t=Vmark ω t (.inl (Lcast i))-(p ω).U 0) ∧
      (∀ i : Fin u.right.length, y.toDrive.right u i t=Vmark ω t (.inr (Rcast i))-(p ω).U 0)
  have hGood : ∀ᵐ ω ∂Q, Good ω (Y ω) := hYa.mono fun ω h =>
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩
  have hGood₀ (ω : Ω) : Good ω (Y₀ ω) := by
    obtain ⟨hg,hf,h0,hlife,hread⟩ := hY₀ ω
    exact ⟨hg,hf,h0,hlife.ge,hread⟩
  obtain ⟨Y',hY'm,hY'e,hY'g,hY'E⟩ := ambient_stage_version hYm hY₀m hYE'.2 hFusual hGood hGood₀
  have hY'law : HasLawOn Q (Stage.path ∘ Y') (chordal q u) := by
    have he : Stage.path ∘ Y'=ᵐ[Q] Stage.path ∘ Y := hY'e.mono fun ω h => congrArg Stage.path h
    exact ⟨hYlaw.1.congr he.symm,(Measure.map_congr he).trans hYlaw.2⟩
  have hY'good (ω : Ω) : (Y' ω).generated ∧ (Y' ω).toDrive.frozen u ∧ (Y' ω).W 0=0 ∧ 0<(Y' ω).life :=
    ⟨(hY'g ω).1,(hY'g ω).2.1,(hY'g ω).2.2.1,(ENNReal.coe_pos.2 (hSpos ω)).trans_le (hY'g ω).2.2.2.1⟩
  have hSle (ω : Ω) : (S ω:ℝ≥0∞)≤(Y' ω).life := (hY'g ω).2.2.2.1
  have hSle' (ω : Ω) : (s (τ ω) ω:ℝ≥0∞)≤(Y' ω).life := by
    rw [←hSread ω]
    exact hSle ω
  have hcent (ω : Ω) : d₀=(p ω).U 0 :=
    (record_sampled_image_eq hWc hW0 hl hr hra hK hφ p A.word.xL A.word.xR
      (Fin.castLEEmb eL) (Fin.castLEEmb eR) hInv ω).2.2.1
  have hYp (ω : Ω) (t : ℝ≥0) (ht : t ≤ s (τ ω) ω) : (Y' ω).W t=(p ω).U t-d₀ := by
    rw [hcent ω]
    exact ((hY'g ω).2.2.2.2 t (by rwa [hSread ω])).1
  have hLost : ∀ z∈J, ∀ᵐ ω ∂Q, z∈fwdHull (Ito.rpath (X ω).W) (τ ω) →
      Tendsto (fun t => ((X ω).reword A.word t.toNNReal).mean q (fwdMap (Ito.rpath (X ω).W) t z)-
        chi q*(logDerivFwd (Ito.rpath (X ω).W) t z).im-
        (((Y' ω).reword u (s t.toNNReal ω)).mean q (fwdMap (Ito.rpath (Y' ω).W) (s t.toNNReal ω) (ψ z))-
          chi q*((logDerivFwd (Ito.rpath (Y' ω).W) (s t.toNNReal ω) (ψ z)).im+a₀ z)))
        (𝓝[<] (swallowTime (Ito.rpath (X ω).W) z).toReal) (𝓝 0) := by
    intro z hz
    filter_upwards [hY'E.2.2.2.2] with ω hYEω hSw
    have h := ambient_prefix_stage_loss (X ω) (Y' ω) A.word eL eR (initialRealChart (A.wall x) φ)
      (hp ω) (hWc ω) (hW0 ω) (p ω) (hτpos ω) hl hr hra hK hφ hXL hXR hLo hRo
      (fun i => (hX ω).2.1.2.1 .left i) (fun i => (hX ω).2.1.2.1 .right i) d₀ ha₀c ha₀ ha₀lim
      (hs ω) (hclock ω) (hτl ω) (hSle' ω) (hYp ω) hYEω
    exact h (fun i t ht => by rw [hcent ω]; exact ((hY'g ω).2.2.2.2 t (by rwa [hSread ω])).2.1 i)
      (fun i t ht => by rw [hcent ω]; exact ((hY'g ω).2.2.2.2 t (by rwa [hSread ω])).2.2 i) z hz hSw
  have hDK (ω : Ω) (t : ℝ≥0) : |D t ω|≤B₀ := (hBounds ω t).1
  have hCK (ω : Ω) (t : ℝ≥0) : |C t ω|≤B₀ := (hBounds ω t).2.1
  have hDpos (ω : Ω) (t : ℝ≥0) (_ : t≤τ ω) : B₀⁻¹≤D t ω := (hBounds ω t).2.2.1
  have hD (ω : Ω) (t : ℝ≥0) (ht : t≤τ ω) : D t ω=(deriv (canonicalChart (A.wall x) K (X ω).W t) ((X ω).W t)).re := by
    simp only [D,min_eq_left ht,recordSlope,W,drvW]
  have hSU (ω : Ω) : s (τ ω) ω≤U := by
    apply NNReal.coe_le_coe.1
    rw [←hSread ω,hSreal]
    exact hNI ω
  obtain ⟨Jref,hJref,hRef,hInt,hEq⟩ := ambient_local_tested_mean_data hQ.ac hF hS' hSm hs hInv₁ hInv₂ hs0 hsc hac hsm
    (fun u => ⟨U+u,fun ω => hSb u ω⟩) hNτ hSN hSU hτ hM hMc hG hGread.continuous hGB
    hDread.adapted.adapted hDread.continuous hcross hIe hsi
    (add_nonneg hBpos.le (sq_nonneg B₀)) hBpos.le (inv_pos.2 hBpos) hBpos.le
    hMK hDK hDpos hMβ (fun t => (hCread.adapted.adapted t).mono (F.le t) le_rfl) hCread.continuous hCK
    hE hY'E hFusual hq hA.1 hWord hβc hBc hXm hY'm hX hY'good hτl
    hSle' p hl hr hra hK hφ d₀ hclock hYp hD ξ ξ' hOld
    hJm hψc hψH ha₀c hξ hpush hLost
  have hSE : S=fun ω => s (τ ω) ω := funext hSread
  have hRef' : TendstoInMeasure Q (predSum (stoppedProcess B (stopE S)) (ambientTestedPoisson (drvW Y') S ξ')) atTop Jref := by
    rw [hSE]
    exact hRef
  have hInt' : ∀ᵐ ω ∂Q, Integrable (fun z => ambientPointTarget q A.word u (drvW X) (drvW Y') (drvL A.word X) (drvR A.word X)
          (drvL u Y') (drvR u Y') τ S J ψ a₀ (ω,z)*ξ z) := by
    rw [hSE]
    exact hInt
  have hEq' : M₀=ᵐ[Q] fun ω => against (u.mean q) ξ'-chi q*against a₀ ξ-Jref ω-
        against (fun z => ambientPointTarget q A.word u (drvW X) (drvW Y') (drvL A.word X) (drvR A.word X)
          (drvL u Y') (drvR u Y') τ S J ψ a₀ (ω,z)) ξ := by
    rw [hSE]
    exact hEq
  have hGK (ω : Ω) (t : ℝ≥0) : |G t ω|≤B₀ := by
    have h := controlEnvelope_bound
      (fun (i : Fin 7) t ω => recordControlVector q (A.wall x) K A.word.xL A.word.ρL A.word.xR A.word.ρR
        (Fin.castLEEmb eL) (Fin.castLEEmb eR) (W · ω) (min t (τ ω)) i) 3 t ω
    have hh := hbound ω (min t (τ ω)) (min_le_right _ _)
    exact h.trans (by simpa only [K,W,drvW,recordControlEnvelope,min_assoc,min_self,controlEnvelope] using hh)
  have hBK (ω : Ω) (t : ℝ≥0) : |B (min t (S ω)) ω|≤B₀ := by
    let v := min t (S ω)
    have hv : s (aS v ω) ω=v := hInv₁ v ω
    have hle : aS v ω≤τ ω := (hs ω).le_iff_le.1 (show s (aS v ω) ω ≤ s (τ ω) ω from by
      rw [hv,←hSread ω]
      exact min_le_right _ _)
    change |B v ω|≤B₀
    rw [←hv,←hGB ω (aS v ω) hle]
    exact hGK ω _
  refine ⟨Q,hQ,F',Y',B,S,Jref,inferInstance,hFusual,hY'm,hY'law,⟨hQ.isProb,hY'E⟩,hBc,hY'good,
    hSstop',fun ω => ⟨hSpos ω,hSle ω,(hSreal ω).trans_le (hIB ω)⟩,?_,hBK,hJref,hRef',hInt',hEq',?_⟩
  · intro ω
    refine ⟨by rw [hSread ω]; exact hclock ω (τ ω) le_rfl,fun t ht => ?_⟩
    rw [hcent ω]
    exact (hY'g ω).2.2.2.2 t ht
  · filter_upwards [hYa,hYr,hY'e] with ω hy hr he hsuccess
    obtain ⟨zg,hzg,hzW,hz0,hzp,hzf,hzfr,hzpath,hztrace,hzlife,hzWcon,hzfull⟩ := hr
    have hrecord := (hzfull hsuccess).2
    have htrace' (t : ℝ≥0) (ht : t∈Icc 0 (T ω)) :
        (Y ω).η (s t ω)=targetInitialChart (A.wall x) φ ((X ω).η t) := by
      have ht' : t≤τ ω := hsuccess.symm ▸ ht.2
      have he' : s t ω=((p ω).s ((p ω).C t)).toNNReal := by rw [←hclock ω t ht',Real.toNNReal_coe]
      rw [he']
      exact hy.2.2.2.2.2.2.1 t ht'
    have hcap : ((s (T ω) ω):ℝ≥0∞)≤(Y ω).life := by rw [←hsuccess,←hSread]; exact hy.2.2.2.2.1
    have hkill (h : (T ω:ℝ≥0∞)=(X ω).life) : (Y ω).life=s (T ω) ω := by
      rw [←hsuccess,←hSread]
      exact hy.2.2.2.2.2.2.2 hsuccess h
    obtain ⟨_,hBbefore,hBterm,hBsupport⟩ := ambient_reference_successful_cap hN hA hx hL hLi hRi hRx hK hφ
      (hX ω).1 (hWc ω) hy.1 (hYc ω).1 (hT ω) (hTl ω) (hbefore ω) (hterminal ω)
      (hsc ω).continuousOn ((hs ω).strictMonoOn _) (hs0 ω) hcap htrace' hkill
    rw [he,hSread ω,hsuccess]
    exact ⟨hrecord,hBbefore,hBterm,hBsupport⟩

set_option maxHeartbeats 2100000 in
theorem ambient_launch_local_mean_data {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    (hl : A.wall L<0) (hr : 0<A.wall R)
    (hK : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    {q : ℝ} (hq : 0<q)
    {nL nR : ℕ} (eL : nL≤A.word.left.length) (eR : nR≤A.word.right.length)
    (hXL : ∀ i : Fin nL, A.word.xL (Fin.castLE eL i)∈Icc (A.wall L) 0)
    (hXR : ∀ i : Fin nR, A.word.xR (Fin.castLE eR i)∈Icc 0 (A.wall R))
    (hLo : ∀ i, i∉range (Fin.castLEEmb eL) → A.word.xL i≤A.wall L)
    (hRo : ∀ i, i∉range (Fin.castLEEmb eR) → A.wall R≤A.word.xR i)
    (hWord : (prefixWord A.word eL eR (initialRealChart (A.wall x)
      (mapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))))).ready)
    (hF : usualAugmentation F P=F) (hXm : Measurable X)
    (hX : ∀ ω, (X ω).generated ∧ (X ω).toDrive.frozen A.word ∧ (X ω).W 0=0 ∧ 0<(X ω).life)
    (hE : IsIntegratedSLEEvolution q A.word.xL A.word.xR A.word.ρL A.word.ρR P F
      (drvW X) (drvL A.word X) (drvR A.word X) β (drvζ X))
    (hpath : ∀ ω, IsIntegratedSLEPath q A.word.xL A.word.xR A.word.ρL A.word.ρR (X ω).W
      (fun i => (X ω).toDrive.left A.word i) (fun j => (X ω).toDrive.right A.word j) (β · ω) (X ω).life)
    (hT : ∀ ω, 0<T ω) (hTl : ∀ ω, (T ω:ℝ≥0∞)≤(X ω).life)
    (hbefore : ∀ ω t, t<T ω → pt ((X ω).η t)∉A.embed '' N.inner.edge.trace)
    (hterminal : ∀ ω, (T ω:ℝ≥0∞)=(X ω).life ∨ pt ((X ω).η (T ω))∈A.embed '' N.inner.edge.trace)
    (hβc : ∀ ω, Continuous (β · ω))
    (hτ : IsStoppingTime F (fun ω => (τ ω:WithTop ℝ≥0)))
    (hτpos : ∀ ω, 0<τ ω) (hτT : ∀ ω, τ ω≤T ω)
    (p : ∀ ω, ProtectedChartGeometry (fun t : ℝ => (X ω).W t.toNNReal) (τ ω)
      (A.wall x) (A.wall L) (A.wall R)
      (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))
      (mapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))))
    {B₀ : ℝ} (hB₀ : 1≤B₀) (hτB : ∀ ω, (τ ω:ℝ)≤B₀)
    (hbound : ∀ ω t, t≤τ ω →
      recordControlEnvelope q (A.wall x) (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))
        A.word.xL A.word.ρL A.word.xR A.word.ρR (Fin.castLEEmb eL) (Fin.castLEEmb eR)
        (X ω).W (τ ω) t≤B₀)
    {a₀ : ℂ → ℝ} (ξ ξ' : HTest) {M₀ : Ω → ℝ}
    (hOld : TendstoInMeasure P (predSum (stoppedProcess β (stopE τ)) (ambientTestedPoisson (drvW X) τ ξ))
      atTop (fun ω => against (A.word.mean q) ξ-M₀ ω)) :
    let K := H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
    let φ := mapOut K
    let u := prefixWord A.word eL eR (initialRealChart (A.wall x) φ)
    let J := H∩(Sec7.targetChange (A.wall x)) ⁻¹' Kᶜ
    let d₀ := recordImageValue (A.wall x) K (fun _ => 0) 0
    let ψ := fun z => φ (Sec7.targetChange (A.wall x) z)-(d₀:ℂ)
    MeasurableSet J → ContinuousOn ψ J → MapsTo ψ J H → ContinuousOn a₀ J →
    (∀ z∈J, ArgOf (a₀ z) (deriv (φ ∘ Sec7.targetChange (A.wall x)) z)) →
    Tendsto a₀ (𝓝[H] (A.wall L:ℂ)) (𝓝 0) → tsupport ξ⊆J →
    (∀ f, against f ξ'=against (f ∘ ψ) ξ) →
    ∃ Q : Measure Ω, MathFin.IsEquivProbMeasure P Q ∧
      ∃ (F' : Filtration ℝ≥0 mΩ) (Y : Ω → Stage) (B : ℝ≥0 → Ω → ℝ)
        (S : Ω → ℝ≥0) (Jref : Ω → ℝ),
      F'.IsRightContinuous ∧ usualAugmentation F' Q=F' ∧ Measurable Y ∧
      HasLawOn Q (Stage.path ∘ Y) (chordal q u) ∧ Evolves q u Q F' (Stage.toDrive ∘ Y) B ∧
      (∀ ω, Continuous (B · ω)) ∧
      (∀ ω, (Y ω).generated ∧ (Y ω).toDrive.frozen u ∧ (Y ω).W 0=0 ∧ 0<(Y ω).life) ∧
      IsStoppingTime F' (stopE S) ∧
      (∀ ω, 0<S ω ∧ (S ω:ℝ≥0∞)≤(Y ω).life ∧ (S ω:ℝ)≤B₀) ∧
      (∀ ω t, |B (min t (S ω)) ω|≤B₀) ∧ MemLp Jref 2 Q ∧
      TendstoInMeasure Q (predSum (stoppedProcess B (stopE S)) (ambientTestedPoisson (drvW Y) S ξ')) atTop Jref ∧
      (M₀=ᵐ[Q] fun ω => against (u.mean q) ξ'-chi q*against a₀ ξ-Jref ω-
        against (fun z => ambientPointTarget q A.word u (drvW X) (drvW Y) (drvL A.word X) (drvR A.word X)
          (drvL u Y) (drvR u Y) τ S J ψ a₀ (ω,z)) ξ) ∧
      (∀ᵐ ω ∂Q, τ ω=T ω →
        let G := targetPhysicalChart A x φ
        referenceRecord N G (Y ω).path=A.segment N (X ω).path ∧
        (∀ t<S ω, pt ((Y ω).η t)∉G '' N.inner.edge.trace) ∧
        ((S ω:ℝ≥0∞)=(Y ω).life ∨ pt ((Y ω).η (S ω))∈G '' N.inner.edge.trace) ∧
        ((Y ω).path.through (G '' N.inner.edge.trace)).trace⊆G '' closure (onSphere N.inner.inside)) := by
  intro K φ u J d₀ ψ hJm hψc hψH ha₀c ha₀ ha₀lim hξ hpush
  obtain ⟨Q,hQ,F',Y,B,S,Jref,hRc,hFu,hYm,hYlaw,hYE,hBc,hYg,hS,hSle,_,hBK,hJref,hRef,_,hEq,hSuc⟩ :=
    ambient_launch_local_mean_full_data hN hA hx hL hLi hRi hRx hl hr hK hq eL eR hXL hXR hLo hRo hWord hF hXm hX
      hE hpath hT hTl hbefore hterminal hβc hτ hτpos hτT p hB₀ hτB hbound ξ ξ' hOld
      hJm hψc hψH ha₀c ha₀ ha₀lim hξ hpush
  exact ⟨Q,hQ,F',Y,B,S,Jref,hRc,hFu,hYm,hYlaw,hYE,hBc,hYg,hS,hSle,hBK,hJref,hRef,hEq,hSuc⟩

end IGBlueprint.Lib.N4_1
