import IGBlueprint.Lib.N4_1AmbientLaunchLocalMeanData
import IGBlueprint.Lib.N4_1AmbientLaunchReferenceCancellation
import IGBlueprint.Lib.N4_1AmbientLocalOriginalMean
import IGBlueprint.Lib.N4_1AmbientPointReferenceRead
import IGBlueprint.Lib.N4_1ControlSuccess
import IGBlueprint.Lib.N4_1ProtectedChartRestrict

set_option autoImplicit false
noncomputable section
open Classical Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage Zhan.Retarget InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N4_1
open N61_1 Sec2 Sec2.Assembly2 InteractingSLE.Ito InteractingSLE.Ito.GenCont N2_2Ito N2_2Adapt N2_2Integrand N4_1Cut

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] [F.IsRightContinuous]
    {β : ℝ≥0 → Ω → ℝ} {T τ : Ω → ℝ≥0} {X : Ω → Stage}

set_option maxHeartbeats 2500000 in
theorem ambient_launch_global_mean {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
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
    (hTstop : IsStoppingTime F (stopE T))
    (p₀ : ∀ ω, ProtectedChartGeometry (fun t : ℝ => (X ω).W t.toNNReal) (T ω)
      (A.wall x) (A.wall L) (A.wall R)
      (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))
      (mapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))))
    {a₀ : ℂ → ℝ} (ξ ξ' ξ₀ : HTest) {M₀ : Ω → ℝ}
    (hFull : TendstoInMeasure P (predSum (stoppedProcess β (stopE T)) (ambientTestedPoisson (drvW X) T ξ))
      atTop (fun ω => against (A.word.mean q) ξ-M₀ ω))
    {F₀ : Sph → Sph} (hFc : ContinuousOn F₀ (closure (onSphere N.inner.inside)))
    (hFi : InjOn F₀ (closure (onSphere N.inner.inside)))
    {c : ℝ≥0} (hc : c≠0)
    {R₀ : Curve → ℝ≥0∞ × (ℝ≥0 → ℝ)} (hR : Measurable R₀) (hRc : ∀ d, Continuous (R₀ d).2)
    (hRread : ∀ (a : Stage) (s : ℝ≥0), a.generated → Continuous a.W → a.W 0=0 → 0<s →
        (s:ℝ≥0∞)≤a.life → (∀ t<s, pt (a.η t)∉F₀ '' N.inner.edge.trace) →
        ((s:ℝ≥0∞)=a.life ∨ pt (a.η s)∈F₀ '' N.inner.edge.trace) →
        (a.path.through (F₀ '' N.inner.edge.trace)).trace⊆F₀ '' closure (onSphere N.inner.inside) →
        R₀ (referenceRecord N F₀ a.path)=((s:ℝ≥0∞),fun t => a.W (min t s)))
    {j : Curve → ℝ} (hj : Measurable j)
    (hpush₀ : ∀ f, against f ξ₀=against (fun z => f (z/(√(c:ℝ):ℂ))) ξ') :
    let K := H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
    let φ := mapOut K
    let u := prefixWord A.word eL eR (initialRealChart (A.wall x) φ)
    let J := H∩(Sec7.targetChange (A.wall x)) ⁻¹' Kᶜ
    let d₀ := recordImageValue (A.wall x) K (fun _ => 0) 0
    let ψ := fun z => φ (Sec7.targetChange (A.wall x) z)-(d₀:ℂ)
    let G := targetPhysicalChart A x φ
    let v := wdil (√(c:ℝ))⁻¹ u
    let Z := fun ω => A.segment N (X ω).path
    let d := fun ω z => if z∉fwdHull (Ito.rpath (X ω).W) (T ω) then
      ambientReferenceActiveMean q v R₀ (Z ω) (ψ z/(√(c:ℝ):ℂ))-
      ambientActiveMean q A.word (drvW X) (drvL A.word X) (drvR A.word X) T ω z-chi q*a₀ z
      else 0
    MeasurableSet J → ContinuousOn ψ J → MapsTo ψ J H → ContinuousOn a₀ J →
    (∀ z∈J, ArgOf (a₀ z) (deriv (φ ∘ Sec7.targetChange (A.wall x)) z)) →
    Tendsto a₀ (𝓝[H] (A.wall L:ℂ)) (𝓝 0) → tsupport ξ⊆J →
    (∀ f, against f ξ'=against (f ∘ ψ) ξ) →
    EqOn F₀ (dilation (√(c:ℝ))⁻¹ ∘ G) (closure (onSphere N.inner.inside)) →
    TendstoInMeasure ((chordal q u).map (referenceRecord N G))
      (ambientReferenceSum q v R₀ ξ₀) atTop j →
    ∀ᵐ ω ∂P, Integrable (fun z => d ω z*ξ z) ∧
      M₀ ω=against (u.mean q) ξ'-chi q*against a₀ ξ-j (Z ω)-against (d ω) ξ := by
  intro K φ u J d₀ ψ G v Z d hJm hψc hψH ha₀c ha₀ ha₀lim hξ hpush hFG hν
  let W := drvW X
  have hWc (ω : Ω) : Continuous (W · ω) := (hX ω).2.1.1
  have hW0 (ω : Ω) : W 0 ω=0 := (hX ω).2.2.1
  have hW : Adapted F W := ambient_frozen_adapted hF hE.2.1
    (fun t => (N4_1Stage.measurable_W_at t).comp hXm)
    (ae_of_all _ fun ω => ⟨(hX ω).2.2.2,hWc ω,fun t ht => ((hX ω).2.1.2.2.2 t ht).1⟩)
  have hφ : IsMapOut K φ := ConformalImage.isMapOut_mapOut hK
  obtain ⟨ha,_,hra,_,_,_,_,_,_⟩ := launch_initial_chart_data hN hA hx hL hLi hRi hRx
  let Y₀ := fun t ω => recordControlEnvelope q (A.wall x) K A.word.xL A.word.ρL A.word.xR A.word.ρR
    (Fin.castLEEmb eL) (Fin.castLEEmb eR) (W · ω) (T ω) t
  let B₀ := recordControlEnvelope q (A.wall x) K A.word.xL A.word.ρL A.word.xR A.word.ρR
    (Fin.castLEEmb eL) (Fin.castLEEmb eR) (fun _ => 0) 0 0
  have hTstop' : IsStoppingTime F (fun ω => (T ω:WithTop ℝ≥0)) := by
    intro t
    convert hTstop t using 1
    ext ω
    simp [stopE]
  have hY₀ : StoppedScalarRead F T Y₀ := (record_control_reads hW hWc hW0 hTstop' ha hl hr hra hK hφ p₀
    q A.word.xL A.word.ρL A.word.xR A.word.ρR (Fin.castLEEmb eL) (Fin.castLEEmb eR) hXL hXR hLo hRo).2
  have hBinit (ω : Ω) : Y₀ 0 ω≤B₀ := (recordControlEnvelope_zero (hW0 ω) q (A.wall x) K
    A.word.xL A.word.ρL A.word.xR A.word.ρR (Fin.castLEEmb eL) (Fin.castLEEmb eR) (T ω)).le
  have hBnon : 0≤B₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let τ := fun n : ℕ => fun ω : Ω => recordControlStop (T ω) ((n:ℝ≥0)+1) (B₀+(n:ℝ)+1) (Y₀ · ω)
  obtain ⟨hτst,_,hτle,hτpos,hτbound,hCover⟩ := exact_recordControlStops hTstop' hY₀.adapted.adapted
    hY₀.continuous hY₀.frozen hBinit
  obtain ⟨hGc,hGi,_,_⟩ := target_physical_chart hN hA hx hL hLi hRi hRx hK hφ
  have hTm := ENNReal.measurable_toNNReal.comp hTstop.measurable'
  have hAll (n : ℕ) : ∀ᵐ ω ∂P, τ n ω=T ω → Integrable (fun z => d ω z*ξ z) ∧
      M₀ ω=against (u.mean q) ξ'-chi q*against a₀ ξ-j (Z ω)-against (d ω) ξ := by
    let Bn := B₀+(n:ℝ)+1
    have hNn : 1≤Bn := by dsimp [Bn]; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hτB (ω : Ω) : (τ n ω:ℝ)≤Bn := by
      have h := NNReal.coe_le_coe.2 (hτle n ω).2
      dsimp [Bn]
      push_cast at h
      linarith
    let p := fun ω => (p₀ ω).restrict (hτle n ω).1
    have hbound (ω : Ω) (t : ℝ≥0) (ht : t≤τ n ω) :
        recordControlEnvelope q (A.wall x) K A.word.xL A.word.ρL A.word.xR A.word.ρR
          (Fin.castLEEmb eL) (Fin.castLEEmb eR) (W · ω) (τ n ω) t≤Bn := by
      have hb := hτbound n ω t ht
      change Y₀ t ω≤Bn at hb
      have hmin : min t (T ω)=t := min_eq_left (ht.trans (hτle n ω).1)
      simp only [Y₀,recordControlEnvelope,hmin] at hb
      simpa only [recordControlEnvelope,min_eq_left ht] using hb
    have hσ : IsStoppingTime F (stopE (τ n)) := by
      intro t
      convert hτst n t using 1
      ext ω
      change ((τ n ω:ℝ≥0∞)≤(t:ℝ≥0∞)) ↔ ((τ n ω:WithTop ℝ≥0)≤(t:WithTop ℝ≥0))
      exact ENNReal.coe_le_coe.trans WithTop.coe_le_coe.symm
    obtain ⟨Mloc,hOld,hLocal⟩ := ambient_local_original_mean hE.1 hβc hW hWc hW0
      (fun ω => (hX ω).1.1) hσ (fun ω => (ENNReal.coe_le_coe.2 (hτle n ω).1).trans (hTl ω))
      hTm ξ (against (A.word.mean q) ξ) hFull
    obtain ⟨Q,hQ,F',Y,B,S,Jref,hRc',hFu,hYm,hYlaw,hYE,hBc,hYg,hS,hSle,_,hBK,hJref,hRef,hInt,hEq,hSuc⟩ :=
      ambient_launch_local_mean_full_data hN hA hx hL hLi hRi hRx hl hr hK hq eL eR hXL hXR hLo hRo hWord
        hF hXm hX hE hpath hT hTl hbefore hterminal hβc (hτst n) (fun ω => hτpos n ω (hT ω))
        (fun ω => (hτle n ω).1) p hNn hτB hbound ξ ξ' hOld hJm hψc hψH ha₀c ha₀ ha₀lim hξ hpush
    haveI := hQ.isProb
    letI := hRc'
    let E := {ω | τ n ω=T ω}
    have hEm : MeasurableSet E := measurableSet_eq_fun (ENNReal.measurable_toNNReal.comp hσ.measurable') hTm
    have hSuc' : ∀ᵐ ω ∂Q, ω∈E → referenceRecord N G (Y ω).path=Z ω ∧
      (∀ t<S ω, pt ((Y ω).η t)∉G '' N.inner.edge.trace) ∧
      ((S ω:ℝ≥0∞)=(Y ω).life ∨ pt ((Y ω).η (S ω))∈G '' N.inner.edge.trace) ∧
      ((Y ω).path.through (G '' N.inner.edge.trace)).trace⊆G '' closure (onSphere N.inner.inside) := hSuc
    have hCancel := ambient_launch_reference_cancellation hN hFc hFi hGc hGi hc hq hFG hFu hYm hYlaw
      hYE hBc hYg hS (T:=Bn.toNNReal) (fun ω => ⟨(hSle ω).1,(hSle ω).2.1,
        NNReal.coe_le_coe.1 (by rw [Real.coe_toNNReal _ (zero_le_one.trans hNn)]; exact (hSle ω).2.2)⟩)
      (zero_le_one.trans hNn) hBK hEm hSuc' hR hRc hRread ξ' ξ₀ hpush₀ hj hRef hν
    have hRead : ∀ᵐ ω ∂Q, ω∈E →
      R₀ (Z ω)=(((S ω/c:ℝ≥0):ℝ≥0∞),fun t => (sdil c (Y ω)).W (min t (S ω/c))) := by
      filter_upwards [hSuc'] with ω h hω
      obtain ⟨he,hbe,hterm,hsupp⟩ := h hω
      rw [←he]
      exact ambient_reference_dilation_record hN hFc hFi hGc hGi hc hFG hRread (hYg ω).1
        (hYg ω).2.1.1 (hYg ω).2.2.1 (hSle ω).1 (hSle ω).2.1 hbe hterm hsupp
    have hPoint := ambient_point_reference_read (w:=A.word) (σ:=τ n) hc (fun ω => (hX ω).2.1.1) hYE
      (fun ω => (hYg ω).2.1) (fun ω => ⟨(hSle ω).1,(hSle ω).2.1⟩) hRead inter_subset_left hψH a₀
    filter_upwards [hQ.ac'.ae_le hCancel,hQ.ac'.ae_le hPoint,hQ.ac'.ae_le hInt,hQ.ac'.ae_le hEq,hLocal] with ω hr hp hi he hl hω
    have hfun : (fun z => ambientPointTarget q A.word u (drvW X) (drvW Y) (drvL A.word X) (drvR A.word X)
        (drvL u Y) (drvR u Y) (τ n) S J ψ a₀ (ω,z)*ξ z)=(fun z => d ω z*ξ z) := by
      funext z
      by_cases hz : z∈J
      · rw [hp hω z hz]
        simp only [d,v,ambientActiveMean,ambientLiveLog,hω]
        rfl
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hξ h)),mul_zero,mul_zero]
    refine ⟨hfun ▸ hi,?_⟩
    rw [←hl hω,he,hr hω]
    congr 1
    exact congrArg (fun f : ℂ → ℝ => ∫ z,f z) hfun
  filter_upwards [ae_all_iff.2 hAll] with ω hw
  obtain ⟨n,hn⟩ := (hCover ω).exists
  exact hw n hn

end IGBlueprint.Lib.N4_1
