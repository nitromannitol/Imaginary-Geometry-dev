import IGBlueprint.Lib.N4_1AmbientLaunchGlobalMean
import IGBlueprint.Lib.N4_1RecordImageReads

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
theorem ambient_launch_global_reference {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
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
    :
    let K := H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
    let φ := mapOut K
    let u := prefixWord A.word eL eR (initialRealChart (A.wall x) φ)
    let d₀ := recordImageValue (A.wall x) K (fun _ => 0) 0
    let G := targetPhysicalChart A x φ
    let witness := fun (ω : Ω) (t : ℝ≥0) =>
      ∃ (p : ProtectedChartGeometry (fun r : ℝ => (X ω).W r.toNNReal) t
        (A.wall x) (A.wall L) (A.wall R) K φ) (b : Stage) (S : ℝ≥0) (B : ℝ≥0 → ℝ),
      b.generated ∧ b.toDrive.frozen u ∧ b.W 0=0 ∧ 0<S ∧ (S:ℝ≥0∞)≤b.life ∧
      IsIntegratedSLEPath q u.xL u.xR u.ρL u.ρR b.W
        (fun i => b.toDrive.left u i) (fun i => b.toDrive.right u i) B b.life ∧
      (S:ℝ)=p.s (p.C t) ∧
      (∀ s≤S, b.W s=p.U s-d₀ ∧
        (∀ i : Fin u.left.length, b.toDrive.left u i s=
          chartImageForces t (p.s ∘ p.C)
            (fun z => canonicalChart (A.wall x) K (X ω).W z.toNNReal)
            (fun z => retainedRecordForces A.word.xL A.word.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) (X ω).W z.toNNReal)
            s (.inl (Fin.cast (prefixWord_left_length (w:=A.word) (hL:=eL) (hR:=eR) (g:=initialRealChart (A.wall x) φ)) i))-d₀) ∧
        (∀ i : Fin u.right.length, b.toDrive.right u i s=
          chartImageForces t (p.s ∘ p.C)
            (fun z => canonicalChart (A.wall x) K (X ω).W z.toNNReal)
            (fun z => retainedRecordForces A.word.xL A.word.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) (X ω).W z.toNNReal)
            s (.inr (Fin.cast (prefixWord_right_length (w:=A.word) (hL:=eL) (hR:=eR) (g:=initialRealChart (A.wall x) φ)) i))-d₀)) ∧
      referenceRecord N G b.path=A.segment N (X ω).path ∧
      (∀ s<S, pt (b.η s)∉G '' N.inner.edge.trace) ∧
      ((S:ℝ≥0∞)=b.life ∨ pt (b.η S)∈G '' N.inner.edge.trace) ∧
      ((b.path.through (G '' N.inner.edge.trace)).trace⊆G '' closure (onSphere N.inner.inside))
    ∀ᵐ ω ∂P, witness ω (T ω) := by
  intro K φ u d₀ G witness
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
  have hAll (n : ℕ) : ∀ᵐ ω ∂P, τ n ω=T ω → witness ω (τ n ω) := by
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
    obtain ⟨Q,hQ,M,hM,hMc,hMβ,hG,hG2,hcross,hsT,hsMon,B,hB,hBc,hBr,hSstop,hInv,Y,hYm,hYlaw,hYE,hYc,hYa,hYr⟩ :=
      launch_local_comparison_full_data (W:=W) hN hA hx hL hLi hRi hRx hl hr hK hq eL eR hXL hXR hLo hRo hWord.1
        (fun ω => ⟨(hX ω).1,(hX ω).2.1⟩) hpath hT hTl hbefore hterminal hW hWc (fun _ _ _ => rfl)
        hE.1 hβc (hτst n) (fun ω => hτpos n ω (hT ω)) (fun ω => (hτle n ω).1) p hNn hτB hbound
    haveI := hQ.isProb
    filter_upwards [hQ.ac'.ae_le hYa,hQ.ac'.ae_le hYr,hQ.ac'.ae_le hYE.2.2.2.2.2] with ω hy hRecord hyPath hω
    let s (t : ℝ≥0) := ((p ω).s ((p ω).C t)).toNNReal
    let S := (recordImageClock (A.wall x) K (W · ω) (min (τ n ω) (τ n ω))).toNNReal
    have hreads := (p ω).record_image_reads (hWc ω) (hW0 ω) hl hr hra hK hφ A.word.xL A.word.xR
      (Fin.castLEEmb eL) (Fin.castLEEmb eR)
    have hSread : (S:ℝ)=(p ω).s ((p ω).C (τ n ω)) := by
      have he := (hreads (τ n ω) le_rfl).1
      change (Real.toNNReal (recordImageClock (A.wall x) K (W · ω) (min (τ n ω) (τ n ω))):ℝ)=_
      rw [min_self,he]
      exact (p ω).image_clock.2.2.2 (τ n ω) ⟨bot_le,le_rfl⟩
    have hS : S=s (τ n ω) := NNReal.eq (hSread.trans ((p ω).image_clock.2.2.2 _ ⟨bot_le,le_rfl⟩).symm)
    have hc₀ : (p ω).U 0=d₀ := by
      have he := (hreads 0 bot_le).2.1
      simp only [Function.comp_apply,NNReal.coe_zero] at he
      have hC0 : (p ω).C 0=0 := clk_zero _
      have hU0 : (p ω).U ((p ω).s ((p ω).C 0))=(p ω).U 0 := by rw [hC0,(p ω).szero]
      have he' : recordImageValue (A.wall x) K (W · ω) 0=(p ω).U 0 := he.trans hU0
      change (canonicalChart (A.wall x) K (X ω).W 0 ((X ω).W 0:ℂ)).re=(p ω).U 0 at he'
      have hw0 : (X ω).W 0=0 := hW0 ω
      rw [hw0,canonicalChart_at_zero hw0] at he'
      exact he'.symm
    have hcap : (S:ℝ≥0∞)≤(Y ω).life := hy.2.2.2.2.1
    have htrace (t : ℝ≥0) (ht : t∈Icc 0 (T ω)) : (Y ω).η (s t)=targetInitialChart (A.wall x) φ ((X ω).η t) :=
      hy.2.2.2.2.2.2.1 t (by change t≤τ n ω; rw [hω]; exact ht.2)
    have hkill (he : (T ω:ℝ≥0∞)=(X ω).life) : (Y ω).life=s (T ω) := by
      rw [←hω,←hS]
      exact hy.2.2.2.2.2.2.2 hω he
    have hsc : ContinuousOn s (Icc 0 (T ω)) := by rw [←hω]; exact (p ω).image_clock.1
    have hsm : StrictMonoOn s (Icc 0 (T ω)) := by rw [←hω]; exact (p ω).image_clock.2.1
    have hscap : (s (T ω):ℝ≥0∞)≤(Y ω).life := by rw [←hω,←hS]; exact hcap
    obtain ⟨_,hbe,hterm,hsupp⟩ := ambient_reference_successful_cap hN hA hx hL hLi hRi hRx hK hφ
      (hX ω).1 (hWc ω) hy.1 (hYc ω).1 (hT ω) (hTl ω) (hbefore ω) (hterminal ω)
      hsc hsm (p ω).image_clock.2.2.1 hscap htrace hkill
    have heS : s (T ω)=S := by rw [←hω]; exact hS.symm
    obtain ⟨z,hzg,hzW,hz0,hzp,hzf,hzfr,hzpath,hztrace,hzlife,hzWcon,hzfull⟩ := hRecord
    refine ⟨p ω,Y ω,S,(B · ω),hy.1,hy.2.1,hy.2.2.1,hy.2.2.2.1,hcap,hyPath,hSread,?_,
      (hzfull hω).2,heS ▸ hbe,heS ▸ hterm,hsupp⟩
    intro t ht
    have h := hy.2.2.2.2.2.1 t ht
    simp only [hc₀] at h
    convert h using 1 <;> rfl
  filter_upwards [ae_all_iff.2 hAll] with ω hw
  obtain ⟨n,hn⟩ := (hCover ω).exists
  exact hn ▸ hw n hn

end IGBlueprint.Lib.N4_1
