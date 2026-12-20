import IGBlueprint.Lib.N4_1AmbientLaunchGlobalMean
import IGBlueprint.Lib.N4_1AmbientOriginalOnGoodMean
import IGBlueprint.Lib.N4_1GeneratedRecordProtection
import IGBlueprint.Lib.N4_1OriginalStageRecord

set_option autoImplicit false
noncomputable section
open Classical Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage Zhan.Retarget InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N4_1
open N61_1 Sec2 Sec2.Assembly2 InteractingSLE.Ito InteractingSLE.Ito.GenCont N2_2Ito N2_2Adapt N2_2Integrand N4_1Cut

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℝ≥0 → Ω → ℝ} {X : Ω → Stage}

set_option maxHeartbeats 2100000 in
theorem ambient_completed_launch_mean {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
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
    {h : Ω → HField} (hC : SignedCoupling q A.word P F X β h)
    (hXm : Measurable X) (r : RecordedDrive A.word X)
    {σ : Ω → ℝ≥0∞} (hσ : IsStoppingTime (driveInfo P A.word X r) σ)
    {Z : Ω → Curve}
    (hGood : ∀ᵐ ω ∂P, (X ω).generated ∧ (X ω).toDrive.frozen A.word ∧
      0<σ ω ∧ σ ω≠⊤ ∧ σ ω≤(X ω).life ∧ Z ω=A.segment N (X ω).path ∧
      (∀ t<(σ ω).toNNReal, pt ((X ω).η t)∉A.embed '' N.inner.edge.trace) ∧
      (σ ω=(X ω).life ∨ pt ((X ω).η (σ ω).toNNReal)∈A.embed '' N.inner.edge.trace))
    {a₀ : ℂ → ℝ} (ξ ξ' ξ₀ : HTest) {M₀ : Ω → ℝ}
    (hFull : TendstoInMeasure P
      (predictableSum (fun ω t => against (chordPoisson (X ω).toDrive t) ξ) β σ) atTop
      (fun ω => against (A.word.mean q) ξ-M₀ ω))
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
    let d := fun ω z => if z∉fwdHull (Ito.rpath (X ω).W) (σ ω).toNNReal then
      ambientReferenceActiveMean q v R₀ (Z ω) (ψ z/(√(c:ℝ):ℂ))-
      ambientActiveMean q A.word (drvW X) (drvL A.word X) (drvR A.word X) (fun ω => (σ ω).toNNReal) ω z-chi q*a₀ z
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
  intro K φ u J d₀ ψ G v d hJm hψc hψH ha₀c ha₀ ha₀lim hξ hpush hFG hν
  have hE := hC.2.1.1
  obtain ⟨D,hD,hDa,hDgood⟩ := OnGood.exists_good
    (hGood.and (hE.2.2.2.2.and hE.1.1.cont))
  let P' := OnGood.onG P D
  haveI := OnGood.isProbabilityMeasure_onG hD hDa
  let F' := usualAugmentation (OnGood.filt (usualAugmentation F P) D) P'
  let X' (ω : D) := X ω.1
  let β' (t : ℝ≥0) (ω : D) := β t ω.1
  let T (ω : D) := (σ ω.1).toNNReal
  have hE' := Ito.isIntegratedSLEEvolution_usualAugmentation (OnGood.evolution_onG hD hDa
    (Ito.isIntegratedSLEEvolution_usualAugmentation hE))
  have hX' (ω : D) : (X' ω).generated ∧ (X' ω).toDrive.frozen A.word ∧ (X' ω).W 0=0 ∧ 0<(X' ω).life := by
    have h := hDgood ω.1 ω.2
    exact ⟨h.1.1,h.1.2.1,h.2.1.1,h.1.2.2.1.trans_le h.1.2.2.2.2.1⟩
  have hfin (ω : D) : σ ω.1≠⊤ := (hDgood ω.1 ω.2).1.2.2.2.1
  have hle (ω : D) : σ ω.1≤(X' ω).life := (hDgood ω.1 ω.2).1.2.2.2.2.1
  have hT (ω : D) : 0<T ω := ENNReal.toNNReal_pos (ne_of_gt (hDgood ω.1 ω.2).1.2.2.1) (hfin ω)
  have hTl (ω : D) : (T ω:ℝ≥0∞)≤(X' ω).life := by
    change ((σ ω.1).toNNReal:ℝ≥0∞)≤(X' ω).life
    rw [ENNReal.coe_toNNReal (hfin ω)]
    exact hle ω
  have hbefore (ω : D) : ∀ t<T ω, pt ((X' ω).η t)∉A.embed '' N.inner.edge.trace :=
    (hDgood ω.1 ω.2).1.2.2.2.2.2.2.1
  have hterminal (ω : D) : (T ω:ℝ≥0∞)=(X' ω).life ∨ pt ((X' ω).η (T ω))∈A.embed '' N.inner.edge.trace := by
    change ((σ ω.1).toNNReal:ℝ≥0∞)=(X' ω).life ∨ _
    rw [ENNReal.coe_toNNReal (hfin ω)]
    exact (hDgood ω.1 ω.2).1.2.2.2.2.2.2.2
  have hX'm : Measurable X' := hXm.comp measurable_subtype_coe
  have hFu : usualAugmentation F' P'=F' := ZhanGT4.A1Ref.usualAugmentation_idem _ _
  have hW := ambient_frozen_adapted hFu hE'.2.1
    (fun t => (N4_1Stage.measurable_W_at t).comp hX'm)
    (ae_of_all _ fun ω => ⟨(hX' ω).2.2.2,(hX' ω).2.1.1,fun t ht => ((hX' ω).2.1.2.2.2 t ht).1⟩)
  have hβc (ω : D) : Continuous (β' · ω) := (hDgood ω.1 ω.2).2.2
  have hT₀ := OnGood.isStoppingTime_filt (G:=D) (isStoppingTime_filt hC r hσ)
  have hTstop : IsStoppingTime F' (stopE T) := by
    have he : stopE T=fun ω : D => σ ω.1 := funext fun ω => ENNReal.coe_toNNReal (hfin ω)
    rw [he]
    exact fun t => Ito.le_usualAugmentation _ P' t _ (hT₀ t)
  have hφ : IsMapOut K φ := ConformalImage.isMapOut_mapOut hK
  have hp₀ (ω : D) : Nonempty (ProtectedChartGeometry (fun t : ℝ => (X' ω).W t.toNNReal) (T ω)
      (A.wall x) (A.wall L) (A.wall R) K φ) := by
    obtain ⟨_,_,_,hcap⟩ := actual_launch_record_stage hN hA (hX' ω).1 (hX' ω).2.1.1
      (hT ω) (hTl ω) (hbefore ω) (hterminal ω)
    exact generated_record_protection hN hA hx hL hLi hRi hRx (hX' ω).1 (hX' ω).2.1.1
      (hX' ω).2.2.1 (hT ω) (hTl ω) hcap hφ
  have hFull' := ambient_original_onGood_mean hC r hσ hD hDa hfin hle
    (fun ω => ⟨(hX' ω).1,(hX' ω).2.1.1,(hX' ω).2.2.1⟩) hβc ξ hFull hW
  have hGlobal := ambient_launch_global_mean hN hA hx hL hLi hRi hRx hl hr hK hq eL eR hXL hXR hLo hRo hWord
    hFu hX'm hX' hE' (fun ω => (hDgood ω.1 ω.2).2.1) hT hTl hbefore hterminal hβc hTstop
    (fun ω => Classical.choice (hp₀ ω)) ξ ξ' ξ₀ hFull' hFc hFi hc hR hRc hRread hj hpush₀
    hJm hψc hψH ha₀c ha₀ ha₀lim hξ hpush hFG hν
  apply (OnGood.ae_onG_iff hD hDa).1
  filter_upwards [hGlobal] with ω hh
  have hZ : Z ω.1=A.segment N (X' ω).path := (hDgood ω.1 ω.2).1.2.2.2.2.2.1
  simp only [d,v,u,ψ,d₀,φ,K,hZ,ambientActiveMean,ambientLiveLog,ambientLiveForward,drvW,drvL,drvR,T,X'] at hh ⊢
  convert hh using 1 <;> rfl

end IGBlueprint.Lib.N4_1
