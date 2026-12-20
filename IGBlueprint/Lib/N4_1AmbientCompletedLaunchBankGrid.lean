import IGBlueprint.Lib.N4_1AmbientCompletedLaunchReference
import IGBlueprint.Lib.N4_1AmbientPrefixStageBank
import IGBlueprint.Lib.N4_1AmbientPhysicalGridFromStage
import IGBlueprint.Lib.N4_1AmbientReferenceDilationRecord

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
theorem ambient_completed_launch_bank_grid {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    (hl : A.wall L<0) (hr : 0<A.wall R)
    (hK : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    {q : ℝ} (hq : 0<q)
    {nL nR : ℕ} (eL : nL≤A.word.left.length) (eR : nR≤A.word.right.length)
    (hXL : ∀ i : Fin nL, A.word.xL (Fin.castLE eL i)∈Icc (A.wall L) 0)
    (hXR : ∀ i : Fin nR, A.word.xR (Fin.castLE eR i)∈Icc 0 (A.wall R))
    (hLo : ∀ i, i∉range (Fin.castLEEmb eL) → A.word.xL i<A.wall L)
    (hRo : ∀ i, i∉range (Fin.castLEEmb eR) → A.wall R<A.word.xR i)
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
    {F₀ : Sph → Sph} (hFc : ContinuousOn F₀ (closure (onSphere N.inner.inside)))
    (hFi : InjOn F₀ (closure (onSphere N.inner.inside)))
    {c : ℝ≥0} (hc : c≠0)
    {R₀ : Curve → ℝ≥0∞ × (ℝ≥0 → ℝ)} (hR : Measurable R₀) (hRc : ∀ d, Continuous (R₀ d).2)
    (hRread : ∀ (a : Stage) (s : ℝ≥0), a.generated → Continuous a.W → a.W 0=0 → 0<s →
        (s:ℝ≥0∞)≤a.life → (∀ t<s, pt (a.η t)∉F₀ '' N.inner.edge.trace) →
        ((s:ℝ≥0∞)=a.life ∨ pt (a.η s)∈F₀ '' N.inner.edge.trace) →
        (a.path.through (F₀ '' N.inner.edge.trace)).trace⊆F₀ '' closure (onSphere N.inner.inside) →
        R₀ (referenceRecord N F₀ a.path)=((s:ℝ≥0∞),fun t => a.W (min t s)))
    {Rold : Curve → ℝ≥0∞ × (ℝ≥0 → ℝ)} (hRoM : Measurable Rold)
    (hRoC : ∀ d, Continuous (Rold d).2)
    (hRoRead : ∀ (a : Stage) (s : ℝ≥0), a.generated → Continuous a.W → a.W 0=0 → 0<s →
      (s:ℝ≥0∞)≤a.life → (∀ t<s, pt (a.η t)∉A.embed '' N.inner.edge.trace) →
      ((s:ℝ≥0∞)=a.life ∨ pt (a.η s)∈A.embed '' N.inner.edge.trace) →
      Rold (A.segment N a.path)=((s:ℝ≥0∞),fun t => a.W (min s t)))
    (hZm : Measurable Z) (D : ℕ → ℂ) {a₀ : ℂ → ℝ} {v₀ : Word} (hv₀ : v₀.ordered) :
    let K := H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
    let φ := mapOut K
    let u := prefixWord A.word eL eR (initialRealChart (A.wall x) φ)
    let J := H∩(Sec7.targetChange (A.wall x)) ⁻¹' Kᶜ
    let d₀ := recordImageValue (A.wall x) K (fun _ => 0) 0
    let ψ := fun z => (φ (Sec7.targetChange (A.wall x) z)-(d₀:ℂ))/(√(c:ℝ):ℂ)
    let G := targetPhysicalChart A x φ
    let v := wdil (√(c:ℝ))⁻¹ u
    MeasurableSet J → ContinuousOn ψ J → ContinuousOn a₀ J →
    (∀ z∈J, ArgOf (a₀ z) (deriv (φ ∘ Sec7.targetChange (A.wall x)) z)) →
    Tendsto a₀ (𝓝[H] (A.wall L:ℂ)) (𝓝 0) →
    MapsTo (localCoord A.embed) (points N.outer.inside) J →
    EqOn F₀ (dilation (√(c:ℝ))⁻¹ ∘ G) (closure (onSphere N.inner.inside)) →
    v.ordered → (∀ s r,v₀.cum s r=v.cum s r) →
    ∀ᵐ y ∂P.map Z,
      ambientPhysicalBankGrid D (points N.outer.inside)
        (ambientRecordPassive Rold y (A.wall L)-(Rold y).2 (Rold y).1.toNNReal)
        (ambientRecordPassive Rold y (A.wall R)-(Rold y).2 (Rold y).1.toNNReal)
        (ambientRecordLiveForward Rold y ∘ localCoord A.embed)
        (fun z => ambientRecordPointTarget q A.word v₀ Rold R₀ J
          (J.piecewise ψ (fun _ => 0)) (J.piecewise a₀ (fun _ => 0)) (y,localCoord A.embed z)) := by
  intro K φ u J d₀ ψ G v hJm hψc ha₀c ha₀ ha₀lim hJphys hFG hv hCum
  have hφ : IsMapOut K φ := ConformalImage.isMapOut_mapOut hK
  obtain ⟨ha,_,hra,_,_,_,_,_,_⟩ := launch_initial_chart_data hN hA hx hL hLi hRi hRx
  obtain ⟨hGc,hGi,_,_⟩ := target_physical_chart hN hA hx hL hLi hRi hRx hK hφ
  have hWit := ambient_completed_launch_reference hN hA hx hL hLi hRi hRx hl hr hK hq eL eR hXL hXR
    (fun i hi => (hLo i hi).le) (fun i hi => (hRo i hi).le) hWord hC hXm r hσ hGood
  have hψm : Measurable (J.piecewise ψ (fun _ => 0)) := hψc.measurable_piecewise continuousOn_const hJm
  have ha₀m : Measurable (J.piecewise a₀ (fun _ => 0)) := ha₀c.measurable_piecewise continuousOn_const hJm
  have hMeas := ambient_record_physical_bank_grid_measurable (q:=q) (w:=A.word) (v:=v₀)
    hRoM hR hRoC hRc hJm hψm ha₀m (localCoord A.embed) (points N.outer.inside)
    (A.wall L) (A.wall R) D
  apply (ae_map_iff (μ:=P) hZm.aemeasurable hMeas).2
  filter_upwards [hWit,hGood,hC.2.1.1.2.2.2.2] with ω hwit h hp
  have hT : 0<(σ ω).toNNReal := ENNReal.toNNReal_pos (ne_of_gt h.2.2.1) h.2.2.2.1
  have hTl : ((σ ω).toNNReal:ℝ≥0∞)≤(X ω).life := by rw [ENNReal.coe_toNNReal h.2.2.2.1]; exact h.2.2.2.2.1
  have hterm : ((σ ω).toNNReal:ℝ≥0∞)=(X ω).life ∨
      pt ((X ω).η (σ ω).toNNReal)∈A.embed '' N.inner.edge.trace := by
    rw [ENNReal.coe_toNNReal h.2.2.2.1]
    exact h.2.2.2.2.2.2.2
  have hOld : Rold (Z ω)=(((σ ω).toNNReal:ℝ≥0∞),fun t => (X ω).W (min t (σ ω).toNNReal)) := by
    rw [h.2.2.2.2.2.1,hRoRead _ _ h.1 h.2.1.1 hp.1 hT hTl h.2.2.2.2.2.2.1 hterm]
    congr 1
    funext t
    rw [min_comm]
  obtain ⟨p,b,S,B',hbg,hbf,hb0,hS,hSl,hbp,hclock,hmarks,hrec,hbefore,hterminal,hsupport⟩ := hwit
  have hRef : R₀ (Z ω)=(((S/c:ℝ≥0):ℝ≥0∞),fun t => (sdil c b).W (min t (S/c))) := by
    rw [h.2.2.2.2.2.1,←hrec]
    exact ambient_reference_dilation_record hN hFc hFi hGc hGi hc hFG hRread hbg hbf.1 hb0 hS hSl hbefore hterminal hsupport
  have hbank := ambient_prefix_stage_bank (q:=q) (X ω) b A.word eL eR (initialRealChart (A.wall x) φ)
    hp h.2.1.1 hp.1 p hT hl hr hra hK hφ hXL hXR hLo hRo
    (fun i => h.2.1.2.1 .left i) (fun i => h.2.1.2.1 .right i) d₀ ha₀c ha₀ ha₀lim
    hS hclock hTl hSl (fun t ht => (hmarks t ht).1) h.2.1 hbp hbf
    (fun i t ht => (hmarks t ht).2.1 i) (fun i t ht => (hmarks t ht).2.2 i)
  exact ambient_record_physical_bank_grid_from_stage h.2.1 hbf hp hbp hT hTl hS hSl p hl hr hφ hclock d₀
    (fun t ht => (hmarks t ht).1) a₀ (Z ω) hOld hc hRef hv₀ hv hCum hbank D hJphys

end IGBlueprint.Lib.N4_1
