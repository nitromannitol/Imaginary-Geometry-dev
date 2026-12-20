import IGBlueprint.Lib.N4_1AmbientCompletedLaunchMean
import IGBlueprint.Lib.N4_1AmbientRecordPointTarget
import Mathlib.MeasureTheory.Integral.SetToL1.DominatedConvergence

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
theorem ambient_completed_launch_record_mean {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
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
    {a₀ : ℂ → ℝ} (ξ ξ' ξ₀ : HTest) {M₀ : Curve → ℝ} (hM₀ : Measurable M₀) (hZm : Measurable Z)
    (hFull : TendstoInMeasure P
      (predictableSum (fun ω t => against (chordPoisson (X ω).toDrive t) ξ) β σ) atTop
      (fun ω => against (A.word.mean q) ξ-M₀ (Z ω)))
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
    let d := ambientRecordPointTarget q A.word v Rold R₀ J
      (J.piecewise (fun z => ψ z/(√(c:ℝ):ℂ)) (fun _ => 0))
      (J.piecewise a₀ (fun _ => 0))
    MeasurableSet J → ContinuousOn ψ J → MapsTo ψ J H → ContinuousOn a₀ J →
    (∀ z∈J, ArgOf (a₀ z) (deriv (φ ∘ Sec7.targetChange (A.wall x)) z)) →
    Tendsto a₀ (𝓝[H] (A.wall L:ℂ)) (𝓝 0) → tsupport ξ⊆J →
    (∀ f, against f ξ'=against (f ∘ ψ) ξ) →
    EqOn F₀ (dilation (√(c:ℝ))⁻¹ ∘ G) (closure (onSphere N.inner.inside)) →
    TendstoInMeasure ((chordal q u).map (referenceRecord N G))
      (ambientReferenceSum q v R₀ ξ₀) atTop j →
    ∀ᵐ y ∂P.map Z, Integrable (fun z => d (y,z)*ξ z) ∧
      M₀ y=against (u.mean q) ξ'-chi q*against a₀ ξ-j y-against (fun z => d (y,z)) ξ := by
  intro K φ u J d₀ ψ G v d hJm hψc hψH ha₀c ha₀ ha₀lim hξ hpush hFG hν
  have hGlobal := ambient_completed_launch_mean hN hA hx hL hLi hRi hRx hl hr hK hq eL eR hXL hXR hLo hRo hWord
    hC hXm r hσ hGood ξ ξ' ξ₀ hFull hFc hFi hc hR hRc hRread hj hpush₀
    hJm hψc hψH ha₀c ha₀ ha₀lim hξ hpush hFG hν
  have hdm : Measurable d := ambient_record_point_target_measurable hRoM hR hRoC hRc hJm
    ((hψc.div_const (√(c:ℝ):ℂ)).measurable_piecewise continuousOn_const hJm)
    (ha₀c.measurable_piecewise continuousOn_const hJm)
  have hprod : Measurable (fun p : Curve × ℂ => d p * ξ p.2) :=
    hdm.mul (ξ.continuous.measurable.comp measurable_snd)
  apply (ae_map_iff (μ:=P) hZm.aemeasurable (p:=fun y => Integrable (fun z => d (y,z)*ξ z) volume ∧
    M₀ y=against (u.mean q) ξ'-chi q*against a₀ ξ-j y-against (fun z => d (y,z)) ξ) ?_).2
  · filter_upwards [hGlobal,hGood,hC.2.1.1.2.2.2.2] with ω hg h hp
    have hT : 0<(σ ω).toNNReal := ENNReal.toNNReal_pos (ne_of_gt h.2.2.1) h.2.2.2.1
    have hTl : ((σ ω).toNNReal:ℝ≥0∞)≤(X ω).life := by rw [ENNReal.coe_toNNReal h.2.2.2.1]; exact h.2.2.2.2.1
    have hterm : ((σ ω).toNNReal:ℝ≥0∞)=(X ω).life ∨
      pt ((X ω).η (σ ω).toNNReal)∈A.embed '' N.inner.edge.trace := by
      rw [ENNReal.coe_toNNReal h.2.2.2.1]
      exact h.2.2.2.2.2.2.2
    have hr : Rold (Z ω)=(((σ ω).toNNReal:ℝ≥0∞),fun t => (X ω).W (min t (σ ω).toNNReal)) := by
      rw [h.2.2.2.2.2.1,hRoRead _ _ h.1 h.2.1.1 hp.1 hT hTl h.2.2.2.2.2.2.1 hterm]
      congr 1
      funext t
      rw [min_comm]
    have hfun : (fun z => d (Z ω,z)*ξ z)=(fun z =>
      (if z∉fwdHull (Ito.rpath (X ω).W) (σ ω).toNNReal then
        ambientReferenceActiveMean q v R₀ (Z ω) (ψ z/(√(c:ℝ):ℂ))-
        ambientActiveMean q A.word (drvW X) (drvL A.word X) (drvR A.word X) (fun ω => (σ ω).toNNReal) ω z-chi q*a₀ z else 0)*ξ z) := by
      funext z
      by_cases hz : z∈J
      · have hh := ambient_record_point_target_read (T:=fun ω => (σ ω).toNNReal) (w:=A.word) (v:=v) ω (Z ω) hr hp h.2.1.1
          (fun i => h.2.1.2.1 .left i) (fun i => h.2.1.2.1 .right i) hT hTl
          (R₂:=R₀) (ψ:=J.piecewise (fun z => ψ z/(√(c:ℝ):ℂ)) (fun _ => 0))
          (a₀:=J.piecewise a₀ (fun _ => 0)) hz hz.1
        change ambientRecordPointTarget q A.word v Rold R₀ J _ _ (Z ω,z)*ξ z=_
        rw [hh,piecewise_eq_of_mem J _ _ hz,piecewise_eq_of_mem J _ _ hz]
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hξ h)),mul_zero,mul_zero]
    refine ⟨hfun.symm ▸ hg.1,?_⟩
    rw [hg.2]
    congr 1
    exact congrArg (fun f : ℂ → ℝ => ∫ z,f z) hfun.symm
  · have hi : MeasurableSet {y : Curve | Integrable (fun z => d (y,z)*ξ z) volume} :=
      _root_.measurableSet_integrable (μ:=volume) hprod.stronglyMeasurable
    have hI : Measurable (fun y => against (fun z => d (y,z)) ξ) :=
      hprod.stronglyMeasurable.integral_prod_right'.measurable
    have hM : Measurable (fun y => against (u.mean q) ξ'-chi q*against a₀ ξ-j y-against (fun z => d (y,z)) ξ) :=
      (measurable_const.sub hj).sub hI
    exact hi.inter (measurableSet_eq_fun hM₀ hM)
end IGBlueprint.Lib.N4_1
