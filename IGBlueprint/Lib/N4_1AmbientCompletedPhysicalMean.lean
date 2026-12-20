import IGBlueprint.Lib.N4_1AmbientCompletedLaunchRecordMean
import IGBlueprint.Lib.N4_1AmbientPhysicalTestMean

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
theorem ambient_completed_physical_mean {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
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
    (φtest : Test N.middle.inside) (ξ ξ' ξ₀ : HTest)
    (hpair : ∀ u, against u ξ=against (u ∘ localCoord A.embed) φtest)
    {a₀ : ℂ → ℝ} {M₀ : Curve → Fld N.middle.inside} (hM₀ : Measurable M₀) (hZm : Measurable Z)
    (hFull : TendstoInMeasure P
      (predictableSum (fun ω t => against (chordPoisson (X ω).toDrive t) ξ) β σ) atTop
      (fun ω => against (A.word.mean q) ξ+against (fun z => -chi q*A.arg z) φtest-M₀ (Z ω) φtest))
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
    localCoord A.embed '' points N.middle.inside⊆J →
    EqOn F₀ (dilation (√(c:ℝ))⁻¹ ∘ G) (closure (onSphere N.inner.inside)) →
    TendstoInMeasure ((chordal q u).map (referenceRecord N G))
      (ambientReferenceSum q v R₀ ξ₀) atTop j →
    ∀ᵐ y ∂P.map Z,
      Integrable (fun z => d (y,localCoord A.embed z)*φtest z) ∧
      Integrable (fun z => chi q*(a₀ (localCoord A.embed z)+A.arg z)*φtest z) ∧
      M₀ y φtest=against (u.mean q) ξ'-j y-
        against (fun z => chi q*(a₀ (localCoord A.embed z)+A.arg z)) φtest-
        against (fun z => d (y,localCoord A.embed z)) φtest := by
  intro K φ u J d₀ ψ G v d hJm hψc hψH ha₀c ha₀ ha₀lim hξ hpush hJphys hFG hν
  let M (y : Curve) := M₀ y φtest-against (fun z => -chi q*A.arg z) φtest
  have hMm : Measurable M := ((N25_2.measurable_eval φtest).comp hM₀).sub_const _
  have hFull' : TendstoInMeasure P
      (predictableSum (fun ω t => against (chordPoisson (X ω).toDrive t) ξ) β σ) atTop
      (fun ω => against (A.word.mean q) ξ-M (Z ω)) := by
    apply hFull.congr_right
    exact ae_of_all _ fun ω => by unfold M; ring
  have hGlobal := ambient_completed_launch_record_mean hN hA hx hL hLi hRi hRx hl hr hK hq eL eR hXL hXR hLo hRo hWord
    hC hXm r hσ hGood ξ ξ' ξ₀ hMm hZm hFull' hFc hFi hc hR hRc hRread hRoM hRoC hRoRead hj hpush₀
    hJm hψc hψH ha₀c ha₀ ha₀lim hξ hpush hFG hν
  let U := points N.middle.inside
  have hU : U⊆points N.outer.inside := middle_subset_outer hN
  have hd : DifferentiableOn ℂ (localCoord A.embed) U := hA.2.2.2.2.2.2.1.mono hU
  have hi : InjOn (localCoord A.embed) U := by
    intro z hz w hw he
    apply OnePoint.coe_injective
    apply hA.2.2.2.1
    · exact subset_closure ⟨z,hU hz,rfl⟩
    · exact subset_closure ⟨w,hU hw,rfl⟩
    · change A.embed (pt z)=A.embed (pt w)
      rw [(embed_pt hA (hU hz)).1,(embed_pt hA (hU hw)).1,he]
  have hH : MapsTo (localCoord A.embed) U H := fun z hz => (embed_pt hA (hU hz)).2
  have hb : ContinuousOn A.arg U := hA.2.2.2.2.2.2.2.1.1.mono hU
  filter_upwards [hGlobal] with y hy
  exact ambient_physical_test_mean hd hi hH φtest ξ hpair hy.1 (ha₀c.mono hJphys) hb hy.2
    (by dsimp [M]; ring)

end IGBlueprint.Lib.N4_1
