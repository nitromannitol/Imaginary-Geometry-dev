import IGBlueprint.Lib.N4_6RandomMap
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.CurveBorel

/-! # 27.1 board draft (igc-c2): the measurable cap-step decoder of the chain

The step decoder `Φ n : Fld C.obs × Curve → Curve` of `positive_of_corridor` takes the corridor
field and the current plane prefix `c`, and returns the next prefix. It reads the field through
a prefix-dependent chart `E c`, decodes the local segment with the cap's reference graph `D`, maps
the decoded segment back to the plane by a prefix-dependent continuous map `F c` on the closed cap
`K`, and appends it to `c`:

`capStepDecoder E g D F (h, c) = joinC (c, image of D (pullAdd W (E c) (g c) h) under F c)`.

* `measurable_capStepDecoder`: jointly measurable in (field, prefix). The ingredients are
  `N29_2.measurable_pullAdd_chartFamily` (chart family over `Ω := Curve`),
  `N4_6RandomMap.measurable_rawImage` (curve image under a varying continuous map of a compact set)
  and `N1_1J.measurable_joinC`.
* `measurable_indexed`: choosing the cap measurably from the prefix (countable index) keeps the step
  measurable.

In the chain, the charts are `E c = C.f⁻¹ ∘ localCoord (inv_c) ∘ o.f` and
`F c = pt ∘ localCoord (inv_c) ∘ o.f`, with `inv_c` read from the prefix hull
(`HullRead.exists_prefix_chart_read`), off a measurable admissible set (default chart outside).
Board only, not compiled before b65. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Topology

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The generic cap step: read through `E c`, decode with `D`, map back with `F c`, append to
the prefix `c`. -/
def capStepDecoder {U W : Window} {K : Set Sph} (E : Curve → ℂ → ℂ) (g : Curve → ℂ → ℝ)
    (D : Fld W → Curve) (F : Curve → C(K, Sph)) (p : Fld U × Curve) : Curve :=
  N1_1J.joinC (p.2, Curve.ofRaw (N4_6RandomMap.rawImage (F p.2) (D (pullAdd W (E p.2) (g p.2) p.1))))

/-- **The cap step is jointly measurable** in (field, prefix), for a chart family admissible for
every prefix and pointwise measurable in it, a measurable decoder and a measurable map-back. -/
theorem measurable_capStepDecoder {U W : Window} {K : Set Sph} (hK : IsCompact K) (a : K)
    {E : Curve → ℂ → ℂ} {g : Curve → ℂ → ℝ}
    (hE : ∀ c, DifferentiableOn ℂ (E c) (points W)) (hEi : ∀ c, InjOn (E c) (points W))
    (hEU : ∀ c, MapsTo (E c) (points W) (points U))
    (hEm : ∀ z ∈ points W, Measurable fun c => E c z)
    (hg : ∀ c, ContinuousOn (g c) (points W)) (hgm : ∀ z ∈ points W, Measurable fun c => g c z)
    {D : Fld W → Curve} (hD : Measurable D) {F : Curve → C(K, Sph)} (hF : Measurable F) :
    Measurable (capStepDecoder (U := U) E g D F) := by
  have h1 : Measurable fun p : Fld U × Curve => pullAdd W (E p.2) (g p.2) p.1 :=
    N29_2.measurable_pullAdd_chartFamily E g hE hEi hEU hEm hg hgm
  have h3 : Measurable fun p : Fld U × Curve =>
      N4_6RandomMap.rawImage (F p.2) (D (pullAdd W (E p.2) (g p.2) p.1)) :=
    (N4_6RandomMap.measurable_rawImage hK a).comp ((hF.comp measurable_snd).prodMk (hD.comp h1))
  exact N1_1J.measurable_joinC.comp
    (measurable_snd.prodMk (CurveBorel.continuous_ofRaw.measurable.comp h3))

/-- **The cap step with the force angle in the state** ((G2-class)). The decoder `D` now reads the
angle (for instance `OpeningWord.selGraph G₀ G₁ G₂`), and `Ξ` gives the next angle (the force
transport, an explicit input). -/
def capStepDecoderX {U W : Window} {K : Set Sph} (E : Curve → ℂ → ℂ) (g : Curve → ℂ → ℝ)
    (D : ℝ × Fld W → Curve) (F : Curve → C(K, Sph)) (Ξ : Fld U × (Curve × ℝ) → ℝ)
    (p : Fld U × (Curve × ℝ)) : Curve × ℝ :=
  (N1_1J.joinC (p.2.1, Curve.ofRaw (N4_6RandomMap.rawImage (F p.2.1)
    (D (p.2.2, pullAdd W (E p.2.1) (g p.2.1) p.1)))), Ξ p)

theorem measurable_capStepDecoderX {U W : Window} {K : Set Sph} (hK : IsCompact K) (a : K)
    {E : Curve → ℂ → ℂ} {g : Curve → ℂ → ℝ}
    (hE : ∀ c, DifferentiableOn ℂ (E c) (points W)) (hEi : ∀ c, InjOn (E c) (points W))
    (hEU : ∀ c, MapsTo (E c) (points W) (points U))
    (hEm : ∀ z ∈ points W, Measurable fun c => E c z)
    (hg : ∀ c, ContinuousOn (g c) (points W)) (hgm : ∀ z ∈ points W, Measurable fun c => g c z)
    {D : ℝ × Fld W → Curve} (hD : Measurable D) {F : Curve → C(K, Sph)} (hF : Measurable F)
    {Ξ : Fld U × (Curve × ℝ) → ℝ} (hΞ : Measurable Ξ) :
    Measurable (capStepDecoderX (U := U) E g D F Ξ) := by
  have h0 : Measurable fun q : Fld U × Curve => pullAdd W (E q.2) (g q.2) q.1 :=
    N29_2.measurable_pullAdd_chartFamily E g hE hEi hEU hEm hg hgm
  have h1 : Measurable fun p : Fld U × (Curve × ℝ) => pullAdd W (E p.2.1) (g p.2.1) p.1 :=
    h0.comp (measurable_fst.prodMk measurable_snd.fst)
  have h3 : Measurable fun p : Fld U × (Curve × ℝ) =>
      N4_6RandomMap.rawImage (F p.2.1) (D (p.2.2, pullAdd W (E p.2.1) (g p.2.1) p.1)) :=
    (N4_6RandomMap.measurable_rawImage hK a).comp
      ((hF.comp measurable_snd.fst).prodMk (hD.comp (measurable_snd.snd.prodMk h1)))
  exact (N1_1J.measurable_joinC.comp
    (measurable_snd.fst.prodMk (CurveBorel.continuous_ofRaw.measurable.comp h3))).prodMk hΞ

/-- **Measurable cap choice.** A countable family of measurable steps, indexed measurably by the
prefix, is a measurable step. -/
theorem measurable_indexed {ι : Type} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {Φ : ι → X → Y} (hΦ : ∀ j, Measurable (Φ j)) {σ : X → ι} (hσ : Measurable σ) :
    Measurable fun x => Φ (σ x) x := by
  have hH : Measurable fun q : X × ι => Φ q.2 q.1 :=
    measurable_from_prod_countable_left fun j => hΦ j
  exact hH.comp (measurable_id.prodMk hσ)

end IGBlueprint.Lib.N27_1
