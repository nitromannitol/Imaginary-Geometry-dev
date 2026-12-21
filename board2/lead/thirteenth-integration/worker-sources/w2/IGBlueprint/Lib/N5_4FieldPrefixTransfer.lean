import IGBlueprint.Lib.N5_4CommonFields
import IGBlueprint.Lib.N5_4PrefixTransfer

/-! The actual full-field pair determines its chordal graph marginals
and transfers positive landing from a proper-prefix comparison. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N5_4

/-- With the proper-prefix comparison on the completed fields, the
original graph path has positive probability of direct confinement. -/
theorem positive_of_field_prefixes {k : ℝ} (hk : 0 < k) {w v : Word}
    (hw : w.ordered) (hv : v.ordered) {P : Measure (HField × HField)}
    (hP₁ : P.map Prod.fst = v.field k) (hP₂ : P.map Prod.snd ≪ w.field k)
    {K A : Set Sph} {L J : Set ℝ} {T U : Region} {F : SphereMap}
    (hK : IsCompact K) (hKn : K.Nonempty) (hKL : K ⊆ realPt '' L)
    (hKhalf : K ⊆ closure half) (hA : IsClosed A)
    (hL : 0 ∉ L) (hJ : 0 ∉ J)
    (hFc : ContinuousOn F (closure half)) (hFi : InjOn F (closure half))
    (hF0 : F (pt 0) = pt 0) (hFH : MapsTo F half half)
    (hFT : F '' closure half ⊆ T) (hKJ : F '' K ⊆ realPt '' J)
    (hpos : Positive (chordal k v) {c | CLQ K A ∅ c})
    (hpre : ∀ᵐ z ∂P, CLQ K A ∅ (graphPath k v z.1) →
      ∀ t ∈ Ioc (0 : ℝ) 1, ((graphPath k v z.1).map F).run t ∈ F '' K →
        ((graphPath k v z.1).map F).run '' Ioo 0 t ⊆ half →
        ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 t) ∧
          (∀ n, u n ∈ Ioo 0 t ∧
            (((graphPath k v z.1).map F).part 0 (u n)).Prefix (graphPath k w z.2))) :
    Positive (chordal k w) {c | ConfinedLanding c J T U True} := by
  have hvG := (N15_6.fieldGraph_graphPath hk hv).1
  have hwG := (N15_6.fieldGraph_graphPath hk hw).1
  have hμ : P.map (graphPath k v ∘ Prod.fst) = chordal k v := by
    rw [← Measure.map_map hvG measurable_fst,hP₁]
    exact (N15_6.hasLawOn_graphPath hk hv).2
  have hν : P.map (graphPath k w ∘ Prod.snd) ≪ chordal k w := by
    rw [← Measure.map_map hwG measurable_snd,← (N15_6.hasLawOn_graphPath hk hw).2]
    exact hP₂.map hwG
  have hgeom : ∀ᵐ c ∂chordal k v, c.start = pt 0 ∧ c.trace ⊆ closure half := by
    simpa only [realPt,Complex.ofReal_zero] using
      (N4_3Start.ae_start hk hv (PathMeasurable.aemeasurable_path hk hv)).and (N3_2.ae_trace hk hv)
  exact positive_of_measurable_prefixes (hvG.comp measurable_fst) (hwG.comp measurable_snd)
    hμ hν hK hKn hKL hKhalf hA hL hJ hFc hFi hF0 hFH hFT hKJ hpos hgeom hpre


end IGBlueprint.Lib.N5_4
