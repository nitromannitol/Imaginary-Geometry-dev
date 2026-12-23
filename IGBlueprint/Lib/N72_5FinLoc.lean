import IGBlueprint.Lib.N72_2FinLegFol
import IGBlueprint.Lib.N7_1Field

/-!
# Node 72.5, the walks: two chords which read the same local field

`transfer`: when two launches of symmetric maps match (marks, heights), then for almost every field `h` of the first word there is a field `g` of the
second word, in any prescribed set of full measure, with the same local field; and the path of `h`, as long as it stays in the image of the smallest
disc, is (in the common coordinate) an initial part of the path of `g`. This is the first clause of 4.1 and the measurability of images.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_5Fin

attribute [-instance] curveTopology

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest

/-- A map carries the points of a set of full measure onto almost all points of each law which its law dominates. -/
theorem ae_image {Ω Ω' X : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
    [StandardBorelSpace X]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure Ω'} {f : Ω → X} {F : Ω' → X} (hf : Measurable f) (hF : Measurable F)
    (h : ν.map F ≪ μ.map f) {P : Ω → Prop} (hP : ∀ᵐ x ∂μ, P x) : ∀ᵐ y ∂ν, ∃ x, P x ∧ f x = F y := by
  let _ := upgradeStandardBorel X
  obtain ⟨S, hS, hSm, hSP⟩ := hP.exists_measurable_mem
  have hA : AnalyticSet (f '' S) := hSm.analyticSet_image hf
  have hn : NullMeasurableSet (f '' S) (μ.map f) := QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet hA _
  have h1 : ∀ᵐ y ∂μ.map f, y ∈ f '' S := by
    rw [ae_iff]
    have e : {y | y ∉ f '' S} = (f '' S)ᶜ := rfl
    rw [e, Measure.map_apply₀ hf.aemeasurable hn.compl]
    exact measure_mono_null (fun x hx hxS => hx ⟨x, hxS, rfl⟩) (mem_ae_iff.1 hS)
  filter_upwards [ae_of_ae_map hF.aemeasurable (h.ae_le h1)] with y ⟨x, hx, e⟩
  exact ⟨x, hSP x hx, e⟩

variable {K R r₁ r₂ r₃ : ℝ} {w v : Word} {Q E : ℂ → ℂ} {a b : ℂ → ℝ}

/-- **Two chords which read the same local field.** -/
theorem transfer (hK : 0 < K) (hw : w.ready) (hv : v.ready) (hQ : Sym R Q) (hE : Sym R E) (h₁ : 0 < r₁) (h₂ : r₁ < r₂) (h₃ : r₂ < r₃)
    (hR : r₃ < R) (ha : Lift (ball 0 R) Q a) (hb : Lift (ball 0 R) E b)
    (hm : (lau w Q a).matchesOn (nst r₁ r₂ r₃) K (lau v E b)) {P : HField → Prop} (hP : ∀ᵐ g ∂v.field K, P g)
    {G : SphereMap} (hG : ∀ z ∈ cdisk r₁, G (pt (Q z)) = pt (E z)) :
    ∀ᵐ h ∂w.field K, ∃ g, P g ∧
      (lau w Q a).localField (nst r₁ r₂ r₃) K h = (lau v E b).localField (nst r₁ r₂ r₃) K g ∧
      ∀ T ∈ unitInterval, (∀ t ∈ Icc 0 T, ∃ z ∈ ball (0 : ℂ) r₁, (graphPath K w h).run t = pt (Q z)) →
        (((graphPath K w h).part 0 T).map G).Prefix (graphPath K v g) := by
  have hN := nst_valid h₁ h₂ h₃
  have h3 : 0 < r₃ := (h₁.trans h₂).trans h₃
  have hA := lau_valid (r₁ := r₁) (r₂ := r₂) hQ h3 hR hw ha
  have hB := lau_valid (r₁ := r₁) (r₂ := r₂) hE h3 hR hv hb
  obtain ⟨⟨hac, -⟩, Γ, hΓ, aA, aB⟩ := (IGBlueprint.n4_1 K hK).1 _ _ _ hN hA hB hm
  have hwo := hw.1
  have hvo := hv.1
  have mA := N4_1.measurable_localField hN hA K
  have mB := N4_1.measurable_localField hN hB K
  have hac' : (w.field K).map ((lau w Q a).localField (nst r₁ r₂ r₃) K) ≪ (v.field K).map ((lau v E b).localField (nst r₁ r₂ r₃) K) := by
    have h1 := hac.map (measurable_snd (α := Curve) (β := Fld (nst r₁ r₂ r₃).middle.inside))
    unfold Launch.experiment at h1
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (N4_1.experiment_aemeasurable hN hA hK),
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (N4_1.experiment_aemeasurable hN hB hK)] at h1
    rw [← N37_3.paired_snd hK hwo, ← N37_3.paired_snd hK hvo, Measure.map_map mA measurable_snd, Measure.map_map mB measurable_snd]
    exact h1
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld (nst r₁ r₂ r₃).middle.inside) := LQGMetric.standardBorelSpace_distOn _
  have : IsProbabilityMeasure (v.field K) := N7_1F.isProb_word K v
  have gA := ae_graph hK hwo (aA.1.and (N4_1.ae_paired_geom hK hwo))
  have gB := ae_graph hK hvo (aB.1.and (N4_1.ae_paired_geom hK hvo))
  filter_upwards [gA, ae_image mB mA hac' (hP.and gB)] with h ⟨a1, a2, a3⟩ ⟨g, ⟨b1, b2, b3, b4⟩, he⟩
  refine ⟨g, b1, he.symm, fun T hT hin => ?_⟩
  refine N72_2Fin.Leg.segment_prefix (R := R) (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) hE hQ h₁ h₂ h₃ hR hv hw hb ha a2 a3 b3 b4 ?_ hG hT hin
  rw [← a1, ← b2, he]

end IGBlueprint.Lib.N72_5Fin
