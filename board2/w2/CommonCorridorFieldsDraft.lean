import IGBlueprint.Lib.N5_4PrefixTransfer
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N7_1Field
import LQGMetric.Field.StandardBorelRange
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1

/-- Extend an existing realization by a second experiment that reads the same
observation. Absolute continuity of the observation laws suffices. The
original marginal is exact and the added marginal is absolutely continuous
with respect to its prescribed law. -/
theorem exists_common_observation {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (f : X → Z) (hf : Measurable f) (g : Y → Z) (hg : Measurable g)
    (hobs : μ.map f ≪ ν.map g) :
    ∃ J : Measure (X × Y), IsProbabilityMeasure J ∧ J.map Prod.fst = μ ∧
      J.map Prod.snd ≪ ν ∧ ∀ᵐ z ∂J, f z.1 = g z.2 := by
  let Ψ := fun y => (g y,y)
  have hΨ : Measurable Ψ := hg.prodMk measurable_id
  let Q := ν.map Ψ
  haveI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 inferInstance
  let K := Q.condKernel
  haveI : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel Q.condKernel)
  have hQfst : Q.fst = ν.map g := by
    change (ν.map Ψ).map Prod.fst = _
    rw [Measure.map_map measurable_fst hΨ]
    rfl
  have hQsnd : Q.map Prod.snd = ν := by
    rw [show Q = ν.map Ψ from rfl,Measure.map_map measurable_snd hΨ]
    exact Measure.map_id
  let J := μ ⊗ₘ (K.comap f hf)
  let Φ := fun z : X × Y => (f z.1,z.2)
  have hΦ : Measurable Φ := (hf.comp measurable_fst).prodMk measurable_snd
  have hJ : J.map Φ = (μ.map f) ⊗ₘ K := by
    ext S hS
    rw [Measure.map_apply hΦ hS,show J = μ ⊗ₘ (K.comap f hf) from rfl,
      Measure.compProd_apply (hΦ hS),Measure.compProd_apply hS,
      lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := K) hS) hf]
    refine lintegral_congr fun x => ?_
    rw [Kernel.comap_apply]
    rfl
  have hQ : J.map Φ ≪ Q := by
    rw [hJ,← Q.disintegrate K,hQfst]
    exact hobs.compProd_left K
  have hright : J.map Prod.snd ≪ ν := by
    rw [← hQsnd,← show (J.map Φ).map Prod.snd = J.map Prod.snd from
      (Measure.map_map measurable_snd hΦ).trans rfl]
    exact hQ.map measurable_snd
  have hE : MeasurableSet {z : Z × Y | z.1 = g z.2} :=
    measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)
  have hQae : ∀ᵐ z ∂Q, z.1 = g z.2 := (ae_map_iff hΨ.aemeasurable hE).2 (ae_of_all _ fun _ => rfl)
  refine ⟨J,inferInstanceAs (IsProbabilityMeasure (μ ⊗ₘ K.comap f hf)),Measure.fst_compProd μ _,hright,?_⟩
  exact ae_of_ae_map hΦ.aemeasurable (hQ.ae_le hQae)

end IGBlueprint.Lib.N14_1

open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N5_4

/-- Complete the reference observation by the original conditional exterior
law. The exact reference full field law and AC original field law are retained. -/
theorem common_corridor_fields {k : ℝ} {w v : Word} {O : Window}
    {f : ℂ → ℂ} {a : ℂ → ℝ} (hO : points O ⊆ H)
    (hf : DifferentiableOn ℂ f H) (hi : InjOn f H) (hm : MapsTo f H H)
    (ha : Lift H f a)
    (he : Equivalent ((w.field k).map (coordField O f a (chi k)))
      ((v.field k).map (restrictField O))) :
    ∃ P : Measure (HField × HField), IsProbabilityMeasure P ∧
      P.map Prod.fst = v.field k ∧ P.map Prod.snd ≪ w.field k ∧
      ∀ᵐ z ∂P, restrictField O z.1 = coordField O f a (chi k) z.2 := by
  haveI := N7_1F.isProb_word k v
  haveI := N7_1F.isProb_word k w
  have hR : Measurable (restrictField (U := hWin) O) := N25_2.measurable_restrictField hO
  have hC : Measurable (coordField O f a (chi k) : HField → Fld O) := by
    exact N4_1.measurable_pullAdd (hf.mono hO) (hi.mono hO) (hm.mono hO subset_rfl)
      (fun z hz => (ha.2 z (hO hz)).1) (continuousOn_const.mul (ha.1.mono hO))
  exact N14_1.exists_common_observation (v.field k) (w.field k)
    (restrictField O) hR (coordField O f a (chi k)) hC he.2

/-- The pair of actual graph paths on a full-field comparison has
the exact reference chordal law and an AC original chordal law. -/
theorem corridor_graph_marginals {k : ℝ} (hk : 0 < k) {w v : Word}
    (hw : w.ordered) (hv : v.ordered) {P : Measure (HField × HField)}
    (hP₁ : P.map Prod.fst = v.field k) (hP₂ : P.map Prod.snd ≪ w.field k) :
    let G := fun z : HField × HField => (graphPath k v z.1,graphPath k w z.2)
    (P.map G).map Prod.fst = chordal k v ∧ (P.map G).map Prod.snd ≪ chordal k w := by
  intro G
  have hvG := (N15_6.fieldGraph_graphPath hk hv).1
  have hwG := (N15_6.fieldGraph_graphPath hk hw).1
  have hG : Measurable G := (hvG.comp measurable_fst).prodMk (hwG.comp measurable_snd)
  constructor
  · rw [Measure.map_map measurable_fst hG]
    change P.map (graphPath k v ∘ Prod.fst) = _
    rw [← Measure.map_map hvG measurable_fst,hP₁]
    exact (N15_6.hasLawOn_graphPath hk hv).2
  · rw [Measure.map_map measurable_snd hG]
    change P.map (graphPath k w ∘ Prod.snd) ≪ _
    rw [← Measure.map_map hwG measurable_snd,← (N15_6.hasLawOn_graphPath hk hw).2]
    exact hP₂.map hwG

end IGBlueprint.Lib.N5_4
