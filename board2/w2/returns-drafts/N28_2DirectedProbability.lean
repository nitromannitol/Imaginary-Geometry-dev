import IGBlueprint.Lib.N28_2DirectedSuccess
import IGBlueprint.Lib.N28_2FixedLabelPositive
import IGBlueprint.Lib.N28_2FixedLabelCopies

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The conditional probability of exact directed sharing, with the
entire helper prefix confined, is Borel in the physical field and
in the selected target curve. It uses one fixed physical seed
kernel at each index. -/
def directedProbability {H : Type*} [MeasurableSpace H] (K : Set Sph)
    (L : Kernel H Curve) (h : H) (c : Curve) : ℝ≥0∞ :=
  L h {d | directedSuccess K c d}

theorem measurable_directedProbability {H : Type*} [MeasurableSpace H]
    {K : Set Sph} (hK : IsClosed K) (L : Kernel H Curve) [IsMarkovKernel L] :
    Measurable (fun y : H×Curve=>directedProbability K L y.1 y.2) := by
  let D : Set ((H×Curve)×Curve) := {z | directedSuccess K z.1.2 z.2}
  have hD : MeasurableSet D := (measurable_fst.snd.prodMk measurable_snd) (measurableSet_directedSuccess hK)
  let L' := L.comap (Prod.fst : H×Curve→H) measurable_fst
  haveI : IsMarkovKernel L' := inferInstance
  exact (Kernel.measurable_kernel_prodMk_left (κ:=L') hD)

/-- The positive-test event is jointly Borel for a chart-dependent
physical read and any countable fixed physical seed list. -/
theorem measurableSet_positive_directed_test {X H : Type*} [MeasurableSpace X] [MeasurableSpace H]
    {K : Set Sph} (hK : IsClosed K) (L : ℕ→Kernel H Curve) [∀ i,IsMarkovKernel (L i)]
    (F : X→H) (hF : Measurable F) (C : X→Curve) (hC : Measurable C) :
    MeasurableSet {y | ∃ i,0<directedProbability K (L i) (F y) (C y)} := by
  rw [show {y | ∃ i,0<directedProbability K (L i) (F y) (C y)}=
      ⋃ i,{y | 0<directedProbability K (L i) (F y) (C y)} by ext y;simp]
  exact MeasurableSet.iUnion fun i=>measurableSet_lt measurable_const
    ((measurable_directedProbability hK (L i)).comp (hF.prodMk hC))

/-- Almost-sure directed coverage in the genuine reference array
implies positivity of the fixed-label test after observing the
actual target curve and its physical retained field. No choice of
seed is made after conditioning. -/
theorem ae_positive_directed_of_cover {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : Set Sph} (hK : IsClosed K)
    (F : Ω→H) (hF : Measurable F) (C : Ω→Curve) (hC : Measurable C)
    (D : ℕ→Ω→Curve) (hD : ∀ i,Measurable (D i))
    (L : ℕ→Kernel H Curve) [∀ i,IsMarkovKernel (L i)]
    (hLaw : ∀ i,Given P (fun y=>(F y,C y)) (D i) ((L i).comap Prod.fst measurable_fst))
    {E : Set (H×Curve)} (hE : MeasurableSet E)
    (hCover : ∀ᵐ y∂P,(F y,C y)∈E→∃ i,directedSuccess K (C y) (D i y)) :
    ∀ᵐ y∂P,(F y,C y)∈E→∃ i,0<directedProbability K (L i) (F y) (C y) := by
  let A := fun y=>(F y,C y)
  let L' (i : ℕ) := (L i).comap (Prod.fst : H×Curve→H) measurable_fst
  letI (i : ℕ) : IsMarkovKernel (L' i) := inferInstance
  let S (_ : ℕ) : Set ((H×Curve)×Curve) := {z | directedSuccess K z.1.2 z.2}
  have hS (i : ℕ) : MeasurableSet (S i) := (measurable_fst.snd.prodMk measurable_snd) (measurableSet_directedSuccess hK)
  have h := fixed_label_positive (hF.prodMk hC) D hD L' hLaw S hS hE hCover
  exact ae_of_ae_map (hF.prodMk hC).aemeasurable h

end IGBlueprint.Lib.N28_2
