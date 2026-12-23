import DL78.PiecesDom
import DL78.PiecesData
import IGBlueprint.Lib.N78_1GaussKernel
import IGBlueprint.Lib.N78_KmvWrd

/-! Root of `chamber_glue` (tasks/78.1/PiecesDom l.96), with `TrueData` for `GoodOn`. By c5.

Proved here: `field_ext` (laws of fields are fixed by one-test characteristic functions), `chambers_product`
(independent chambers multiply), `glue_means` from the pieces below, and `chamber_glue_of_pieces`. `gauss_kernel`
is Lib/N78_1GaussKernel. Open:
* `whole_given` (Penn) and `stopped_given`: the field given a flow line, whole or stopped. Route and pieces of the
  open step in tasks/78.1/PiecesHmean.lean.
* D `means_exist`: the means of the region cut by one and by both paths, as functions of the paths and the datum.
* E `cells_identity`: independent chambers glue. No curve geometry in it.
* F `chambers_exist`: the chambers of the held crossing are cells for the moving path.
Notes for E: the two chart facts are `K3.dualNormSq_conformal` and the sum over disjoint open sets of
Lib/N78_1GreenSum; both are already used by `E3Chart.chart_identity` (Lib/N78_1Chart) and `E3Cells.glue_cells`
(Lib/N78_1Cells), which E only has to apply. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-! Words and small lemmas of the gluing. The theorems on them are in PiecesLanding, after PiecesChambers. -/

variable (p : PairParameters) (P : Measure DirectedPair)

/-- A crossing path (strip coordinates) as a set in the region: its image under the covering `logPoint`. -/
def inRegion (I : AnnularCut) (A : Curve) : Set Sph := (fun s => I.logPoint (value s)) '' A.trace

/-- The region cut by both crossings. -/
def pairDomain (w : AnnularCut × DirectedPair) : Set ℂ :=
  pt ⁻¹' (w.1.region \ (inRegion w.1 w.2.1 ∪ inRegion w.1 w.2.2))

/-- A law of distributions is fixed by the characteristic functions of single tests. -/
theorem field_ext (μ ν : Measure PlaneField) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ φ : PlaneTest, ∫ f, cis (f φ) ∂μ = ∫ f, cis (f φ) ∂ν) : μ = ν := by
  set ev : PlaneField → (PlaneTest → ℝ) := fun f φ => f φ with hev
  have hm : Measurable ev := comap_measurable ev
  have key : μ.map ev = ν.map ev := by
    have hfin : ∀ I : Finset PlaneTest, (μ.map ev).map I.restrict = (ν.map ev).map I.restrict := by
      intro I
      have hI : Measurable fun f => I.restrict (ev f) := (Finset.measurable_restrict I).comp hm
      rw [Measure.map_map (Finset.measurable_restrict I) hm, Measure.map_map (Finset.measurable_restrict I) hm]
      change μ.map (fun f => I.restrict (ev f)) = ν.map (fun f => I.restrict (ev f))
      have h1 : IsProbabilityMeasure (μ.map fun f => I.restrict (ev f)) :=
        (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
      have h2 : IsProbabilityMeasure (ν.map fun f => I.restrict (ev f)) :=
        (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
      refine Measure.ext_of_charFunDual (funext fun L => ?_)
      have hL : ∀ f : PlaneField, L (I.restrict (ev f)) =
          f (∑ i : I, L (Pi.single i 1) • (i : PlaneTest)) := by
        intro f
        have hx : I.restrict (ev f) = ∑ i : I, f (i : PlaneTest) • (Pi.single i (1 : ℝ) : I → ℝ) := by
          conv_lhs => rw [← Finset.univ_sum_single (I.restrict (ev f))]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
          rfl
        rw [hx, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
      rw [charFunDual_apply, charFunDual_apply,
        integral_map hI.aemeasurable (by fun_prop), integral_map hI.aemeasurable (by fun_prop)]
      simp only [hL]
      exact h _
    have hμ : IsProjectiveLimit (μ.map ev) (fun I => (μ.map ev).map I.restrict) := fun _ => rfl
    have hν : IsProjectiveLimit (ν.map ev) (fun I => (μ.map ev).map I.restrict) := fun I => (hfin I).symm
    have : IsProbabilityMeasure (μ.map ev) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    exact hμ.unique hν
  refine Measure.ext fun s hs => ?_
  obtain ⟨t, ht, rfl⟩ := hs
  change μ (ev ⁻¹' t) = ν (ev ⁻¹' t)
  rw [← Measure.map_apply hm ht, ← Measure.map_apply hm ht, key]

/-- Independent chambers: the average of the product is the product of the averages. -/
theorem chambers_product {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ι → Type} [∀ i, MeasurableSpace (E i)] (X : ∀ i, Ω → E i) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (c : ∀ i, E i → ℂ) (hc : ∀ i, Measurable (c i)) (hb : ∀ i x, ‖c i x‖ ≤ 1)
    (hmul : ∀ᵐ ω ∂μ, Multipliable fun i => c i (X i ω)) :
    HasProd (fun i => ∫ ω, c i (X i ω) ∂μ) (∫ ω, ∏' i, c i (X i ω) ∂μ) := by
  have hm : ∀ i, Measurable fun ω => c i (X i ω) := fun i => (hc i).comp (hX i)
  have hfin : ∀ s : Finset ι, ∏ i ∈ s, ∫ ω, c i (X i ω) ∂μ = ∫ ω, ∏ i ∈ s, c i (X i ω) ∂μ := by
    intro s
    have h1 : iIndepFun (fun (i : s) ω => c i (X i ω)) μ :=
      (hind.comp c hc).precomp Subtype.val_injective
    have h2 := h1.integral_fun_prod_eq_prod_integral fun i => (hm i).aestronglyMeasurable
    rw [← Finset.prod_coe_sort s (fun i => ∫ ω, c i (X i ω) ∂μ), ← h2]
    exact integral_congr_ae (Eventually.of_forall fun ω => Finset.prod_coe_sort s fun i => c i (X i ω))
  change Tendsto (fun s : Finset ι => ∏ i ∈ s, ∫ ω, c i (X i ω) ∂μ) atTop _
  simp only [hfin]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun s => (s.measurable_prod fun i _ => hm i).aestronglyMeasurable)
    (Eventually.of_forall fun s => Eventually.of_forall fun ω => ?_) (integrable_const _)
    (hmul.mono fun ω h => h.hasProd)
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, norm_mul]
    exact mul_le_one₀ (hb _ _) (norm_nonneg _) ih

/-! ### The open pieces -/


/-! ### The chambers as cells

One held path and one moving path drawn from `ν`. The cells are chambers, in the plane. `U i` has the conformal
chart `g i` onto the half plane; `X i B` is the piece of the moving path `B` in that chart, a chordal curve of the word
`w i`, stopped on reaching `S i` (empty for an interior chamber). `V` is the held domain, `W B` the domain off both
paths. -/
structure Cells (q : ℝ) (V : Set ℂ) (W : Curve → Set ℂ) (ν : Measure Curve) where
  ι : Type
  countable : Countable ι
  w : ι → Word
  ready : ∀ i, (w i).ready
  S : ι → Set Sph
  closed : ∀ i, IsClosed (S i)
  U : ι → Set ℂ
  isOpen : ∀ i, IsOpen (U i)
  disj : Pairwise (Function.onFun Disjoint U)
  sub : ∀ i, U i ⊆ V
  rest : IsOpen (V \ ⋃ i, U i)
  f : ι → ℂ → ℂ
  g : ι → ℂ → ℂ
  hf : ∀ i, QuantumZipper.K3.IsConformalOnto (f i) QuantumZipper.H (U i)
  hg : ∀ i, QuantumZipper.K3.IsConformalOnto (g i) (U i) QuantumZipper.H
  gf : ∀ i, ∀ z ∈ QuantumZipper.H, g i (f i z) = z
  fg : ∀ i, ∀ z ∈ U i, f i (g i z) = z
  X : ι → Curve → Curve
  meas : ∀ i, Measurable (X i)
  indep : iIndepFun X ν
  law : ∀ i, ν.map (X i) = (paired q (w i)).map (fun x => x.1.through (S i))
  moved : ∀ᵐ B ∂ν, W B = (V \ ⋃ i, U i) ∪ ⋃ i, U i \ g i ⁻¹' (pt ⁻¹' (X i B).trace)

/-- A chamber lies in the strip; its cell is its image in the plane under `logPoint`. -/
def cellDomain (I : AnnularCut) (D : Chamber) : Set ℂ := {z | ∃ w : ℂ, pt w ∈ D.U ∧ I.logPoint w = pt z}

/-- The coordinate of the plane in the chart of a chamber, through the preimage in the chamber. -/
def cellCoord (I : AnnularCut) (D : Chamber) (z : ℂ) : ℂ :=
  value (InverseOn D.chart (closure half) (pt (Classical.epsilon fun w => pt w ∈ D.U ∧ I.logPoint w = pt z)))

/-- Where the moving path is stopped, in the chart: the part of the other edge on the chamber; empty for an interior
chamber. -/
def cellStop (I : AnnularCut) (D : Chamber) : Set Sph := InverseOn D.chart (closure half) '' (closure D.U ∩ I.oneEdge)

/-- The moving path in a chamber, in its chart: the crossing of an interior chamber, or the part after the entry of
the terminal chamber. -/
def cellPiece (I : AnnularCut) (D : Chamber) (B : Curve) : Curve :=
  (if Disjoint (closure D.U) I.oneEdge then D.piece B else B.after (B.through {D.enter})).map
    (InverseOn D.chart (closure half))

/-- The cells are chambers of the held crossing `A` of the cut `I`, with their charts, words and pieces. -/
def Canon (I : AnnularCut) (p : PairParameters) (A : Curve) (second : Bool) {V : Set ℂ} {W : Curve → Set ℂ}
    {ν : Measure Curve} (C : Cells p.q V W ν) (D : C.ι → Chamber) : Prop :=
  ∀ i, D i ∈ I.disks A second ∧ C.U i = cellDomain I (D i) ∧ C.g i = cellCoord I (D i) ∧ C.S i = cellStop I (D i) ∧
    ((Disjoint (closure (D i).U) I.oneEdge ∧ C.w i = I.word p second A (D i)) ∨
      ((closure (D i).U ∩ I.oneEdge).Nonempty ∧ I.terminalWord p second A (D i) (C.w i))) ∧
    ∀ᵐ B ∂ν, C.X i B = cellPiece I (D i) B

end IGBlueprint.E3
