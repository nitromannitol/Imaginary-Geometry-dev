import IGBlueprint.QScratch.PiecesDom
import IGBlueprint.QScratch.PiecesData
import IGBlueprint.Lib.N78_1GaussKernel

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

/-- Sub-part E0, in the half-plane: the field given the WHOLE flow line. The library has it for the path stopped at a
time (IsOptionalHullCoupling; Lib/N2_2FieldB and N4_1Conditional* for tests meeting the path). Passage to the end:
martingale convergence of the conditional characteristic function, and convergence of `greenCov (H \ track t)` to
`greenCov (H \ trace)` for the increasing connected hulls. The boundary values of `M` are sub-part D. -/
theorem whole_given (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (w : Word) (hw : w.ordered) :
    ∃ M : Curve → ℂ → ℝ, Measurable (fun B => regular hWin (M B)) ∧
      (∀ᵐ x ∂paired k w, LocallyIntegrableOn (M x.1) (points hWin) ∧
        Harmonic (points hWin \ pt ⁻¹' x.1.trace) (M x.1)) ∧
      ∀ (φ : Test hWin) (F : Set Curve), MeasurableSet F →
        ∫ x in Prod.fst ⁻¹' F, cis (x.2 φ) ∂paired k w =
          ∫ x in Prod.fst ⁻¹' F, charGaussian (regular hWin (M x.1) φ)
            (greenCov (points hWin \ pt ⁻¹' x.1.trace) φ φ) ∂paired k w := by
  sorry

/-- The conditional field given the curve stopped on reaching `S`: `M` of the stopped curve. `S = ∅` is the
whole curve. -/
def StoppedMean (k : ℝ) (w : Word) (S : Set Sph) (M : Curve → ℂ → ℝ) : Prop :=
  Measurable (fun B => regular hWin (M B)) ∧
  (∀ᵐ x ∂paired k w, LocallyIntegrableOn (M (x.1.through S)) (points hWin) ∧
    Harmonic (points hWin \ pt ⁻¹' (x.1.through S).trace) (M (x.1.through S))) ∧
  ∀ (φ : Test hWin) (F : Set Curve), MeasurableSet F →
    ∫ x in (fun x => x.1.through S) ⁻¹' F, cis (x.2 φ) ∂paired k w =
      ∫ x in (fun x => x.1.through S) ⁻¹' F, charGaussian (regular hWin (M (x.1.through S)) φ)
        (greenCov (points hWin \ pt ⁻¹' (x.1.through S).trace) φ φ) ∂paired k w

/-- The stopped form of `whole_given` (tasks/78.1/PiecesHmean.lean, `hmean_stopped`). -/
theorem stopped_given (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (w : Word) (hw : w.ready) (S : Set Sph)
    (hS : IsClosed S) : ∃ M : Curve → ℂ → ℝ, StoppedMean k w S M := by
  sorry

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
      ((closure (D i).U ∩ I.oneEdge).Nonempty ∧ I.terminalWord p second A (D i) (C.w i) ∧ TightWord (C.w i))) ∧
    ∀ᵐ B ∂ν, C.X i B = cellPiece I (D i) B

/-- Piece E: cells give the identity. In each cell `E3Chart.chart_identity` (with the field marginal of
`paired q (w i)` the field of the word, and `M` the stopped mean), then `E3Cells.glue_cells` with the rest of `V` as
one more cell. Finiteness of the covariance on the unbounded `V`: `E3Cells.N_lt_top_adm`. -/
theorem cells_identity {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 4) (Mf : Word → Set Sph → Curve → ℂ → ℝ)
    (hMf : ∀ w S, w.ready → IsClosed S → StoppedMean q w S (Mf w S))
    {V : Set ℂ} {W : Curve → Set ℂ} (ν : Measure Curve) [IsProbabilityMeasure ν] (C : Cells q V W ν)
    (m : ℂ → ℝ) (m' : Curve → ℂ → ℝ) (hV : FieldData V m)
    (means : ∀ᵐ B ∂ν, (∀ i, ∀ᵐ z ∂volume.restrict (C.U i),
        m' B z = m z + (Mf (C.w i) (C.S i) (C.X i B) (C.g i z) - (C.w i).mean q (C.g i z))) ∧
      ∀ᵐ z ∂(volume : Measure ℂ), z ∉ ⋃ i, C.U i → m' B z = m z)
    (int : LocallyIntegrable m) (int' : ∀ᵐ B ∂ν, LocallyIntegrable (m' B)) (φ : PlaneTest) :
    ∫ B, charGaussian (regular ⊤ (m' B) φ) (greenCov (W B) φ φ) ∂ν =
      charGaussian (regular ⊤ m φ) (greenCov V φ φ) := by
  sorry

/-- Piece F: the chambers of the held crossing are cells for the moving path. All of it is geometry of the chambers
and the flow clause (`FlowPart`): laws and independence of the pieces. -/
theorem chambers_exist (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) (ρ : Measure Seen)
    (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p (S.R δ u D) j ρ κ) :
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
      ∃ (C : Cells p.q (heldDomain (z.1.outer, z.1, z.2.1)) (fun B => pairDomain (z.1, pairAt j z.2.2 B))
          (κ (z.1, z.2.2))) (ch : C.ι → Chamber), Canon z.1 p z.2.2 (!j) C ch := by
  sorry

/-- Piece D: the means, defined from the paths and the datum alone. In every chamber the mean given both paths is the
mean given the held path plus the change of the flow line mean of the word, carried by the chart; elsewhere the two
agree. -/
theorem means_exist (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) :
    ∃ (m : Bool → Held → ℂ → ℝ) (mP : AnnularCut × DirectedPair → ℂ → ℝ) (G : Bool → Set Held)
      (GP : Set (AnnularCut × DirectedPair)),
      (∀ j, MeasurableSet (G j)) ∧ MeasurableSet GP ∧
      (∀ j, ∀ z ∈ G j, FieldData (heldDomain z) (m j z)) ∧ (∀ w ∈ GP, FieldData (pairDomain w) (mP w)) ∧
      (∀ j, Measurable fun z => regular ⊤ (m j z)) ∧ Measurable (fun w => regular ⊤ (mP w)) ∧
      (∀ φ : PlaneTest, Measurable fun z => greenCov (heldDomain z) φ φ) ∧
      (∀ φ : PlaneTest, Measurable fun w => greenCov (if w ∈ GP then pairDomain w else ∅) φ φ) ∧
      ∀ (Mf : Word → Set Sph → Curve → ℂ → ℝ),
        (∀ w S, w.ready → IsClosed S → StoppedMean p.q w S (Mf w S)) →
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          (∀ᵐ y ∂(onSuccess (S.R δ u D)).map (heldOf j), y ∈ G j ∧ y.1 = y.2.1.outer ∧ y.2.1.marked ∧
            y.2.1.takesRight p {w | y.2.1.logPoint w ∈ y.2.1.region \ y.2.2.trace}
              (fun w => m j y (value (y.2.1.logPoint w)) - AnnularCut.γ p * (y.2.1.diskLift w).im -
                chi p.q * y.2.1.diskTurn w)) ∧
          ∀ (ρ : Measure Seen) (κ : AnnularCut × Curve → Measure Curve), MovingLaw p (S.R δ u D) j ρ κ →
            ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
              (z.1.outer, z.1, z.2.1) ∈ G j ∧
              (∀ᵐ B ∂κ (z.1, z.2.2), (z.1, pairAt j z.2.2 B) ∈ GP) ∧
              ∀ (C : Cells p.q (heldDomain (z.1.outer, z.1, z.2.1))
                  (fun B => pairDomain (z.1, pairAt j z.2.2 B)) (κ (z.1, z.2.2))) (ch : C.ι → Chamber),
                Canon z.1 p z.2.2 (!j) C ch →
                  (∀ᵐ B ∂κ (z.1, z.2.2), (∀ i, ∀ᵐ x ∂volume.restrict (C.U i),
                      mP (z.1, pairAt j z.2.2 B) x = m j (z.1.outer, z.1, z.2.1) x +
                        (Mf (C.w i) (C.S i) (C.X i B) (C.g i x) - (C.w i).mean p.q (C.g i x))) ∧
                    ∀ᵐ x ∂(volume : Measure ℂ), x ∉ ⋃ i, C.U i →
                      mP (z.1, pairAt j z.2.2 B) x = m j (z.1.outer, z.1, z.2.1) x) ∧
                  LocallyIntegrable (m j (z.1.outer, z.1, z.2.1)) ∧
                  ∀ᵐ B ∂κ (z.1, z.2.2), LocallyIntegrable (mP (z.1, pairAt j z.2.2 B)) := by
  sorry

/-- The curve part, from the means (D), their identity (E) and the chambers (F). -/
theorem glue_means (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) :
    ∃ (m : Bool → Held → ℂ → ℝ) (mP : AnnularCut × DirectedPair → ℂ → ℝ) (G : Bool → Set Held)
      (GP : Set (AnnularCut × DirectedPair)),
      (∀ j, MeasurableSet (G j)) ∧ MeasurableSet GP ∧
      (∀ j, ∀ z ∈ G j, FieldData (heldDomain z) (m j z)) ∧ (∀ w ∈ GP, FieldData (pairDomain w) (mP w)) ∧
      (∀ j, Measurable fun z => regular ⊤ (m j z)) ∧ Measurable (fun w => regular ⊤ (mP w)) ∧
      (∀ φ : PlaneTest, Measurable fun z => greenCov (heldDomain z) φ φ) ∧
      (∀ φ : PlaneTest, Measurable fun w => greenCov (if w ∈ GP then pairDomain w else ∅) φ φ) ∧
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          (∀ᵐ y ∂(onSuccess (S.R δ u D)).map (heldOf j), y ∈ G j ∧ y.1 = y.2.1.outer ∧ y.2.1.marked ∧
            y.2.1.takesRight p {w | y.2.1.logPoint w ∈ y.2.1.region \ y.2.2.trace}
              (fun w => m j y (value (y.2.1.logPoint w)) - AnnularCut.γ p * (y.2.1.diskLift w).im -
                chi p.q * y.2.1.diskTurn w)) ∧
          ∀ (ρ : Measure Seen) (κ : AnnularCut × Curve → Measure Curve), MovingLaw p (S.R δ u D) j ρ κ →
            ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
              (z.1.outer, z.1, z.2.1) ∈ G j ∧
              (∀ᵐ B ∂κ (z.1, z.2.2), (z.1, pairAt j z.2.2 B) ∈ GP) ∧
              ∀ φ : PlaneTest,
                ∫ B, charGaussian (regular ⊤ (mP (z.1, pairAt j z.2.2 B)) φ)
                    (greenCov (pairDomain (z.1, pairAt j z.2.2 B)) φ φ) ∂κ (z.1, z.2.2) =
                  charGaussian (regular ⊤ (m j (z.1.outer, z.1, z.2.1)) φ)
                    (greenCov (heldDomain (z.1.outer, z.1, z.2.1)) φ φ) := by
  classical
  have hq : p.q ∈ Ioo (0 : ℝ) 4 := hp.1
  have hex : ∀ (w : Word) (S : Set Sph), ∃ M : Curve → ℂ → ℝ,
      w.ready → IsClosed S → StoppedMean p.q w S M := by
    intro w S
    by_cases h : w.ready ∧ IsClosed S
    · obtain ⟨M, hM⟩ := stopped_given p.q hq.1 hq.2 w h.1 S h.2
      exact ⟨M, fun _ _ => hM⟩
    · exact ⟨0, fun hw hS => absurd ⟨hw, hS⟩ h⟩
  choose Mf hMf using hex
  obtain ⟨m, mP, G, GP, h1, h2, h3, h4, h5, h6, h7, h8, H⟩ := means_exist p P hp hP u hu δ hm ht
  refine ⟨m, mP, G, GP, h1, h2, h3, h4, h5, h6, h7, h8, fun J hJ e S D hae j => ?_⟩
  obtain ⟨ha, hb⟩ := H Mf hMf J hJ e S D hae j
  refine ⟨ha, fun ρ κ hML => ?_⟩
  filter_upwards [hb ρ κ hML, chambers_exist p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML] with z hz hz' hpos
  obtain ⟨hzG, hzP, hmeans⟩ := hz hpos
  obtain ⟨C, ch, hC⟩ := hz' hpos
  obtain ⟨hmn, hint, hint'⟩ := hmeans C ch hC
  have := hML.2.1 (z.1, z.2.2)
  exact ⟨hzG, hzP, fun φ => cells_identity hq Mf hMf (κ (z.1, z.2.2)) C _ (fun B => mP (z.1, pairAt j z.2.2 B))
    (h3 j _ hzG) hmn hint hint' φ⟩

/-! ### Assembly -/

/-- `chamber_glue` of PiecesDom, with `TrueData` for `GoodOn`. -/
theorem chamber_glue_of_pieces (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (δ : Decor) (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) :
    ∃ (lam : Kernel (AnnularCut × DirectedPair) PlaneField) (m : Bool → Held → ℂ → ℝ)
      (N : Bool → Kernel Held PlaneField),
      IsMarkovKernel lam ∧ (∀ j, IsMarkovKernel (N j)) ∧ (∀ j, Measurable fun z => regular ⊤ (m j z)) ∧
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          (∀ᵐ y ∂(onSuccess (S.R δ u D)).map (heldOf j), HeldGood p y (m j y) (N j y)) ∧
          ∀ (ρ : Measure Seen) (κ : AnnularCut × Curve → Measure Curve), MovingLaw p (S.R δ u D) j ρ κ →
            ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
              (κ (z.1, z.2.2)).bind (fun B => lam (z.1, pairAt j z.2.2 B)) = N j (z.1.outer, z.1, z.2.1) := by
  obtain ⟨m, mP, G, GP, hG, hGP, hd, hdP, hmm, hmP, hv, hvP, H⟩ := glue_means p P hp hP u hu δ hm ht
  obtain ⟨lam, hlam, hlamc'⟩ := gauss_kernel (fun w => if w ∈ GP then pairDomain w else ∅) mP GP hGP
    (fun w hw => by rw [if_pos hw]; exact hdP w hw) hmP hvP
  have hlamc : ∀ t ∈ GP, ∀ φ : PlaneTest, ∫ h, cis (h φ) ∂lam t =
      charGaussian (regular ⊤ (mP t) φ) (greenCov (pairDomain t) φ φ) := fun t ht φ => by
    have h := hlamc' t ht φ
    rwa [if_pos ht] at h
  have hN := fun j => gauss_kernel heldDomain (m j) (G j) (hG j) (hd j) (hmm j) hv
  choose N hN hNc using hN
  refine ⟨lam, m, N, hlam, hN, hmm, fun J hJ e S D hae j => ?_⟩
  obtain ⟨h1, h2⟩ := H J hJ e S D hae j
  refine ⟨h1.mono fun y hy => ⟨hy.2.1, hy.2.2.1, (hd j y hy.1).2, hy.2.2.2, fun φ => hNc j y hy.1 φ⟩,
    fun ρ κ hML => ?_⟩
  filter_upwards [h2 ρ κ hML] with z hz hpos
  obtain ⟨hzG, hae', hav⟩ := hz hpos
  have hprob := hML.2.1 (z.1, z.2.2)
  have hN' := hN j
  have hf : Measurable fun B : Curve => (z.1, pairAt j z.2.2 B) := by
    refine measurable_const.prodMk ?_
    cases j
    · exact measurable_const.prodMk measurable_id
    · exact measurable_id.prodMk measurable_const
  have hk : Measurable fun B : Curve => lam (z.1, pairAt j z.2.2 B) := lam.measurable.comp hf
  have : IsProbabilityMeasure ((κ (z.1, z.2.2)).bind fun B => lam (z.1, pairAt j z.2.2 B)) := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ hk.aemeasurable]
    simp
  refine field_ext _ _ fun φ => ?_
  have hev : Measurable fun h : PlaneField => cis (h φ) := by
    have h0 : Measurable fun h : PlaneField => h φ :=
      (measurable_pi_apply φ).comp (comap_measurable fun (h : PlaneField) (ψ : PlaneTest) => h ψ)
    exact (h0.complex_ofReal.mul_const _).cexp
  have hb : ∀ h : PlaneField, ‖cis (h φ)‖ ≤ 1 := fun h => by
    rw [cis, Complex.norm_exp_ofReal_mul_I]
  have hbind : ∫ h, cis (h φ) ∂(κ (z.1, z.2.2)).bind (fun B => lam (z.1, pairAt j z.2.2 B)) =
      ∫ B, ∫ h, cis (h φ) ∂lam (z.1, pairAt j z.2.2 B) ∂κ (z.1, z.2.2) :=
    Kernel.integral_comp (κ := Kernel.const Unit (κ (z.1, z.2.2))) (η := lam.comap _ hf) (a := ())
      (Integrable.of_bound hev.aestronglyMeasurable 1 (Eventually.of_forall hb))
  rw [hNc j _ hzG φ, ← hav φ, hbind]
  exact integral_congr_ae (hae'.mono fun B hB => hlamc _ hB φ)

#print axioms IGBlueprint.E3.field_ext
#print axioms IGBlueprint.E3.chambers_product
#print axioms IGBlueprint.E3.chamber_glue_of_pieces

end IGBlueprint.E3
