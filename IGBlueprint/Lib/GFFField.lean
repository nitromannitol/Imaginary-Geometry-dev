import IGBlueprint.Fields
import IGBlueprint.Lib.FlowLineLaw
import IGBlueprint.Lib.N2_3Couple
import InteractingSLE.Spec.Supplement.GW2JointKernelProofChart
import InteractingSLE.Spec.Supplement.GB6RestartProofData
import InteractingSLE.Spec.Supplement.BRLeafGB6
import InteractingSLE.Spec.Exist.StagedLawStep
import InteractingSLE.Spec.Exist.Param12Canonical
import InteractingSLE.Spec.Sec5.CfRegQ
import InteractingSLE.Spec.Exist.StagedLaw3Main

/-!
# A field for a given counterflow, and the word read off a field's law

Two general bridge steps from IG I's fields to the chordal laws of this package.

* `returnInv a k = returnField (a - 2πk) (-k)`: **the inverse of the return field**
  (`returnField_returnInv`, `returnInv_returnField`).
* **A field for a given word** (B1): on the law space `DistOn ℍ` under `c.gffLaw` (the GFF law
  with the data of a sorted boundary word `c`), the field `canonField κ = returnInv (πχ) χ` has
  return field the identity, so its return field is a GFF with data `c`
  (`isGFF_returnField_canonField`), it is itself a GFF (`isGFF_canonField`), and the
  field-determined driver `canonDrv` drives its centred counterflow
  (`isCenteredCounterflowDriver_canon`); the path of that driver has law
  `chordal (16/κ) (flowWord (16/κ) c.fn c.jumps 0)` (`chordal_canon`).
* **The word is determined by the law** (B2): two piecewise-constant data of one GFF (or of two
  fields with one law) give the same flow-line word (`flowWord_eq_of_isGFF`,
  `flowWord_eq_of_law`); hence a centred counterflow driver of a field whose return field has
  the data of `c` drives the flow line for the data of `c` itself
  (`isFlowLineDriver_of_counterflow`), and its path has law
  `chordal (16/κ) (flowWord (16/κ) c.fn c.jumps 0)` (`chordal_counterflow_word`).
* `adjWord K l r`: a sorted boundary word with one jump at `0` whose flow-line word is the
  adjacent word: `flowWord K (adjWord K l r).fn (adjWord K l r).jumps 0 = Word.adjacent l r`
  (`flowWord_adjWord`), so `adjLaw K l r` is the law of the canonical counterflow path
  (`adjLaw_eq_map_canon`).
* `exists_isStagedHistory_canon`: for `0 < κ < 4` the canonical field has the staged histories
  of Theorem 1.4 (the entry point of the boundary walks).
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.GFFField

open IGBlueprint IGBlueprint.Lib.FlowLineLaw
open InteractingSLE InteractingSLE.Sec7.StripSysField
open LQGMetric (DistOn TestOn)
open QuantumZipper (H chiC)

/-! ### The inverse of the return field -/

/-- The inverse of `returnField a k`. -/
def returnInv (a k : ℝ) : DistOn hWin → DistOn hWin :=
  returnField (a - 2 * Real.pi * k) (-k)

theorem measurable_returnInv (a k : ℝ) : Measurable (returnInv a k) :=
  measurable_returnField _ _

/-- `∫ ℓ · (R φ) = -2π ∫ φ - ∫ ℓ φ` for the source lift `ℓ` and the return chart `R`. -/
theorem integral_lift_pushTest (φ : TestOn hWin) :
    ∫ z, infinitySourceChart.2.2 z * Chart.pushTest isConformal_infinityReturnChart φ z =
      -(2 * Real.pi) * (∫ w, φ w) - ∫ w, infinitySourceChart.2.2 w * φ w := by
  rw [Chart.integral_mul_pushTest isConformal_infinityReturnChart φ]
  have hi1 : Integrable fun w => φ w :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hi2 : Integrable fun w => infinitySourceChart.2.2 w * φ w :=
    InteractingSLE.integrable_mul_testOn_of_continuousOn continuousOn_infinitySourceChart_lift' φ
  rw [← integral_const_mul, ← integral_sub (hi1.const_mul _) hi2]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change infinitySourceChart.2.2 (-w⁻¹) * φ w = -(2 * Real.pi) * φ w - infinitySourceChart.2.2 w * φ w
  by_cases hw : w ∈ H
  · rw [Theorem14.GW2JointKernel.infinitySourceChart_lift_negInv hw]
    ring
  · rw [InteractingSLE.testOn_eq_zero_of_notMem_H φ hw]
    ring

/-- **`returnInv a k` is a right inverse of `returnField a k`.** -/
theorem returnField_returnInv (a k : ℝ) (g : DistOn hWin) :
    returnField a k (returnInv a k g) = g := by
  ext φ
  rw [returnInv, returnField_apply, returnField_apply, pushTest_return_pushTest' φ,
    Chart.integral_pushTest isConformal_infinityReturnChart φ, integral_lift_pushTest]
  ring
where
  pushTest_return_pushTest' (φ : TestOn hWin) :
      Chart.pushTest isConformal_infinityReturnChart
        (Chart.pushTest isConformal_infinityReturnChart φ) = φ := by
    have := pushTest_return_pushTest φ
    rwa [← Theorem14.GW2JointKernel.pushTest_return_eq φ] at this

/-- **`returnInv a k` is a left inverse of `returnField a k`.** -/
theorem returnInv_returnField (a k : ℝ) (Y : DistOn hWin) :
    returnInv a k (returnField a k Y) = Y := by
  have h := returnField_returnInv (a - 2 * Real.pi * k) (-k) Y
  rw [returnInv] at h ⊢
  have e1 : a - 2 * Real.pi * k - 2 * Real.pi * -k = a := by ring
  rw [e1, neg_neg] at h
  exact h

/-! ### The word of a field's law -/

/-- The flow-line word as a function of the genuine jumps and the one-sided limits. -/
def flowWordOf (κ θ : ℝ) (S : Finset ℝ) (L R : ℝ → ℝ) : Word :=
  wordOf (nL := (S.filter (· < 0)).card + 1) (nR := (S.filter (0 < ·)).card + 1)
    (Fin.cons 0 fun i => (S.filter (· < 0)).orderEmbOfFin rfl (Fin.rev i) - 0)
    (Fin.cons 0 fun i => (S.filter (0 < ·)).orderEmbOfFin rfl i - 0)
    (Fin.cons (-(L 0 + θ * chiC κ) / sleLambda κ - 1) fun i =>
      let y := (S.filter (· < 0)).orderEmbOfFin rfl (Fin.rev i)
      (R y - L y) / sleLambda κ)
    (Fin.cons ((R 0 + θ * chiC κ) / sleLambda κ - 1) fun i =>
      let y := (S.filter (0 < ·)).orderEmbOfFin rfl i
      (R y - L y) / sleLambda κ)

theorem flowWord_eq_flowWordOf (κ θ : ℝ) (b : ℝ → ℝ) (J : Finset ℝ) :
    flowWord κ b J θ = flowWordOf κ θ (PiecewiseConstantBoundaryData.jumpSet b J)
      (PiecewiseConstantBoundaryData.leftLim b) (PiecewiseConstantBoundaryData.rightLim b) := rfl

open PiecewiseConstantBoundaryData in
/-- The flow-line word depends on the data only through its genuine jumps and one-sided limits. -/
theorem flowWord_congr {κ θ : ℝ} {b b' : ℝ → ℝ} {J J' : Finset ℝ}
    (hJ : jumpSet b' J' = jumpSet b J) (hL : leftLim b' = leftLim b) (hR : rightLim b' = rightLim b) :
    flowWord κ b' J' θ = flowWord κ b J θ := by
  rw [flowWord_eq_flowWordOf, flowWord_eq_flowWordOf, hJ, hL, hR]

open PiecewiseConstantBoundaryData in
/-- **Two data of one GFF give the same flow-line word.** -/
theorem flowWord_eq_of_isGFF {κ θ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → DistOn hWin} {b b' : ℝ → ℝ} {J J' : Finset ℝ}
    (hb : IsPiecewiseConstantBoundaryData b J) (hb' : IsPiecewiseConstantBoundaryData b' J')
    (h₁ : IsGFFWithBoundaryData P g b J) (h₂ : IsGFFWithBoundaryData P g b' J') :
    flowWord κ b' J' θ = flowWord κ b J θ := by
  have e := Exist.StagedLaw.eq_of_isGFFWithBoundaryData hb hb' h₁ h₂
  have e' : ∀ y ∉ J ∪ J', b' y = b y := fun y hy => (e y hy).symm
  refine flowWord_congr ?_ (Restart.leftLim_congr e') (Restart.rightLim_congr e')
  rw [← Exist.StagedLaw.jumpSet_eq_of_subset hb' Finset.subset_union_right, Restart.jumpSet_congr e',
    Exist.StagedLaw.jumpSet_eq_of_subset hb Finset.subset_union_left]

/-- **The flow-line word is determined by the law of the field.** -/
theorem flowWord_eq_of_law {κ θ : ℝ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} {g : Ω → DistOn hWin}
    {g' : Ω' → DistOn hWin} {b b' : ℝ → ℝ} {J J' : Finset ℝ}
    (hb : IsPiecewiseConstantBoundaryData b J) (hb' : IsPiecewiseConstantBoundaryData b' J')
    (h₁ : IsGFFWithBoundaryData P g b J) (h₂ : IsGFFWithBoundaryData P' g' b' J')
    (hlaw : P.map g = P'.map g') :
    flowWord κ b' J' θ = flowWord κ b J θ :=
  flowWord_eq_of_isGFF hb hb' h₁ (Sec5.CfRegQ.isGFFWithBoundaryData_of_map_eq h₂ h₁.1 hlaw.symm)

/-- **A centred counterflow driver drives the flow line of the returned field for the data of
any word of that field.** -/
theorem isFlowLineDriver_of_counterflow {κ : ℝ} (hκ : 0 < κ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistOn hWin}
    {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} (hW : IsCenteredCounterflowDriver κ P h W ζ)
    {c : Restart.BoundaryWord}
    (hc : IsGFFWithBoundaryData P (fun ω => returnField (Real.pi * chiC κ) (chiC κ) (h ω)) c.fn c.jumps) :
    IsFlowLineDriver (16 / κ) c.fn c.jumps 0 P
      (fun ω => returnField (Real.pi * chiC κ) (chiC κ) (h ω)) W ζ := by
  obtain ⟨b', J', h', hb', htr, hF⟩ := hW
  have e : h' = fun ω => returnField (Real.pi * chiC κ) (chiC κ) (h ω) :=
    funext fun ω => Supp8.GB6.eq_returnField_of_isChartTransport_R hκ (htr ω)
  subst e
  exact Exist.StagedLaw.isFlowLineDriver_word (by positivity) hc hb' hF

/-- **The law of a centred counterflow path, read with the word of its returned field.** -/
theorem chordal_counterflow_word {κ : ℝ} (hκ : 0 < κ) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistOn hWin}
    {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} (hW : IsCenteredCounterflowDriver κ P h W ζ)
    {c : Restart.BoundaryWord}
    (hc : IsGFFWithBoundaryData P (fun ω => returnField (Real.pi * chiC κ) (chiC κ) (h ω)) c.fn c.jumps) :
    chordal (16 / κ) (flowWord (16 / κ) c.fn c.jumps 0) =
      P.map fun ω => drvPath (fun t => W t ω) (ζ ω) :=
  chordal_flowWord (by positivity) (isFlowLineDriver_of_counterflow hκ hW hc)

/-! ### The canonical field of a word -/

/-- Theorem 1.2 of IG I with its parameter kernel, at universe `0`. -/
theorem theorem12Param : Exist.Staged.Theorem12ParamStatement.{0} :=
  Exist.Param12.theorem12ParamStatement_of_thm12_thm13 N2_3.theorem12 N2_3.theorem13

/-- The canonical field: the inverse return field of a sample of the law space. -/
def canonField (κ : ℝ) : DistOn hWin → DistOn hWin :=
  returnInv (Real.pi * chiC κ) (chiC κ)

/-- The field-determined counterflow driver of the canonical field. -/
def canonDrv {κ : ℝ} (hκ : 0 < κ) (c : Restart.BoundaryWord) (g : DistOn hWin) :
    (ℝ≥0 → ℝ) × ℝ≥0∞ :=
  Theorem14.BRLeaf.cfDrv theorem12Param (k := 16 / κ) (by positivity) c g

theorem returnField_canonField (κ : ℝ) (g : DistOn hWin) :
    returnField (Real.pi * chiC κ) (chiC κ) (canonField κ g) = g :=
  returnField_returnInv _ _ g

/-- **The return field of the canonical field is a GFF with the data of the word.** -/
theorem isGFF_returnField_canonField (κ : ℝ) {c : Restart.BoundaryWord} (hc : c.IsSorted) :
    IsGFFWithBoundaryData c.gffLaw
      (fun g => returnField (Real.pi * chiC κ) (chiC κ) (canonField κ g)) c.fn c.jumps := by
  simp only [returnField_canonField]
  exact c.isGFFWithBoundaryData_gffLaw hc

/-- **The canonical field is a GFF** (with the returned data of the word). -/
theorem isGFF_canonField (κ : ℝ) {c : Restart.BoundaryWord} (hc : c.IsSorted) :
    IsGFFWithBoundaryData c.gffLaw (canonField κ)
      (returnData (Real.pi * chiC κ - 2 * Real.pi * chiC κ) (-chiC κ) c.fn)
      (returnExcept c.jumps) :=
  isGFFWithBoundaryData_returnField _ _ ⟨c.mean, c.isBoundedHarmonicExtension_mean hc⟩
    (c.isGFFWithBoundaryData_gffLaw hc)

/-- **A field for a given word**: under the GFF law of the word, the canonical driver drives the
centred counterflow of the canonical field. -/
theorem isCenteredCounterflowDriver_canon {κ : ℝ} (hκ : 0 < κ) {c : Restart.BoundaryWord}
    (hc : c.IsSorted) :
    IsCenteredCounterflowDriver κ c.gffLaw (canonField κ) (fun t g => (canonDrv hκ c g).1 t)
      (fun g => (canonDrv hκ c g).2) := by
  have h := Theorem14.BRLeaf.isCenteredCounterflowDriver_cfDrv theorem12Param N2_3.theorem13 hκ
    (by positivity) (measurable_returnInv _ _) (isGFF_returnField_canonField κ hc)
  simp only [returnField_returnInv] at h
  exact h

/-- **The law of the canonical counterflow path.** -/
theorem chordal_canon {κ : ℝ} (hκ : 0 < κ) {c : Restart.BoundaryWord} (hc : c.IsSorted) :
    chordal (16 / κ) (flowWord (16 / κ) c.fn c.jumps 0) =
      c.gffLaw.map fun g => drvPath (canonDrv hκ c g).1 (canonDrv hκ c g).2 :=
  chordal_counterflow_word hκ (isCenteredCounterflowDriver_canon hκ hc)
    (isGFF_returnField_canonField κ hc)

/-- **Staged histories of the canonical field**: for `0 < κ < 4`, the canonical field under the GFF
law of a sorted word (a standard Borel space) has staged histories of Theorem 1.4 for every
boundary-continued program, with its piecewise-constant returned data. -/
theorem exists_isStagedHistory_canon {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ < 4) {c : Restart.BoundaryWord}
    (hc : c.IsSorted) :
    ∃ E : ExplSpec → ℕ → DistOn hWin → (ℝ≥0 → ℝ) × ℝ≥0∞, ∀ spec : ExplSpec,
      IsBoundaryContinuedProgram spec.2.2 →
        IsStagedHistory κ (returnData (Real.pi * chiC κ - 2 * Real.pi * chiC κ) (-chiC κ) c.fn)
          (returnExcept c.jumps) c.gffLaw (canonField κ) spec (E spec) :=
  Exist.StagedLaw.exists_isStagedHistory_of_param theorem12Param N2_3.theorem13 hκ hκ4 _ _
    (isPiecewiseConstant_returnData _ _ c.isPiecewiseConstantBoundaryData) (isGFF_canonField κ hc)

/-! ### The adjacent word -/

/-- A flow-line word without genuine jumps off `0` has one mark on each side. -/
theorem flowWordOf_of_empty {κ θ : ℝ} {S : Finset ℝ} {L R : ℝ → ℝ} (hl : S.filter (· < 0) = ∅)
    (hr : S.filter (0 < ·) = ∅) :
    flowWordOf κ θ S L R =
      ⟨[(0, -(L 0 + θ * chiC κ) / sleLambda κ - 1)], [(0, (R 0 + θ * chiC κ) / sleLambda κ - 1)]⟩ := by
  simp only [flowWordOf, wordOf, List.ofFn_succ, Fin.cons_zero, Word.mk.injEq, List.cons.injEq,
    List.ofFn_eq_nil_iff, Finset.card_eq_zero, hl, hr, Fin.cast_zero, and_self]

/-- A boundary word with one jump at `0`, whose flow-line word at variance `K` is the adjacent
word with weights `l` and `r`. -/
def adjWord (K l r : ℝ) : Restart.BoundaryWord :=
  (1, fun _ => 0, fun i => if i = 0 then -sleLambda K * (1 + l) else sleLambda K * (1 + r))

theorem adjWord_isSorted (K l r : ℝ) : (adjWord K l r).IsSorted := fun _ _ _ _ => le_rfl

theorem fn_adjWord (K l r y : ℝ) :
    (adjWord K l r).fn y = if 0 < y then sleLambda K * (1 + r) else -sleLambda K * (1 + l) := by
  by_cases hy : 0 < y
  · have : (adjWord K l r).index y = 1 := by
      simp [Restart.BoundaryWord.index, adjWord, hy]
    simp only [Restart.BoundaryWord.fn, this, hy, ↓reduceIte]
    simp [adjWord]
  · have : (adjWord K l r).index y = 0 := by
      simp [Restart.BoundaryWord.index, adjWord, hy]
    simp only [Restart.BoundaryWord.fn, this, hy, ↓reduceIte]
    simp [adjWord]

theorem mem_jumps_adjWord {K l r y : ℝ} (hy : y ∈ (adjWord K l r).jumps) : y = 0 := by
  obtain ⟨i, -, hi⟩ := Restart.BoundaryWord.mem_jumps.1 hy
  exact hi.symm

open PiecewiseConstantBoundaryData in
theorem leftLim_adjWord (K l r : ℝ) : leftLim (adjWord K l r).fn 0 = -sleLambda K * (1 + l) := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
  have hy' : ¬ 0 < y := not_lt.2 hy.le
  simp only [fn_adjWord, hy', ↓reduceIte]

open PiecewiseConstantBoundaryData in
theorem rightLim_adjWord (K l r : ℝ) : rightLim (adjWord K l r).fn 0 = sleLambda K * (1 + r) := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  simp only [fn_adjWord, hy, ↓reduceIte]

/-- **The flow-line word of the adjacent boundary word is the adjacent word.** -/
theorem flowWord_adjWord {K : ℝ} (hK : 0 < K) (l r : ℝ) :
    flowWord K (adjWord K l r).fn (adjWord K l r).jumps 0 = Word.adjacent l r := by
  have hS : ∀ y ∈ PiecewiseConstantBoundaryData.jumpSet (adjWord K l r).fn (adjWord K l r).jumps,
      y = 0 := fun y hy => mem_jumps_adjWord (Finset.mem_filter.1 hy).1
  have hl : (PiecewiseConstantBoundaryData.jumpSet (adjWord K l r).fn (adjWord K l r).jumps).filter
      (· < 0) = ∅ := Finset.filter_eq_empty_iff.2 fun y hy h => by rw [hS y hy] at h; exact lt_irrefl _ h
  have hr : (PiecewiseConstantBoundaryData.jumpSet (adjWord K l r).fn (adjWord K l r).jumps).filter
      (0 < ·) = ∅ := Finset.filter_eq_empty_iff.2 fun y hy h => by rw [hS y hy] at h; exact lt_irrefl _ h
  rw [flowWord_eq_flowWordOf, flowWordOf_of_empty hl hr, leftLim_adjWord, rightLim_adjWord]
  have hlam : sleLambda K ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hK)).ne'
  have e1 : -(-sleLambda K * (1 + l) + 0 * chiC K) / sleLambda K - 1 = l := by
    field_simp
    ring
  have e2 : (sleLambda K * (1 + r) + 0 * chiC K) / sleLambda K - 1 = r := by
    field_simp
    ring
  rw [e1, e2]
  rfl

/-- **The adjacent chord as a canonical counterflow path**: for `K > 0`, `adjLaw K l r` is the law,
under the GFF law of `adjWord K l r`, of the path of the canonical counterflow driver at
`κ = 16/K`. -/
theorem adjLaw_eq_map_canon {K : ℝ} (hK : 0 < K) (l r : ℝ) :
    adjLaw K l r = (adjWord K l r).gffLaw.map fun g =>
      drvPath (canonDrv (κ := 16 / K) (by positivity) (adjWord K l r) g).1
        (canonDrv (κ := 16 / K) (by positivity) (adjWord K l r) g).2 := by
  have h := chordal_canon (κ := 16 / K) (by positivity) (adjWord_isSorted K l r)
  have e : (16 : ℝ) / (16 / K) = K := by field_simp
  rw [e, flowWord_adjWord hK] at h
  exact h

end IGBlueprint.Lib.GFFField
