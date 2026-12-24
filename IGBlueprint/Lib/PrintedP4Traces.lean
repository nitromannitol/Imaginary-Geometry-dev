import IGBlueprint.Lib.PrintedP4Records
import IGBlueprint.Lib.PrintedP4UnionMany
import IGBlueprint.Lib.N21_2FinOut
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N43_1Fin

/-!
# The traces of several stopped flow lines, read from the record of the stops

The closed traces and their complement as measurable functions of the values of the stop record, defined for every
value of the record. At the record of a sample they are the traces of the stopped lines (a boundary line together
with the real line), and the complement of the union of all traces.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Classical

namespace IGBlueprint.PrintedIV

variable {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- The values of the record of `N` stops. -/
abbrev StopVals (N : ℕ) := Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))

/-- The points of the trace of stop `j`, read from the record. -/
def recPts (z : Fin q → ℂ) (ξ : Fin N → Fin p ⊕ Fin q) (r : StopVals N) (j : Fin N) : ℚ ⊕ ℚ → ℂ :=
  Sum.elim (fun s => Sum.elim (fun a : ℚ => s.2.2 a.toNNRat) fun b : ℚ => ((b : ℝ) : ℂ))
    (fun s => rayPts s.2 (Sum.elim (fun _ => 0) z (ξ j))) (r j)

theorem measurable_recPts (z : Fin q → ℂ) (ξ : Fin N → Fin p ⊕ Fin q) (j : Fin N) (a : ℚ ⊕ ℚ) :
    Measurable fun r : StopVals N => recPts z ξ r j a := by
  have key : Measurable fun v : (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) =>
      Sum.elim (fun s => Sum.elim (fun a : ℚ => s.2.2 a.toNNRat) fun b : ℚ => ((b : ℝ) : ℂ))
        (fun s => rayPts s.2 (Sum.elim (fun _ => 0) z (ξ j))) v a := by
    refine measurable_fun_sum ?_ ?_
    · rcases a with a | b
      · exact (measurable_pi_apply a.toNNRat).comp (measurable_snd.comp measurable_snd)
      · exact measurable_const
    · rcases a with a | b
      · have h : Measurable fun s : ℝ × (ℚ → ℂ) => s.2 a := (measurable_pi_apply a).comp measurable_snd
        exact Measurable.ite ((measurableSet_eq_fun h measurable_const).compl) (h.cexp.add_const _) measurable_const
      · exact measurable_const
  exact key.comp (measurable_pi_apply j)

/-- The records whose point families are all chained. -/
def recGood (z : Fin q → ℂ) (ξ : Fin N → Fin p ⊕ Fin q) : Set (StopVals N) :=
  {r | ∀ j, Chained (recPts z ξ r j)}

/-- The closed set of stop `j`. -/
def recSet (z : Fin q → ℂ) (ξ : Fin N → Fin p ⊕ Fin q) (j : Fin N) (r : StopVals N) : Set ℂ :=
  closure (range (recPts z ξ r j))

/-- The closed set of stop `j`, emptied on the records which are not chained. -/
def recCut (z : Fin q → ℂ) (ξ : Fin N → Fin p ⊕ Fin q) (j : Fin N) (r : StopVals N) : Set ℂ :=
  if r ∈ recGood z ξ then recSet z ξ j r else ∅

/-- The complement in the half plane of all the sets of the record. -/
def recRest (z : Fin q → ℂ) (ξ : Fin N → Fin p ⊕ Fin q) (r : StopVals N) : Set ℂ :=
  H \ ⋃ j, recSet z ξ j r

variable (z : Fin q → ℂ) (ξ : Fin N → Fin p ⊕ Fin q)

theorem measurableSet_recGood : MeasurableSet (recGood z ξ) := by
  have e : recGood z ξ = ⋂ j, {r | Chained (recPts z ξ r j)} := by
    ext r; simp [recGood]
  rw [e]
  exact MeasurableSet.iInter fun j => measurableSet_chained fun a => measurable_recPts z ξ j a

theorem recCut_closed (j : Fin N) (r : StopVals N) : IsClosed (recCut z ξ j r) := by
  unfold recCut
  split
  · exact isClosed_closure
  · exact isClosed_empty

theorem recCut_connected (j : Fin N) (r : StopVals N) : IsPreconnected (recCut z ξ j r) := by
  unfold recCut
  split
  · rename_i h
    exact isPreconnected_of_chained (h j)
  · exact isPreconnected_empty

theorem measurableSet_disjoint_recCut (j : Fin N) (a : ℂ) (t : ℝ) :
    MeasurableSet {r | Disjoint (closedBall a t) (recCut z ξ j r)} := by
  have e : {r | Disjoint (closedBall a t) (recCut z ξ j r)} =
      (recGood z ξ ∩ {r | closedBall a t ⊆ (closure (range (recPts z ξ r j)))ᶜ}) ∪ (recGood z ξ)ᶜ := by
    ext r
    by_cases h : r ∈ recGood z ξ
    · simp [recCut, recSet, h, subset_compl_iff_disjoint_right]
    · simp [recCut, h]
  rw [e]
  exact ((measurableSet_recGood z ξ).inter (measurableSet_subset_compl_closure
    (fun b => measurable_recPts z ξ j b) (isCompact_closedBall a t))).union (measurableSet_recGood z ξ).compl

theorem recRest_open (r : StopVals N) : IsOpen (recRest z ξ r) ∧ recRest z ξ r ⊆ H :=
  ⟨IsOpen.sdiff (show IsOpen H from isOpen_lt continuous_const continuous_im)
    (isClosed_iUnion_of_finite fun _ => isClosed_closure), sdiff_subset⟩

theorem measurable_gc_recRest (φ : HTest) : Measurable fun r => IGBlueprint.Lib.N42_1Fin.gc (recRest z ξ r) φ φ := by
  refine IGBlueprint.Lib.N21_2Fin.measurable_greenCov_open (fun r => (recRest_open z ξ r).1) (fun K hK => ?_) φ φ
  have e : {r : StopVals N | K ⊆ recRest z ξ r} =
      {_r | K ⊆ H} ∩ ⋂ j, {r | K ⊆ (closure (range (recPts z ξ r j)))ᶜ} := by
    ext r
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, recRest, recSet, subset_sdiff, subset_compl_iff_disjoint_right,
      disjoint_iUnion_right]
  rw [e]
  exact (MeasurableSet.const _).inter
    (MeasurableSet.iInter fun j => measurableSet_subset_compl_closure (fun a => measurable_recPts z ξ j a) hK)

/-- **The record of a sample.** For almost every sample, the sets read from the record are the closed traces (a
boundary line with the real line added), and they are chained. -/
theorem ae_recSet (P : Measure Ω) [IsProbabilityMeasure P] {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    {h : Ω → HField} {x φ : Fin p → ℝ} {z : Fin q → ℂ} {θ : Fin q → ℝ}
    {η : Fin p → Ω → ℝ≥0 → ℂ} {ζ : Fin p → Ω → ℝ≥0∞} {γ : Fin q → Ω → Ray}
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    {ξ : Fin N → Fin p ⊕ Fin q} {σ : Fin N → Ω → ℝ≥0∞} {ρ : Fin N → Ω → ℝ}
    (hσζ : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω) :
    ∀ᵐ ω ∂P,
      let r : StopVals N := fun j => stopRec η ζ z γ k θ ξ σ ρ j ω
      r ∈ recGood z ξ ∧
      (∀ j i, ξ j = .inl i →
        recSet z ξ j r = stopTrace η z γ k θ ξ σ ρ j ω ∪ range ((↑) : ℝ → ℂ)) ∧
      (∀ j i, ξ j = .inr i → recSet z ξ j r = stopTrace η z γ k θ ξ σ ρ j ω) ∧
      recRest z ξ r = manyRest η z γ k θ ξ σ ρ ω := by
  have hline : ∀ i, ∀ᵐ ω ∂P, ContinuousOn (η i ω) {t | (t : ℝ≥0∞) ≤ ζ i ω} ∧ η i ω 0 = x i := by
    intro i
    obtain ⟨h', 𝓕, W, VL, VR, B, -, -, hgen⟩ := hη i
    filter_upwards [hgen] with ω hgen
    refine ⟨?_, sub_eq_zero.1 hgen.1⟩
    have hsub : Continuous fun w : ℂ => w + (x i : ℂ) := continuous_id.add continuous_const
    exact (hsub.comp_continuousOn hgen.2.1).congr fun t _ => (sub_add_cancel (η i ω t) (x i : ℂ)).symm
  have hray : ∀ i, ∀ᵐ ω ∂P, IGBlueprint.Lib.N28_2Fin.Fine (around hWin (z i)) (γ i ω) := fun i =>
    IGBlueprint.Lib.N28_2Fin.ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1
      (IGBlueprint.Lib.N28_4Fin.good hk) hk.2 (IGBlueprint.Lib.N43_1Fin.half_fits (k := k) hb) (hγ i)
  have hle : ∀ᵐ ω ∂P, ∀ j i, ξ j = .inl i → σ j ω ≤ ζ i ω := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun i => ?_
    by_cases h : ξ j = .inl i
    · exact (hσζ j i h).mono fun ω h1 _ => h1
    · exact ae_of_all _ fun ω h1 => absurd h1 h
  filter_upwards [ae_all_iff.2 hline, ae_all_iff.2 hray, hle] with ω hline hray hle r
  have hL : ∀ j i, ξ j = .inl i →
      recSet z ξ j r = stopTrace η z γ k θ ξ σ ρ j ω ∪ range ((↑) : ℝ → ℂ) ∧ Chained (recPts z ξ r j) := by
    intro j i hj
    have e : recPts z ξ r j = linePts (η i ω) (σ j ω) (ζ i ω) := by
      simp only [r, recPts, stopRec, hj, Sum.elim_inl]
      rfl
    have e' : stopTrace η z γ k θ ξ σ ρ j ω = closure (η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ j ω}) := by
      simp only [stopTrace, hj, Sum.elim_inl]
    obtain ⟨h1, h2⟩ := line_record (η i ω) (x i) (hle j i hj) (hline i).1 (hline i).2
    rw [recSet, e, e']
    exact ⟨h1, h2⟩
  have hR : ∀ j i, ξ j = .inr i →
      recSet z ξ j r = stopTrace η z γ k θ ξ σ ρ j ω ∧ Chained (recPts z ξ r j) := by
    intro j i hj
    have e : recPts z ξ r j = rayPts (rayPast (z i) (γ i) k (θ i) (ρ j ω) ω) (z i) := by
      simp only [r, recPts, stopRec, hj, Sum.elim_inr]
    have e' : stopTrace η z γ k θ ξ σ ρ j ω = closure ((Passage.ray hWin (z i) (γ i ω) k (θ i)).pos ''
        ((Passage.ray hWin (z i) (γ i ω) k (θ i)).I ∩ Iic (ρ j ω))) := by
      simp only [stopTrace, hj, Sum.elim_inr]
    have hdeck : IGBlueprint.deck 0 ∘ Ray.logPath (around hWin (z i)) (γ i ω) =
        Ray.logPath (around hWin (z i)) (γ i ω) := by
      funext t
      simp [IGBlueprint.deck]
    have hI := (hray i).logArc 0
    rw [hdeck] at hI
    obtain ⟨h1, h2⟩ := ray_record hI ⟨_, IGBlueprint.Lib.N25_6Fin.endTime_alive 0⟩ (z i) (ρ j ω)
      (g := rayPast (z i) (γ i) k (θ i) (ρ j ω) ω) (fun a => rfl)
    have epos : (Passage.ray hWin (z i) (γ i ω) k (θ i)).pos =
        fun t => cexp (Ray.logPath (around hWin (z i)) (γ i ω) t) + z i := by
      funext t
      show cexp (IGBlueprint.deck 0 (Ray.logPath (around hWin (z i)) (γ i ω) t)) + z i = _
      simp [IGBlueprint.deck]
    rw [recSet, e, e', epos]
    exact ⟨h1, h2⟩
  refine ⟨fun j => ?_, fun j i hj => (hL j i hj).1, fun j i hj => (hR j i hj).1, ?_⟩
  · rcases hj : ξ j with i | i
    · exact (hL j i hj).2
    · exact (hR j i hj).2
  · have key : ∀ w ∈ H, ∀ j, w ∈ recSet z ξ j r ↔ w ∈ stopTrace η z γ k θ ξ σ ρ j ω := by
      intro w hw j
      rcases hj : ξ j with i | i
      · rw [(hL j i hj).1, mem_union, or_iff_left]
        rintro ⟨y, rfl⟩
        exact lt_irrefl (0 : ℝ) (show (0 : ℝ) < (y : ℂ).im from hw)
      · rw [(hR j i hj).1]
    ext w
    simp only [recRest, manyRest, Set.mem_sdiff, Set.mem_iUnion]
    exact and_congr_right fun hw => not_congr (exists_congr fun j => key w hw j)

end IGBlueprint.PrintedIV
