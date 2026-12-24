import IGBlueprint.Lib.N79_1FedTafLog
import IGBlueprint.Lib.N79_1FedTafSet
import IGBlueprint.Lib.N79_1FedEvt
import IGBlueprint.Lib.N37_4FinGrpMeb

/-!
# `follows_edge` of node 79.1: the event at a contact of the remaining path

`Zset`: at each contact of the radial path with the real line (in the cover, for a short time) the path runs, before and after the contact, along a line
of a field with constant data, and the field of the pair is there such a field with its heights. `Zset_null`: this event is measurable up to null sets.
It has rational data and does not depend on the word of the pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed.Taf

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N22_1Fin (StdAe)

variable {q ρ st κ : ℝ} {d : ℚ≥0} {i : Fin 4} {c ε y a b : ℚ} {R : DiskPair → DiskPair}

/-- The four constant values which occur for one force. -/
def vals (q ρ : ℝ) : Fin 4 → ℝ := ![-lam q, -(lam q * (1 + ρ)), lam q, lam q * (1 + ρ)]

/-- The rational data of an arc: the value, the half disc, the height of the line, the times. -/
abbrev Ix := Fin 4 × ℚ × ℚ × ℚ × ℚ × ℚ

/-- The data are legal, and the times are in `(0, 2d]`. -/
structure OkA (q ρ : ℝ) (d : ℚ≥0) (i : Fin 4) (c ε y a b : ℚ) : Prop where
  pos : 0 < ε
  small : (ε : ℝ) ≤ 1
  near : |(y : ℝ) - c| < ε
  ready : ((flat (vals q ρ i)).word q (-(y : ℝ)) 0).ready
  start : 0 < a
  lt : a < b
  stop : (b : ℝ) ≤ 2 * (d : ℝ)

/-- The path on the cover between two times. -/
def piece (a b : ℚ) (r : Radial) : Curve := Curve.ofFun fun u => pt (tipZ ((a : ℝ) + (b - a) * u).toNNReal r)

/-- The path runs between the times `a` and `b` along the line of the field from the height `y`. -/
def Ev (q ρ st : ℝ) (i : Fin 4) (c ε y a b : ℚ) : Set DiskPair :=
  {x | logRead q st c ε x.2 ∈ fineSet q (vals q ρ i) c ε ∧
    (piece a b x.1).subarc (rdF q (vals q ρ i) c ε y (logRead q st c ε x.2))}

/-- A contact with the real line at the point `ξ` in the times `[0, d]`, not the start. -/
def At (d : ℚ≥0) (x : DiskPair) (ξ : ℝ) : Prop :=
  ξ ≠ x.1.W 0 ∧ ∀ n : ℕ, ∃ u : ℚ≥0, u ≤ d ∧ ‖tipZ (u : ℝ≥0) x.1 - ξ‖ ≤ 1 / (n + 1)

/-- Outside the times `(a,b)` the path is away from `ξ`. -/
def Off (d : ℚ≥0) (a b : ℚ) (x : DiskPair) (ξ : ℝ) : Prop :=
  ∃ n : ℕ, ∀ u : ℚ≥0, u ≤ 2 * d → ((u : ℝ) ≤ a ∨ (b : ℝ) ≤ u) → 1 / ((n : ℝ) + 1) ≤ ‖tipZ (u : ℝ≥0) x.1 - ξ‖

/-- **The event.** -/
def Zset (q ρ st κ : ℝ) (d : ℚ≥0) : Set DiskPair :=
  {x | Short κ 0 d x.1 → ∀ ξ : ℝ, At d x ξ → ∃ (i : Fin 4) (c ε y a b : ℚ), OkA q ρ d i c ε y a b ∧ Off d a b x ξ ∧ x ∈ Ev q ρ st i c ε y a b}

theorem piece_aem {μ : Measure DiskPair} (hR : Measurable R) (hc : ∀ᵐ x ∂μ, Continuous fun u : ℝ≥0 => tipZ u (R x).1) (a b : ℚ) :
    AEMeasurable (fun x : DiskPair => piece a b (R x).1) μ := by
  refine N37_4Fin.aem_ofFun (F := fun (x : DiskPair) u => pt (tipZ ((a : ℝ) + (b - a) * u).toNNReal (R x).1)) (fun u => ?_) ?_
  · exact OnePoint.continuous_coe.measurable.comp ((tipZ_meas _).comp (measurable_fst.comp hR))
  · filter_upwards [hc] with x hx
    exact (OnePoint.continuous_coe.comp (hx.comp (continuous_real_toNNReal.comp (by fun_prop)))).continuousOn

theorem read_meas' (h : OkA q ρ d i c ε y a b) : Measurable fun x : DiskPair => logRead q st c ε x.2 := by
  have h1 : Measurable (logRead q st c ε) := logRead_meas (h.small.trans (by linarith [Real.pi_gt_three]))
  exact h1.comp measurable_snd

theorem line_meas' (hq : flowing q) (h : OkA q ρ d i c ε y a b) :
    Measurable fun x : DiskPair => rdF q (vals q ρ i) c ε y (logRead q st c ε x.2) := by
  have h1 : Measurable (rdF q (vals q ρ i) c ε y) := (rdF_reads hq h.near h.ready).1
  exact h1.comp (read_meas' h)

theorem Ev_null (hq : flowing q) {μ : Measure DiskPair} [IsFiniteMeasure μ] (hR : Measurable R)
    (hc : ∀ᵐ x ∂μ, Continuous fun u : ℝ≥0 => tipZ u (R x).1) (h : OkA q ρ d i c ε y a b) :
    NullMeasurableSet {x | R x ∈ Ev q ρ st i c ε y a b} μ := by
  have h0 : MeasurableSet {x : DiskPair | logRead q st c ε (R x).2 ∈ fineSet q (vals q ρ i) c ε} :=
    (fineSet_spec hq).1.preimage ((read_meas' h).comp hR)
  set f : DiskPair → Curve × Curve := fun x => (piece a b (R x).1, rdF q (vals q ρ i) c ε y (logRead q st c ε (R x).2)) with hf
  have h1 : AEMeasurable f μ := (piece_aem hR hc a b).prodMk ((line_meas' hq h).comp hR).aemeasurable
  have h2 : NullMeasurableSet (f ⁻¹' {z | z.1.subarc z.2}) μ := by
    refine ((N63_1Fin.null_subarc (μ.map (h1.mk f))).preimage (h1.measurable_mk.quasiMeasurePreserving μ)).congr ?_
    filter_upwards [h1.ae_eq_mk] with x hx
    show ((h1.mk f x) ∈ {z : Curve × Curve | z.1.subarc z.2}) = (f x ∈ {z : Curve × Curve | z.1.subarc z.2})
    rw [hx]
  exact h0.nullMeasurableSet.inter h2

theorem At_meas : MeasurableSet {z : DiskPair × ℝ | At d z.1 z.2} := by
  have hW : Measurable fun z : DiskPair × ℝ => z.1.1.W 0 := ((measurable_pi_apply 0).comp N20_1T.measurable_W).comp measurable_fst.fst
  have hT : ∀ u : ℝ≥0, Measurable fun z : DiskPair × ℝ => tipZ u z.1.1 := fun u => (tipZ_meas u).comp measurable_fst.fst
  have hh : Measurable fun z : DiskPair × ℝ => ((z.2 : ℝ) : ℂ) := Complex.measurable_ofReal.comp measurable_snd
  refine (measurableSet_eq_fun measurable_snd hW).compl.inter ?_
  show MeasurableSet {z : DiskPair × ℝ | ∀ n : ℕ, ∃ u : ℚ≥0, u ≤ d ∧ _}
  simp only [ofPred_forall, ofPred_exists, ofPred_and]
  exact .iInter fun n => .iUnion fun u => (MeasurableSet.const _).inter (measurableSet_le ((hT _).sub hh).norm measurable_const)

theorem Off_meas : MeasurableSet {z : DiskPair × ℝ | Off d a b z.1 z.2} := by
  have hT : ∀ u : ℝ≥0, Measurable fun z : DiskPair × ℝ => tipZ u z.1.1 := fun u => (tipZ_meas u).comp measurable_fst.fst
  have hh : Measurable fun z : DiskPair × ℝ => ((z.2 : ℝ) : ℂ) := Complex.measurable_ofReal.comp measurable_snd
  simp only [Off, ofPred_forall, ofPred_exists]
  exact .iUnion fun n => .iInter fun u => .iInter fun _ => .iInter fun _ => measurableSet_le measurable_const ((hT _).sub hh).norm

/-- **The event is measurable up to null sets.** -/
theorem Zset_null (hq : flowing q) {μ : Measure DiskPair} [IsFiniteMeasure μ] (hμ : StdAe μ) (hR : Measurable R)
    (hc : ∀ᵐ x ∂μ, Continuous fun u : ℝ≥0 => tipZ u (R x).1) : NullMeasurableSet {x | R x ∈ Zset q ρ st κ d} μ := by
  have h1 : ∀ i : Ix, ∃ E : Set DiskPair, MeasurableSet E ∧ (OkA q ρ d i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2 →
      ∀ᵐ y ∂μ, R y ∈ Ev q ρ st i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2 ↔ y ∈ E) := by
    intro i
    by_cases h : OkA q ρ d i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2
    · obtain ⟨E, hE, he⟩ := Ev_null (st := st) hq hR hc h
      exact ⟨E, hE, fun _ => he.mono fun y hy => by simpa using hy⟩
    · exact ⟨∅, .empty, fun h' => absurd h' h⟩
  choose E hE he using h1
  have hR1 : Measurable fun z : DiskPair × ℝ => (R z.1, z.2) := (hR.comp measurable_fst).prodMk measurable_snd
  set Q : Set (DiskPair × ℝ) := {z | Short κ 0 d (R z.1).1 → At d (R z.1) z.2 → ∃ i : Ix,
    OkA q ρ d i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2 ∧ Off d i.2.2.2.2.1 i.2.2.2.2.2 (R z.1) z.2 ∧ z.1 ∈ E i} with hQ
  have hRm : MeasurableSet Q := by
    refine MeasurableSet.imp (Short_meas.preimage (hR.comp measurable_fst)) (MeasurableSet.imp (At_meas.preimage hR1) ?_)
    simp only [ofPred_exists]
    exact .iUnion fun i => (MeasurableSet.const _).inter ((Off_meas.preimage hR1).inter ((hE i).preimage measurable_fst))
  refine (N27_1Fin.forall_null hμ hRm).congr ?_
  filter_upwards [ae_all_iff.2 fun i => (by
    by_cases h : OkA q ρ d i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2
    · exact (he i h).mono fun y hy _ => hy
    · exact ae_of_all _ fun y h' => absurd h' h : ∀ᵐ y ∂μ, OkA q ρ d i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2 →
      (R y ∈ Ev q ρ st i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2 ↔ y ∈ E i))] with y hy
  refine propext ⟨fun h hs t htn => ?_, fun h t hs htn => ?_⟩
  · obtain ⟨⟨i, c, ε, x, a, b⟩, h2, h3, h4⟩ := h t hs htn
    exact ⟨i, c, ε, x, a, b, h2, h3, (hy _ h2).2 h4⟩
  · obtain ⟨i, c, ε, x, a, b, h2, h3, h4⟩ := h hs t htn
    exact ⟨(i, c, ε, x, a, b), h2, h3, (hy (i, c, ε, x, a, b) h2).1 h4⟩

end IGBlueprint.Lib.N79_1Fed.Taf
