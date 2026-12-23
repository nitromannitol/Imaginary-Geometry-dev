import IGBlueprint.Lib.N62_6FinObj
import IGBlueprint.Lib.ExtWangWuLevelContact
import IGBlueprint.Lib.N1_1LiftMeas

/-!
# Node 62.6: the event of the arrival, and its measurability

`Adm`: the frame map carries the outside of a disk near the landing point; this is a property of the record. `Runs`: every line which stays outside such a disk runs along
the probe, tested at rational times. `Lies`: near the landing point there are lines which stay outside any disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib

variable {k φ l c₀ : ℝ} {ρ : HField → Rec} {p : Side → Rec → ℝ} {x : Rec → ℝ} {T : Rec × ℝ → ℝ} {Φ : Curve × ℂ → ℂ} {Lm : ℚ → HField → Curve}

theorem far_iff {ξ M : ℝ} {c : Curve} : c ∈ Far ξ M ↔ ∀ s : ℚ, (s:ℝ) ∈ Icc (0:ℝ) 1 → c.run s = pole ∨ M ≤ ‖value (c.run s) + ξ‖ := by
  refine ⟨fun h s hs => h ⟨s, hs, rfl⟩, fun h => ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  by_contra hn
  have h1 : (c.run ⁻¹' {p : Sph | p = pole ∨ M ≤ ‖value p + ξ‖}ᶜ) ∈ 𝓝[Icc (0:ℝ) 1] s :=
    (N1_2.continuousOn_run c s hs) ((far_closed ξ M).isOpen_compl.mem_nhds hn)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  obtain ⟨q, h3, h4⟩ := exists_rat_btwn (show max 0 (s - δ) < min 1 (s + δ) by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨one_pos, by linarith [hs.1]⟩, by linarith [hs.2], by linarith⟩)
  obtain ⟨h5, h6⟩ := max_lt_iff.1 h3
  obtain ⟨h7, h8⟩ := lt_min_iff.1 h4
  exact h2 (a := (q:ℝ)) ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩, h5.le, h7.le⟩ (h q ⟨h5.le, h7.le⟩)

/-- The outside of the disk of radius `R'` is carried near the landing point. -/
def Adm (Φ : Curve × ℂ → ℂ) (p : Side → Rec → ℝ) (x : Rec → ℝ) (R' ε : ℝ) (r : Rec) : Prop :=
  ∀ a b : ℚ, 0 ≤ (b:ℝ) → R' < ‖(((a:ℝ):ℂ) + ((b:ℝ):ℂ) * Complex.I)‖ → ‖Φ (r.1, (p .left r : ℂ) - (((a:ℝ):ℂ) + ((b:ℝ):ℂ) * Complex.I)⁻¹) - (x r : ℂ)‖ ≤ ε

/-- The place of the line from `v` at the time `s` in the half-plane. -/
def place (Φ : Curve × ℂ → ℂ) (k φ l c₀ : ℝ) (p : Side → Rec → ℝ) (T : Rec × ℝ → ℝ) (v : ℝ) (s : ℝ) (q : Rec × HField) : Sph :=
  pt (Φ (q.1.1, (p .left q.1 : ℂ) - (((xi p T v q.1 : ℝ) : ℂ) + value ((crv k φ l c₀ p T v q).run s))⁻¹))

/-- Every line which stays far away runs along the probe. -/
def Runs (Φ : Curve × ℂ → ℂ) (k φ l c₀ : ℝ) (ρ : HField → Rec) (p : Side → Rec → ℝ) (x : Rec → ℝ) (T : Rec × ℝ → ℝ) (Lm : ℚ → HField → Curve) (i : Idx) :
    Set (HField × HField) :=
  {q | ∀ v R' ε : ℚ, 2 / (i.2.2.2 : ℝ) ≤ R' → 0 < (ε:ℝ) → (v:ℝ) < x (ρ q.1) → |x (ρ q.1) - i.2.1| + 2 * ε ≤ i.2.2.1 → Adm Φ p x R' ε (ρ q.1) →
    crv k φ l c₀ p T v (ρ q.1, q.2) ∈ Far (xi p T v (ρ q.1)) (R' + 1) → ∀ s : ℚ, (s:ℝ) ∈ Ico (0:ℝ) 1 →
      place Φ k φ l c₀ p T v s (ρ q.1, q.2) ∈ (Lm v q.1).trace}

/-- Near the landing point some lines stay far away. -/
def Lies (k φ l c₀ : ℝ) (ρ : HField → Rec) (p : Side → Rec → ℝ) (x : Rec → ℝ) (T : Rec × ℝ → ℝ) : Set (HField × HField) :=
  {q | ∀ M n : ℕ, ∃ v : ℚ, (v:ℝ) ∈ Ioo (x (ρ q.1) - 1 / ((n:ℝ) + 1)) (x (ρ q.1)) ∧ crv k φ l c₀ p T v (ρ q.1, q.2) ∈ Far (xi p T v (ρ q.1)) M}

theorem meas_run' (s : ℝ) : Measurable fun c : Curve => c.run s := N1_1.measurable_run s

theorem meas_farP (hρ : Measurable ρ) (hp : ∀ s, Measurable (p s)) (hT : Measurable T) (v M : ℝ) :
    MeasurableSet {q : HField × HField | crv k φ l c₀ p T v (ρ q.1, q.2) ∈ Far (xi p T v (ρ q.1)) M} := by
  have h1 : Measurable fun q : HField × HField => ((ρ q.1, q.2) : Rec × HField) := (hρ.comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable fun q : HField × HField => crv k φ l c₀ p T v (ρ q.1, q.2) := (meas_crv hp hT v).comp h1
  have h3 : Measurable fun q : HField × HField => xi p T v (ρ q.1) := (meas_xi hp hT v).comp (hρ.comp measurable_fst)
  simp only [far_iff, ofPred_forall]
  refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => ?_
  have h4 : Measurable fun q : HField × HField => (crv k φ l c₀ p T v (ρ q.1, q.2)).run s := (meas_run' _).comp h2
  exact (h4 (measurableSet_singleton pole)).union (measurableSet_le measurable_const (((N1_1.measurable_value.comp h4).add (Complex.measurable_ofReal.comp h3)).norm))

theorem meas_adm (hΦ : Measurable Φ) (hp : ∀ s, Measurable (p s)) (hx : Measurable x) (R' ε : ℝ) : MeasurableSet {r | Adm Φ p x R' ε r} := by
  simp only [Adm, ofPred_forall]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => measurableSet_le ?_ measurable_const
  exact ((hΦ.comp (measurable_fst.prodMk ((Complex.measurable_ofReal.comp (hp .left)).sub_const _))).sub (Complex.measurable_ofReal.comp hx)).norm

theorem meas_place (hΦ : Measurable Φ) (hp : ∀ s, Measurable (p s)) (hT : Measurable T) (v s : ℝ) : Measurable (place Φ k φ l c₀ p T v s) := by
  have h1 : Measurable fun q : Rec × HField => value ((crv k φ l c₀ p T v q).run s) := N1_1.measurable_value.comp ((meas_run' s).comp (meas_crv hp hT v))
  have h2 : Measurable fun q : Rec × HField => ((xi p T v q.1 : ℝ) : ℂ) := Complex.measurable_ofReal.comp ((meas_xi hp hT v).comp measurable_fst)
  have h3 : Measurable fun q : Rec × HField => (p .left q.1 : ℂ) := Complex.measurable_ofReal.comp ((hp .left).comp measurable_fst)
  exact OnePoint.continuous_coe.measurable.comp (hΦ.comp ((measurable_fst.comp measurable_fst).prodMk (h3.sub (h2.add h1).inv)))

theorem meas_imp {Y : Type} [MeasurableSpace Y] {A B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) : MeasurableSet {q | q ∈ A → q ∈ B} := by
  have h : {q | q ∈ A → q ∈ B} = Aᶜ ∪ B := ext fun q => imp_iff_not_or
  rw [h]; exact hA.compl.union hB

theorem meas_runs (hΦ : Measurable Φ) (hρ : Measurable ρ) (hp : ∀ s, Measurable (p s)) (hx : Measurable x) (hT : Measurable T) (hL : ∀ v, Measurable (Lm v)) (i : Idx) :
    MeasurableSet (Runs Φ k φ l c₀ ρ p x T Lm i) := by
  have h1 : Measurable fun q : HField × HField => ((ρ q.1, q.2) : Rec × HField) := (hρ.comp measurable_fst).prodMk measurable_snd
  have hxρ : Measurable fun q : HField × HField => x (ρ q.1) := hx.comp (hρ.comp measurable_fst)
  simp only [Runs, ofPred_forall]
  refine MeasurableSet.iInter fun v => MeasurableSet.iInter fun R' => MeasurableSet.iInter fun ε => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  refine meas_imp (A := {q | (v:ℝ) < x (ρ q.1)}) (measurableSet_lt measurable_const hxρ) (meas_imp (A := {q | |x (ρ q.1) - i.2.1| + 2 * ε ≤ i.2.2.1}) ?_ (meas_imp (A := {q : HField × HField | Adm Φ p x R' ε (ρ q.1)})
    ((hρ.comp measurable_fst) (meas_adm hΦ hp hx R' ε)) (meas_imp (meas_farP hρ hp hT v (R' + 1)) (B := {q | ∀ s : ℚ, (s:ℝ) ∈ Ico (0:ℝ) 1 → place Φ k φ l c₀ p T v s (ρ q.1, q.2) ∈ (Lm v q.1).trace}) ?_)))
  · exact measurableSet_le (((hxρ.sub_const _).abs).add_const _) measurable_const
  · simp only [ofPred_forall]
    refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => ?_
    exact (((meas_place hΦ hp hT v s).comp h1).prodMk ((hL v).comp measurable_fst)) ExtWangWuLevel.measurableSet_mem_trace_pair

theorem meas_lies (hρ : Measurable ρ) (hp : ∀ s, Measurable (p s)) (hx : Measurable x) (hT : Measurable T) : MeasurableSet (Lies k φ l c₀ ρ p x T) := by
  have hxρ : Measurable fun q : HField × HField => x (ρ q.1) := hx.comp (hρ.comp measurable_fst)
  simp only [Lies, ofPred_forall, ofPred_exists]
  refine MeasurableSet.iInter fun M => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun v => ?_
  exact ((measurableSet_lt (hxρ.sub_const _) measurable_const).inter (measurableSet_lt measurable_const hxρ)).inter (meas_farP hρ hp hT v M)

end IGBlueprint.Lib.N62_6Fin
