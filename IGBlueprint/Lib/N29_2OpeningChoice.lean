import IGBlueprint.Lib.N29_2BankWindow
import IGBlueprint.Lib.N24_5E

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Topology
open scoped Real

namespace IGBlueprint.Lib.N29_2

open IGBlueprint

/-- The angular position of the opening pole depends only on the chosen target. -/
theorem pivot_fixed_target (w v ρ : ℝ) (z : ℂ) (R x : ℝ) :
    (PlaneTurn.before w v ρ z R x).pivot = (PlaneTurn.before 0 0 ρ z R x).pivot := by
  have hp (a y : ℝ) : (cis (a + y) = cis a * star z / z) ↔ cis y = star z / z := by
    have ha : cis a ≠ 0 := Complex.exp_ne_zero _
    rw [N21_2.cis_add, mul_div_assoc, mul_right_inj' ha]
  unfold Opening.pivot
  congr 1
  funext y
  change (y ∈ Ioo 0 fullTurn ∧ cis (w + y) = cis w * star z / z) =
    (y ∈ Ioo 0 fullTurn ∧ cis (0 + y) = cis 0 * star z / z)
  rw [hp, hp]

/-- The reciprocal word of generated ray geometry is legal for every strength above −2. -/
theorem legal_lifted_of_generated {e : PlaneRay} (he : e.generated) {ρ : ℝ} (hρ : -2 < ρ) (s : ℝ) :
    (e.lifted ρ s).legal := by
  have hX := ((he s).2.2.2 s le_rfl).1
  have hd (i : Fin 1) : (e.lifted ρ s).gap i = fullTurn - e.X s := by
    have h : i = 0 := Subsingleton.elim _ _
    subst i
    change -(e.U s + e.X s) + 2 * π * ((1 : ℤ) : ℝ) - (-e.U s) = _
    unfold fullTurn
    push_cast
    ring
  constructor
  · refine ⟨fun i j _ => le_of_eq (show (e.lifted ρ s).gap i = (e.lifted ρ s).gap j from
      (hd i).trans (hd j).symm), fun i => ?_⟩
    rw [hd i]
    have hlo := hX.1
    have hhi := hX.2
    change 0 ≤ e.X s at hlo
    change e.X s ≤ fullTurn at hhi
    change 0 ≤ fullTurn - e.X s ∧ fullTurn - e.X s ≤ 2 * π
    exact ⟨by linarith, by unfold fullTurn at *; linarith⟩
  · intro x _
    change -2 < (∑ i : Fin 1, if (e.lifted ρ s).gap i ≤ x then (e.lifted ρ s).ρ i else 0) ∧
      -2 < (∑ i : Fin 1, if x ≤ (e.lifted ρ s).gap i then (e.lifted ρ s).ρ i else 0)
    have h : (e.lifted ρ s).ρ (0 : Fin 1) = ρ := rfl
    simp only [Fin.sum_univ_one, h]
    split_ifs <;> constructor <;> linarith

/-- The admissibility checks for a fixed target, radius and anchor, expressed using measurable
coordinates of the one-mark word. -/
def openingReady (w v ρ : ℝ) (z : ℂ) (R x : ℝ) : Prop :=
  let o := PlaneTurn.before w v ρ z R x
  let i : Fin 1 := 0
  cis v ≠ o.poleImage ∧ |o.location i| ∉ Ioo (3 * R / 2) (2 * R) ∧
    (o.a.gap i < o.pivot → x < 0) ∧ (o.pivot < o.a.gap i → 0 < x)

theorem measurableSet_openingReady {Ω : Type} [MeasurableSpace Ω] {w v : Ω → ℝ}
    (hw : Measurable w) (hv : Measurable v) (ρ : ℝ) (z : ℂ) (R x : ℝ) :
    MeasurableSet {ω | openingReady (w ω) (v ω) ρ z R x} := by
  let o := fun ω => PlaneTurn.before (w ω) (v ω) ρ z R x
  let θ := (PlaneTurn.before 0 0 ρ z R x).pivot
  let i : Fin 1 := 0
  have hm : Measurable fun ω => (o ω).poleImage :=
    ((N21_2.continuous_cis.measurable.comp hw).mul_const (star z)).div_const z
  have hv' := N21_2.continuous_cis.measurable.comp hv
  have hloc : Measurable fun ω => (o ω).location i := by
    change Measurable fun ω => ((cis (v ω) * star z - (o ω).poleImage * z) /
      (cis (v ω) - (o ω).poleImage)).re
    exact Complex.continuous_re.measurable.comp (((hv'.mul_const _).sub (hm.mul_const _)).div (hv'.sub hm))
  have hgap : Measurable fun ω => (o ω).a.gap i := by
    change Measurable fun ω => v ω + 2 * π * ((1 : ℤ) : ℝ) - w ω
    exact (hv.add_const _).sub hw
  have hp (ω : Ω) : (o ω).pivot = θ := pivot_fixed_target (w ω) (v ω) ρ z R x
  have himp (a : Ω → Prop) (b : Prop) (ha : MeasurableSet {ω | a ω}) :
      MeasurableSet {ω | a ω → b} := by
    classical
    have he : {ω | a ω → b} = {ω | a ω}ᶜ ∪ {ω : Ω | b} := by
      ext ω
      simp [imp_iff_not_or]
    rw [he]
    exact ha.compl.union (MeasurableSet.const _)
  change MeasurableSet {ω | cis (v ω) ≠ (o ω).poleImage ∧
    |(o ω).location i| ∉ Ioo (3 * R / 2) (2 * R) ∧
      ((o ω).a.gap i < (o ω).pivot → x < 0) ∧ ((o ω).pivot < (o ω).a.gap i → 0 < x)}
  simp only [hp, setOf_and]
  exact (measurableSet_eq_fun hv' hm).compl.inter
    (((hloc.abs (isOpen_Ioo.measurableSet : MeasurableSet (Ioo (3 * R / 2) (2 * R)))).compl).inter
      ((himp _ _ (measurableSet_lt hgap measurable_const)).inter
        (himp _ _ (measurableSet_lt measurable_const hgap))))

/-- These observable checks imply validity, an unforced anchor, and the fixed word-independent
interval of the cap. -/
theorem openingReady_spec {w v ρ : ℝ} {z : ℂ} {R x : ℝ} (hw : (CircleWord.reciprocal w v ρ).legal)
    (hR : 0 < R) (hz : 8 * R < z.im) (hx : |x| ∈ Ioo (3 * R / 2) (2 * R))
    (hr : openingReady w v ρ z R x) :
    let o := PlaneTurn.before w v ρ z R x
    o.valid ∧ o.unforced ∧ o.interval = unmarkedAnchorInterval R x := by
  let o := PlaneTurn.before w v ρ z R x
  have hmarks : Disjoint {y : ℝ | |y| ∈ Ioo (3 * R / 2) (2 * R)} o.word.marks := by
    refine Set.disjoint_left.2 fun y hy hym => ?_
    change |y| ∈ Ioo (3 * R / 2) (2 * R) at hy
    rcases mem_insert_iff.1 (marks_subset_single w v ρ z R x hym) with rfl | he
    · rw [abs_zero] at hy
      linarith [hy.1]
    · rw [mem_singleton_iff.1 he] at hy
      exact hr.2.1 hy
  refine ⟨⟨hw, hR, hz, ?_, hx, ?_⟩, ?_, interval_eq_unmarkedAnchorInterval hmarks⟩
  · intro i
    have he : (i : Fin 1) = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance i 0
    rw [he]
    exact hr.1
  · exact fun h => Set.disjoint_left.1 hmarks hx h
  · intro i
    have he : (i : Fin 1) = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance i 0
    rw [he]
    exact hr.2.2

end IGBlueprint.Lib.N29_2
