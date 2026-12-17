import IGBlueprint.Lib.N20_0Kernel
import IGBlueprint.Lib.RMkStop

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N20_0

open RMk

abbrev PlaneRecord := ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord

theorem measurable_reciprocalWord (ρ : ℝ) : Measurable fun x : ℝ × ℝ => CircleWord.reciprocal x.1 x.2 ρ := by
  have hl : Measurable fun x : ℝ × ℝ => ([(x.2, ρ, (1 : ℤ))] : List (ℝ × ℝ × ℤ)) := by
    rw [measurable_iff_comap_le]
    show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _
    rw [MeasurableSpace.comap_comp]
    refine measurable_iff_comap_le.1 (measurable_pi_iff.2 fun i => ?_)
    rcases i with _ | i
    · exact measurable_some' (measurable_snd.prodMk measurable_const)
    · simp only [Function.comp_apply, List.getElem?_cons_succ, List.getElem?_nil]
      exact measurable_const
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.1 (measurable_fst.prodMk hl)

def reciprocalSet (ρ : ℝ) : Set CircleWord :=
  {a | a.data[1]? = none ∧ a.data[0]? ∈ (some '' {p : ℝ × ℝ × ℤ | p.2 = (ρ, 1)})}

theorem measurableSet_reciprocalSet (ρ : ℝ) : MeasurableSet (reciprocalSet ρ) := by
  show MeasurableSet ((fun a : CircleWord => a.data[1]?) ⁻¹' {none} ∩
    (fun a : CircleWord => a.data[0]?) ⁻¹' (some '' {p : ℝ × ℝ × ℤ | p.2 = (ρ, 1)}))
  refine ((measurable_getElem 1) ?_).inter ((measurable_getElem 0) ?_)
  · exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  · refine MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨_, ?_, rfl⟩)
    exact measurable_snd (measurableSet_singleton _)

theorem eq_reciprocal_of_mem {ρ : ℝ} {a : CircleWord} (h : a ∈ reciprocalSet ρ) :
    a = CircleWord.reciprocal a.w (headV a) ρ := by
  obtain ⟨h1, ⟨p, hp, h0⟩⟩ := h
  rcases a with ⟨w, l⟩
  rcases l with _ | ⟨p', _ | ⟨p'', l⟩⟩
  · simp at h0
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
    subst h0
    obtain ⟨v, ρ', k⟩ := p
    have hp' : (ρ', k) = (ρ, 1) := hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp'
    rfl
  · simp at h1

def planeMarks (z : PlaneRecord) : ℝ × ℝ :=
  (z.2.2.w, headV z.2.2 + 2 * π - z.2.2.w)

theorem measurable_planeMarks : Measurable planeMarks := by
  have hw := measurable_cw.comp (measurable_snd.comp measurable_snd : Measurable fun z : PlaneRecord => z.2.2)
  have hv := measurable_headV.comp (measurable_snd.comp measurable_snd : Measurable fun z : PlaneRecord => z.2.2)
  exact hw.prodMk ((hv.add_const _).sub hw)

theorem planeMarks_record (a : PlaneRay) (ρ s : ℝ) :
    planeMarks (a.record ρ s) = (a.w s, 2 * π - a.X s) := by
  apply Prod.ext
  · rfl
  · change a.w s - a.X s + 2 * π - a.w s = 2 * π - a.X s
    ring

def legalPlaneRecord (ρ : ℝ) : Set PlaneRecord :=
  {z | z.2.2 ∈ reciprocalSet ρ ∧ (planeMarks z).2 ∈ Icc 0 (2 * π)}

theorem measurableSet_legalPlaneRecord (ρ : ℝ) : MeasurableSet (legalPlaneRecord ρ) :=
  ((measurable_snd.comp measurable_snd) (measurableSet_reciprocalSet ρ)).inter
    ((measurable_snd.comp measurable_planeMarks) measurableSet_Icc)

theorem record_legalPlaneRecord {a : PlaneRay} (ha : a.generated) (ρ s : ℝ) :
    a.record ρ s ∈ legalPlaneRecord ρ := by
  refine ⟨⟨rfl, ⟨(a.v s, ρ, 1), rfl, rfl⟩⟩, ?_⟩
  rw [planeMarks_record]
  have hx : a.X s ∈ Icc 0 (2 * π) := ((ha s).2.2.2 s le_rfl).1
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

end IGBlueprint.Lib.N20_0
