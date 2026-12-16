import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N1_2Restart
import IGBlueprint.Couplings
import IGBlueprint.Windows

/-!
# Node 37.3, input MC: the path cut at a closed set is measurable

`c.through A = c.part 0 (c.firstTime A)` is the raw curve `s ↦ c.rep (τ s)` with
`τ = c.firstTime A`, a continuous function of `(c.rep, τ)` (`through_eq`). The representative is
measurable (`CurveRepMeasurable.measurable_rep`). For closed `A`, `c.firstTime A ≤ a` holds iff
`1 ≤ a` or the representative meets `A` at a time `≤ a`. That is a closed condition on the
representative, since the time interval is compact (`measurable_firstTime`). Hence
`c ↦ c.through A` is measurable (`measurable_through`), and input MC of report 03 follows
(`MC`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N37_3

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CurveRepMeasurable

attribute [local instance] sphMetric sph_secondCountable

local notation "I" => unitInterval

/-- The clock change `s ↦ τ s`, clamped to the unit interval, continuous in `τ`. -/
def scaleMap : C(ℝ, C(I, I)) :=
  ContinuousMap.curry ⟨fun q : ℝ × I => projIcc 0 1 zero_le_one (q.1 * q.2),
    continuous_projIcc.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))⟩

/-- The raw prefix `s ↦ p (τ s)`. -/
def cutRaw (q : RawCurve × ℝ) : RawCurve := q.1.comp (scaleMap q.2)

theorem continuous_cutRaw : Continuous cutRaw :=
  ContinuousMap.continuous_comp'.comp ((scaleMap.continuous.comp continuous_snd).prodMk continuous_fst)

theorem through_eq (c : Curve) (A : Set Sph) :
    c.through A = Curve.ofRaw (cutRaw (c.rep, c.firstTime A)) := by
  unfold Curve.through Curve.part
  refine N1_2.ofFun_eq_ofRaw fun u => ?_
  rw [N17_2Window.run_eq, sub_zero, zero_add]
  rfl

theorem isCompact_trace (c : Curve) : IsCompact c.trace :=
  isCompact_Icc.image (N17_2Window.continuous_run c)

/-- For closed `A`, the first time in `A` is at most `a` iff `1 ≤ a` or the representative meets
`A` at a time `≤ a`. -/
theorem firstTime_le_iff {A : Set Sph} (hA : IsClosed A) (c : Curve) (a : ℝ) :
    c.firstTime A ≤ a ↔ 1 ≤ a ∨ ∃ t : I, (t : ℝ) ≤ a ∧ c.rep t ∈ A := by
  set T := {t ∈ I | c.run t ∈ A} with hT
  have hbdd : BddBelow (insert (1 : ℝ) T) := ⟨0, by
    rintro x (rfl | hx)
    · exact zero_le_one
    · exact hx.1.1⟩
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    have hTc : IsClosed T :=
      (N17_2Window.continuous_run c).continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hA
    have hK : IsCompact (insert (1 : ℝ) T) :=
      (isCompact_Icc.of_isClosed_subset hTc fun x hx => hx.1).insert 1
    have hmem := hK.sInf_mem (insert_nonempty 1 T)
    rcases hmem with h1 | hTm
    · exact absurd (h1 ▸ h) (not_le.2 hn.1)
    · obtain ⟨hI, hA'⟩ := hTm
      exact hn.2 ⟨_, hI⟩ h (by rw [← N1_2.run_eq_rep]; exact hA')
  · rintro (h | ⟨t, hta, htA⟩)
    · exact (csInf_le hbdd (mem_insert 1 T)).trans h
    · refine (csInf_le hbdd (mem_insert_of_mem 1 ⟨t.2, ?_⟩)).trans hta
      rwa [N1_2.run_eq_rep]

theorem isClosed_meets {A : Set Sph} (hA : IsClosed A) (a : ℝ) :
    IsClosed {p : RawCurve | ∃ t : I, (t : ℝ) ≤ a ∧ p t ∈ A} := by
  have hC : IsClosed {q : RawCurve × I | (q.2 : ℝ) ≤ a ∧ q.1 q.2 ∈ A} :=
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).inter
      (hA.preimage continuous_eval)
  have := isClosedMap_fst_of_compactSpace _ hC
  convert this using 1
  ext p
  simp only [mem_setOf_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]

theorem measurable_firstTime {A : Set Sph} (hA : IsClosed A) :
    Measurable fun c : Curve => c.firstTime A := by
  refine measurable_of_Iic fun a => ?_
  have e : (fun c : Curve => c.firstTime A) ⁻¹' Iic a =
      {_c : Curve | 1 ≤ a} ∪ Curve.rep ⁻¹' {p : RawCurve | ∃ t : I, (t : ℝ) ≤ a ∧ p t ∈ A} := by
    ext c
    simp only [mem_preimage, mem_Iic, mem_union, mem_setOf_eq]
    exact firstTime_le_iff hA c a
  rw [e]
  exact (MeasurableSet.const _).union (measurable_rep (isClosed_meets hA a).measurableSet)

/-- **The path cut at a closed set is measurable.** -/
theorem measurable_through {A : Set Sph} (hA : IsClosed A) :
    Measurable fun c : Curve => c.through A := by
  have e : (fun c : Curve => c.through A) =
      (Curve.ofRaw ∘ cutRaw) ∘ fun c : Curve => (c.rep, c.firstTime A) :=
    funext fun c => through_eq c A
  rw [e]
  exact (continuous_ofRaw.comp continuous_cutRaw).measurable.comp
    (measurable_rep.prodMk (measurable_firstTime hA))

/-- **MC** (report 03): the path cut at the inner edge is measurable. -/
theorem MC (k : ℝ) (w : Word) (N : Nest) (_hN : N.valid) :
    AEMeasurable (fun x : Curve × HField => x.1.through N.inner.edge.trace) (paired k w) :=
  ((measurable_through (isCompact_trace _).isClosed).comp measurable_fst).aemeasurable

end IGBlueprint.Lib.N37_3
