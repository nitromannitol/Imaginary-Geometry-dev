import IGBlueprint.Lib.N43_1FinRep

/-!
# Node 43.1: the representation relation is a Borel relation

`measurableSet_repW`: for an open set `O` the pairs `(c, e)` with `RepW O c e` form a Borel set. The
times in the relation lie in a compact cube, and the conditions are closed or open.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.CurveMeas

local notation "I" => unitInterval

/-- Projection along a compact set of an open condition and a closed one. -/
theorem measurableSet_proj {Y X : Type} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [PseudoMetricSpace X] {K : Set X} (hK : IsCompact K) {U C : Set (Y × X)} (hU : IsOpen U)
    (hC : IsClosed C) : MeasurableSet {y | ∃ x ∈ K, (y, x) ∈ U ∧ (y, x) ∈ C} := by
  obtain ⟨F, hF, -, hFU, -⟩ := hU.exists_iUnion_isClosed
  have e : {y | ∃ x ∈ K, (y, x) ∈ U ∧ (y, x) ∈ C} = ⋃ n, {y | ∃ x ∈ K, (y, x) ∈ F n ∩ C} := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, ← hFU, mem_inter_iff]
    constructor
    · rintro ⟨x, hx, ⟨n, hn⟩, hc⟩; exact ⟨n, x, hx, hn, hc⟩
    · rintro ⟨n, x, hx, hn, hc⟩; exact ⟨x, hx, ⟨n, hn⟩, hc⟩
  rw [e]
  refine MeasurableSet.iUnion fun n => IsClosed.measurableSet ?_
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h1 : IsClosed ((fun q : Y × K => (q.1, (q.2 : X))) ⁻¹' (F n ∩ C)) :=
    ((hF n).inter hC).preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have h2 := isClosedMap_fst_of_compactSpace _ h1
  convert h2 using 1
  ext y
  constructor
  · rintro ⟨x, hx, h⟩; exact ⟨(y, ⟨x, hx⟩), h, rfl⟩
  · rintro ⟨⟨y', x⟩, h, rfl⟩; exact ⟨x, x.2, h⟩

theorem continuous_ev : Continuous fun q : RawCurve × ℝ => ex q.1 q.2 :=
  continuous_eval.comp (continuous_fst.prodMk ((continuous_projIcc (h := zero_le_one)).comp continuous_snd))

theorem image_iff {O : Set Sph} {p : RawCurve} {s : ℝ} (hs : 0 ≤ s) :
    ex p '' Icc 0 s ⊆ O ↔ MapsTo (partOf p 0 s) univ O := by
  have key : ∀ u : I, partOf p 0 s u = ex p (s * u) := fun u => by
    show p (projIcc 0 1 _ (0 + (s - 0) * u)) = _
    rw [zero_add, sub_zero]; rfl
  constructor
  · intro h u _
    rw [key]
    exact h ⟨_, ⟨mul_nonneg hs u.2.1, mul_le_of_le_one_right hs u.2.2⟩, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    rcases hs.eq_or_lt with h0 | h0
    · have h1 := h (mem_univ (0 : I))
      rw [key] at h1
      have : x = 0 := le_antisymm (hx.2.trans h0.symm.le) hx.1
      rw [this]; simpa using h1
    · have h1 := h (mem_univ (⟨x / s, div_nonneg hx.1 hs, (div_le_one h0).2 hx.2⟩ : I))
      rw [key] at h1
      have : s * (x / s) = x := by field_simp
      rwa [this] at h1

/-- **The representation relation is Borel.** -/
theorem measurableSet_repW {O : Set Sph} (hO : IsOpen O) :
    MeasurableSet {x : Curve × Curve | RepW O x.1 x.2} := by
  let _ : MetricSpace Sph := CurveBorel.sphMetric
  borelize RawCurve
  have hsc : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have hsc' : SecondCountableTopology RawCurve := inferInstance
  have key : MeasurableSet {y : RawCurve × RawCurve | RawW O y.1 y.2} := by
    let U : Set ((RawCurve × RawCurve) × (ℝ × ℝ × ℝ)) := {q | MapsTo (partOf q.1.1 0 q.2.1) univ O ∧
      ex q.1.1 q.2.1 ≠ ex q.1.1 0 ∧ ex q.1.1 q.2.1 ≠ ex q.1.1 1 ∧
      MapsTo (partOf q.1.2 0 q.2.2.1) univ O ∧ ex q.1.2 q.2.2.1 ≠ ex q.1.2 0}
    let C : Set ((RawCurve × RawCurve) × (ℝ × ℝ × ℝ)) := {q | q.2.2.1 ≤ q.2.2.2 ∧
      Curve.ofRaw (partOf q.1.1 q.2.1 1) = Curve.ofRaw (partOf q.1.2 q.2.2.1 q.2.2.2)}
    have c1 : Continuous fun q : (RawCurve × RawCurve) × (ℝ × ℝ × ℝ) => q.1.1 :=
      continuous_fst.comp continuous_fst
    have c2 : Continuous fun q : (RawCurve × RawCurve) × (ℝ × ℝ × ℝ) => q.1.2 :=
      continuous_snd.comp continuous_fst
    have s1 : Continuous fun q : (RawCurve × RawCurve) × (ℝ × ℝ × ℝ) => q.2.1 :=
      continuous_fst.comp continuous_snd
    have s2 : Continuous fun q : (RawCurve × RawCurve) × (ℝ × ℝ × ℝ) => q.2.2.1 :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have s3 : Continuous fun q : (RawCurve × RawCurve) × (ℝ × ℝ × ℝ) => q.2.2.2 :=
      continuous_snd.comp (continuous_snd.comp continuous_snd)
    have hop : IsOpen {p : RawCurve | MapsTo p univ O} :=
      ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hO
    have hU : IsOpen U := by
      refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)))
      · exact hop.preimage (continuous_partOf.comp (c1.prodMk (continuous_const.prodMk s1)))
      · exact isOpen_ne_fun (continuous_ev.comp (c1.prodMk s1)) (continuous_ev.comp (c1.prodMk continuous_const))
      · exact isOpen_ne_fun (continuous_ev.comp (c1.prodMk s1)) (continuous_ev.comp (c1.prodMk continuous_const))
      · exact hop.preimage (continuous_partOf.comp (c2.prodMk (continuous_const.prodMk s2)))
      · exact isOpen_ne_fun (continuous_ev.comp (c2.prodMk s2)) (continuous_ev.comp (c2.prodMk continuous_const))
    have hC : IsClosed C := by
      refine IsClosed.inter (isClosed_le s2 s3) (isClosed_eq ?_ ?_)
      · exact CurveBorel.continuous_ofRaw.comp (continuous_partOf.comp (c1.prodMk (s1.prodMk continuous_const)))
      · exact CurveBorel.continuous_ofRaw.comp (continuous_partOf.comp (c2.prodMk (s2.prodMk s3)))
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    convert measurableSet_proj hK hU hC using 1
    ext y
    constructor
    · rintro ⟨s, t, t', h⟩
      exact ⟨(s, t, t'), ⟨h.hs, h.ht, h.ht'⟩, ⟨(image_iff h.hs.1).1 h.inO, h.ne0, h.ne1,
        (image_iff h.ht.1).1 h.inO', h.ne0'⟩, h.le, h.eq⟩
    · rintro ⟨⟨s, t, t'⟩, ⟨h1, h2, h3⟩, ⟨a1, a2, a3, a4, a5⟩, b1, b2⟩
      exact ⟨s, t, t', h1, h2, h3, b1, (image_iff h1.1).2 a1, a2, a3, (image_iff h2.1).2 a4,
        a5, b2⟩
  exact ((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk
    (CurveRepMeasurable.measurable_rep.comp measurable_snd)) key

end IGBlueprint.Lib.N43_1Fin
