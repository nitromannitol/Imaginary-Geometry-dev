import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.S28GraphData

/-! # Borel facts about curve mergers and the join of two branches -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.CurveMeas

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.WindSwap

attribute [local instance] CurveBorel.sphMetric

/-! ### Mergers -/

/-- The tail relation of two raw curves. -/
def tailRel : Set ((RawCurve × RawCurve) × (ℝ × ℝ)) :=
  {y | Curve.ofRaw (partOf y.1.1 y.2.1 1) = Curve.ofRaw (partOf y.1.2 y.2.2 1)}

theorem isClosed_tailRel : IsClosed tailRel :=
  isClosed_eq (continuous_ofRaw.comp (continuous_partOf.comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_snd).prodMk continuous_const))))
    (continuous_ofRaw.comp (continuous_partOf.comp
      ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_snd).prodMk continuous_const))))

def box : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1

/-- The tail pairs of two raw curves. -/
def T (x : RawCurve × RawCurve) : Set (ℝ × ℝ) := {q | q ∈ box ∧ (x, q) ∈ tailRel}

theorem tailPairs_eq (a b : Curve) : a.tailPairs b = T (a.rep, b.rep) := by
  ext q
  simp only [Curve.tailPairs, T, box, tailRel, mem_setOf_eq, mem_prod, part_eq_partOf]
  tauto

theorem isClosed_hits {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    IsClosed {x : RawCurve × RawCurve | ∃ q ∈ K, (x, q) ∈ tailRel} := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hc : IsClosed {y : (RawCurve × RawCurve) × K | (y.1, (y.2 : ℝ × ℝ)) ∈ tailRel} :=
    isClosed_tailRel.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have h := isClosedMap_fst_of_compactSpace _ hc
  convert h using 1
  ext x
  constructor
  · rintro ⟨q, hq, h⟩
    exact ⟨(x, ⟨q, hq⟩), h, rfl⟩
  · rintro ⟨⟨x', q⟩, h, rfl⟩
    exact ⟨q, q.2, h⟩

/-- Tail pairs below `(r₁, r₂)`. -/
def G (r₁ r₂ : ℝ) : Set (RawCurve × RawCurve) := {x | ∃ q ∈ T x, q.1 < r₁ ∧ q.2 < r₂}

theorem measurableSet_G (r₁ r₂ : ℝ) : MeasurableSet (G r₁ r₂) := by
  set K : ℕ → Set (ℝ × ℝ) := fun n =>
    Icc (1 / ((n : ℝ) + 2)) (min r₁ 1 - 1 / ((n : ℝ) + 2)) ×ˢ
      Icc (1 / ((n : ℝ) + 2)) (min r₂ 1 - 1 / ((n : ℝ) + 2))
  have e : G r₁ r₂ = ⋃ n, {x | ∃ q ∈ K n, (x, q) ∈ tailRel} := by
    ext x
    simp only [G, T, box, mem_setOf_eq, mem_iUnion, mem_prod, mem_Ioo, K, mem_Icc]
    constructor
    · rintro ⟨q, ⟨⟨⟨h1, h2⟩, h3, h4⟩, hq⟩, h5, h6⟩
      have hm : 0 < min (min q.1 (min r₁ 1 - q.1)) (min q.2 (min r₂ 1 - q.2)) :=
        lt_min (lt_min h1 (sub_pos.2 (lt_min h5 h2))) (lt_min h3 (sub_pos.2 (lt_min h6 h4)))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hm
      have hn2 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      simp only [lt_min_iff] at hn
      refine ⟨n, q, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, hq⟩
    · rintro ⟨n, q, ⟨⟨h1, h2⟩, h3, h4⟩, hq⟩
      have hp : 0 < 1 / ((n : ℝ) + 2) := by positivity
      refine ⟨q, ⟨⟨⟨by linarith, by linarith [min_le_right r₁ 1]⟩, by linarith,
        by linarith [min_le_right r₂ 1]⟩, hq⟩, by linarith [min_le_left r₁ 1],
        by linarith [min_le_left r₂ 1]⟩
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    (isClosed_hits (K := K n) (isCompact_Icc.prod isCompact_Icc)).measurableSet

theorem bdd_fst (x : RawCurve × RawCurve) : BddBelow (Prod.fst '' T x) :=
  ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact hq.1.1.1.le⟩

theorem bdd_snd (x : RawCurve × RawCurve) : BddBelow (Prod.snd '' T x) :=
  ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact hq.1.2.1.le⟩

theorem nonempty_iff (x : RawCurve × RawCurve) : (T x).Nonempty ↔ x ∈ G 2 2 := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, hq, by linarith [hq.1.1.2], by linarith [hq.1.2.2]⟩
  · rintro ⟨q, hq, -⟩
    exact ⟨q, hq⟩

/-- The coordinatewise infimum of the tail pairs. -/
def sig (x : RawCurve × RawCurve) : ℝ × ℝ := (sInf (Prod.fst '' T x), sInf (Prod.snd '' T x))

theorem measurable_sig : Measurable sig := by
  refine Measurable.prodMk (measurable_of_Iio fun r => ?_) (measurable_of_Iio fun r => ?_)
  · have e : (fun x => (sig x).1) ⁻¹' Iio r = G r 2 ∪ ((G 2 2)ᶜ ∩ {_x | 0 < r}) := by
      ext x
      simp only [mem_preimage, mem_Iio, sig, mem_union, mem_inter_iff, mem_compl_iff,
        mem_setOf_eq]
      by_cases hn : (T x).Nonempty
      · rw [csInf_lt_iff (bdd_fst x) (hn.image _)]
        have : x ∈ G 2 2 := (nonempty_iff x).1 hn
        constructor
        · rintro ⟨_, ⟨q, hq, rfl⟩, hlt⟩
          exact Or.inl ⟨q, hq, hlt, by linarith [hq.1.2.2]⟩
        · rintro (⟨q, hq, hlt, -⟩ | ⟨h, -⟩)
          · exact ⟨q.1, ⟨q, hq, rfl⟩, hlt⟩
          · exact absurd this h
      · have he : T x = ∅ := not_nonempty_iff_eq_empty.1 hn
        have hG : x ∉ G r 2 := fun ⟨q, hq, _⟩ => hn ⟨q, hq⟩
        have hG2 : x ∉ G 2 2 := fun h => hn ((nonempty_iff x).2 h)
        rw [he, image_empty, Real.sInf_empty]
        tauto
    change MeasurableSet ((fun x => (sig x).1) ⁻¹' Iio r)
    rw [e]
    exact (measurableSet_G r 2).union ((measurableSet_G 2 2).compl.inter (MeasurableSet.const _))
  · have e : (fun x => (sig x).2) ⁻¹' Iio r = G 2 r ∪ ((G 2 2)ᶜ ∩ {_x | 0 < r}) := by
      ext x
      simp only [mem_preimage, mem_Iio, sig, mem_union, mem_inter_iff, mem_compl_iff,
        mem_setOf_eq]
      by_cases hn : (T x).Nonempty
      · rw [csInf_lt_iff (bdd_snd x) (hn.image _)]
        have : x ∈ G 2 2 := (nonempty_iff x).1 hn
        constructor
        · rintro ⟨_, ⟨q, hq, rfl⟩, hlt⟩
          exact Or.inl ⟨q, hq, by linarith [hq.1.1.2], hlt⟩
        · rintro (⟨q, hq, -, hlt⟩ | ⟨h, -⟩)
          · exact ⟨q.2, ⟨q, hq, rfl⟩, hlt⟩
          · exact absurd this h
      · have he : T x = ∅ := not_nonempty_iff_eq_empty.1 hn
        have hG : x ∉ G 2 r := fun ⟨q, hq, _⟩ => hn ⟨q, hq⟩
        have hG2 : x ∉ G 2 2 := fun h => hn ((nonempty_iff x).2 h)
        rw [he, image_empty, Real.sInf_empty]
        tauto
    change MeasurableSet ((fun x => (sig x).2) ⁻¹' Iio r)
    rw [e]
    exact (measurableSet_G 2 r).union ((measurableSet_G 2 2).compl.inter (MeasurableSet.const _))

theorem isLeast_sig_iff (x : RawCurve × RawCurve) :
    (∃ p, IsLeast (T x) p) ↔ sig x ∈ T x := by
  constructor
  · rintro ⟨p, hp, hlow⟩
    have h1 : IsLeast (Prod.fst '' T x) p.1 :=
      ⟨⟨p, hp, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact (hlow hq).1⟩
    have h2 : IsLeast (Prod.snd '' T x) p.2 :=
      ⟨⟨p, hp, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact (hlow hq).2⟩
    have : sig x = p := Prod.ext h1.csInf_eq h2.csInf_eq
    rw [this]; exact hp
  · intro h
    exact ⟨sig x, h, fun q hq => ⟨csInf_le (bdd_fst x) ⟨q, hq, rfl⟩,
      csInf_le (bdd_snd x) ⟨q, hq, rfl⟩⟩⟩

theorem isLeast_sig {x : RawCurve × RawCurve} (h : sig x ∈ T x) : IsLeast (T x) (sig x) :=
  ⟨h, fun q hq => ⟨csInf_le (bdd_fst x) ⟨q, hq, rfl⟩, csInf_le (bdd_snd x) ⟨q, hq, rfl⟩⟩⟩

open Classical in
/-- The merger read through the representatives. -/
theorem merger_eq (a b : Curve) : a.merger b =
    if sig (a.rep, b.rep) ∈ T (a.rep, b.rep) then sig (a.rep, b.rep)
    else Classical.epsilon fun _ : ℝ × ℝ => (2 : ℕ) = 3 := by
  unfold Curve.merger
  rw [tailPairs_eq]
  split_ifs with h
  · have hs := Classical.epsilon_spec (p := IsLeast (T (a.rep, b.rep))) ⟨_, isLeast_sig h⟩
    exact hs.unique (isLeast_sig h)
  · exact epsilon_eq_of_not_exists (fun hp => h ((isLeast_sig_iff _).1 hp)) (fun ⟨_, h⟩ => by omega)

open Classical in
theorem measurable_merger : Measurable fun p : Curve × Curve => p.1.merger p.2 := by
  have hR : Measurable fun p : Curve × Curve => (p.1.rep, p.2.rep) :=
    (CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk
      (CurveRepMeasurable.measurable_rep.comp measurable_snd)
  have hS : MeasurableSet {x : RawCurve × RawCurve | sig x ∈ T x} := by
    have e : {x : RawCurve × RawCurve | sig x ∈ T x} =
        sig ⁻¹' box ∩ (fun x => (x, sig x)) ⁻¹' tailRel := rfl
    rw [e]
    exact (measurable_sig (isOpen_Ioo.prod isOpen_Ioo).measurableSet).inter
      ((measurable_id.prodMk measurable_sig) isClosed_tailRel.measurableSet)
  have e : (fun p : Curve × Curve => p.1.merger p.2) = fun p =>
      if sig (p.1.rep, p.2.rep) ∈ T (p.1.rep, p.2.rep) then sig (p.1.rep, p.2.rep)
      else Classical.epsilon fun _ : ℝ × ℝ => (2 : ℕ) = 3 := funext fun p => merger_eq p.1 p.2
  rw [e]
  exact Measurable.ite (hR hS) (measurable_sig.comp hR) measurable_const

/-! ### The join of two branches -/

attribute [local instance] sph_borel

/-- **The tree join of two curves is Borel.** -/
theorem measurable_joinPath : Measurable fun p : Curve × Curve => p.1.joinPath p.2 := by
  have hM1 : Measurable fun p : Curve × Curve => (p.1.merger p.2).1 :=
    measurable_fst.comp measurable_merger
  have hM2 : Measurable fun p : Curve × Curve => (p.1.merger p.2).2 :=
    measurable_snd.comp measurable_merger
  have hA : Measurable fun p : Curve × Curve => p.1.part 0 (p.1.merger p.2).1 :=
    measurable_part.comp (measurable_fst.prodMk (measurable_const.prodMk hM1))
  have hB : Measurable fun p : Curve × Curve => p.2.part 0 (p.1.merger p.2).2 :=
    measurable_part.comp (measurable_snd.prodMk (measurable_const.prodMk hM2))
  have hBr : Measurable fun p : Curve × Curve => (p.2.part 0 (p.1.merger p.2).2).rev :=
    measurable_part.comp (hB.prodMk (measurable_const (a := ((1 : ℝ), (0 : ℝ)))))
  have hS : MeasurableSet {p : Curve × Curve | p.1.start = p.2.start} :=
    measurableSet_eq_fun (N4_3Start.continuous_start.measurable.comp measurable_fst)
      (N4_3Start.continuous_start.measurable.comp measurable_snd)
  exact Measurable.ite hS (measurable_const_curve.comp
    (N4_3Start.continuous_start.measurable.comp measurable_fst))
    (measurable_join.comp (hA.prodMk hBr))

end IGBlueprint.Lib.CurveMeas
