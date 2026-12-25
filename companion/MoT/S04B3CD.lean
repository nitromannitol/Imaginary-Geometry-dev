import MoT.S04B3CB
import MoT.S04B3CC
import MoT.POIA

/-!
# 4.B3c, part D: the marks with labels in `(u,u')`, reflected and reversed, have the same Poisson law

`refl u u' (v, e) = (u + u' - v, revMark e)`. `good` is the set of the marks which are not zero before their lifetime; every mark of a gap is in it, and
the excursion measure is σ-finite on it (`sigmaFinite_good`), which is what the uniqueness of Poisson laws needs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Classical

namespace MoT.S04B3C

/-- Reflection of the label in the ends of the block, with the mark reversed. -/
def refl (u u' : ℝ≥0) (p : Pt) : Pt := (u + u' - p.1, revMark p.2)

/-- The marks which are positive somewhere before their lifetime. -/
def good : Set (C(ℝ≥0, ℝ) × ℝ≥0) := {e | ∃ s, 0 < e.1 (e.2 - s)}

theorem measurable_refl (u u' : ℝ≥0) : Measurable (refl u u') :=
  (measurable_const.sub measurable_fst).prodMk (measurable_revMark.comp measurable_snd)

theorem isOpen_level (ε : ℝ) : IsOpen {e : C(ℝ≥0, ℝ) × ℝ≥0 | ∃ s, ε < e.1 (e.2 - s)} := by
  rw [ofPred_exists]
  exact isOpen_iUnion fun s => isOpen_lt continuous_const (by fun_prop)

theorem measurableSet_good : MeasurableSet good := (isOpen_level 0).measurableSet

theorem revMark_preimage_good : revMark ⁻¹' good = good := by
  ext e
  show (∃ s, 0 < e.1 (e.2 - (e.2 - s))) ↔ ∃ s, 0 < e.1 (e.2 - s)
  constructor
  · rintro ⟨s, hs⟩; exact ⟨e.2 - s, hs⟩
  · rintro ⟨s, hs⟩
    refine ⟨e.2 - s, ?_⟩
    rwa [tsub_tsub_cancel_of_le tsub_le_self]

/-- A measure for which the marks above each positive level have finite mass is σ-finite on `good`. -/
theorem sigmaFinite_good {n : Measure (C(ℝ≥0, ℝ) × ℝ≥0)} (h : ∀ ε : ℝ, 0 < ε → n {e | ∃ s, ε < e.1 s} < ⊤) :
    SigmaFinite (n.restrict good) := by
  let A : ℕ → Set (C(ℝ≥0, ℝ) × ℝ≥0) := fun k => {e | ∃ s, 1 / ((k : ℝ) + 1) < e.1 (e.2 - s)} ∪ goodᶜ
  have hA : ∀ k, MeasurableSet (A k) := fun k => (isOpen_level _).measurableSet.union measurableSet_good.compl
  refine ⟨⟨⟨A, fun _ => trivial, fun k => ?_, ?_⟩⟩⟩
  · rw [Measure.restrict_apply (hA k)]
    refine (measure_mono ?_).trans_lt (h (1 / ((k : ℝ) + 1)) (by positivity))
    rintro e ⟨⟨s, hs⟩ | he, hg⟩
    · exact ⟨_, hs⟩
    · exact absurd hg he
  · refine eq_univ_of_forall fun e => mem_iUnion.2 ?_
    by_cases he : e ∈ good
    · obtain ⟨s, hs⟩ := he
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hs
      exact ⟨k, Or.inl ⟨s, hk⟩⟩
    · exact ⟨0, Or.inr he⟩

theorem leb_restrict (u u' : ℝ≥0) : leb.restrict (Ioo u u') = (volume.restrict (Ioo (u : ℝ) u')).map Real.toNNReal := by
  rw [leb, Measure.restrict_map measurable_real_toNNReal measurableSet_Ioo, Measure.restrict_restrict (measurable_real_toNNReal measurableSet_Ioo)]
  congr 2
  ext s
  constructor
  · rintro ⟨⟨h1, h2⟩, h0⟩
    exact ⟨Real.lt_toNNReal_iff_coe_lt.1 h1, (Real.toNNReal_lt_iff_lt_coe h0).1 h2⟩
  · rintro ⟨h1, h2⟩
    have h0 : 0 ≤ s := u.coe_nonneg.trans h1.le
    exact ⟨⟨Real.lt_toNNReal_iff_coe_lt.2 h1, (Real.toNNReal_lt_iff_lt_coe h0).2 h2⟩, h0⟩

theorem map_reflect (u u' : ℝ≥0) : (leb.restrict (Ioo u u')).map (fun v => u + u' - v) = leb.restrict (Ioo u u') := by
  have hm : Measurable fun v : ℝ≥0 => u + u' - v := measurable_const.sub measurable_id
  have hs : Measurable fun s : ℝ => (u : ℝ) + u' - s := by fun_prop
  have h1 := ((Measure.measurePreserving_sub_left (volume : Measure ℝ) ((u : ℝ) + u')).restrict_preimage (s := Ioo (u : ℝ) u') measurableSet_Ioo).map_eq
  have h2 : (fun s : ℝ => (u : ℝ) + u' - s) ⁻¹' Ioo (u : ℝ) u' = Ioo (u : ℝ) u' := by
    ext s
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  rw [h2] at h1
  rw [leb_restrict, Measure.map_map hm measurable_real_toNNReal]
  conv_rhs => rw [← h1, Measure.map_map measurable_real_toNNReal hs]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs'
  have h0 : 0 ≤ s := u.coe_nonneg.trans hs'.1.le
  show u + u' - s.toNNReal = ((u : ℝ) + u' - s).toNNReal
  rw [NNReal.sub_def, NNReal.coe_add, Real.coe_toNNReal s h0]

instance : SigmaFinite leb := by
  refine ⟨⟨⟨fun k => Iio (k : ℝ≥0), fun _ => trivial, fun k => ?_, ?_⟩⟩⟩
  · rw [leb, Measure.map_apply measurable_real_toNNReal measurableSet_Iio, Measure.restrict_apply (measurable_real_toNNReal measurableSet_Iio)]
    refine (measure_mono (t := Icc 0 (k : ℝ)) ?_).trans_lt (by simp)
    rintro s ⟨h1, h0⟩
    exact ⟨h0, by simpa using ((Real.toNNReal_lt_iff_lt_coe h0).1 h1).le⟩
  · exact eq_univ_of_forall fun x => mem_iUnion.2 (exists_nat_gt x)

/-- **The reflected marks have the same law.** -/
theorem identDistrib_refl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure Pt} {n : Measure (C(ℝ≥0, ℝ) × ℝ≥0)} [SFinite n]
    (h : IsPoisson N (leb.prod n) P) (hn : ∀ ε : ℝ, 0 < ε → n {e | ∃ s, ε < e.1 s} < ⊤) (hr : n.map revMark = n) (u u' : ℝ≥0) :
    IdentDistrib (fun ω => (N ω).restrict (Ioo u u' ×ˢ good)) (fun ω => ((N ω).restrict (Ioo u u' ×ˢ good)).map (refl u u')) P P ∧
      AEMeasurable read (P.map fun ω => (N ω).restrict (Ioo u u' ×ˢ good)) := by
  have := sigmaFinite_good hn
  have h1 := POIA.isPoisson_restrict h (measurableSet_Ioo.prod measurableSet_good : MeasurableSet (Ioo u u' ×ˢ good))
  rw [← Measure.prod_restrict] at h1
  have h2 := POIA.isPoisson_map h1 (measurable_refl u u')
  have h3 : ((leb.restrict (Ioo u u')).prod (n.restrict good)).map (refl u u') = (leb.restrict (Ioo u u')).prod (n.restrict good) := by
    have h4 : (n.restrict good).map revMark = n.restrict good := by
      conv_lhs => rw [← revMark_preimage_good]
      rw [← Measure.restrict_map measurable_revMark measurableSet_good, hr]
    have hm : Measurable fun v : ℝ≥0 => u + u' - v := measurable_const.sub measurable_id
    have h5 := Measure.map_prod_map (leb.restrict (Ioo u u')) (n.restrict good) hm measurable_revMark
    rw [map_reflect, h4] at h5
    exact h5.symm
  rw [h3] at h2
  have m1 := POIA.aemeasurable h1
  exact ⟨POIA.identDistrib h1 h2 m1 (POIA.aemeasurable h2), aemeasurable_read h1 m1⟩

end MoT.S04B3C
