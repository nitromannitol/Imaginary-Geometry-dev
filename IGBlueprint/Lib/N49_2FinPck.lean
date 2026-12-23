import IGBlueprint.Lib.N49_2FinRul
import IGBlueprint.Lib.N36_2FinOrd
import IGBlueprint.Lib.ExtMillerSheffieldIG1Map
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N12_1FinRef

/-!
# Node 49.2, step `PickStep`: a measurable choice of the curve

The pairs (field, curve) such that the curve has dense single visits and the order of the rule form a Borel set (`meas_rel`), and by the order
step of 36.2 each field has at most one curve in it. So the curve is a Borel function of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_1Fin (Cts openH)
open IGBlueprint.Lib.N36_2Fin (near times_of_once once_of_times first_mem)

local notation "I" => unitInterval

section Curves
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The curve visits the point between two times. -/
def Wn (a b : ℝ) : Set (Curve × ℂ) := {z | ∃ t ∈ I, a ≤ t ∧ t ≤ b ∧ z.1.run t = pt z.2}

theorem meas_Wn (a b : ℝ) : MeasurableSet (Wn a b) := by
  let C : Set ((RawCurve × Sph) × unitInterval) := {q | a ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ b ∧ q.1.1 q.2 = q.1.2}
  have hC : IsClosed C := by
    refine (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      ((isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).inter ?_)
    exact isClosed_eq (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) (continuous_snd.comp continuous_fst)
  have hK : IsClosed (Prod.fst '' C) := isClosedMap_fst_of_compactSpace C hC
  have hm : Measurable fun z : Curve × ℂ => ((z.1.rep, pt z.2) : RawCurve × Sph) :=
    (CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk (PathMeasurable.measurable_pt.comp measurable_snd)
  convert hK.measurableSet.preimage hm using 1
  ext z
  constructor
  · rintro ⟨t, ht, h1, h2, h3⟩
    exact ⟨(_, ⟨t, ht⟩), ⟨h1, h2, (N1_2.run_eq_rep z.1 ⟨t, ht⟩).symm.trans h3⟩, rfl⟩
  · rintro ⟨⟨w, t⟩, ⟨h1, h2, h3⟩, h4⟩
    subst h4
    exact ⟨t, t.2, h1, h2, (N1_2.run_eq_rep z.1 t).trans h3⟩

/-- The points which the curve visits once. -/
def On : Set (Curve × ℂ) := {z | Once z.1 z.2}

theorem on_eq : On = Wn 0 1 ∩ ⋂ p : ℚ, ⋂ q : ℚ, {z | p < q → ¬ (z ∈ Wn 0 p ∧ z ∈ Wn q 1)} := by
  ext z
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, not_and]
  constructor
  · rintro ⟨t, ht, hu⟩
    refine ⟨⟨t, ht.1, ht.1.1, ht.1.2, ht.2⟩, fun p q hpq => ?_⟩
    rintro ⟨t₁, i1, -, l1, e1⟩ ⟨t₂, i2, l2, -, e2⟩
    have h1 := hu t₁ ⟨i1, e1⟩
    have h2 := hu t₂ ⟨i2, e2⟩
    have h3 : (p:ℝ) < q := by exact_mod_cast hpq
    rw [h1] at l1; rw [h2] at l2
    linarith
  · rintro ⟨⟨t, ht, -, -, e⟩, h⟩
    have key : ∀ s₁ ∈ z.1.times (pt z.2), ∀ s₂ ∈ z.1.times (pt z.2), ¬ s₁ < s₂ := fun s₁ h1 s₂ h2 hlt => by
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hlt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
      exact h p q (by exact_mod_cast hq1) ⟨s₁, h1.1, h1.1.1, hp1.le, h1.2⟩ ⟨s₂, h2.1, hq2.le, h2.1.2, h2.2⟩
    exact ⟨t, ⟨ht, e⟩, fun s hs => le_antisymm (not_lt.1 (key t ⟨ht, e⟩ s hs)) (not_lt.1 (key s hs t ⟨ht, e⟩))⟩

theorem meas_On : MeasurableSet On := by
  rw [on_eq]
  refine (meas_Wn 0 1).inter (MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => ?_)
  by_cases h : p < q
  · simp only [h, true_imp_iff]
    exact ((meas_Wn 0 p).inter (meas_Wn q 1)).compl
  · simp only [h, false_imp_iff]; exact MeasurableSet.univ

/-- The dense times are seen on sets of points of positive area. -/
theorem dense_iff {A : Curve} (h1 : ∀ᵐ v ∂HA, Once A v) : I ⊆ closure {t | ∃ v ∈ H, A.times (pt v) = {t}} ↔
    ∀ a b : ℚ, (a:ℝ) ∈ I → (b:ℝ) ∈ I → a < b → HA {v | (A, v) ∈ On ∩ Wn a b} ≠ 0 := by
  constructor
  · intro h a b ha hb hab
    have hab' : (a:ℝ) < b := by exact_mod_cast hab
    obtain ⟨t, ⟨v, hv, ht⟩, htd⟩ := Metric.mem_closure_iff.1 (h (show ((a:ℝ)+b)/2 ∈ I from ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩))
      (((b:ℝ)-a)/4) (by linarith)
    rw [Real.dist_eq, abs_lt] at htd
    obtain ⟨O, hO, hvO, hOH, hn⟩ := near hv ht (show 0 < ((b:ℝ)-a)/4 by linarith)
    have h0 : ∃ᵐ w ∂HA, w ∈ O := by
      refine frequently_ae_iff.2 ?_
      show HA O ≠ 0
      rw [Measure.restrict_apply hO.measurableSet, inter_eq_left.2 hOH]
      exact (hO.measure_pos volume ⟨v, hvO⟩).ne'
    refine frequently_ae_iff.1 ((h0.and_eventually h1).mono fun w ⟨hw, h2⟩ => ⟨h2, ?_⟩)
    obtain ⟨m1, m2⟩ := first_mem h2
    have h3 := abs_lt.1 (hn w hw _ ⟨m1, m2⟩)
    exact ⟨_, m1, by linarith [h3.1, htd.2], by linarith [h3.2, htd.1], m2⟩
  · intro h
    have h2 : closure (Ioo (0:ℝ) 1) = I := closure_Ioo zero_ne_one
    rw [← h2]
    refine closure_minimal (fun s hs => Metric.mem_closure_iff.2 fun ε hε => ?_) isClosed_closure
    obtain ⟨a, a1, a2⟩ := exists_rat_btwn (show max 0 (s-ε) < s from max_lt hs.1 (by linarith))
    obtain ⟨b, b1, b2⟩ := exists_rat_btwn (show s < min 1 (s+ε) from lt_min hs.2 (by linarith))
    have a3 := max_lt_iff.1 a1
    have b3 := lt_min_iff.1 b2
    have h3 := h a b ⟨a3.1.le, by linarith [hs.2]⟩ ⟨by linarith [hs.1], b3.1.le⟩ (by exact_mod_cast a2.trans b1)
    have h4 : ∃ᵐ v ∂HA, (A, v) ∈ On ∩ Wn a b := frequently_ae_iff.2 h3
    obtain ⟨v, ⟨hv1, t, tI, t1, t2, t3⟩, hvH⟩ := (h4.and_eventually (ae_restrict_mem openH.measurableSet)).exists
    have hv1 : Once A v := hv1
    refine ⟨t, ⟨v, hvH, ?_⟩, ?_⟩
    · have h5 : t ∈ A.times (pt v) := ⟨tI, t3⟩
      rw [times_of_once hv1] at h5 ⊢
      rw [mem_singleton_iff.1 h5]
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [a3.2, b3.2]

/-- The curves which fill the closed half-plane and have dense single visits. -/
def Fl : Set Curve := {A | A.trace = closure half ∧ N36_2Fin.Sparse A}

theorem ae_meas {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {M : Set (X × Y)} (hM : MeasurableSet M) :
    MeasurableSet {x | ∀ᵐ y ∂ν, (x, y) ∈ M} := by
  have h1 : Measurable fun x => ν (Prod.mk x ⁻¹' Mᶜ) := measurable_measure_prodMk_left hM.compl
  exact h1 (measurableSet_singleton 0)

theorem meas_Fl : MeasurableSet Fl := by
  have e : Fl = ({A : Curve | A.trace ⊆ closure half} ∩ {A : Curve | closure half ⊆ A.trace}) ∩ ({A | ∀ᵐ v ∂HA, (A, v) ∈ On} ∩
      ⋂ a : ℚ, ⋂ b : ℚ, {A | (a:ℝ) ∈ I → (b:ℝ) ∈ I → a < b → HA {v | (A, v) ∈ On ∩ Wn a b} ≠ 0}) := by
    ext A
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1.subset, h1.symm.subset⟩, h2, mem_iInter.2 fun a => mem_iInter.2 fun b => (dense_iff h2).1 h3 a b⟩
    · rintro ⟨⟨h1, h1'⟩, h2, h3⟩
      exact ⟨Subset.antisymm h1 h1', h2, (dense_iff h2).2 fun a b => mem_iInter.1 (mem_iInter.1 h3 a) b⟩
  rw [e]
  refine (N12_1Fin.measurableSet_sub.inter (N10_9Fin.measurableSet_covers _)).inter
    ((ae_meas meas_On).inter (MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_))
  by_cases h : (a:ℝ) ∈ I ∧ (b:ℝ) ∈ I ∧ a < b
  · simp only [h.1, h.2.1, h.2.2, true_imp_iff]
    have h1 : Measurable fun A : Curve => HA (Prod.mk A ⁻¹' (On ∩ Wn a b)) := measurable_measure_prodMk_left (meas_On.inter (meas_Wn a b))
    exact (h1 (measurableSet_singleton 0)).compl
  · have : {A : Curve | (a:ℝ) ∈ I → (b:ℝ) ∈ I → a < b → HA {v | (A, v) ∈ On ∩ Wn a b} ≠ 0} = univ :=
      eq_univ_of_forall fun A h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
    rw [this]; exact MeasurableSet.univ

/-- The order of the visits. -/
theorem meas_prior : MeasurableSet {z : Curve × (ℂ × ℂ) | Prior z.1 z.2.2 z.2.1} := by
  let F : Curve × Sph → ℝ := fun z => z.1.firstTime {z.2}
  have hF : Measurable F := N14_1.measurable_firstTime_point
  have m1 : Measurable fun z : Curve × (ℂ × ℂ) => (z.1, pt z.2.1) := measurable_fst.prodMk (PathMeasurable.measurable_pt.comp measurable_snd.fst)
  have m2 : Measurable fun z : Curve × (ℂ × ℂ) => (z.1, pt z.2.2) := measurable_fst.prodMk (PathMeasurable.measurable_pt.comp measurable_snd.snd)
  have h1 : MeasurableSet {z : Curve × (ℂ × ℂ) | (F ∘ fun z : Curve × (ℂ × ℂ) => (z.1, pt z.2.2)) z < (F ∘ fun z : Curve × (ℂ × ℂ) => (z.1, pt z.2.1)) z} :=
    measurableSet_lt (hF.comp m2) (hF.comp m1)
  exact h1

end Curves

variable {K : ℝ} {s : Side}

/-- The pairs of points in the order of the rule. -/
def Rs (K : ℝ) (s : Side) : Set ((ℂ × ℂ) × HField) :=
  {p | p.1.1 ∈ H ∧ p.1.2 ∈ H ∧ Cts (RR K s p.1.1 p.2) ∧ RuleR K s p.1.1 p.1.2 p.2}

/-- The field and its curve. -/
def Rel (K : ℝ) (s : Side) : Set (HField × Curve) := {z | z.2 ∈ Fl ∧ ∀ᵐ p ∂HA.prod HA, Prior z.2 p.2 p.1 ↔ (p, z.1) ∈ Rs K s}

theorem meas_rel (h : MeasurableSet (Rs K s)) : MeasurableSet (Rel K s) := by
  have h0 : MeasurableSet {z : HField × Curve | z.2 ∈ Fl} := measurable_snd meas_Fl
  have m1 : Measurable fun z : (HField × Curve) × (ℂ × ℂ) => (z.1.2, z.2) := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have m2 : Measurable fun z : (HField × Curve) × (ℂ × ℂ) => (z.2, z.1.1) := measurable_snd.prodMk (measurable_fst.comp measurable_fst)
  have h3 : MeasurableSet {z : (HField × Curve) × (ℂ × ℂ) | Prior z.1.2 z.2.2 z.2.1 ↔ (z.2, z.1.1) ∈ Rs K s} := MeasurableSet.iff (m1 meas_prior) (m2 h)
  have h4 : MeasurableSet {z : HField × Curve | ∀ᵐ p ∂HA.prod HA, Prior z.2 p.2 p.1 ↔ (p, z.1) ∈ Rs K s} := by
    have h5 := ae_meas (ν := HA.prod HA) h3
    simpa only [mem_ofPred_eq] using h5
  have e : Rel K s = {z : HField × Curve | z.2 ∈ Fl} ∩ {z : HField × Curve | ∀ᵐ p ∂HA.prod HA, Prior z.2 p.2 p.1 ↔ (p, z.1) ∈ Rs K s} := by
    ext z; exact Iff.rfl
  rw [e]
  exact h0.inter h4

/-- **The step `PickStep`.** -/
theorem pickStep (hR : RuleMeasR) (F : FineRStep) : PickStep := by
  intro K s hK
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨G, hG, h⟩ := ExtMillerSheffieldIG1.exists_measurable_of_functional (meas_rel (hR K s hK).2) fun g A B hA hB => by
    refine N36_2Fin.orderStep A B hA.1.1 hB.1.1 hA.1.2 hB.1.2 ?_
    filter_upwards [hA.2, hB.2] with p h1 h2 using h1.trans h2.symm
  refine ⟨G, hG, ?_⟩
  have h1 : ∀ᵐ g ∂JR K s, ∀ᵐ v ∂HA, Cts (RR K s v g) := cts_of (hR K s hK).1 fun v hv => (F K s hK v hv).mono fun _ h => ⟨h.cW, h.cV⟩
  filter_upwards [h1] with g h2 A hA hS
  refine h g A ⟨⟨hA.2.2.1, hA.2.2.2⟩, ?_⟩
  have h3 : ∀ᵐ p ∂HA.prod HA, Cts (RR K s p.1 g) := Measure.quasiMeasurePreserving_fst.ae h2
  have h4 : ∀ᵐ p ∂HA.prod HA, p.1 ∈ H ∧ p.2 ∈ H := (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem openH.measurableSet)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem openH.measurableSet))
  filter_upwards [hS, h3, h4] with p a b c
  exact a.trans ⟨fun d => ⟨c.1, c.2, b, d⟩, fun d => d.2.2.2⟩

end IGBlueprint.Lib.N49_2Fin
