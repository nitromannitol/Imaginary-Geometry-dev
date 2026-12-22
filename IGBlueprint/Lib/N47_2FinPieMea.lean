import IGBlueprint.Lib.N47_2FinPieDet
import IGBlueprint.Lib.N47_2FinWalSid
import IGBlueprint.Lib.N27_1FinRdC
import IGBlueprint.Lib.N27_5CnlMeas
import IGBlueprint.Lib.N43_4FinSbp

/-!
# Node 47.2, `PieceStep`: the following of curves is null measurable

`fol_iff`: the property `Fol` is read at rational times. For fixed times it is an analytic condition; so `null_fol`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N47_2Fin.Pie

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin

local notation "𝕀" => unitInterval

variable {ι : Type} {R : ι → Curve}

/-- The condition of `Fol` for one curve and fixed times. -/
def Cnd (r u v : ℝ) (z : Curve × Curve) : Prop :=
  ∃ w : (ℝ × ℝ) × (ℝ × ℝ), (r < w.1.1 ∧ w.1.1 < u ∧ v ≤ w.1.2 ∧ w.1.2 ≤ 1) ∧ (0 ≤ w.2.1 ∧ w.2.1 ≤ w.2.2 ∧ w.2.2 ≤ 1) ∧
    z.1.part w.1.1 w.1.2 = z.2.part w.2.1 w.2.2 ∧ Disjoint (z.2.part 0 w.2.1).trace (z.1.part u v).trace

theorem cnd_iff {Y C : Curve} {r u v : ℝ} (hr : 0 < r) (hu : r < u) (hv : u < v) (h1 : v < 1) : Cnd r u v (Y, C) ↔
    ∃ t ∈ Ioo r u, ∃ v' ∈ Icc v 1, ∃ q q' : ℝ, 0 ≤ q ∧ q ≤ q' ∧ q' ≤ 1 ∧
      Curve.ofFun (fun s => Y.run (t + (v' - t) * s)) = C.part q q' ∧ Disjoint (C.run '' Icc 0 q) (Y.run '' Icc u v) := by
  have e : ∀ t v' : ℝ, Curve.ofFun (fun s => Y.run (t + (v' - t) * s)) = Y.part t v' := fun t v' => rfl
  constructor
  · rintro ⟨⟨⟨t, v'⟩, q, q'⟩, ⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7⟩, a8, a9⟩
    refine ⟨t, ⟨a1, a2⟩, v', ⟨a3, a4⟩, q, q', a5, a6, a7, (e _ _).trans a8, ?_⟩
    rwa [← N15_1.trace_part C le_rfl a5 (a6.trans a7), ← N15_1.trace_part Y (hr.trans hu).le hv.le h1.le]
  · rintro ⟨t, ⟨a1, a2⟩, v', ⟨a3, a4⟩, q, q', a5, a6, a7, a8, a9⟩
    refine ⟨⟨⟨t, v'⟩, q, q'⟩, ⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7⟩, a8, ?_⟩
    show Disjoint (C.part 0 q).trace (Y.part u v).trace
    rwa [N15_1.trace_part C le_rfl a5 (a6.trans a7), N15_1.trace_part Y (hr.trans hu).le hv.le h1.le]

/-- **The property at rational times.** -/
theorem fol_iff {Y q : Curve} : Fol (half \ q.trace) Y.run R ↔ ∀ r u v : ℚ, (0 : ℝ) < r → (r : ℝ) < u → (u : ℝ) < v → (v : ℝ) < 1 →
    Y.run '' Icc (r : ℝ) v ⊆ half → Disjoint (Y.part r v).trace q.trace → ∃ i, Cnd r u v (Y, R i) := by
  have hA : IsOpen (half \ q.trace) := N17_2Far.isOpen_half.sdiff (N9_8.isClosed_trace q)
  constructor
  · intro h r u v h1 h2 h3 h4 h5 h6
    rw [N15_1.trace_part Y h1.le (h2.trans h3).le h4.le] at h6
    obtain ⟨i, hi⟩ := h r u v h1 h2 h3 h4 (subset_sdiff.2 ⟨h5, h6⟩)
    exact ⟨i, (cnd_iff h1 h2 h3 h4).2 hi⟩
  · intro h r u v h1 h2 h3 h4 h5
    obtain ⟨r₁, hr1, hr2⟩ := exists_rat_btwn h2
    obtain ⟨u₁, hu1, hu2⟩ := exists_rat_btwn hr2
    have hv0 : 0 < v := (h1.trans h2).trans h3
    have hY : Continuous Y.run := N17_2Window.continuous_run Y
    have h6 : ∀ᶠ x in 𝓝 v, Y.run x ∈ half \ q.trace :=
      hY.continuousAt.eventually (hA.mem_nhds (h5 ⟨v, ⟨(h2.trans h3).le, le_rfl⟩, rfl⟩))
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h6
    obtain ⟨v₁, hv1, hv2⟩ := exists_rat_btwn (show v < min (v + ε) 1 from lt_min (by linarith) h4)
    have h7 : Y.run '' Icc (r₁ : ℝ) v₁ ⊆ half \ q.trace := by
      rintro _ ⟨x, hx, rfl⟩
      rcases le_total x v with hxv | hxv
      · exact h5 ⟨x, ⟨hr1.le.trans hx.1, hxv⟩, rfl⟩
      · refine hb x (Metric.mem_ball.2 ?_)
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        have := hx.2.trans_lt (hv2.trans_le (min_le_left _ _))
        linarith
    have g1 : (0 : ℝ) < r₁ := h1.trans hr1
    have g3 : (u₁ : ℝ) < v₁ := hu2.trans (h3.trans hv1)
    have g4 : (v₁ : ℝ) < 1 := hv2.trans_le (min_le_right _ _)
    obtain ⟨i, hi⟩ := h r₁ u₁ v₁ g1 hu1 g3 g4 (h7.trans sdiff_subset) (by
      rw [N15_1.trace_part Y g1.le (hu1.trans g3).le g4.le]; exact (subset_sdiff.1 h7).2)
    obtain ⟨t, ht, v', hv', s, s', a1, a2, a3, a4, a5⟩ := (cnd_iff g1 hu1 g3 g4).1 hi
    exact ⟨i, t, ⟨hr1.trans ht.1, ht.2.trans hu2⟩, v', ⟨hv1.le.trans hv'.1, hv'.2⟩, s, s', a1, a2, a3, a4,
      a5.mono_right (image_mono (Icc_subset_Icc hu2.le hv1.le))⟩

theorem stdAe_id {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) : N22_1Fin.StdAe μ :=
  ⟨X, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩

theorem null_cnd (r u v : ℝ) (μ : Measure (Curve × Curve)) [IsFiniteMeasure μ] : NullMeasurableSet {z | Cnd r u v z} μ := by
  refine N27_1Fin.proj_null (stdAe_id μ) (R := {y : (Curve × Curve) × ((ℝ × ℝ) × (ℝ × ℝ)) | (r < y.2.1.1 ∧ y.2.1.1 < u ∧ v ≤ y.2.1.2 ∧
    y.2.1.2 ≤ 1) ∧ (0 ≤ y.2.2.1 ∧ y.2.2.1 ≤ y.2.2.2 ∧ y.2.2.2 ≤ 1) ∧ y.1.1.part y.2.1.1 y.2.1.2 = y.1.2.part y.2.2.1 y.2.2.2 ∧
    Disjoint (y.1.2.part 0 y.2.2.1).trace (y.1.1.part u v).trace}) ?_
  have mp : ∀ {X : Type} [MeasurableSpace X] {c : X → Curve} {a b : X → ℝ}, Measurable c → Measurable a → Measurable b →
      Measurable fun x => (c x).part (a x) (b x) := fun hc ha hb => CurveMeas.measurable_part.comp (hc.prodMk (ha.prodMk hb))
  have c1 : Measurable fun y : (Curve × Curve) × ((ℝ × ℝ) × (ℝ × ℝ)) => y.1.1 := by fun_prop
  have c2 : Measurable fun y : (Curve × Curve) × ((ℝ × ℝ) × (ℝ × ℝ)) => y.1.2 := by fun_prop
  have t1 : Measurable fun y : (Curve × Curve) × ((ℝ × ℝ) × (ℝ × ℝ)) => y.2.1.1 := by fun_prop
  have t2 : Measurable fun y : (Curve × Curve) × ((ℝ × ℝ) × (ℝ × ℝ)) => y.2.1.2 := by fun_prop
  have t3 : Measurable fun y : (Curve × Curve) × ((ℝ × ℝ) × (ℝ × ℝ)) => y.2.2.1 := by fun_prop
  have t4 : Measurable fun y : (Curve × Curve) × ((ℝ × ℝ) × (ℝ × ℝ)) => y.2.2.2 := by fun_prop
  refine MeasurableSet.inter ((measurableSet_lt measurable_const t1).inter ((measurableSet_lt t1 measurable_const).inter
    ((measurableSet_le measurable_const t2).inter (measurableSet_le t2 measurable_const)))) (MeasurableSet.inter
    ((measurableSet_le measurable_const t3).inter ((measurableSet_le t3 t4).inter (measurableSet_le t4 measurable_const)))
    (MeasurableSet.inter (measurableSet_eq_fun (mp c1 t1 t2) (mp c2 t3 t4)) ?_))
  exact Wal.measurableSet_disj.preimage ((mp c2 measurable_const t3).prodMk (mp c1 measurable_const measurable_const))

/-- **The property is null measurable.** -/
theorem null_fol {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] [Countable ι] {Y q : Ω → Curve} {R : Ω → ι → Curve}
    (hY : AEMeasurable Y P) (hq : AEMeasurable q P) (hR : ∀ i, AEMeasurable (fun x => R x i) P) :
    NullMeasurableSet {x | Fol (half \ (q x).trace) (Y x).run (R x)} P := by
  have e : {x | Fol (half \ (q x).trace) (Y x).run (R x)} = ⋂ r : ℚ, ⋂ u : ℚ, ⋂ v : ℚ,
      {x | (0 : ℝ) < r → (r : ℝ) < u → (u : ℝ) < v → (v : ℝ) < 1 → (Y x).run '' Icc (r : ℝ) v ⊆ half →
        Disjoint ((Y x).part r v).trace (q x).trace → ∃ i, Cnd r u v (Y x, R x i)} := by
    ext x; simp only [mem_iInter, mem_ofPred_eq]; exact fol_iff
  rw [e]
  refine NullMeasurableSet.iInter fun r => NullMeasurableSet.iInter fun u => NullMeasurableSet.iInter fun v => ?_
  by_cases h : (0 : ℝ) < r ∧ (r : ℝ) < u ∧ (u : ℝ) < v ∧ (v : ℝ) < 1
  swap
  · convert (MeasurableSet.univ (α := Ω)).nullMeasurableSet using 1
    exact eq_univ_of_forall fun x h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have n1 : NullMeasurableSet (Y ⁻¹' {c : Curve | c.run '' Icc (r : ℝ) v ⊆ half}) P :=
    hY.nullMeasurable (N43_4Fin.measurable_in_half r v h1.le (h2.trans h3).le h4.le)
  have n2 : NullMeasurableSet ((fun x => ((Y x).part r v, q x)) ⁻¹' {z : Curve × Curve | Disjoint z.1.trace z.2.trace}) P :=
    (((N43_4Fin.measurable_partAt r v).comp_aemeasurable hY).prodMk hq).nullMeasurable Wal.measurableSet_disj
  have n3 : NullMeasurableSet (⋃ i, (fun x => (Y x, R x i)) ⁻¹' {z | Cnd r u v z}) P :=
    NullMeasurableSet.iUnion fun i => N27_5Cnl.null_preimage (hY.prodMk (hR i)) fun μ _ => null_cnd r u v μ
  convert (n1.inter n2).compl.union n3 using 1
  ext x
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, mem_preimage, mem_iUnion]
  constructor
  · intro h
    by_cases h5 : (Y x).run '' Icc (r : ℝ) v ⊆ half ∧ Disjoint ((Y x).part r v).trace (q x).trace
    · exact Or.inr (h h1 h2 h3 h4 h5.1 h5.2)
    · exact Or.inl h5
  · rintro (h | h) - - - - h5 h6
    · exact absurd ⟨h5, h6⟩ h
    · exact h

end IGBlueprint.Lib.N47_2Fin.Pie
