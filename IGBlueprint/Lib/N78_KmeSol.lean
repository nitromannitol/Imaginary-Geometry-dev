import IGBlueprint.Lib.N78_KmeCod

/-!
# Node 78.1, `FlowMeasStmt`: the equation of one force point is a Borel condition

`Solves σ x T W V`: the clauses of `ForceFlow` for one force point `V` with start `x`, on the side `σ = ±1` of the driver `W`, before the time `T`.
For continuous `W`, `V` they are read at rational times (`solves_iff`), so the set of parameters where they hold is measurable (`meas_solves`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Kme

/-- The rational times. -/
def rat (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal

theorem rat_dense : DenseRange rat := by
  have h1 : Function.Surjective Real.toNNReal := fun t => ⟨t, Real.toNNReal_coe⟩
  exact h1.denseRange.comp Rat.denseRange_cast continuous_real_toNNReal

theorem rat_between {t : ℝ≥0} {T : ℝ≥0∞} (h : (t : ℝ≥0∞) < T) : ∃ q, t < rat q ∧ (rat q : ℝ≥0∞) < T := by
  obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  obtain ⟨_, ⟨q, rfl⟩, h3, h4⟩ := rat_dense.exists_between (ENNReal.coe_lt_coe.1 h1)
  exact ⟨q, h3, (ENNReal.coe_lt_coe.2 h4).trans h2⟩

/-- A closed condition before `T` is read at rational times. -/
theorem forall_rat {T : ℝ≥0∞} {C : Set ℝ≥0} (hC : IsClosed C) :
    (∀ t : ℝ≥0, (t : ℝ≥0∞) < T → t ∈ C) ↔ ∀ q, (rat q : ℝ≥0∞) < T → rat q ∈ C := by
  refine ⟨fun h q hq => h _ hq, fun h t ht => ?_⟩
  have hO : IsOpen {t : ℝ≥0 | (t : ℝ≥0∞) < T} := isOpen_lt ENNReal.continuous_coe continuous_const
  have h1 := rat_dense.open_subset_closure_inter hO ht
  refine closure_minimal ?_ hC h1
  rintro _ ⟨h2, q, rfl⟩
  exact h q h2

/-- The clauses of one force point. -/
def Solves (σ x : ℝ) (T : ℝ≥0∞) (W V : ℝ≥0 → ℝ) : Prop :=
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < T → 0 ≤ σ * (V t - W t) ∧
    IntervalIntegrable (fun s : ℝ => (W s.toNNReal - V s.toNNReal)⁻¹) volume 0 t ∧
    V t = x + ∫ s in (0 : ℝ)..t, 2 / (V s.toNNReal - W s.toNNReal)) ∧
  V 0 = x ∧ volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < T ∧ W s.toNNReal = V s.toNNReal} = 0

theorem int_two {W V : ℝ≥0 → ℝ} {t : ℝ} (h : IntervalIntegrable (fun s : ℝ => (W s.toNNReal - V s.toNNReal)⁻¹) volume 0 t) :
    IntervalIntegrable (fun s : ℝ => 2 / (V s.toNNReal - W s.toNNReal)) volume 0 t := by
  refine (h.const_mul (-2)).congr fun s _ => ?_
  show -2 * (W s.toNNReal - V s.toNNReal)⁻¹ = 2 / (V s.toNNReal - W s.toNNReal)
  rw [← neg_sub (V s.toNNReal), inv_neg, div_eq_mul_inv]
  ring

/-- The equation at the rational times gives it at all times. -/
theorem eq_of_rat {x : ℝ} {T : ℝ≥0∞} {W V : ℝ≥0 → ℝ} (hV : Continuous V)
    (hi : ∀ q, (rat q : ℝ≥0∞) < T → IntervalIntegrable (fun s : ℝ => (W s.toNNReal - V s.toNNReal)⁻¹) volume 0 (rat q))
    (he : ∀ q, (rat q : ℝ≥0∞) < T → V (rat q) = x + ∫ s in (0 : ℝ)..(rat q : ℝ), 2 / (V s.toNNReal - W s.toNNReal))
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < T) : V t = x + ∫ s in (0 : ℝ)..t, 2 / (V s.toNNReal - W s.toNNReal) := by
  obtain ⟨q, h1, h2⟩ := rat_between ht
  have hc : ContinuousOn (fun r : ℝ => ∫ s in (0 : ℝ)..r, 2 / (V s.toNNReal - W s.toNNReal)) (Icc 0 (rat q : ℝ)) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (int_two (hi q h2)) (left_mem_uIcc (a := (0 : ℝ)) (b := (rat q : ℝ)))
    rwa [uIcc_of_le (rat q).coe_nonneg] at h
  have hm : Continuous fun r : ℝ≥0 => ((min r (rat q) : ℝ≥0) : ℝ) := NNReal.continuous_coe.comp (continuous_id.min continuous_const)
  have hF : Continuous fun r : ℝ≥0 => x + ∫ s in (0 : ℝ)..((min r (rat q) : ℝ≥0) : ℝ), 2 / (V s.toNNReal - W s.toNNReal) :=
    continuous_const.add (hc.comp_continuous hm fun r => ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (min_le_right _ _)⟩)
  have hG : Continuous fun r : ℝ≥0 => V (min r (rat q)) := hV.comp (continuous_id.min continuous_const)
  have h := congrFun (hG.ext_on rat_dense hF (by
    rintro _ ⟨p, rfl⟩
    rcases le_total (rat p) (rat q) with h | h
    · show V (min _ _) = x + ∫ s in (0 : ℝ)..((min _ _ : ℝ≥0) : ℝ), _
      rw [min_eq_left h]
      exact he p ((ENNReal.coe_le_coe.2 h).trans_lt h2)
    · show V (min _ _) = x + ∫ s in (0 : ℝ)..((min _ _ : ℝ≥0) : ℝ), _
      rw [min_eq_right h]
      exact he q h2)) t
  simpa only [min_eq_left h1.le] using h

theorem solves_iff {σ x : ℝ} {T : ℝ≥0∞} {W V : ℝ≥0 → ℝ} (hW : Continuous W) (hV : Continuous V) : Solves σ x T W V ↔
    (∀ q, (rat q : ℝ≥0∞) < T → 0 ≤ σ * (V (rat q) - W (rat q)) ∧
      IntervalIntegrable (fun s : ℝ => (W s.toNNReal - V s.toNNReal)⁻¹) volume 0 (rat q) ∧
      V (rat q) = x + ∫ s in (0 : ℝ)..(rat q : ℝ), 2 / (V s.toNNReal - W s.toNNReal)) ∧
    V 0 = x ∧ volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < T ∧ W s.toNNReal = V s.toNNReal} = 0 := by
  refine and_congr_left fun _ => ⟨fun h q hq => h _ hq, fun h t ht => ⟨?_, ?_, ?_⟩⟩
  · exact (forall_rat (C := {t | 0 ≤ σ * (V t - W t)}) (isClosed_le continuous_const (continuous_const.mul (hV.sub hW)))).2
      (fun q hq => (h q hq).1) t ht
  · obtain ⟨q, h1, h2⟩ := rat_between ht
    refine (h q h2).2.1.mono_set ?_
    rw [uIcc_of_le t.coe_nonneg, uIcc_of_le (rat q).coe_nonneg]
    exact Icc_subset_Icc le_rfl (NNReal.coe_le_coe.2 h1.le)
  · exact eq_of_rat hV (fun q hq => (h q hq).2.1) (fun q hq => (h q hq).2.2) ht

section Meas

variable {α : Type*} [MeasurableSpace α] {W V : α → ℝ≥0 → ℝ} {x : α → ℝ} {T : α → ℝ≥0∞}

/-- A continuous process is measurable jointly with the time. -/
theorem meas_joint {β : Type*} [MeasurableSpace β] [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β] [BorelSpace β] {V : α → ℝ≥0 → β}
    (hV : ∀ a, Continuous (V a)) (hVm : ∀ t, Measurable fun a => V a t) : Measurable fun p : α × ℝ≥0 => V p.1 p.2 :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun t a => V a t) hV hVm).comp measurable_swap

theorem meas_solves (σ : ℝ) (hW : ∀ a, Continuous (W a)) (hWm : ∀ t, Measurable fun a => W a t) (hV : ∀ a, Continuous (V a))
    (hVm : ∀ t, Measurable fun a => V a t) (hx : Measurable x) (hT : Measurable T) :
    MeasurableSet {a | Solves σ (x a) (T a) (W a) (V a)} := by
  have hW2 : Measurable fun p : α × ℝ => W p.1 p.2.toNNReal :=
    (meas_joint hW hWm).comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))
  have hV2 : Measurable fun p : α × ℝ => V p.1 p.2.toNNReal :=
    (meas_joint hV hVm).comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))
  have hg : Measurable fun p : α × ℝ => (W p.1 p.2.toNNReal - V p.1 p.2.toNNReal)⁻¹ := (hW2.sub hV2).inv
  have hg2 : Measurable fun p : α × ℝ => 2 / (V p.1 p.2.toNNReal - W p.1 p.2.toNNReal) := measurable_const.div (hV2.sub hW2)
  simp only [solves_iff (hW _) (hV _)]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter (measurableSet_eq_fun (hVm 0) hx) ?_)
  · have e : {a | ∀ q, (rat q : ℝ≥0∞) < T a → 0 ≤ σ * (V a (rat q) - W a (rat q)) ∧
        IntervalIntegrable (fun s : ℝ => (W a s.toNNReal - V a s.toNNReal)⁻¹) volume 0 (rat q) ∧
        V a (rat q) = x a + ∫ s in (0 : ℝ)..(rat q : ℝ), 2 / (V a s.toNNReal - W a s.toNNReal)} =
        ⋂ q, ({a | (rat q : ℝ≥0∞) < T a}ᶜ ∪ ({a | 0 ≤ σ * (V a (rat q) - W a (rat q))} ∩
          ({a | Integrable (fun s : ℝ => (W a s.toNNReal - V a s.toNNReal)⁻¹) (volume.restrict (Ioc 0 (rat q : ℝ)))} ∩
          {a | V a (rat q) = x a + ∫ s, 2 / (V a s.toNNReal - W a s.toNNReal) ∂(volume.restrict (Ioc 0 (rat q : ℝ)))}))) := by
      ext a
      simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_inter_iff, imp_iff_not_or,
        intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg _), intervalIntegral.integral_of_le (NNReal.coe_nonneg _), IntegrableOn]
    show MeasurableSet {a | ∀ q, _}
    rw [e]
    refine MeasurableSet.iInter fun q => (measurableSet_lt measurable_const hT).compl.union ?_
    refine (measurableSet_le measurable_const (measurable_const.mul ((hVm _).sub (hWm _)))).inter (MeasurableSet.inter ?_ ?_)
    · exact measurableSet_integrable (f := fun a (s : ℝ) => (W a s.toNNReal - V a s.toNNReal)⁻¹) hg.stronglyMeasurable
    · exact measurableSet_eq_fun (hVm _) (hx.add (StronglyMeasurable.integral_prod_right'
        (f := fun p : α × ℝ => 2 / (V p.1 p.2.toNNReal - W p.1 p.2.toNNReal)) hg2.stronglyMeasurable).measurable)
  · have hS : MeasurableSet {p : α × ℝ | 0 ≤ p.2 ∧ (p.2.toNNReal : ℝ≥0∞) < T p.1 ∧ W p.1 p.2.toNNReal = V p.1 p.2.toNNReal} :=
      (measurableSet_le measurable_const measurable_snd).inter ((measurableSet_lt
        (measurable_coe_nnreal_ennreal.comp (measurable_real_toNNReal.comp measurable_snd)) (hT.comp measurable_fst)).inter (measurableSet_eq_fun hW2 hV2))
    exact (measurable_measure_prodMk_left (ν := volume) hS) (measurableSet_singleton 0)

end Meas

end IGBlueprint.Lib.N78_Kme
