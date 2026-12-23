import IGBlueprint.Lib.N65_1FinArmEvt
import IGBlueprint.Lib.N77_2FinMea
import IGBlueprint.Lib.N78_MldTxt
import IGBlueprint.Lib.N78_MocMea

/-!
# Node 78.1, `CatchContStep`: the event is null measurable
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mcc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N62_6Fin (run_c)
open IGBlueprint.Lib.N78_Mld (Catches)

attribute [-instance] curveTopology

variable {q : ℝ} {w : Word}

theorem run_in (c : Curve) (t : ℝ) : c.run t ∈ c.trace :=
  ⟨projIcc 0 1 zero_le_one t, (projIcc 0 1 zero_le_one t).2, by rw [N17_2Window.run_eq, N17_2Window.run_eq, projIcc_val]⟩

/-- A closed set contains a trace when it contains the points of the rational times. -/
theorem trace_sub_iff {c : Curve} {T : Set Sph} (hT : IsClosed T) : c.trace ⊆ T ↔ ∀ r : ℚ, c.run r ∈ T := by
  refine ⟨fun h r => h (run_in c r), ?_⟩
  rintro h _ ⟨t, -, rfl⟩
  have h1 : IsClosed (c.run ⁻¹' T) := hT.preimage (run_c c)
  have h2 : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  exact h1.closure_subset_iff.2 (show range ((↑) : ℚ → ℝ) ⊆ c.run ⁻¹' T by rintro _ ⟨r, rfl⟩; exact h r) (h2 t)

theorem meas_trace_sub {X : Type} [MeasurableSpace X] {f g : X → Curve} (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | (f x).trace ⊆ (g x).trace} := by
  have e : {x | (f x).trace ⊆ (g x).trace} = ⋂ r : ℚ, {x | (f x).run r ∈ (g x).trace} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    exact trace_sub_iff (N19_2.isCompact_trace _).isClosed
  rw [e]
  exact MeasurableSet.iInter fun r => N10_9Fin.measurableSet_on.preimage (((N1_1.measurable_run r).comp hf).prodMk hg)

theorem cball_iff {p : Sph} {x ε : ℝ} : p ∈ pt '' closedBall (x : ℂ) ε ↔ p ≠ pole ∧ ‖value p - x‖ ≤ ε := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨OnePoint.coe_ne_infty _, by exact mem_closedBall_iff_norm.1 hu⟩
  · rintro ⟨h1, h2⟩
    induction p using OnePoint.rec with
    | infty => exact absurd rfl h1
    | coe u => exact ⟨u, mem_closedBall_iff_norm.2 (by have h3 : value (pt u) = u := rfl; rw [← h3]; exact h2), rfl⟩

theorem meas_ball {X : Type} [MeasurableSpace X] {f : X → Curve} {x : X → ℝ} (hf : Measurable f) (hx : Measurable x) (ε : ℝ) :
    MeasurableSet {y | (f y).trace ⊆ pt '' closedBall (x y : ℂ) ε} := by
  have e : {y | (f y).trace ⊆ pt '' closedBall (x y : ℂ) ε} = ⋂ r : ℚ, ({y | (f y).run r = pole}ᶜ ∩ {y | ‖value ((f y).run r) - x y‖ ≤ ε}) := by
    ext y
    simp only [mem_iInter, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    refine (trace_sub_iff ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed).trans (forall_congr' fun r => cball_iff)
  rw [e]
  refine MeasurableSet.iInter fun r => ?_
  have h1 := (N1_1.measurable_run r).comp hf
  exact (h1 (measurableSet_singleton pole)).compl.inter (measurableSet_le ((N1_1.measurable_value.comp h1).sub (Complex.measurable_ofReal.comp hx)).norm measurable_const)

/-- The relation of the times, with a closed ball. -/
def Rel (ε : ℝ) : Set (((Curve × Curve) × ℝ) × ℝ × ℝ × ℝ × ℝ) :=
  {p | (0 ≤ p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 ≤ 1 ∧ 0 ≤ p.2.2.2.1 ∧ p.2.2.2.1 < p.2.2.2.2 ∧ p.2.2.2.2 ≤ 1) ∧
    p.1.1.1.run p.2.1 = p.1.1.2.run p.2.2.2.1 ∧
    ((p.1.1.1.part p.2.1 p.2.2.1).trace ⊆ (p.1.1.2.part p.2.2.2.1 p.2.2.2.2).trace ∧ (p.1.1.2.part p.2.2.2.1 p.2.2.2.2).trace ⊆ (p.1.1.1.part p.2.1 p.2.2.1).trace) ∧
    (p.1.1.1.part 0 p.2.2.1).trace ⊆ pt '' closedBall (p.1.2 : ℂ) ε}

theorem meas_rel (ε : ℝ) : MeasurableSet (Rel ε) := by
  have m1 : Measurable fun p : ((Curve × Curve) × ℝ) × ℝ × ℝ × ℝ × ℝ => p.1.1.1 := by fun_prop
  have m2 : Measurable fun p : ((Curve × Curve) × ℝ) × ℝ × ℝ × ℝ × ℝ => p.1.1.2 := by fun_prop
  have m3 : Measurable fun p : ((Curve × Curve) × ℝ) × ℝ × ℝ × ℝ × ℝ => p.1.2 := by fun_prop
  have a : Measurable fun p : ((Curve × Curve) × ℝ) × ℝ × ℝ × ℝ × ℝ => p.2.1 := by fun_prop
  have b : Measurable fun p : ((Curve × Curve) × ℝ) × ℝ × ℝ × ℝ × ℝ => p.2.2.1 := by fun_prop
  have c : Measurable fun p : ((Curve × Curve) × ℝ) × ℝ × ℝ × ℝ × ℝ => p.2.2.2.1 := by fun_prop
  have d : Measurable fun p : ((Curve × Curve) × ℝ) × ℝ × ℝ × ℝ × ℝ => p.2.2.2.2 := by fun_prop
  have pa : ∀ {f : ((Curve × Curve) × ℝ) × ℝ × ℝ × ℝ × ℝ → Curve} {s t : ((Curve × Curve) × ℝ) × ℝ × ℝ × ℝ × ℝ → ℝ}, Measurable f → Measurable s → Measurable t →
      Measurable fun p => (f p).part (s p) (t p) := fun hf hs ht => CurveMeas.measurable_part.comp (hf.prodMk (hs.prodMk ht))
  refine ((measurableSet_le measurable_const a).inter ((measurableSet_lt a b).inter ((measurableSet_le b measurable_const).inter
    ((measurableSet_le measurable_const c).inter ((measurableSet_lt c d).inter (measurableSet_le d measurable_const)))))).inter ?_
  refine MeasurableSet.inter ?_ (((meas_trace_sub (pa m1 a b) (pa m2 c d)).inter (meas_trace_sub (pa m2 c d) (pa m1 a b))).inter
    (meas_ball (pa m1 measurable_const b) m3 ε))
  have h1 : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have h2 : BorelSpace Sph := CurveMeas.sph_borel
  exact measurableSet_eq_fun (N77_2Fin.meas_runs.comp (m1.prodMk a)) (N77_2Fin.meas_runs.comp (m2.prodMk c))

theorem rel_iff {ℓ Y : Curve} {x ε : ℝ} : (∃ t, ((((ℓ, Y), x), t) : ((Curve × Curve) × ℝ) × ℝ × ℝ × ℝ × ℝ) ∈ Rel ε) ↔
    ∃ a b c d : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c < d ∧ d ≤ 1 ∧ ℓ.run a = Y.run c ∧ ℓ.run '' Icc a b = Y.run '' Icc c d ∧
      ℓ.run '' Icc 0 b ⊆ pt '' closedBall (x : ℂ) ε := by
  constructor
  · rintro ⟨⟨a, b, c, d⟩, ⟨h1, h2, h3, h4, h5, h6⟩, h7, ⟨h8, h9⟩, h10⟩
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    rw [N15_1.trace_part _ h1 h2.le h3, N15_1.trace_part _ h4 h5.le h6] at h8 h9
    rw [N15_1.trace_part _ le_rfl (h1.trans h2.le) h3] at h10
    exact ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7, h8.antisymm h9, h10⟩
  · rintro ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7, h8, h10⟩
    refine ⟨(a, b, c, d), ⟨h1, h2, h3, h4, h5, h6⟩, h7, ?_, ?_⟩
    · dsimp only
      rw [N15_1.trace_part _ h1 h2.le h3, N15_1.trace_part _ h4 h5.le h6]
      exact ⟨h8.subset, h8.symm.subset⟩
    · dsimp only
      rw [N15_1.trace_part _ le_rfl (h1.trans h2.le) h3]; exact h10

/-- All lines from the free side near `x` run into `C`. -/
def Ct (q : ℝ) (w : Word) (h : HField) (x : ℝ) (C : Curve) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ y : ℚ, 0 < x * (y - x) → |y - x| < η → Catches q w h C x ε y

/-- The same with countable data. -/
theorem ct_iff {h : HField} {x : ℝ} {C : Curve} : Ct q w h x C ↔ ∀ n : ℕ, ∃ m : ℕ, ∀ y : ℚ, ¬ (0 < x * (y - x) ∧ |y - x| < 1 / ((m:ℝ) + 1)) ∨
    (((N7_1H.stepsOf q w).word q y 0).ready ∧ ∃ t, (((((N7_1H.stepsOf q w).line q y 0 h, C), x), t) : ((Curve × Curve) × ℝ) × ℝ × ℝ × ℝ × ℝ) ∈ Rel (1 / ((n:ℝ) + 1))) := by
  constructor
  · intro H n
    obtain ⟨η, h1, h2⟩ := H (1 / ((n:ℝ) + 1)) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt h1
    refine ⟨m, fun y => ?_⟩
    by_cases hy : 0 < x * (y - x) ∧ |y - x| < 1 / ((m:ℝ) + 1)
    · obtain ⟨h3, a, b, c, d, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := h2 y hy.1 (hy.2.trans hm)
      exact .inr ⟨h3, rel_iff.2 ⟨a, b, c, d, k1, k2, k3, k4, k5, k6, k7, k8, k9.trans (image_mono ball_subset_closedBall)⟩⟩
    · exact .inl hy
  · intro H ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨m, hm⟩ := H n
    refine ⟨1 / ((m:ℝ) + 1), by positivity, fun y h1 h2 => ?_⟩
    obtain ⟨h3, h4⟩ := (hm y).resolve_left (not_not.2 ⟨h1, h2⟩)
    obtain ⟨a, b, c, d, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := rel_iff.1 h4
    exact ⟨h3, a, b, c, d, k1, k2, k3, k4, k5, k6, k7, k8, k9.trans (image_mono (closedBall_subset_ball hn))⟩

/-- **The event is null measurable.** -/
theorem null_ct (hq : flowing q) {C : HField → Curve} (hC : AEMeasurable C (w.field q)) {x : HField → ℝ} (hx : AEMeasurable x (w.field q)) :
    NullMeasurableSet {h | Ct q w h (x h) (C h)} (w.field q) := by
  have e : {h | Ct q w h (x h) (C h)} = ⋂ n : ℕ, ⋃ m : ℕ, ⋂ y : ℚ, ({h | 0 < x h * (y - x h) ∧ |y - x h| < 1 / ((m:ℝ) + 1)}ᶜ ∪
      ({_h : HField | ((N7_1H.stepsOf q w).word q y 0).ready} ∩
        {h | ∃ t, (((((N7_1H.stepsOf q w).line q y 0 h, C h), x h), t) : ((Curve × Curve) × ℝ) × ℝ × ℝ × ℝ × ℝ) ∈ Rel (1 / ((n:ℝ) + 1))})) := by
    ext h
    simp only [mem_iInter, mem_iUnion]
    exact ct_iff
  rw [e]
  refine .iInter fun n => .iUnion fun m => .iInter fun y => .union (.compl ?_) (.inter (.const _) ?_)
  · have h1 : MeasurableSet {t : ℝ | 0 < t * (y - t) ∧ |y - t| < 1 / ((m:ℝ) + 1)} :=
      ((isOpen_lt (f := fun _ : ℝ => (0:ℝ)) (g := fun t : ℝ => t * ((y : ℝ) - t)) continuous_const (by fun_prop)).inter
        (isOpen_lt (f := fun t : ℝ => |(y : ℝ) - t|) (g := fun _ => 1 / ((m:ℝ) + 1)) (by fun_prop) continuous_const)).measurableSet
    exact hx.nullMeasurableSet_preimage h1
  · exact N65_1Fin.ArmS.pre_null (F := fun h => (((N7_1H.stepsOf q w).line q y 0 h, C h), x h))
      (((N27_3Fin.measurable_line hq _ _ _).aemeasurable.prodMk hC).prodMk hx) (meas_rel _)

end IGBlueprint.Lib.N78_Mcc
