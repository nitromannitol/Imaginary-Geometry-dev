import IGBlueprint.Lib.N14_1FinTstDefs
import IGBlueprint.Lib.N14_1Meas
import IGBlueprint.Lib.N14_1Between
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N10_9TsFinD
import IGBlueprint.Lib.N12_1FinRun

/-!
# Node 14.1, uniqueness: the tests are measurable

`measurableSet_longL`, `measurableSet_rightD`, `measurableSet_filled`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N14_1FinTst
open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

instance : Finite End := ⟨show End ≃ Fin 2 from ⟨fun e => if e = .bottom then 0 else 1, fun i => if i = 0 then .bottom else .top,
  fun e => by cases e <;> rfl, fun i => by fin_cases i <;> rfl⟩⟩

theorem measurable_arc (A : ℝ) : Measurable (arc A) :=
  N12_1Fin.measurable_rev.comp ((N37_3.measurable_through (N14_1.isClosed_atLevel _)).comp
    (N12_1Fin.measurable_rev.comp (N37_3.measurable_through (N14_1.isClosed_atLevel _))))

theorem measurable_moveHeight (h : ℝ) : Measurable (moveHeight h) :=
  N61_1.measurable_cmap (N17_2Rev.continuous_dilation (Real.exp_pos _))

theorem measurable_winArc (A h : ℝ) : Measurable fun c : Curve => arc A (moveHeight h c) :=
  (measurable_arc A).comp (measurable_moveHeight h)

theorem noReturn_iff {a d : ℝ} (hd : 0 ≤ d) {c : Curve} :
    noReturn a d c ↔ ¬ N10_9Fin.Occ c.rep (N10_9Fin.Rt a d) := by
  constructor
  · rintro h ⟨s, u, t, h1, h2, h3, h4⟩
    rcases (h1.trans h2).eq_or_lt with e | h5
    · subst e
      exact N10_8Fin.high_not_low (N10_8Fin.high_mono (by linarith) h3) h4
    · refine h s t s.2.1 h5 t.2.2 ?_ ?_ <;> rw [N17_2Chart.run_coe] <;> assumption
  · intro h i j hi hij hj a1 a2
    refine h ⟨⟨i, hi, hij.le.trans hj⟩, ⟨i, hi, hij.le.trans hj⟩, ⟨j, hi.trans hij.le, hj⟩, le_rfl, hij.le, ?_⟩
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe]; exact ⟨a1, a2⟩

theorem measurableSet_noReturn (a : ℝ) {d : ℝ} (hd : 0 ≤ d) : MeasurableSet {c : Curve | noReturn a d c} := by
  have e : {c : Curve | noReturn a d c} = {c : Curve | N10_9Fin.Occ c.rep (N10_9Fin.Rt a d)}ᶜ :=
    ext fun c => noReturn_iff hd
  rw [e]
  exact (N10_9Fin.Ts.isOpen_occ (N10_9Fin.isOpen_Rt a d)).measurableSet.compl

theorem measurableSet_win {A : ℝ} (hA : 0 < A) (ρ h : ℝ) (γ : Curve) : MeasurableSet {c : Curve | Win A ρ h γ c} :=
  (measurableSet_lt ((measurable_winArc A h).dist measurable_const) measurable_const).inter
    ((measurableSet_noReturn _ (by positivity)).inter (measurableSet_noReturn _ (by positivity)))

theorem measurableSet_longL {a : ℝ} (ha : 0 < a) (ρ : ℝ) (n : ℕ) (γ : End → Curve) : MeasurableSet (LongL a ρ n γ) := by
  have e : LongL a ρ n γ = ⋂ e, {x | Win (4 * a) ρ (lev n e) (γ e) x} := by ext; simp [LongL]
  rw [e]; exact MeasurableSet.iInter fun e => measurableSet_win (by linarith) _ _ _

theorem measurableSet_rightD {a : ℝ} (ha : 0 < a) (θ ρ : ℝ) (n : ℕ) : MeasurableSet (RightD a θ ρ n) := by
  have e : RightD a θ ρ n = ⋂ e, {x | Win (2 * a) ρ (lev n e) (radial a θ) x} := by ext; simp [RightD]
  rw [e]; exact MeasurableSet.iInter fun e => measurableSet_win (by linarith) _ _ _

/-- The interior points of a simple chord are neither end. -/
theorem open_ends {x : Curve} (h1 : halfChord x) (h2 : x.Simple) {p : Sph} (hp : p ∈ x.openTrace) :
    p ≠ pt 0 ∧ p ≠ pole := by
  obtain ⟨t, ht, rfl⟩ := hp
  have m0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have mt : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
  exact ⟨fun h => ht.1.ne' (h2 mt m0 (h.trans h1.1.symm)), fun h => ht.2.ne (h2 mt m1 (h.trans h1.2.1.symm))⟩

theorem ray_trace (s : Side) : (alongRay s).trace = insert (pt 0) (insert pole s.physicalRay) := by
  have e : unitInterval = insert (0 : ℝ) (insert 1 (Ioo 0 1)) := by
    rw [Ioo_insert_right zero_lt_one, Ioc_insert_left zero_le_one]
  show (alongRay s).run '' unitInterval = _
  rw [e, image_insert_eq, image_insert_eq]
  exact congrArg₂ insert (N14_1.alongRay_start s) (congrArg₂ insert (N14_1.alongRay_finish s) (N14_1.alongRay_openTrace s))

theorem measurableSet_lft : MeasurableSet {x : Curve | Lft x} := by
  have hd : MeasurableSet {x : Curve | Disjoint x.openTrace (alongRay .right).trace} :=
    N14_1.measurableSet_disjoint_openTrace.preimage (measurable_id.prodMk measurable_const)
  have e : {x : Curve | Lft x} = {c | halfChord c ∧ c.Simple} ∩ {x | Disjoint x.openTrace (alongRay .right).trace} := by
    ext x
    constructor
    · intro h
      refine ⟨⟨h.chord, h.simple⟩, disjoint_left.2 fun p hp h' => ?_⟩
      rw [ray_trace] at h'
      rcases h' with h' | h' | h'
      · exact (open_ends h.chord h.simple hp).1 h'
      · exact (open_ends h.chord h.simple hp).2 h'
      · exact disjoint_left.1 h.off hp h'
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, h3.mono_right ?_⟩
      rw [ray_trace]
      exact fun p hp => Or.inr (Or.inr hp)
  rw [e]
  exact N9_4Fin.measurableSet_chord.inter hd

theorem measurableSet_rgt : MeasurableSet {x : Curve | Rgt x} := by
  have hd : MeasurableSet {x : Curve | Disjoint x.openTrace (alongRay .left).trace} :=
    N14_1.measurableSet_disjoint_openTrace.preimage (measurable_id.prodMk measurable_const)
  have e : {x : Curve | Rgt x} = {c | halfChord c ∧ c.Simple} ∩ {x | Disjoint x.openTrace (alongRay .left).trace} := by
    ext x
    constructor
    · intro h
      refine ⟨⟨h.chord, h.simple⟩, disjoint_left.2 fun p hp h' => ?_⟩
      rw [ray_trace] at h'
      rcases h' with h' | h' | h'
      · exact (open_ends h.chord h.simple hp).1 h'
      · exact (open_ends h.chord h.simple hp).2 h'
      · exact disjoint_left.1 h.off hp h'
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, h3.mono_right ?_⟩
      rw [ray_trace]
      exact fun p hp => Or.inr (Or.inr hp)
  rw [e]
  exact N9_4Fin.measurableSet_chord.inter hd

theorem continuous_logPoint : Continuous logPoint := OnePoint.continuous_coe.comp Complex.continuous_exp

theorem measurableSet_clear (b m : ℝ) : MeasurableSet {z : Curve | ∀ ζ : ℂ, 0 ≤ ζ.im → ζ.im ≤ b → m ≤ |ζ.re| →
    logPoint ζ ∉ z.trace} := by
  let S : ℕ → Set ℂ := fun j => (Icc (-(j : ℝ)) j ×ℂ Icc 0 b) ∩ {ζ | m ≤ |ζ.re|}
  have hS : ∀ j, IsCompact (logPoint '' S j) := fun j =>
    (((isCompact_Icc.reProdIm isCompact_Icc)).inter_right
      (isClosed_le continuous_const (continuous_abs.comp Complex.continuous_re))).image continuous_logPoint
  have e : {z : Curve | ∀ ζ : ℂ, 0 ≤ ζ.im → ζ.im ≤ b → m ≤ |ζ.re| → logPoint ζ ∉ z.trace} =
      ⋂ j, {z : Curve | Disjoint z.trace (logPoint '' S j)} := by
    ext z
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · rintro h j
      refine disjoint_right.2 ?_
      rintro _ ⟨ζ, ⟨h1, h2⟩, rfl⟩
      exact h ζ h1.2.1 h1.2.2 h2
    · intro h ζ h1 h2 h3 h4
      obtain ⟨j, hj⟩ := exists_nat_ge |ζ.re|
      exact disjoint_left.1 (h j) h4 ⟨ζ, ⟨⟨abs_le.1 hj, h1, h2⟩, h3⟩, rfl⟩
  rw [e]
  exact MeasurableSet.iInter fun j => N4_1.measurableSet_disjoint_trace (hS j)

theorem measurable_takeStubs (m : ℝ) : Measurable (takeStubs m) :=
  (N37_3.measurable_through (N14_1.isClosed_atLevel _)).prodMk
    ((N37_3.measurable_through (N14_1.isClosed_atLevel _)).comp N12_1Fin.measurable_rev)

theorem measurableSet_filled (a θ : ℝ) (n : ℕ) : MeasurableSet {z : Curve | Filled a θ n z} := by
  have h1 : MeasurableSet {z : Curve | takeStubs (n + 5 * a) z = takeStubs (n + 5 * a) axis} := by
    have h := measurable_takeStubs (n + 5 * a)
    exact (h.fst (measurableSet_singleton (takeStubs (n + 5 * a) axis).1)).inter
      (h.snd (measurableSet_singleton (takeStubs (n + 5 * a) axis).2)) |>.congr (by ext z; exact Prod.ext_iff.symm)
  have e : {z : Curve | Filled a θ n z} = {z | Lft z} ∩ ({z | takeStubs (n + 5 * a) z = takeStubs (n + 5 * a) axis} ∩
      {z : Curve | ∀ ζ : ℂ, 0 ≤ ζ.im → ζ.im ≤ 3 * θ / 2 → n - 3 * a ≤ |ζ.re| → logPoint ζ ∉ z.trace}) :=
    ext fun z => ⟨fun h => ⟨h.left, h.ends, h.clear⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  exact measurableSet_lft.inter (h1.inter (measurableSet_clear _ _))

end IGBlueprint.Lib.N14_1FinTst
