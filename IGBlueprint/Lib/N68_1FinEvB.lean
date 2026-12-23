import IGBlueprint.Lib.N68_1FinEvA
import IGBlueprint.Lib.N68_1FinDes
import IGBlueprint.Lib.N66_1FinCelFlt

/-!
# Node 68.1: the event of the cell

`Rd`: six paths, one point and one word. `Cnd`: the clauses of the cell for one side, with the times and points as free variables. `cnd_meas`: this is a Borel
condition on the values of the paths at rational times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local notation "I" => unitInterval

/-- The times `a, β, v, t` and the points `p, q`. -/
abbrev Th := (ℝ × ℝ × ℝ × ℝ) × (Sph × Sph)

/-- The values at rational times, a point and a word. -/
abbrev Dt := (Fin 6 → ℚ → Sph) × (Sph × Word)

/-- Six paths, a point and a word. The paths: the lift, the path below it, a bank, the bank below, the path in the cell, the chart on the real line. -/
structure Rd where
  P : Fin 6 → ℝ → Sph
  x₀ : Sph
  b : Word

/-- The values at rational times. -/
def Rd.dt (R : Rd) : Dt := (fun i ρ => R.P i ρ, R.x₀, R.b)

/-- The distance to the image of a shore, from the rational points. -/
def shd (s : Side) (f : ℚ → Sph) (q : Sph) : ℝ := infDist q (range fun ρ : {ρ : ℚ // (ρ : ℝ) ∈ s.opp.ray} => f ρ)

/-- The clauses for one side. -/
structure Cnd (s : Side) (R : Rd) (a β v t : ℝ) (p q : Sph) : Prop where
  a1 : ∃ r ∈ I, r = a ∧ R.P 0 r = p
  a2 : ∃ r ∈ I, r = a ∧ R.P 1 r = R.x₀
  a3 : ¬ ∃ r ∈ I, R.P 1 r = R.x₀ ∧ r < a
  a4 : ¬ ∃ r ∈ I, R.P 0 r = p ∧ r ≠ a
  b1 : ∃ r ∈ I, r = β ∧ R.P 2 r = p
  b2 : ¬ ∃ r ∈ I, R.P 2 r = p ∧ r < β
  t1 : ∃ r ∈ I, r = t ∧ R.P 3 r = q
  e1 : ¬ ∃ r ∈ I, R.P 4 r = pole
  v3 : ¬ ∃ r ∈ I, ∃ x ∈ s.opp.ray, |v| < |x| ∧ R.P 4 r = realPt x
  r1 : ¬ ∃ r ∈ I, (t ≤ r ∧ r ≤ β) ∧ 0 < shd s (fun ρ => R.P 5 ρ) (R.P 3 r)
  t2 : t ≤ β
  v1 : v ∈ s.opp.ray
  v2 : v ∉ R.b.breaks
  q1 : ∀ n : ℕ, ∃ ρ : ℚ, |(ρ : ℝ) - v| < 1 / ((n : ℝ) + 1) ∧ dist (R.P 5 ρ) q < 1 / ((n : ℝ) + 1)

theorem ray_rat (s : Side) : Nonempty {ρ : ℚ // (ρ : ℝ) ∈ s.ray} := by
  cases s
  · exact ⟨⟨-1, by show 0 < Side.left.sign * (((-1 : ℚ)) : ℝ); simp [Side.sign]⟩⟩
  · exact ⟨⟨1, by show 0 < Side.right.sign * (((1 : ℚ)) : ℝ); simp [Side.sign]⟩⟩

theorem shd_eq (s : Side) (f : ℚ → Sph) (q : Sph) : shd s f q = infDist q (range fun ρ : {ρ : ℚ // (ρ : ℝ) ∈ s.opp.ray} => f ρ) := rfl

theorem shd_cont (s : Side) (f : ℚ → Sph) : Continuous (shd s f) := by
  rw [funext (shd_eq s f)]; exact continuous_infDist_pt _

theorem shd_pos (s : Side) (f : ℚ → Sph) (q : Sph) : ¬ 0 < shd s f q ↔ q ∈ closure (range fun ρ : {ρ : ℚ // (ρ : ℝ) ∈ s.opp.ray} => f ρ) := by
  have := ray_rat s.opp
  rw [shd_eq, mem_closure_iff_infDist_zero (range_nonempty _)]
  exact ⟨fun h => le_antisymm (not_lt.1 h) infDist_nonneg, fun h => h ▸ lt_irrefl _⟩

/-- One clause. -/
theorem one_meas (i : Fin 6) {C U : Set ((ℝ × Sph) × (Sph × Th))} (hC : IsClosed C) (hU : IsOpen U) :
    ∃ S : Set (Dt × Th), MeasurableSet S ∧ ∀ (R : Rd) (θ : Th), ContinuousOn (R.P i) I →
      ((R.dt, θ) ∈ S ↔ ∃ r ∈ I, ((r, R.P i r), (R.x₀, θ)) ∈ C ∩ U) := by
  have hφ : ∀ ρ : ℚ, Measurable fun y : Dt × Th => (((ρ : ℝ), y.1.1 i ρ), (y.1.2.1, y.2)) := fun ρ => by
    have h1 : Measurable fun y : Dt × Th => y.1.1 i ρ := (measurable_pi_apply ρ).comp ((measurable_pi_apply i).comp measurable_fst.fst)
    exact (measurable_const.prodMk h1).prodMk (measurable_fst.snd.fst.prodMk measurable_snd)
  obtain ⟨S, hS, h⟩ := hit_meas hφ hC hU
  exact ⟨S, hS, fun R θ hR => h (R.dt, θ) (fun r => ((r, R.P i r), (R.x₀, θ))) ((continuousOn_id.prodMk hR).prodMk continuousOn_const) fun ρ _ => rfl⟩

/-- The clause on the ride. -/
theorem ride_meas (s : Side) : ∃ S : Set (Dt × Th), MeasurableSet S ∧ ∀ (R : Rd) (a β v t : ℝ) (p q : Sph), ContinuousOn (R.P 3) I →
      ((R.dt, ((a, β, v, t), (p, q))) ∈ S ↔ ∃ r ∈ I, (t ≤ r ∧ r ≤ β) ∧ 0 < shd s (fun ρ => R.P 5 ρ) (R.P 3 r)) := by
  have hφ : ∀ ρ : ℚ, Measurable fun y : Dt × Th => (((ρ : ℝ), shd s (y.1.1 5) (y.1.1 3 ρ)), (y.2.1.2.2.2, y.2.1.2.1)) := fun ρ => by
    have h1 : ∀ (i : Fin 6) (ρ : ℚ), Measurable fun y : Dt × Th => y.1.1 i ρ := fun i ρ =>
      (measurable_pi_apply ρ).comp ((measurable_pi_apply i).comp measurable_fst.fst)
    have h2 : Measurable fun y : Dt × Th => shd s (y.1.1 5) (y.1.1 3 ρ) := by
      unfold shd infDist infEDist
      simp only [iInf_range]
      exact (Measurable.iInf fun ρ' : {ρ : ℚ // (ρ : ℝ) ∈ s.opp.ray} => (h1 3 ρ).edist (h1 5 ρ')).ennreal_toReal
    exact (measurable_const.prodMk h2).prodMk (measurable_snd.fst.snd.snd.snd.prodMk measurable_snd.fst.snd.fst)
  have hC : IsClosed {m : (ℝ × ℝ) × (ℝ × ℝ) | m.2.1 ≤ m.1.1 ∧ m.1.1 ≤ m.2.2} :=
    (isClosed_le (f := fun m : (ℝ × ℝ) × (ℝ × ℝ) => m.2.1) (g := fun m => m.1.1) (by fun_prop) (by fun_prop)).inter
      (isClosed_le (f := fun m : (ℝ × ℝ) × (ℝ × ℝ) => m.1.1) (g := fun m => m.2.2) (by fun_prop) (by fun_prop))
  have hU : IsOpen {m : (ℝ × ℝ) × (ℝ × ℝ) | 0 < m.1.2} := isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨S, hS, h⟩ := hit_meas hφ hC hU
  refine ⟨S, hS, fun R a β v t p q hR => ?_⟩
  exact h (R.dt, ((a, β, v, t), (p, q))) (fun r => ((r, shd s (fun ρ => R.P 5 ρ) (R.P 3 r)), (t, β)))
    ((continuousOn_id.prodMk ((shd_cont s _).comp_continuousOn hR)).prodMk continuousOn_const) fun ρ _ => rfl

theorem far_iff (s : Side) (v : ℝ) (y : Sph) : (∃ x ∈ s.opp.ray, |v| < |x| ∧ y = realPt x) ↔
    y ∈ frontier half ∧ y ≠ pole ∧ 0 < s.opp.sign * (value y).re ∧ |v| < |(value y).re| := by
  constructor
  · rintro ⟨x, h1, h2, rfl⟩
    have h3 : (value (realPt x)).re = x := by show ((x : ℝ) : ℂ).re = x; simp
    refine ⟨?_, OnePoint.coe_ne_infty _, by rw [h3]; exact h1, by rw [h3]; exact h2⟩
    exact (IGBlueprint.Lib.N66_1Fin.front_real (OnePoint.coe_ne_infty _)).2 ⟨x, rfl⟩
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨x, rfl⟩ := (IGBlueprint.Lib.N66_1Fin.front_real h2).1 h1
    have h5 : (value (realPt x)).re = x := by show ((x : ℝ) : ℂ).re = x; simp
    rw [h5] at h3 h4
    exact ⟨x, h3, h4, rfl⟩

theorem far_open (s : Side) : IsOpen {m : (ℝ × Sph) × (Sph × Th) | m.1.2 ≠ pole ∧ 0 < s.opp.sign * (value m.1.2).re ∧ |m.2.2.1.2.2.1| < |(value m.1.2).re|} := by
  have h1 : IsOpen {m : (ℝ × Sph) × (Sph × Th) | m.1.2 ≠ pole} := isOpen_ne_fun (by fun_prop) continuous_const
  have hv : ContinuousOn (fun m : (ℝ × Sph) × (Sph × Th) => (value m.1.2).re) {m | m.1.2 ≠ pole} := fun m hm =>
    (Complex.continuous_re.continuousAt.comp (f := fun m : (ℝ × Sph) × (Sph × Th) => value m.1.2)
      ((N4_5.continuousAt_value hm).comp (f := fun m : (ℝ × Sph) × (Sph × Th) => m.1.2) (by fun_prop))).continuousWithinAt
  have hg : ContinuousOn (fun m : (ℝ × Sph) × (Sph × Th) => (s.opp.sign * (value m.1.2).re, |(value m.1.2).re| - |m.2.2.1.2.2.1|)) {m | m.1.2 ≠ pole} :=
    (continuousOn_const.mul hv).prodMk (hv.abs.sub (by fun_prop))
  have h2 := hg.isOpen_inter_preimage h1 ((isOpen_Ioi (a := (0 : ℝ))).prod (isOpen_Ioi (a := (0 : ℝ))))
  convert h2 using 1
  ext m
  simp [sub_pos]

/-- **The clauses are a Borel condition.** -/
theorem cnd_meas (s : Side) : ∃ S : Set (Dt × Th), MeasurableSet S ∧ ∀ (R : Rd) (a β v t : ℝ) (p q : Sph), (∀ i, i ≠ 5 → ContinuousOn (R.P i) I) →
    ((R.dt, ((a, β, v, t), (p, q))) ∈ S ↔ Cnd s R a β v t p q) := by
  have U0 : IsOpen (univ : Set ((ℝ × Sph) × (Sph × Th))) := isOpen_univ
  obtain ⟨A1, mA1, hA1⟩ := one_meas 0 (C := {m | m.1.1 = m.2.2.1.1 ∧ m.1.2 = m.2.2.2.1})
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))) U0
  obtain ⟨A2, mA2, hA2⟩ := one_meas 1 (C := {m | m.1.1 = m.2.2.1.1 ∧ m.1.2 = m.2.1})
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))) U0
  obtain ⟨A3, mA3, hA3⟩ := one_meas 1 (C := {m | m.1.2 = m.2.1}) (U := {m | m.1.1 < m.2.2.1.1})
    (isClosed_eq (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))
  obtain ⟨A4, mA4, hA4⟩ := one_meas 0 (C := {m | m.1.2 = m.2.2.2.1}) (U := {m | m.1.1 ≠ m.2.2.1.1})
    (isClosed_eq (by fun_prop) (by fun_prop)) (isOpen_ne_fun (by fun_prop) (by fun_prop))
  obtain ⟨B1, mB1, hB1⟩ := one_meas 2 (C := {m | m.1.1 = m.2.2.1.2.1 ∧ m.1.2 = m.2.2.2.1})
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))) U0
  obtain ⟨B2, mB2, hB2⟩ := one_meas 2 (C := {m | m.1.2 = m.2.2.2.1}) (U := {m | m.1.1 < m.2.2.1.2.1})
    (isClosed_eq (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))
  obtain ⟨T1, mT1, hT1⟩ := one_meas 3 (C := {m | m.1.1 = m.2.2.1.2.2.2 ∧ m.1.2 = m.2.2.2.2})
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))) U0
  obtain ⟨E1, mE1, hE1⟩ := one_meas 4 (C := {m | m.1.2 = pole}) (isClosed_eq (by fun_prop) continuous_const) U0
  obtain ⟨V3, mV3, hV3⟩ := one_meas 4 (C := {m | m.1.2 ∈ frontier half}) (isClosed_frontier.preimage (by fun_prop)) (far_open s)
  obtain ⟨R1, mR1, hR1⟩ := ride_meas s
  have mT2 : MeasurableSet {y : Dt × Th | y.2.1.2.2.2 ≤ y.2.1.2.1} := measurableSet_le measurable_snd.fst.snd.snd.snd measurable_snd.fst.snd.fst
  have mV1 : MeasurableSet {y : Dt × Th | y.2.1.2.2.1 ∈ s.opp.ray} :=
    measurableSet_lt measurable_const (measurable_snd.fst.snd.snd.fst.const_mul _)
  have mV2 : MeasurableSet {y : Dt × Th | y.2.1.2.2.1 ∈ y.1.2.2.breaks} :=
    (measurable_fst.snd.snd.prodMk measurable_snd.fst.snd.snd.fst : Measurable fun y : Dt × Th => (y.1.2.2, y.2.1.2.2.1)) brk_meas
  have mQ1 : MeasurableSet {y : Dt × Th | ∀ n : ℕ, ∃ ρ : ℚ, |(ρ : ℝ) - y.2.1.2.2.1| < 1 / ((n : ℝ) + 1) ∧ dist (y.1.1 5 ρ) y.2.2.2 < 1 / ((n : ℝ) + 1)} := by
    simp only [ofPred_forall, ofPred_exists]
    refine .iInter fun n => .iUnion fun ρ => ?_
    have h1 : Measurable fun y : Dt × Th => y.1.1 5 ρ := (measurable_pi_apply ρ).comp ((measurable_pi_apply 5).comp measurable_fst.fst)
    exact (measurableSet_lt (measurable_const.sub measurable_snd.fst.snd.snd.fst).abs measurable_const).inter
      (measurableSet_lt (h1.dist measurable_snd.snd.snd) measurable_const)
  refine ⟨A1 ∩ (A2 ∩ (A3ᶜ ∩ (A4ᶜ ∩ (B1 ∩ (B2ᶜ ∩ (T1 ∩ (E1ᶜ ∩ (V3ᶜ ∩ (R1ᶜ ∩ ({y : Dt × Th | y.2.1.2.2.2 ≤ y.2.1.2.1} ∩ ({y : Dt × Th | y.2.1.2.2.1 ∈ s.opp.ray} ∩
    ({y : Dt × Th | y.2.1.2.2.1 ∈ y.1.2.2.breaks}ᶜ ∩ {y : Dt × Th | ∀ n : ℕ, ∃ ρ : ℚ, |(ρ : ℝ) - y.2.1.2.2.1| < 1 / ((n : ℝ) + 1) ∧
      dist (y.1.1 5 ρ) y.2.2.2 < 1 / ((n : ℝ) + 1)})))))))))))), ?_, fun R a β v t p q hR => ?_⟩
  · exact mA1.inter (mA2.inter (mA3.compl.inter (mA4.compl.inter (mB1.inter (mB2.compl.inter (mT1.inter (mE1.compl.inter (mV3.compl.inter
      (mR1.compl.inter (mT2.inter (mV1.inter (mV2.compl.inter mQ1))))))))))))
  · have c0 := hR 0 (by decide)
    have c1 := hR 1 (by decide)
    have c2 := hR 2 (by decide)
    have c3 := hR 3 (by decide)
    have c4 := hR 4 (by decide)
    simp only [mem_inter_iff, mem_compl_iff, hA1 R _ c0, hA2 R _ c1, hA3 R _ c1, hA4 R _ c0, hB1 R _ c2, hB2 R _ c2, hT1 R _ c3, hE1 R _ c4, hV3 R _ c4,
      hR1 R a β v t p q c3, mem_ofPred_eq, mem_univ, and_true]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun ⟨r, hr, h⟩ => h9 ⟨r, hr, (far_iff s v _).1 h⟩, h10, h11, h12, h13, h14⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun ⟨r, hr, h⟩ => h9 ⟨r, hr, (far_iff s v _).2 h⟩, h10, h11, h12, h13, h14⟩

end IGBlueprint.Lib.N68_1Fin
