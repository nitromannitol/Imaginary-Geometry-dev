import IGBlueprint.Lib.N78_Mxy

/-!
# Node 78.1, `cx_cond`: `Arrives` is a Borel event

`Reads` is a projection of a Borel set with ONE point over each pair (observation, curve): the chart of the disk is unique, the points `z` are unique, and the angle is unique, since the
other receiver is not empty. So the event is Borel (Lusin, Souslin), and not only analytic. `arrives_meas` is the end.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzt
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy
open IGBlueprint.Piece IGBlueprint.Piece.GADisk IGBlueprint.Piece.GARing

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- The two lines and the ends of the receivers, and a curve. -/
abbrev Seen := (DirectedPair × (Bool → ℝ × ℝ)) × Curve

theorem seen_sep : MeasurableSpace.CountablySeparated (Seen × (Maps × ℝ)) ∧ MeasurableSpace.CountablySeparated Seen ∧
    StandardBorelSpace ((Seen × (Maps × ℝ)) × ℂ) ∧ StandardBorelSpace (Seen × (Maps × ℝ)) := by
  have i1 : StandardBorelSpace Maps := maps_standard
  have i2 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have i3 : StandardBorelSpace DirectedPair := inferInstanceAs (StandardBorelSpace (Curve × Curve))
  have i4 : StandardBorelSpace Seen := inferInstance
  have i5 : StandardBorelSpace (Seen × (Maps × ℝ)) := inferInstance
  have i6 : StandardBorelSpace ((Seen × (Maps × ℝ)) × ℂ) := inferInstance
  have key : ∀ (α : Type) [MeasurableSpace α] [StandardBorelSpace α], MeasurableSpace.CountablySeparated α := fun α _ _ => inferInstance
  exact ⟨key _, key _, i6, i5⟩

/-- The point `z` of the disk shows the curve at the time `t`, near the angle `w.2.2`. -/
def Shows (l : Lens) (n : ℕ) (t : ℚ) (w : Seen × (Maps × ℝ)) (z : ℂ) : Prop :=
  ‖z‖ < 1 ∧ ‖z - cis w.2.2‖ ≤ 1 / ((n : ℝ) + 1) ∧ w.2.1 (clamp z) = look l (w.1.2.run t)

/-- The chart is the chart of the disk of the two lines. -/
def Chd (w : Seen × (Maps × ℝ)) : Prop := pole ∈ cut pa pb (unseen w.1.1) ∧ DiskGood pa pb (unseen w.1.1) w.2.1

theorem cis_cont : Continuous cis := by unfold cis; fun_prop

theorem clamp_meas : Measurable clamp := by
  unfold clamp
  exact Measurable.dite measurable_id measurable_const Metric.isClosed_closedBall.measurableSet

theorem chd_meas : MeasurableSet {w : Seen × (Maps × ℝ) | Chd w} :=
  ((meas_unseen.comp measurable_fst.fst).prodMk measurable_snd.fst) (measurableSet_good meas_pa meas_pb)

theorem point_inj {o : OuterObservation} {f : Maps} (hf : DiskGood pa pb o f) {z z' : ℂ} (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1)
    (h : f (clamp z) = f (clamp z')) : z = z' := by
  have a : (clamp z : ℂ) = z := clamp_of_mem (mem_closedBall_zero_iff.2 hz.le)
  have b : (clamp z' : ℂ) = z' := clamp_of_mem (mem_closedBall_zero_iff.2 hz'.le)
  rw [← a, ← b, hf.inj (clamp z) (clamp z') (by rwa [a]) (by rwa [b]) h]

/-- One time. -/
theorem shows_meas {l : Lens} (hl : ContinuousOn (look l) (closure half)) (n : ℕ) (t : ℚ) :
    MeasurableSet {w : Seen × (Maps × ℝ) | Chd w ∧ ∃ z, Shows l n t w z} := by
  obtain ⟨i1, -, i2, -⟩ := seen_sep
  have hev : Measurable fun q : Maps × ℂ => q.1 (clamp q.2) :=
    (continuous_eval.measurable (α := Maps × Ball)).comp (measurable_fst.prodMk (clamp_meas.comp measurable_snd))
  have hC : MeasurableSet {q : (Seen × (Maps × ℝ)) × ℂ | Chd q.1 ∧ Shows l n t q.1 q.2} := by
    refine (measurable_fst chd_meas).inter ((measurableSet_lt measurable_snd.norm measurable_const).inter ((measurableSet_le
      (measurable_snd.sub (cis_cont.measurable.comp measurable_fst.snd.snd)).norm measurable_const).inter
      (measurableSet_eq_fun (hev.comp (measurable_fst.snd.fst.prodMk measurable_snd))
        ((look_meas hl).comp ((N1_1.measurable_run t).comp measurable_fst.fst.snd)))))
  have hi : InjOn Prod.fst {q : (Seen × (Maps × ℝ)) × ℂ | Chd q.1 ∧ Shows l n t q.1 q.2} := by
    rintro ⟨w, z⟩ ⟨h1, h2, -, h3⟩ ⟨w', z'⟩ ⟨-, h2', -, h3'⟩ e
    obtain rfl : w = w' := e
    exact Prod.ext rfl (point_inj h1.2 h2 h2' (h3.trans h3'.symm))
  have h := hC.image_of_measurable_injOn measurable_fst hi
  convert h using 1
  ext w
  exact ⟨fun ⟨h1, z, h2⟩ => ⟨(w, z), ⟨h1, h2⟩, rfl⟩, fun ⟨⟨w', z⟩, ⟨h1, h2⟩, e⟩ => by
    obtain rfl : w' = w := e
    exact ⟨h1, z, h2⟩⟩

/-- The curve ends at the angle `w.2.2`. -/
def Ends (l : Lens) (w : Seen × (Maps × ℝ)) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ t : ℚ, 1 - 1 / ((m : ℝ) + 1) < t ∧ (t : ℝ) < 1 → ∃ z, Shows l n t w z

/-- The receivers are not empty and do not meet. -/
def Arcs (y : Bool → ℝ × ℝ) (s : Bool) : Prop :=
  (y (!s)).1 < (y (!s)).2 ∧ Disjoint (cis '' Ioo (y s).1 (y s).2) (cis '' Ioo (y (!s)).1 (y (!s)).2)

theorem arcs_meas (s : Bool) : MeasurableSet {y : Bool → ℝ × ℝ | Arcs y s} := by
  have hm : ∀ b : Bool, Measurable fun y : Bool → ℝ × ℝ => y b := fun b => measurable_pi_apply b
  have e : {y : Bool → ℝ × ℝ | Disjoint (cis '' Ioo (y s).1 (y s).2) (cis '' Ioo (y (!s)).1 (y (!s)).2)} =
      ⋂ k : ℤ, {y | max (y s).1 ((y (!s)).1 + k * (2 * π)) < min (y s).2 ((y (!s)).2 + k * (2 * π))}ᶜ := by
    ext y
    rw [mem_iInter]
    exact arcs_disjoint _ _ _ _
  refine (measurableSet_lt (hm (!s)).fst (hm (!s)).snd).inter (?_ : MeasurableSet {y : Bool → ℝ × ℝ | Disjoint _ _})
  rw [e]
  exact MeasurableSet.iInter fun k => (measurableSet_lt ((hm s).fst.max ((hm (!s)).fst.add_const _))
    ((hm s).snd.min ((hm (!s)).snd.add_const _))).compl

theorem cis_shift (a : ℝ) (k : ℤ) : cis (a + k * (2 * π)) = cis a := by
  unfold cis
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨k, by push_cast; ring⟩

/-- An angle of a receiver is known from its point on the circle. -/
theorem angle_inj {y : Bool → ℝ × ℝ} {s : Bool} (h : Arcs y s) {a b : ℝ} (ha : a ∈ Ioo (y s).1 (y s).2) (hb : b ∈ Ioo (y s).1 (y s).2)
    (e : cis a = cis b) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha e.symm (le_of_not_ge hab)).symm
  by_contra hne
  have hlt : a < b := lt_of_le_of_ne hab hne
  have h2 : a + 2 * π ≤ b := by
    unfold cis at e
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    have hk' : a = b + k * (2 * π) := by
      have := congrArg Complex.im hk
      simpa using this
    have hk0 : (k : ℝ) < 0 := by
      by_contra h0
      have : 0 ≤ (k : ℝ) * (2 * π) := mul_nonneg (not_lt.1 h0) (by positivity)
      linarith
    have hk1 : (k : ℝ) ≤ -1 := by
      have : k < 0 := by exact_mod_cast hk0
      exact_mod_cast Int.le_sub_one_of_lt this
    nlinarith [Real.pi_pos]
  obtain ⟨φ, hφ⟩ := exists_between h.1
  have h3 := toIcoMod_mem_Ico (Real.two_pi_pos) a φ
  have h5 := Set.disjoint_left.1 h.2
  refine @h5 (cis φ) ⟨toIcoMod Real.two_pi_pos a φ, ⟨ha.1.trans_le h3.1, h3.2.trans_le (h2.trans hb.2.le)⟩, ?_⟩ ⟨φ, hφ, rfl⟩
  have h4 : toIcoMod Real.two_pi_pos a φ = φ + (-(toIcoDiv Real.two_pi_pos a φ) : ℤ) * (2 * π) := by
    rw [toIcoMod, zsmul_eq_mul]; push_cast; ring
  rw [h4, cis_shift]

/-- Two angles at which the same curve ends have the same point on the circle. -/
theorem ends_unique {l : Lens} {y : Seen} {f : Maps} {a b : ℝ} (hc : Chd (y, (f, a))) (ha : Ends l (y, (f, a))) (hb : Ends l (y, (f, b))) :
    cis a = cis b := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨m, h1⟩ := ha n
  obtain ⟨m', h2⟩ := hb n
  have hp : ∀ m : ℕ, 1 - 1 / ((m : ℝ) + 1) < 1 := fun m => sub_lt_self _ (by positivity)
  obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (max_lt (hp m) (hp m'))
  obtain ⟨z, z1, z2, z3⟩ := h1 t ⟨(le_max_left _ _).trans_lt ht1, ht2⟩
  obtain ⟨z', w1, w2, w3⟩ := h2 t ⟨(le_max_right _ _).trans_lt ht1, ht2⟩
  obtain rfl : z = z' := point_inj hc.2 z1 w1 (z3.trans w3.symm)
  rw [dist_eq_norm, show cis a - cis b = (z - cis b) - (z - cis a) by ring]
  exact (norm_sub_le _ _).trans (by linarith [show ‖z - cis b‖ ≤ 1 / ((n : ℝ) + 1) from w2, show ‖z - cis a‖ ≤ 1 / ((n : ℝ) + 1) from z2])

/-- The event for the seen data. -/
def Hits (l : Lens) (s : Bool) (y : Seen) : Prop := Arcs y.1.2 s ∧ ∃ q : Maps × ℝ, Chd (y, q) ∧ q.2 ∈ Ioo (y.1.2 s).1 (y.1.2 s).2 ∧ Ends l (y, q)

theorem hits_meas {l : Lens} (hl : ContinuousOn (look l) (closure half)) (s : Bool) : MeasurableSet {y : Seen | Hits l s y} := by
  obtain ⟨-, i1, -, i2⟩ := seen_sep
  have he : Measurable fun w : Seen × (Maps × ℝ) => w.1.1.2 := measurable_fst.fst.snd
  have hes : Measurable fun w : Seen × (Maps × ℝ) => w.1.1.2 s := (measurable_pi_apply s).comp he
  have hE : MeasurableSet {w : Seen × (Maps × ℝ) | Chd w ∧ Ends l w} := by
    have e : {w : Seen × (Maps × ℝ) | Chd w ∧ Ends l w} = {w | Chd w} ∩ ⋂ n : ℕ, ⋃ m : ℕ, ⋂ t : ℚ,
        {w | 1 - 1 / ((m : ℝ) + 1) < t ∧ (t : ℝ) < 1 → Chd w ∧ ∃ z, Shows l n t w z} := by
      ext w
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun n => (h2 n).imp fun m h t ht => ⟨h1, h t ht⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun n => (h2 n).imp fun m h t ht => (h t ht).2⟩⟩
    rw [e]
    refine chd_meas.inter (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.iInter fun t => ?_)
    by_cases ht : 1 - 1 / ((m : ℝ) + 1) < t ∧ (t : ℝ) < 1
    · simpa only [ht, and_self, true_imp_iff] using shows_meas hl n t
    · simp only [ht, false_imp_iff]; exact MeasurableSet.univ
  have hB : MeasurableSet {w : Seen × (Maps × ℝ) | (Chd w ∧ Ends l w) ∧ Arcs w.1.1.2 s ∧ w.2.2 ∈ Ioo (w.1.1.2 s).1 (w.1.1.2 s).2} :=
    hE.inter ((he (arcs_meas s)).inter ((measurableSet_lt hes.fst measurable_snd.snd).inter (measurableSet_lt measurable_snd.snd hes.snd)))
  have hi : InjOn Prod.fst {w : Seen × (Maps × ℝ) | (Chd w ∧ Ends l w) ∧ Arcs w.1.1.2 s ∧ w.2.2 ∈ Ioo (w.1.1.2 s).1 (w.1.1.2 s).2} := by
    rintro ⟨y, f, a⟩ ⟨⟨h1, h2⟩, h3, h4⟩ ⟨y', f', b⟩ ⟨⟨h1', h2'⟩, -, h4'⟩ e
    obtain rfl : y = y' := e
    obtain rfl : f = f' := diskGood_unique h1.1 h1.2 h1'.2
    obtain rfl : a = b := angle_inj h3 h4 h4' (ends_unique h1 h2 h2')
    rfl
  have h := hB.image_of_measurable_injOn measurable_fst hi
  convert h using 1
  ext y
  exact ⟨fun ⟨h1, q, h2, h3, h4⟩ => ⟨(y, q), ⟨⟨h2, h4⟩, h1, h3⟩, rfl⟩, fun ⟨⟨y', q⟩, ⟨⟨h2, h4⟩, h1, h3⟩, e⟩ => by
    obtain rfl : y' = y := e
    exact ⟨h1, q, h2, h3, h4⟩⟩

/-- A cut with the observation `o`; only `o` counts. -/
def asCut (o : OuterObservation) : AnnularCut := ⟨o, Curve.const (pt 0), 0, 0, 0, 0⟩

theorem asCut_meas : Measurable asCut := by
  refine measurable_comap_iff.2 ?_
  show Measurable fun o : OuterObservation => (o, Curve.const (pt 0), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ))
  exact measurable_id.prodMk measurable_const

theorem arrives_hits {o : OuterObservation} {l : Lens} {s : Bool} {c : Curve} :
    Arrives o l s c ↔ asCut o ∈ IGBlueprint.Piece.Simple ∧ Hits l s (seen o, c) := by
  constructor
  · intro h
    have hg := h.1
    obtain ⟨f, ⟨h1, h2⟩, θ, h3, h4⟩ := (reads_seen o l s c).2 ((arrives_iff hg).1 h)
    have hS := ((good_iff (asCut o)).1 hg).1
    refine ⟨hS, ⟨hS.2.2.1 (!s), ?_⟩, (f, θ), ⟨h1, h2⟩, h3, fun n => ?_⟩
    · cases s
      · exact hS.2.2.2.1
      · exact hS.2.2.2.1.symm
    · obtain ⟨m, hm⟩ := h4 n
      exact ⟨m, fun t ht => (hm t).imp fun z hz => hz ht⟩
  · rintro ⟨hS, -, ⟨f, θ⟩, ⟨h1, h2⟩, h3, h4⟩
    have h2' : DiskGood ga gb (asCut o) f := ⟨h2.zero, h2.miss, h2.edge, h2.inj, h2.holo, h2.deriv⟩
    have hg : o.good := (good_iff (asCut o)).2 ⟨hS, chart_of_code (asCut o) f h1 h2'⟩
    refine (arrives_iff hg).2 ((reads_seen o l s c).1 ⟨f, ⟨h1, h2⟩, θ, h3, fun n => ?_⟩)
    obtain ⟨m, hm⟩ := h4 n
    refine ⟨m, fun t => ?_⟩
    by_cases ht : 1 - 1 / ((m : ℝ) + 1) < t ∧ (t : ℝ) < 1
    · exact (hm t ht).imp fun z hz _ => hz
    · exact ⟨0, fun h => absurd h ht⟩

/-- **`Arrives` is a Borel event** in the observation and the curve. -/
theorem arrives_meas {l : Lens} (hl : ContinuousOn (look l) (closure half)) (s : Bool) :
    MeasurableSet {y : OuterObservation × Curve | Arrives y.1 l s y.2} := by
  have e : {y : OuterObservation × Curve | Arrives y.1 l s y.2} =
      (fun y : OuterObservation × Curve => asCut y.1) ⁻¹' IGBlueprint.Piece.Simple ∩ (fun y : OuterObservation × Curve => (seen y.1, y.2)) ⁻¹' {y | Hits l s y} := by
    ext y; exact arrives_hits
  rw [e]
  exact ((asCut_meas.comp measurable_fst) measurableSet_Simple).inter (((meas_seen.comp measurable_fst).prodMk measurable_snd) (hits_meas hl s))

end IGBlueprint.Lib.N78_Mzt
