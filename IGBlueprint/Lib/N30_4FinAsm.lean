import IGBlueprint.Lib.N30_4FinDefs
import IGBlueprint.Lib.N30_2Fin

/-!
# Node 30.4: assembly from the separate steps

`n30_4_of_steps`: the frozen conclusion of node 30.4 from the steps of `N30_4FinDefs.lean` and 30.3.
`outgoing_of`, `initial_of`: the clauses of `resumes` at one sample from the statements about one ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint N22_1Fin N25_1Fin N30_2Fin

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {r : SurveyRun d m Ω} {x : Ω}

theorem fit_of_legal (hr : r.legal P) (hc : r.compact P) : Fit P r :=
  ⟨hr.1, hr.2.elim (N30_2FinG.geomAll d m P r.h r.γ r.s hr.1 hc) fun h => h.1, hc⟩

/-- What is used of almost every sample. -/
structure Reg (r : SurveyRun d m Ω) (x : Ω) : Prop where
  rg : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)
  fits : d.cutsFit (r.γ x) (r.s x)
  full : Schedule.noFull (r.s x)
  seeds : ∀ i, d.z i ∈ points d.b.U

theorem ae_reg (h : Fit P r) : ∀ᵐ x ∂P, Reg r x := by
  obtain ⟨hs, ha, hc⟩ := h
  have hf := hs.2.2.2
  have hrg : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i) := ae_all_iff.2 fun i =>
    N27_5FinHR.ae_rg1 hs.1 hf.1 (hf.2.2.2.1 i)
  filter_upwards [hrg, hc, ae_all_iff.2 fun j => (ha.2 j).1] with x h1 h2 h3
  exact ⟨h1, h3, h2, fun i => (hf.2.2.2.1 i).1⟩

omit [MeasurableSpace Ω] in
theorem Reg.closed_seen (H : Reg r x) (j : Fin m) : IsClosed ((r.s x j).seen d.b.U d.z (r.γ x)) :=
  (N30_2FinE.seen_compact (H.rg _) (H.fits j) (H.full j)).isClosed

omit [MeasurableSpace Ω] in
theorem Reg.closed_others (H : Reg r x) (i : Fin n) : IsClosed (r.others x i) :=
  isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => H.closed_seen j

omit [MeasurableSpace Ω] in
theorem Reg.points_complement (H : Reg r x) :
    points (r.complement x) = points d.b.U \ ⋃ j, (r.s x j).seen d.b.U d.z (r.γ x) := by
  rw [show r.complement x = Schedule.outside d.b.U d.z (r.γ x) (r.s x) from rfl, points_outside,
    (isClosed_iUnion_of_finite H.closed_seen).closure_eq]

theorem past_eq {p : Seed} {V : Window} {g : Ray} (h : Rg p V g) {s t : ℝ} (hst : s ≤ t) (ht : Ray.live V g t) :
    (Ray.atClock V g t).η s = (Ray.atClock V g s).η s :=
  N30_1ClockConsistency.atClock_past_eq (fun i => exhausts_mono h.ex (Nat.le_succ i)) h.cons hst ht

/-- An earlier front lies in the trace at the clock time. -/
theorem front_sub {p : Seed} {U : Window} {z : ℂ} {g : Ray} (h : Rg p (around U z) g) {s t : ℝ} (hts : t ≤ s)
    (hs : Ray.live (around U z) g s) :
    (Ray.front U z g t).finiteTrace ⊆ (· + z) '' (Ray.atClock (around U z) g s).trace s := by
  have ht : Ray.live (around U z) g t := hs.imp fun _ => hts.trans
  rw [N30_2Cpl.front_finiteTrace (h.adm _).continuous_η (h.adm _).tendsto]
  refine image_mono (insert_subset_insert ?_)
  rintro _ ⟨v, hv, rfl⟩
  have hv : v ≤ t := hv
  refine ⟨v, hv.trans hts, ?_⟩
  rw [past_eq h (hv.trans hts) hs, ← past_eq h hv ht]
  show (g _).η (min t v) = _
  rw [min_eq_right hv]
  rfl

omit [MeasurableSpace Ω] in
/-- What the requests of the ray itself have seen before the time `s`. -/
theorem own_sub (H : Reg r x) {i : Fin n} {s : ℝ} (hs : Ray.live (around d.b.U (d.z i)) (r.γ x i) s)
    (ha : r.advancing x i s) {j : Fin m} (hj : (r.s x j).label = i) :
    (r.s x j).seen d.b.U d.z (r.γ x) ⊆
      (· + d.z i) '' (Ray.atClock (around d.b.U (d.z i)) (r.γ x i) s).trace s := by
  subst hj
  unfold Request.seen
  rcases ha j rfl with h | ⟨t, ht, h⟩
  · rw [h]
    rintro _ rfl
    exact ⟨0, mem_insert _ _, zero_add _⟩
  · rw [h]
    exact front_sub (H.rg _) ht hs

omit [MeasurableSpace Ω] in
theorem field_shift (r : SurveyRun d m Ω) (x : Ω) : r.field x = shift (r.h x) (((-r.origin x : ℤ) : ℝ) * d.p.r) := by
  unfold SurveyRun.field; push_cast; rfl

omit [MeasurableSpace Ω] in
/-- **The clause `outgoing` from the continuation of one ray.** -/
theorem outgoing_of (hT : StartsTurn d.p) (hp : d.p.good) (H : Reg r x) {i : Fin n} {s : ℝ}
    (hs : r.precontact x i s) (h : Starts d.p d.b.U (d.z i) (d.θ i) (r.γ x i) (r.h x) s) : r.outgoing x i s := by
  obtain ⟨hl, ha, hpre⟩ := hs
  have h' := hT hp d.b.U (d.z i) (d.θ i) (r.γ x i) (r.h x) s (-r.origin x) h
  rw [← field_shift] at h'
  set V := around d.b.U (d.z i) with hV
  set e := Ray.atClock V ((r.γ x i).addIndex (-r.origin x)) s with he
  have hη : ∀ v, (Ray.atClock V ((r.γ x i).addIndex (-r.origin x)) v).η v = (Ray.atClock V (r.γ x i) v).η v := fun v => rfl
  have hout : e.η s + d.z i ∉ r.others x i := hpre s le_rfl ha
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (H.closed_others i).isOpen_compl _ hout
  have hfar : ∀ w, ‖w - e.η s‖ < ε → w + d.z i ∉ r.others x i := fun w hw => by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_add_right_eq_sub]
    exact hw
  unfold SurveyRun.outgoing
  filter_upwards [h' ε hε] with j hj
  obtain ⟨h1, h2, h3, h4, t, ht, h5, h6, h7⟩ := hj
  refine ⟨h1, h2, h3, fun w hw => ?_, t, ht, ⟨h5, ?_, ?_⟩, h7⟩
  · obtain ⟨h8, h9, h10⟩ := h4 w hw
    rw [H.points_complement]
    refine ⟨h8, fun h11 => ?_⟩
    obtain ⟨u, h11⟩ := mem_iUnion.1 h11
    by_cases hu : (r.s x u).label = i
    · obtain ⟨y, hy, hyw⟩ := own_sub H hl ha hu h11
      exact h9 ((add_right_cancel hyw : y = _) ▸ hy)
    · exact hfar _ h10 (mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨hu, h11⟩⟩)
  · intro u hu
    exact (ha u hu).imp id fun ⟨t', h8, h9⟩ => ⟨t', h8.trans ht.le, h9⟩
  · intro v hv hav
    rcases le_total v s with h8 | h8
    · exact hpre v h8 hav
    · exact hfar _ (h6 v ⟨h8, hv⟩)

theorem reduce_shift {U : Window} (r : ℝ) (h : Fld U) (N : ℤ) : reduceField r (shift h (N * r)) = reduceField r h :=
  (Quot.sound ⟨N, rfl⟩).symm

omit [MeasurableSpace Ω] in
/-- **The clause `initialGraph`.** -/
theorem initial_of (H : Reg r x) {i : Fin n} (hu : r.unstarted x i) (hz : d.z i ∉ r.others x i)
    (hr : d.ordinary)
    (h : ∀ᶠ j : ℕ in atTop,
      let z := d.z i
      let D : TravelDisk := ⟨z,(1/2 : ℝ)^j⟩
      let g := moveField (around D.collar z) z (d.θ i*d.p.σ) (r.h x)
      let c := D.graph d.p.q z (reduceField (Seed.flow d.p.q 0 0).r g)
      insideCompactly D.outer d.b.U ∧
      ∃ t, Ray.live (around d.b.U z) (r.γ x i) t ∧ (∀ v ≤ t, Ray.atPoint d.b.U z (r.γ x i) v ∈ points D.outer) ∧
        Ray.front d.b.U z (r.γ x i) t = c.map (translate z)) : r.initialGraph x i := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (H.closed_others i).isOpen_compl _ hz
  have hsmall : ∀ᶠ j : ℕ in atTop, 3 * (1/2 : ℝ)^j < ε := by
    have h1 : Tendsto (fun j : ℕ => 3 * (1/2 : ℝ)^j) atTop (𝓝 (3 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 3
    rw [mul_zero] at h1
    exact h1.eventually_lt_const hε
  unfold SurveyRun.initialGraph
  filter_upwards [h, hsmall] with j hj hs
  obtain ⟨h1, t, h2, h3, h4⟩ := hj
  have hsub : points (TravelDisk.outer ⟨d.z i, (1/2 : ℝ)^j⟩) ⊆ Metric.ball (d.z i) ε := fun w hw => by
    have h5 : w ∈ interior (Metric.ball (d.z i) (3 * (1/2 : ℝ)^j)) := hw
    exact Metric.ball_subset_ball hs.le (interior_subset h5)
  have hdis : Disjoint (points (TravelDisk.outer ⟨d.z i, (1/2 : ℝ)^j⟩)) (r.others x i) :=
    disjoint_left.2 fun w hw hw' => hball (hsub hw) hw'
  refine ⟨h1, hdis, t, ⟨h2, fun u hu' => Or.inl (hu u hu'), fun v hv _ => disjoint_left.1 hdis (h3 v hv)⟩, ?_⟩
  rw [h4]
  congr 2
  have hcU : ∀ w ∈ points (around (TravelDisk.collar ⟨d.z i, (1/2 : ℝ)^j⟩) (d.z i)), w + d.z i ∈ points d.b.U := fun w hw => by
    have h5 : w + d.z i ∈ Metric.ball (d.z i) (2 * (1/2 : ℝ)^j) := interior_subset (N28_2Fin.around_maps w hw)
    refine h1.2 (subset_closure ?_)
    have h6 : (0 : ℝ) < (1/2 : ℝ)^j := by positivity
    exact mem_interior_iff_mem_nhds.2 (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) h5))
  have h5 : moveField (around (TravelDisk.collar ⟨d.z i, (1/2 : ℝ)^j⟩) (d.z i)) (d.z i) (d.θ i * d.p.σ) (r.field x) =
      shift (moveField (around (TravelDisk.collar ⟨d.z i, (1/2 : ℝ)^j⟩) (d.z i)) (d.z i) (d.θ i * d.p.σ) (r.h x))
        (((-r.origin x : ℤ) : ℝ) * (Seed.flow d.p.q 0 0).r) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N28_2Fin.moveField_apply hcU, N25_2Pin.shift_apply, N28_2Fin.moveField_apply hcU, field_shift,
      N25_2Pin.shift_apply, N28_2Fin.mass_bk, ← show d.p.r = (Seed.flow d.p.q 0 0).r from congrArg Seed.r hr]
    ring
  rw [h5, reduce_shift]

end IGBlueprint.Lib.N30_4Fin
