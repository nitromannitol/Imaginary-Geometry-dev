import IGBlueprint.Lib.N30_5FinAsm
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N30_4FinIniTurn

/-!
# Node 30.5 from its steps

`n30_5_of_steps`: the frozen conclusion of node 30.5 from the steps of `N30_5FinDefs.lean` and three steps of node 30.4
about one ray (`CapExists`, `CurrentStarts` for one request, `InitialReads`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_5Fin
open IGBlueprint N22_1Fin N25_1Fin

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {r : SurveyRun d m Ω} {x : Ω}

/-- What is used of almost every sample. -/
structure Rel (r : SurveyRun d m Ω) (x : Ω) : Prop where
  rg : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)
  seeds : ∀ i, d.z i ∈ points d.b.U
  closed : ∀ j, points d.b.U ∩ closure ((r.s x j).seen d.b.U d.z (r.γ x)) ⊆ (r.s x j).seen d.b.U d.z (r.γ x)
  compl : points (r.complement x) = points d.b.U \ ⋃ j, (r.s x j).seen d.b.U d.z (r.γ x)

theorem ae_rel (hC : ClosedFull d m) (h : Obs P r) : ∀ᵐ x ∂P, Rel r x := by
  filter_upwards [(N30_2FinG.ae_rays h.1).2, hC P r h] with x h1 h2
  exact ⟨h1, fun i => (h.1.2.2.2.2.2.2.1 i).1, fun j => (h2.1 j).2, h2.2⟩

omit [MeasurableSpace Ω] in
/-- A point of the window off the other pieces has a small disc off the other pieces. -/
theorem Rel.off (H : Rel r x) {i : Fin n} {w : ℂ} (hw : w ∈ points d.b.U) (ho : w ∉ r.others x i) :
    ∃ ε > 0, ∀ y, ‖y - w‖ < ε → y ∉ r.others x i := by
  have hcl : w ∉ closure (r.others x i) := by
    unfold SurveyRun.others
    rw [closure_iUnion_of_finite]
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    rw [closure_iUnion_of_finite] at hj
    obtain ⟨hl, hj⟩ := mem_iUnion.1 hj
    exact ho (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hl, H.closed j ⟨hw, hj⟩⟩⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hcl
  refine ⟨ε, hε, fun y hy h => hball ?_ (subset_closure h)⟩
  rwa [Metric.mem_ball, dist_eq_norm]

omit [MeasurableSpace Ω] in
/-- What the requests of the ray itself have seen before the time `s`. -/
theorem Rel.own (H : Rel r x) {i : Fin n} {s : ℝ} (hs : Ray.live (around d.b.U (d.z i)) (r.γ x i) s)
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
    exact N30_4Fin.front_sub (H.rg _) ht hs

omit [MeasurableSpace Ω] in
/-- **The clause `outgoing` from the continuation of one ray.** -/
theorem outgoing_of (hp : d.p.good) (H : Rel r x) {i : Fin n} {s : ℝ}
    (hs : r.precontact x i s) (h : N30_4Fin.Starts d.p d.b.U (d.z i) (d.θ i) (r.γ x i) (r.h x) s) :
    r.outgoing x i s := by
  obtain ⟨hl, ha, hpre⟩ := hs
  have h' := (N30_4Fin.starts_turn hp (N30_4Fin.disk_of_rg (H.rg i) hl) (-r.origin x)).2 h
  rw [← N30_4Fin.field_shift] at h'
  set V := around d.b.U (d.z i) with hV
  set e := Ray.atClock V ((r.γ x i).addIndex (-r.origin x)) s with he
  have hin : e.η s + d.z i ∈ points d.b.U :=
    mem_around.1 ((N28_2Fin.walks_of_rg (H.rg i)).inside_at hl le_rfl)
  obtain ⟨ε, hε, hball⟩ := H.off hin (hpre s le_rfl ha)
  have hfar : ∀ w, ‖w - e.η s‖ < ε → w + d.z i ∉ r.others x i := fun w hw =>
    hball _ (by rwa [add_sub_add_right_eq_sub])
  unfold SurveyRun.outgoing
  filter_upwards [h' ε hε] with j hj
  obtain ⟨h1, h2, h3, h4, t, ht, h5, h6, h7⟩ := hj
  refine ⟨h1, h2, h3, fun w hw => ?_, t, ht, ⟨h5, ?_, ?_⟩, h7⟩
  · obtain ⟨h8, h9, h10⟩ := h4 w hw
    rw [H.compl]
    refine ⟨h8, fun h11 => ?_⟩
    obtain ⟨u, h11⟩ := mem_iUnion.1 h11
    by_cases hu : (r.s x u).label = i
    · obtain ⟨y, hy, hyw⟩ := H.own hl ha hu h11
      exact h9 ((add_right_cancel hyw : y = _) ▸ hy)
    · exact hfar _ h10 (mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨hu, h11⟩⟩)
  · intro u hu
    exact (ha u hu).imp id fun ⟨t', h8, h9⟩ => ⟨t', h8.trans ht.le, h9⟩
  · intro v hv hav
    rcases le_total v s with h8 | h8
    · exact hpre v h8 hav
    · exact hfar _ (h6 v ⟨h8, hv⟩)

omit [MeasurableSpace Ω] in
/-- **The clause `initialGraph`.** -/
theorem initial_of (H : Rel r x) {i : Fin n} (hu : r.unstarted x i) (hz : d.z i ∉ r.others x i) (hr : d.ordinary)
    (h : ∀ᶠ j : ℕ in atTop,
      let z := d.z i
      let D : TravelDisk := ⟨z,(1/2 : ℝ)^j⟩
      let g := moveField (around D.collar z) z (d.θ i*d.p.σ) (r.h x)
      let c := D.graph d.p.q z (reduceField (Seed.flow d.p.q 0 0).r g)
      insideCompactly D.outer d.b.U ∧
      ∃ t, Ray.live (around d.b.U z) (r.γ x i) t ∧ (∀ v ≤ t, Ray.atPoint d.b.U z (r.γ x i) v ∈ points D.outer) ∧
        Ray.front d.b.U z (r.γ x i) t = c.map (translate z)) : r.initialGraph x i := by
  obtain ⟨ε, hε, hball⟩ := H.off (H.seeds i) hz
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
    disjoint_left.2 fun w hw hw' => hball w (by rw [← dist_eq_norm]; exact hsub hw) hw'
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
    rw [N28_2Fin.moveField_apply hcU, N25_2Pin.shift_apply, N28_2Fin.moveField_apply hcU, N30_4Fin.field_shift,
      N25_2Pin.shift_apply, N28_2Fin.mass_bk, ← show d.p.r = (Seed.flow d.p.q 0 0).r from congrArg Seed.r hr]
    ring
  rw [h5, N30_4Fin.reduce_shift]

/-- **The continuation clauses.** -/
theorem resumes_part (hCap : N30_4Fin.CapExists) (hS : N30_4Fin.CurrentStarts d 1)
    (hI : N30_4Fin.InitialReads d) (hK : ∀ m, MarkedOn d m) (hCl : ClosedFull d m) (hCu : CurrentFull d)
    (hF : FieldFull d m) (hR : CodeFull d m) (h : Obs P r) (ho : d.ordinary) : r.resumes P := by
  have hs := h.1
  have hC : CapVersion d.p.q (capGraph d.p.q) := Classical.epsilon_spec (hCap d.p.q ⟨hs.1.1, hs.2.1⟩)
  have h1 := hF ho P r h
  refine ⟨hC, N30_4Fin.Recovers.trans (N30_4Fin.Recovers.pair ⟨h1.1, Prod.fst, measurable_fst, ae_of_all _ fun _ => rfl⟩ h1)
    (hR ho P r h), ?_⟩
  filter_upwards [ae_rel hCl h, hCu hK hC ho m P r h, N30_4Fin.time_starts hC hS ho hs, hI ho P r.h r.γ hs]
    with x hx h2 h3 h4 i
  refine ⟨fun h5 h6 => initial_of hx h5 h6 ho (h4 i), fun s hs' h5 => outgoing_of hs.1 hx hs' ?_⟩
  rcases h5 with h5 | ⟨q, rfl⟩
  · exact h2 i s hs' h5
  · exact h3 i q hs'.1

/-- **Node 30.5 from its steps and 30.4.** -/
theorem n30_5_of_steps (h4 : Input30_4) (hCap : N30_4Fin.CapExists)
    (hS : N30_4Fin.CurrentStarts d 1) (hI : N30_4Fin.InitialReads d) (hK : ∀ m, MarkedOn d m) (hCl : ClosedFull d m)
    (hCu : CurrentFull d) (hF : FieldFull d m) (hR : CodeFull d m) (hMix : RelMixed d) (hHeld : RelHeld d)
    (hFam : FamilyLaw) (hMv : FamilyMove d m) (hCon : ContainedOf d m) (hPl : PlaneLattice d m)
    (hr : r.legal P) (he : r.escapes P) : r.terminal P := by
  have h := obs_of_legal hr he
  obtain ⟨M, hM⟩ := markedFull (hK m) P r h
  refine ⟨⟨M, hM, mixtureFull P r M hr.1 hM⟩, fun ho => ⟨resumes_part hCap hS hI hK hCl hCu hF hR h ho, ?_,
    fun hg hl => ⟨hMv P r h hg ho hl (hFam d P r.h r.γ hr.1 ho), hPl P r h ho hl⟩⟩⟩
  have hgeo : ∀ (m : ℕ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω), d.samples P r.h r.γ →
      r.geometric P → RelOn P r := hMix h4 hK ho
  exact hCon hFam P r h ho (known_of_relOn h (hr.2.elim (hgeo m P r hr.1) (hHeld hgeo m P r hr.1)))

end IGBlueprint.Lib.N30_5Fin
