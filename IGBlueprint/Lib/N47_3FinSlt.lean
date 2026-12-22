import IGBlueprint.Lib.N47_3FinRun
import IGBlueprint.Lib.N47_2FinSli
import IGBlueprint.Lib.N47_2FinPieDsc

/-!
# Node 47.3: a program at the tip of a slit

`cand_path`: almost surely, if a candidate is available, the plan of a program (read behind the log of the slit) has a good run in the field at
the tip. `cand_eq`: the states of the program are the states of this run.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin

section Gen

variable {k : ℝ} {P : Measure HField} [IsProbabilityMeasure P] {b : Steps} {u v : BoundaryPlan} {c : HField → Outward}
  {n : ℕ} {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {d : HField → C} {Φ : C → Skel} {γ : WordLog → C}

/-- **Almost sure properties of fixed data hold at the tip**, also for properties which use the log. -/
theorem inv_transferL (hk : 0 < k) (h : Inv P k b u c n d Φ γ) {G : Steps → Prop} {q : WordLog → Steps → HField → Prop}
    (hG : ∀ᵐ ω ∂P, (c ω).state.done = false → G ((c ω).stepMean k))
    (hq : ∀ (l : WordLog) (b' : Steps), b'.valid → G b' → ∀ᵐ g ∂b'.law, q l b' g)
    (hN : NullMeasurableSet {ω | (c ω).state.done = false → q (c ω).log ((c ω).stepMean k) (c ω).state.h} P) :
    ∀ᵐ ω ∂P, (c ω).state.done = false → q (c ω).log ((c ω).stepMean k) (c ω).state.h := by
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) hN.compl ?_
  filter_upwards [inv_fiber hk h, hG, h.fibers, h.same] with ω₀ a1 a2 a3 a4
  by_cases hd : (c ω₀).state.done = false
  · obtain ⟨b1, b2, b3, b4⟩ := a1 hd
    have h1 := hq (c ω₀).log _ (tipSteps_valid _ _) (a2 hd)
    rw [← stepMean_eq, ← b4] at h1
    filter_upwards [b1, ae_of_ae_map b3.aemeasurable h1] with ω e1 e2 e3
    have e4 : (c ω).stepMean k = (c ω₀).stepMean k := by
      rw [stepMean_eq, stepMean_eq, e1.w, e1.l, b2.w, b2.l]; rfl
    have e5 : (c ω).log = (c ω₀).log := e1.log.trans b2.log.symm
    rw [e4, e5, e1.h e3]
    exact e2
  · filter_upwards [a3.2.1] with ω e1 e2
    exact absurd (a4.done.trans (e1.done.symm.trans e2)) hd

/-- The stage `n` of the plan `v`, started at the tip of `c` with the log of `c`. -/
def runL (k : ℝ) (v : BoundaryPlan) (c : Outward) (n : ℕ) : Outward := pre c.log (runOf k (after v c.log) c n)

theorem runL_succ (v : BoundaryPlan) (c : Outward) (n : ℕ) : runL k v c (n + 1) = (runL k v c n).step k v := by
  unfold runL runOf
  rw [atStage_succ, pre_step]

theorem st_pre {x : Outward} {l : WordLog} {b' : Steps} : St k b' v x → St k b' v (pre l x) := fun h => ⟨h.tame, h.live, h.dead⟩

theorem fit_after {l : WordLog} {f : SphereMap} {q : Curve} {w : Word} {t : ℝ} {b' : Steps} : Fit k b' (after v l) f q w t ↔ Fit k b' v f q w t := by
  constructor <;> rintro ⟨h1, h2, h3, ⟨S, hS, h4⟩, h5⟩
  · exact ⟨h1, h2, h3, ⟨S, hS, fun s x hx hn hq i hi => h4 s x hx hn hq (shiftT l i) (List.mem_map_of_mem hi)⟩, h5⟩
  · refine ⟨h1, h2, h3, ⟨S, hS, fun s x hx hn hq i hi => ?_⟩, h5⟩
    obtain ⟨j, hj, rfl⟩ := mem_after hi
    exact h4 s x hx hn hq j hj

theorem st_after {l : WordLog} {x : Outward} {b' : Steps} : St k b' (after v l) x ↔ St k b' v x :=
  ⟨fun h => ⟨h.tame, fun hd => ⟨fit_after.1 (h.live hd).1, (h.live hd).2⟩, h.dead⟩,
    fun h => ⟨h.tame, fun hd => ⟨fit_after.2 (h.live hd).1, (h.live hd).2⟩, h.dead⟩⟩

/-- The stages of the run are measurable, and the launched strands are good. -/
theorem inv_runL (hk : flowing k) (hv : v.valid) (h : Inv P k b u c n d Φ γ)
    (hG : ∀ᵐ ω ∂P, (c ω).state.done = false → ((c ω).stepMean k).permits k v) (m : ℕ) :
    MO (fun ω => runL k v (c ω) m) (P.restrict {ω | (c ω).state.done = false}) ∧
      ∀ᵐ ω ∂P, (c ω).state.done = false → St k ((c ω).stepMean k) (after v (c ω).log) (runOf k (after v (c ω).log) (c ω) m) ∧
        N42_1Fin.Launch k (after v (c ω).log) (runOf k (after v (c ω).log) (c ω) m) := by
  set Q := P.restrict {ω | (c ω).state.done = false} with hQ
  have hE := inv_live h
  have hac : Q ≪ P := Measure.restrict_le_self.absolutelyContinuous
  have hlive : ∀ᵐ ω ∂Q, (c ω).state.done = false := ae_restrict_mem₀ hE
  have key : ∀ m, MO (fun ω => runL k v (c ω) m) Q →
      (∀ᵐ ω ∂P, (c ω).state.done = false → St k ((c ω).stepMean k) (after v (c ω).log) (runOf k (after v (c ω).log) (c ω) m)) →
      ∀ᵐ ω ∂P, (c ω).state.done = false → N42_1Fin.Launch k (after v (c ω).log) (runOf k (after v (c ω).log) (c ω) m) := by
    intro m hm hs
    have h1 : NullMeasurableSet {ω | N42_1Fin.Launch k v (runL k v (c ω) m)} Q := by
      refine mild_launch hm ?_
      filter_upwards [hac.ae_le hs, hlive] with ω e1 e2
      exact mild_of (st_pre (l := (c ω).log) (e1 e2))
    refine inv_transferL (q := fun l b' g => N42_1Fin.Launch k (after v l) (Outward.atStage k b' (after v l) g m)) hk.1 h hG
      (fun l b' hb' hp => (ae_path hk hb' (after_valid hv l) (after_permits hp l)).mono fun g hg => hg.launch m) ?_
    obtain ⟨t, -, ht, hte⟩ := h1.exists_measurable_superset_ae_eq
    have h2 : ∀ᵐ ω ∂P, (c ω).state.done = false → (ω ∈ t ↔ N42_1Fin.Launch k v (runL k v (c ω) m)) := by
      have := (ae_restrict_iff'₀ hE).1 hte.mem_iff
      exact this
    refine (hE.compl.union ht.nullMeasurableSet).congr ?_
    filter_upwards [h2] with ω e1
    refine propext ?_
    show (ω ∈ {ω | (c ω).state.done = false}ᶜ ∨ ω ∈ t) ↔ ((c ω).state.done = false → _)
    by_cases e : (c ω).state.done = false
    · exact ⟨fun e2 _ => pre_launch.1 ((e1 e).1 (e2.resolve_left fun e3 => e3 e)), fun e2 => Or.inr ((e1 e).2 (pre_launch.2 (e2 e)))⟩
    · exact ⟨fun _ e2 => absurd e2 e, fun _ => Or.inl e⟩
  induction m with
  | zero =>
    have h0 := runOf_mo_zero hk.1 v (h.mo.mono hac) hlive
    have h1 : MO (fun ω => runL k v (c ω) 0) Q := by
      refine ⟨(h.mo.log.mono_ac hac).congr (Eventually.of_forall fun ω => ?_), h0.idx, h0.last, h0.done, h0.w, h0.past, h0.chart, h0.fld⟩
      exact (List.append_nil _).symm
    have h2 : ∀ᵐ ω ∂P, (c ω).state.done = false → St k ((c ω).stepMean k) (after v (c ω).log) (runOf k (after v (c ω).log) (c ω) 0) :=
      Eventually.of_forall fun ω _ => st_initial hk (tipSteps_valid _ _)
    refine ⟨h1, ?_⟩
    filter_upwards [h2, key 0 h1 h2] with ω e1 e2 e3
    exact ⟨e1 e3, e2 e3⟩
  | succ m ih =>
    have he : (fun ω => runL k v (c ω) (m + 1)) = fun ω => (runL k v (c ω) m).step k v := funext fun ω => runL_succ _ _ _
    have h1 : MO (fun ω => runL k v (c ω) (m + 1)) Q := by
      rw [he]
      have h3 : ∀ᵐ ω ∂Q, St k ((c ω).stepMean k) (after v (c ω).log) (runOf k (after v (c ω).log) (c ω) m) ∧
          N42_1Fin.Launch k (after v (c ω).log) (runOf k (after v (c ω).log) (c ω) m) := by
        filter_upwards [hac.ae_le ih.2, hlive] with ω e1 e2
        exact e1 e2
      exact mo_step hk hv.2.1 ih.1 (h3.mono fun ω e => mild_of (st_pre (l := (c ω).log) e.1)) (h3.mono fun ω e => pre_launch.2 e.2)
    have h2 : ∀ᵐ ω ∂P, (c ω).state.done = false →
        St k ((c ω).stepMean k) (after v (c ω).log) (runOf k (after v (c ω).log) (c ω) (m + 1)) := by
      filter_upwards [ih.2] with ω e1 e2
      rw [show runOf k (after v (c ω).log) (c ω) (m + 1) = (runOf k (after v (c ω).log) (c ω) m).step k (after v (c ω).log) from atStage_succ m]
      exact (e1 e2).1.step hk (after_valid hv _).2.2 fun i hi hr => ((e1 e2).2 i hi hr).ok
    refine ⟨h1, ?_⟩
    filter_upwards [h2, key _ h1 h2] with ω e1 e2 e3
    exact ⟨e1 e3, e2 e3⟩

/-- **The run is almost surely good.** -/
theorem inv_pathL (hk : flowing k) (hv : v.valid) (h : Inv P k b u c n d Φ γ)
    (hG : ∀ᵐ ω ∂P, (c ω).state.done = false → ((c ω).stepMean k).permits k v) :
    ∀ᵐ ω ∂P, (c ω).state.done = false → Path k ((c ω).stepMean k) (after v (c ω).log) (c ω).state.h := by
  filter_upwards [ae_all_iff.2 fun m => (inv_runL hk hv h hG m).2] with ω e1 e2
  exact ⟨fun m => (e1 m e2).1, fun m => (e1 m e2).2⟩

end Gen

/-! ### The slit of a candidate -/

variable {K : ℝ} {w : Word} {d : Candidate} {V : BoundaryPlan} {D : HitBook} {p : HitProgram} {u : ℂ}

/-- The data of the program of a candidate. -/
def cb (d : Candidate) (K : ℝ) (w : Word) : Steps := (d.profile K w).moved d.x

theorem cb_valid (d : Candidate) (K : ℝ) (w : Word) : (cb d K w).valid := moved_valid (profile_valid d K w) d.x

theorem join_valid (hd : d.valid K w) (hV : V.valid) (hVa : ∀ i ∈ V, |i.θ| ≤ π / 2) : (d.plan ++ V).valid :=
  plan_valid (fun h => hV.1 (List.append_eq_nil_iff.1 h).2) (fun i hi => (List.mem_append.1 hi).elim (hd.2.2.1.1.2.1 i) (hV.2.1 i))
    fun i hi => (List.mem_append.1 hi).elim (plan_angles hd i) (hVa i)

theorem join_angles (hd : d.valid K w) (hVa : ∀ i ∈ V, |i.θ| ≤ π / 2) : ∀ i ∈ d.plan ++ V, |i.θ| ≤ π / 2 := fun i hi =>
  (List.mem_append.1 hi).elim (plan_angles hd i) (hVa i)

/-- The outward state at the tip, for a longer plan, and the run of the slit. -/
theorem slit_stateV (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) (hV : V.valid) (hVa : ∀ i ∈ V, |i.θ| ≤ π / 2) :
    ∀ᵐ h ∂(cb d K w).law, St (dual K) (cb d K w) (d.plan ++ V) (Outward.result (dual K) (cb d K w) d.plan h) ∧
      ((Outward.result (dual K) (cb d K w) d.plan h).state.done = false → ∀ z : HP,
        pt (mv (Outward.result (dual K) (cb d K w) d.plan h).log z) = (Outward.result (dual K) (cb d K w) d.plan h).state.chart (pt z)) := by
  filter_upwards [ae_path (dual_flowing hK) (cb_valid d K w) (join_valid hd hV hVa) (profile_permits hK hw hd (join_angles hd hVa))] with h hh
  obtain ⟨n, hn⟩ := result_append (k := dual K) (b := cb d K w) (u := d.plan) (v := V) h
  rw [← hn]
  exact ⟨hh.st n, mv_run hh n⟩

theorem slit_permitsV (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) (hV : V.valid) (hVa : ∀ i ∈ V, |i.θ| ≤ π / 2) :
    ∀ᵐ h ∂(cb d K w).law, let c := Outward.result (dual K) (cb d K w) d.plan h
      c.state.done = false → (c.stepMean (dual K)).permits (dual K) V := by
  filter_upwards [slit_stateV hK hw hd hV hVa] with h hs c hl i hi
  exact tip_permits (dual_flowing hK).1 (hs.1.live hl).1 (profile_permits hK hw hd (join_angles hd hVa)) i (List.mem_append_right _ hi)

/-- **The run of a plan at the tip of the slit is good.** -/
theorem slit_pathV (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) (hV : V.valid) (hVa : ∀ i ∈ V, |i.θ| ≤ π / 2) :
    ∀ᵐ h ∂(cb d K w).law, let c := Outward.result (dual K) (cb d K w) d.plan h
      c.state.done = false → N42_1Fin.Path (dual K) (c.stepMean (dual K)) (after V c.log) c.state.h := by
  have := prob_law (dual_flowing hK) (cb_valid d K w)
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
  exact inv_pathL (dual_flowing hK) hV hI (slit_permitsV hK hw hd hV hVa)

/-- **At an available candidate**: the state, the chart read from the log, and the run of the plan. -/
theorem cand_path (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) (hV : V.valid) (hVa : ∀ i ∈ V, |i.θ| ≤ π / 2) :
    ∀ᵐ g ∂w.field K, St (dual K) (cb d K w) (d.plan ++ V) (d.slit K w g) ∧ (d.available K w g → (d.slit K w g).state.done = false ∧
      (∀ z : HP, pt (mv (d.slit K w g).log z) = (d.slit K w g).state.chart (pt z)) ∧
      N42_1Fin.Path (dual K) ((d.slit K w g).stepMean (dual K)) (after V (d.slit K w g).log) (d.slit K w g).state.h) := by
  filter_upwards [slit_ae hK hw hd (slit_stateV hK hw hd hV hVa), slit_ae hK hw hd (slit_pathV hK hw hd hV hVa)] with g a1 a2
  refine ⟨a1.1, fun ha => ?_⟩
  have hl := live_of_available (K := K) (w := w) a1.1 ha
  exact ⟨hl, a1.2 hl, a2 hl⟩

/-! ### The program of a candidate -/

theorem tests_compact (D : HitBook) (i : HitName) : IsCompact (D.tests i) := by
  cases i with
  | inl q =>
    unfold HitBook.tests
    dsimp only
    split_ifs
    · exact isCompact_closedBall _ _
    · exact isCompact_empty
  | inr j => exact isCompact_singleton

theorem aim_closed (p : HitProgram) (D : HitBook) (j : ℕ) : IsClosed (p.aim D j) := by
  unfold HitProgram.aim
  split
  · exact isClosed_empty
  · next x _ => exact ((tests_compact D x.2).image OnePoint.continuous_coe).isClosed

/-- **The states of the program are the states of the run of its plan.** -/
theorem cand_eq (hu : u ∈ H) (hd : d.valid K w) {g : HField} (hS : St (dual K) (cb d K w) (d.plan ++ V) (d.slit K w g))
    (hl : (d.slit K w g).state.done = false)
    (hm : ∀ z : HP, pt (mv (d.slit K w g).log z) = (d.slit K w g).state.chart (pt z))
    (hP : N42_1Fin.Path (dual K) ((d.slit K w g).stepMean (dual K)) (after (planOf p D (d.place u)) (d.slit K w g).log)
      (d.slit K w g).state.h) (n : ℕ) :
    p.atStep D (d.chart K w u g) (dual K) (d.slit K w g) n =
      Outward.atStage (dual K) ((d.slit K w g).stepMean (dual K)) (after (planOf p D (d.place u)) (d.slit K w g).log)
        (d.slit K w g).state.h n := by
  have hgeo := (hS.live hl).1.geo
  exact atStep_eq (aim_closed p D) (placeStep d u hu hd.1 hd.2.1).1 hgeo.cont hgeo.maps hm (fun q => rfl) hP n

theorem place_half (hu : u ∈ H) (hd : d.valid K w) : ContinuousOn (d.place u) half :=
  (placeStep d u hu hd.1 hd.2.1).1.mono subset_closure

/-- The plan of a program. -/
abbrev PV (p : HitProgram) (D : HitBook) (d : Candidate) (u : ℂ) : BoundaryPlan := planOf p D (d.place u)

theorem result_of_atStep (hu : u ∈ H) (hd : d.valid K w) {g : HField} (hS : St (dual K) (cb d K w) (d.plan ++ V) (d.slit K w g))
    (hl : (d.slit K w g).state.done = false)
    (hm : ∀ z : HP, pt (mv (d.slit K w g).log z) = (d.slit K w g).state.chart (pt z))
    (hP : N42_1Fin.Path (dual K) ((d.slit K w g).stepMean (dual K)) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g).state.h) :
    p.outcome D K w u g d = Outward.result (dual K) ((d.slit K w g).stepMean (dual K)) (after (PV p D d u) (d.slit K w g).log)
      (d.slit K w g).state.h := by
  have h1 := cand_eq hu hd hS hl hm hP
  unfold HitProgram.outcome HitProgram.result Outward.result Outward.count
  have h2 : ∀ x : Outward, p.ended x ↔ x.ended (after (PV p D d u) (d.slit K w g).log) := fun x => by
    unfold HitProgram.ended Outward.ended
    rw [after_length, planOf_length]
  simp only [h1, h2]

end IGBlueprint.Lib.N47_3Fin
