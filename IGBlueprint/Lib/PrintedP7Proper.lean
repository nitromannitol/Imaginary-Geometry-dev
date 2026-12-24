import IGBlueprint.Lib.P6cDefs
import IGBlueprint.Lib.P6cCross
import IGBlueprint.Lib.P6cLines
import IGBlueprint.Lib.P6cThick
import IGBlueprint.Lib.P7Capacity
import IGBlueprint.Lib.PrintedP7Outer
import IGBlueprint.Lib.PrintedP7Paths
import IGBlueprint.Lib.N27_6FinFbA
import IGBlueprint.Lib.N35_1Swept
import IGBlueprint.Lib.N35_1Circle
import IGBlueprint.Lib.N22_1FinPathMeas
import IGBlueprint.Lib.N20_0RecordMeas
import IGBlueprint.Lib.N27_1History
import IGBlueprint.Lib.N27_5BankStage

/-!
# IG IV, Theorem 1.8 for complete interior lines in a proper window, given the paths alone

`r.Z` is the record of the paths and labels without the integers, `r.J` the integers. A line which is followed to its
end has divergent capacity under each of the three conditions below; then its integers are one measurable function of
its trace, so `r.J` is a function of `r.Z`, and the mixture of `complete_lines` has one term.

(a): thick boundary (every component of the sphere complement has more than one point); a special case of (b).
(b): no one-point component in the plane, and infinity in a component with more than one point
(`p6cThickAtInfinity`) or the complement not thin at infinity (`notThinAtInfinity`, as in `p6c_crossing`).
(c): punctures allowed: kappa = 2 and the mean bounded at the punctures (as in `p6c_lines`), with the same
condition at infinity.

In (a), (b) and (c) the mean M takes the flow line values at both banks and, away from the lines, the boundary values
of the field on the boundary of the window (the last clause, as in `complete_lines_outer`).

Not covered: a window with compact complement in the plane and infinity a one-point component, and the other windows
outside (b) and (c). Also not here: lines stopped before their end (so no continuation or order statement), starting
points on the boundary, fields other than the ordinary one. `GreenGiven` fixes M almost surely; what is not said is that
M is the bounded solution of these boundary values (the bank and boundary clauses alone allow an extra harmonic term
vanishing on all banks and on the boundary). The plane is in the file on the paths in the plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.PrintedP7Proper
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N22_1Fin

/-! ## One line -/

/-- The rays of a sample in a proper window are continuous, stop at their exits and are consistent. -/
theorem ray_facts {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background} {k θ : ℝ} {z : ℂ}
    {h : Ω → Fld b.U} {γ : Ω → Ray} (hk : flowing k) (hf : b.fits (.flow k 0 0)) (hu : b.U ≠ ⊤)
    (hs : RaySample b (.flow k 0 0) P z θ h γ) :
    Exhausts (around b.U z) (exhauster (around b.U z)) ∧
    ∀ᵐ x ∂P, (∀ n, γ x n ∈ planeCont) ∧
      (∀ n, (γ x n).stoppedAt (exhauster (around b.U z) n) ∧
        (γ x n).geometricTo (Ray.endTime (around b.U z) (γ x) n)) ∧
      Ray.consistent (exhauster (around b.U z)) (γ x) := by
  obtain ⟨hV, hE, hJ, hg⟩ := IGBlueprint.Lib.N26_3.proper_sample hk hf hu hs
  refine ⟨hE, ?_⟩
  have hp : (Seed.flow k 0 0).good := IGBlueprint.Lib.N26_1.flow_seed_good hk
  have h22 := n22_1 (Seed.flow k 0 0) _ _ hp hV
  have hc := IGBlueprint.Lib.N27_1.ae_planeCont_of_exitLaws hJ.2.2
    (fun i => Classical.epsilon_spec (h22.1 _ (hE.1 i).1).1.exists)
  have hs2 := hs.2.2
  dsimp only at hs2
  rw [if_neg hu] at hs2
  rw [← hs2.2] at hc
  filter_upwards [ae_of_ae_map hs2.1 hc, hg, IGBlueprint.Lib.N35_1.consistent351 hk hf hu hs] with x a1 a2 a3
  exact ⟨a1, a2, a3⟩

/-- The traces of the exits: compact connected sets through the start which increase and leave every compact set. -/
theorem trace_facts {U : Window} {z : ℂ} (hu : U ≠ ⊤) {γ : Ray}
    (hE : Exhausts (around U z) (exhauster (around U z)))
    (hc : Ray.consistent (exhauster (around U z)) γ)
    (hg : ∀ n, (γ n).stoppedAt (exhauster (around U z) n) ∧
      (γ n).geometricTo (Ray.endTime (around U z) γ n)) :
    (∀ n, IsCompact (Ray.geometry U z γ n).finiteTrace ∧ (Ray.geometry U z γ n).finiteTrace ⊆ points U ∧
      IsPreconnected (Ray.geometry U z γ n).finiteTrace ∧ z ∈ (Ray.geometry U z γ n).finiteTrace) ∧
    (Monotone fun n => (Ray.geometry U z γ n).finiteTrace) ∧
    ∀ L : Set ℂ, IsCompact L → L ⊆ points U → ∀ᶠ n in atTop, ¬ (Ray.geometry U z γ n).finiteTrace ⊆ L := by
  set W := exhauster (around U z) with hW
  have hfin : ∀ n, (Ray.geometry U z γ n).finiteTrace =
      (fun w : ℂ => w + z) '' (γ n).trace (Ray.endTime (around U z) γ n) ∧
      IsCompact ((γ n).trace (Ray.endTime (around U z) γ n)) ∧
      IsPreconnected ((γ n).trace (Ray.endTime (around U z) γ n)) :=
    fun n => IGBlueprint.Lib.N26_3.move_trace (hg n).2 z
  have h0 : ∀ n, (0 : ℂ) ∈ points (W n) := fun n => (hE.1 n).1.1
  have hsub : ∀ n, (γ n).trace (Ray.endTime (around U z) γ n) ⊆ closure (points (W n)) := by
    intro n
    have hT : Ray.endTime (around U z) γ n = (γ n).exitTime (W n) := rfl
    rintro w (rfl | ⟨u, hu', rfl⟩)
    · exact subset_closure (h0 n)
    · rcases (Set.mem_Iic.1 hu').lt_or_eq with hlt | rfl
      · exact subset_closure ((hg n).1.2.1 u (hT ▸ hlt))
      · have hlim : Tendsto (γ n).η (𝓝[<] (Ray.endTime (around U z) γ n))
            (𝓝 ((γ n).η (Ray.endTime (around U z) γ n))) :=
          ((hg n).2.2.2.1 _ (Set.mem_Iic.2 le_rfl)).mono_left
            (nhdsWithin_mono _ Iio_subset_Iic_self)
        exact mem_closure_of_tendsto hlim
          (eventually_nhdsWithin_of_forall fun v hv => (hg n).1.2.1 v (hT ▸ hv))
  have hback : ∀ w, w ∈ points (around U z) → w + z ∈ points U := fun w hw => by
    rw [IGBlueprint.Lib.N30_2Around.points_around hu z] at hw
    exact hw
  have hcont : Continuous (fun w : ℂ => w + z) := by fun_prop
  refine ⟨fun n => ?_, ?_, fun L hL hLU => ?_⟩
  · rw [(hfin n).1]
    refine ⟨(hfin n).2.1.image hcont, ?_, (hfin n).2.2.image _ hcont.continuousOn,
      ⟨0, Set.mem_insert _ _, zero_add z⟩⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hback w ((hE.1 n).1.2.2.2 (hsub n hw))
  · obtain ⟨hmono, hstep⟩ := IGBlueprint.Lib.N27_1.mono_step_of_consistent hE hc
    refine monotone_nat_of_le_succ fun n => ?_
    show (Ray.geometry U z γ n).finiteTrace ⊆ (Ray.geometry U z γ (n+1)).finiteTrace
    rw [(hfin n).1, (hfin (n+1)).1]
    refine image_mono ?_
    have himg : (γ n).η '' Iic (Ray.endTime (around U z) γ n) =
        (γ (n+1)).η '' Iic (Ray.endTime (around U z) γ n) :=
      image_congr fun u hu' => (hstep n u hu').symm
    unfold PlaneRay.trace
    rw [himg]
    exact insert_subset_insert (image_mono (Iic_subset_Iic.2 (hmono n.le_succ)))
  · have hcont' : Continuous (fun w : ℂ => w - z) := by fun_prop
    have hL' : IsCompact ((fun w : ℂ => w - z) '' L) := hL.image hcont'
    have hmono : Monotone (fun n => points (W n)) :=
      monotone_nat_of_le_succ fun n => subset_closure.trans (hE.1 n).2.2
    have hcov : (fun w : ℂ => w - z) '' L ⊆ ⋃ n, points (W n) := by
      rw [hE.2, IGBlueprint.Lib.N30_2Around.points_around hu z]
      rintro _ ⟨w, hw, rfl⟩
      change w - z + z ∈ points U
      rw [sub_add_cancel]
      exact hLU hw
    obtain ⟨N, hN⟩ := hL'.elim_directed_cover (fun n => points (W n)) (fun n => (W n).isOpen)
      hcov hmono.directed_le
    filter_upwards [eventually_ge_atTop N] with n hn hKL
    rw [(hfin n).1] at hKL
    have hmem : (γ n).η (Ray.endTime (around U z) γ n) ∈
        (γ n).trace (Ray.endTime (around U z) γ n) :=
      Set.mem_insert_of_mem _ ⟨_, Set.mem_Iic.2 le_rfl, rfl⟩
    have h1 := hKL ⟨_, hmem, rfl⟩
    have h2 : (γ n).η (Ray.endTime (around U z) γ n) ∈ (fun w : ℂ => w - z) '' L :=
      ⟨_, h1, add_sub_cancel_right _ _⟩
    exact (hg n).1.1 (hmono hn (hN h2))

/-- On the event of divergent capacity the indices are one measurable function of the trace. -/
theorem reader_meas {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background} {k θ : ℝ} {z : ℂ}
    {h : Ω → Fld b.U} {γ : Ω → Ray} (hk : flowing k) (hf : b.fits (.flow k 0 0)) (hu : b.U ≠ ⊤)
    (hs : RaySample b (.flow k 0 0) P z θ h γ) :
    ∃ g : OpenPath → ℕ → ℤ, Measurable g ∧
      ∀ᵐ x ∂P, divergent b.U (Ray.geometry b.U z (γ x)) →
        Ray.indices (around b.U z) (γ x) = g (Ray.geometry b.U z (γ x)) := by
  set V := around b.U z with hVdef
  obtain ⟨hV, hE, hJ, hgood⟩ := IGBlueprint.Lib.N26_3.proper_sample hk hf hu hs
  have hp : (Seed.flow k 0 0).good := IGBlueprint.Lib.N26_1.flow_seed_good hk
  have hUniq : IGBlueprint.Lib.N26_1.ExitUniquePremise (Seed.flow k 0 0) (around b.U z)
      (fun w => b.m (w + z) + θ * (Seed.flow k 0 0).σ) :=
    fun W hW => ((n22_1 _ _ _ hp hV).1 W hW).1
  have hr := IGBlueprint.Lib.N26_1.recovers_indices_of_exitUnique hk hV hUniq hE hJ
  obtain ⟨-, g, hgm, he⟩ := hr
  have hJe := ae_imp_of_ae_restrict he
  refine ⟨fun Y => g (IGBlueprint.Lib.N26_3.shiftCode (-z) Y),
    hgm.comp (IGBlueprint.Lib.N26_3.shift_code (-z)).1, ?_⟩
  have hs2 := hs.2.2
  dsimp only at hs2
  rw [if_neg hu] at hs2
  have hJ2 := hJe
  rw [← hs2.2] at hJ2
  filter_upwards [ae_of_ae_map hs2.1 hJ2, hgood] with x hx hg hd
  have hdV : divergent V (Ray.code V (γ x)) := by
    have e : (fun n => capacity b.U (Ray.geometry b.U z (γ x) n).finiteTrace) =
        fun n => capacity V (Ray.code V (γ x) n).finiteTrace := by
      funext n
      have h1 : (Ray.geometry b.U z (γ x) n).finiteTrace =
          (fun w => w + z) '' (γ x n).trace (Ray.endTime V (γ x) n) :=
        (IGBlueprint.Lib.N26_3.move_trace (hg n).2 z).1
      have h2 : (Ray.code V (γ x) n).finiteTrace = (γ x n).trace (Ray.endTime V (γ x) n) :=
        IGBlueprint.Lib.N26_1.prefixTo_finiteTrace_eq (hg n).2
      rw [h1, h2]
      exact IGBlueprint.Lib.N26_3.move_capacity hu z _
    unfold divergent at hd ⊢
    rwa [e] at hd
  show Ray.indices V (γ x) =
    g (IGBlueprint.Lib.N26_3.shiftCode (-z) (IGBlueprint.Lib.N26_3.shiftCode z (Ray.code V (γ x))))
  rw [(IGBlueprint.Lib.N26_3.shift_code z).2]
  exact (hx hdV).symm

/-! ## Measurability on records -/

/-- The index as a function of the value of the driving angle. -/
def turnR (u : ℝ) : ℤ := (⟨fun _ => u, fun _ => 0, fun _ => 0⟩ : PlaneRay).index 0

theorem index_turnR (e : PlaneRay) (t : ℝ) : e.index t = turnR (e.U t) := rfl

theorem measurable_turnR : Measurable turnR := by
  have h : Measurable fun u : ℝ => (⟨fun _ => u, fun _ => 0, fun _ => 0⟩ : PlaneRay) := by
    refine measurable_comap_iff.2 ?_
    show Measurable fun u : ℝ => ((fun _ : ℝ => u), (fun _ : ℝ => (0 : ℝ)), (fun _ : ℝ => (0 : ℂ)),
      decide (Continuous (fun _ : ℝ => u) ∧ Continuous (fun _ : ℝ => (0 : ℂ))),
      decide (Continuous (fun _ : ℝ => (0 : ℝ))))
    simp only [continuous_const, and_self, decide_true]
    exact (measurable_pi_iff.2 fun _ => measurable_id).prodMk measurable_const
  exact (IGBlueprint.Lib.N27_5.measurable_planeIndex 0).comp h

theorem measurable_optionElim {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {g : α → β}
    (hg : Measurable g) (c : β) : @Measurable (Option α) β optionSigma _ fun o => o.elim c g := by
  intro B hB
  have e : (fun o : Option α => o.elim c g) ⁻¹' B = {o | o = none ∧ c ∈ B} ∪ some '' (g ⁻¹' B) := by
    ext o
    cases o with
    | none => simp
    | some a => simp
  rw [e]
  refine MeasurableSet.union ?_ (MeasurableSpace.measurableSet_generateFrom
    (mem_insert_of_mem _ ⟨_, hg hB, rfl⟩))
  by_cases hc : c ∈ B
  · have e1 : {o : Option α | o = none ∧ c ∈ B} = {none} := by
      ext o
      simp [hc]
    rw [e1]
    exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  · have e1 : {o : Option α | o = none ∧ c ∈ B} = ∅ := by
      ext o
      simp [hc]
    rw [e1]
    exact @MeasurableSet.empty _ optionSigma

theorem measurableSet_full : MeasurableSet {c : RayCut | c = .full} := by
  have h : @MeasurableSet (Option (Option ℝ)) optionSigma {some none} := by
    refine MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨{none}, ?_, by simp⟩)
    exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  have e : {c : RayCut | c = .full} = RayCut.encode ⁻¹' {some none} := by
    ext c
    cases c <;> simp [RayCut.encode]
  rw [e]
  exact (comap_measurable RayCut.encode) h

theorem measurableSet_seed : MeasurableSet {c : RayCut | c = .seed} := by
  have h : @MeasurableSet (Option (Option ℝ)) optionSigma {none} :=
    MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  have e : {c : RayCut | c = .seed} = RayCut.encode ⁻¹' {none} := by
    ext c
    cases c <;> simp [RayCut.encode]
  rw [e]
  exact (comap_measurable RayCut.encode) h

/-- The time at which the index of a stopped ray is read: before the stop, and before time zero. -/
def readTime (c : RayCut) : ℝ := (RayCut.encode c).elim 0 fun o => o.elim 0 fun s => min s 0

theorem measurable_readTime : Measurable readTime :=
  (measurable_optionElim (measurable_optionElim (measurable_id.min measurable_const) (0 : ℝ)) 0).comp
    (comap_measurable RayCut.encode)

theorem foldr_pick {α β : Type} (p : α → Prop) [DecidablePred p] (f : α → β) (a c : β) :
    ∀ l : List α, (∀ j ∈ l, p j → f j = a) → (∃ j ∈ l, p j) →
      l.foldr (fun j acc => if p j then f j else acc) c = a
  | [], _, hex => by simp at hex
  | j :: l, h, hex => by
    rw [List.foldr_cons]
    by_cases hj : p j
    · rw [if_pos hj]
      exact h j (List.mem_cons_self ..) hj
    · rw [if_neg hj]
      refine foldr_pick p f a c l (fun i hi => h i (List.mem_cons_of_mem _ hi)) ?_
      obtain ⟨i, hi, hpi⟩ := hex
      rcases List.mem_cons.1 hi with rfl | hi
      · exact absurd hpi hj
      · exact ⟨i, hi, hpi⟩

/-! ## The integers are a function of the paths -/

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- What `legal` says about each ordinary line. -/
theorem line_data (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (ho : d.ordinary) :
    flowing d.p.q ∧ d.b.fits (.flow d.p.q 0 0) ∧
      ∀ i, RaySample d.b (.flow d.p.q 0 0) P (d.z i) (d.θ i) r.h (fun x => r.γ x i) := by
  obtain ⟨⟨hgood, hq4, -, hfit, -, -, hs, -⟩, -⟩ := hr
  obtain ⟨k, hk⟩ : ∃ k, k = d.p.q := ⟨_, rfl⟩
  have hp : d.p = Seed.flow k 0 0 := hk ▸ ho
  rw [← hk]
  rw [hp] at hfit
  refine ⟨⟨hk ▸ hgood.1, hk ▸ hq4⟩, hfit, fun i => ?_⟩
  have := hs i
  rwa [hp] at this

/-- If every line has divergent capacity, the integers are a function of the record of the paths. -/
theorem recovers_J (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : d.b.U ≠ ⊤) (ho : d.ordinary)
    (ha : r.allLabels P)
    (hdiv : ∀ i, ∀ᵐ x ∂P, divergent d.b.U (Ray.geometry d.b.U (d.z i) (r.γ x i)))
    (hZ : AEMeasurable r.Z (P.restrict r.positive)) : Recovers (P.restrict r.positive) r.Z r.J := by
  refine ⟨hZ, ?_⟩
  by_cases hn : IsEmpty (Fin n)
  · exact ⟨fun _ _ => 0, measurable_const,
      ae_of_all _ fun x => funext fun j => (hn.false (r.s x j).label).elim⟩
  obtain ⟨i0⟩ := not_isEmpty_iff.1 hn
  obtain ⟨hk, hf, hs⟩ := line_data P r hr ho
  choose g hgm hg using fun i => reader_meas hk hf hU (hs i)
  have hfacts := fun i => (ray_facts hk hf hU (hs i)).2
  -- the entries of a record
  let ent : Fin m → Reports n → Fin n × RayCut × Bool × Ray := fun j y =>
    (y[(j : ℕ)]?).elim (i0, .seed, false, default) id
  let full : Fin n → Reports n → Ray := fun i y =>
    (List.finRange m).foldr
      (fun j acc => if (ent j y).1 = i ∧ (ent j y).2.1 = RayCut.full then (ent j y).2.2.2 else acc) default
  let Φ : Fin n → Ray → OpenPath := fun i w l =>
    (exitCurve (exhauster (around d.b.U (d.z i)) l) (w l)).map (translate (d.z i))
  let H : Fin m → Fin n → Reports n → ℤ := fun j i y =>
    g i (Φ i (full i y)) 0 + (planeContinuous (full i y 0)).index (readTime (ent j y).2.1) -
      ((ent j y).2.2.2 0).index 0
  let F : Reports n → Charges m := fun y j => if (ent j y).2.1 = RayCut.seed then 0 else H j (ent j y).1 y
  have hget : ∀ j : ℕ, @Measurable (Reports n) (Option (Fin n × RayCut × Bool × Ray)) _ optionSigma
      fun y => y[j]? := fun j => (measurable_pi_apply j).comp (comap_measurable _)
  have hent : ∀ j, Measurable (ent j) := fun j =>
    (measurable_optionElim measurable_id _).comp (hget j)
  have hcut : ∀ j, Measurable fun y => (ent j y).2.1 := fun j => (hent j).snd.fst
  have hray : ∀ j, Measurable fun y => (ent j y).2.2.2 := fun j => (hent j).snd.snd.snd
  have hfull : ∀ i, Measurable (full i) := by
    intro i
    suffices h : ∀ l : List (Fin m), Measurable fun y => l.foldr
        (fun j acc => if (ent j y).1 = i ∧ (ent j y).2.1 = RayCut.full then (ent j y).2.2.2 else acc)
        (default : Ray) from h _
    intro l
    induction l with
    | nil => exact measurable_const
    | cons j l ih =>
      simp only [List.foldr_cons]
      exact Measurable.ite (((hent j).fst (measurableSet_singleton i)).inter (hcut j measurableSet_full))
        (hray j) ih
  have hΦ : ∀ i, Measurable (Φ i) := fun i => measurable_pi_iff.2 fun l =>
    (IGBlueprint.Lib.N26_3Fin.measurable_mapCurve (IGBlueprint.Lib.N30_2Trace.continuous_translate (d.z i))).comp
      ((measurable_exitCurve _).comp (measurable_pi_apply l))
  have hH : ∀ j i, Measurable (H j i) := by
    intro j i
    have h1 : Measurable fun y => g i (Φ i (full i y)) 0 :=
      (measurable_pi_apply 0).comp ((hgm i).comp ((hΦ i).comp (hfull i)))
    have hR : Measurable fun y => planeContinuous (full i y 0) :=
      measurable_planeContinuous.comp ((measurable_pi_apply 0).comp (hfull i))
    have h2 : Measurable fun y => (planeContinuous (full i y 0)).index (readTime (ent j y).2.1) := by
      simp only [index_turnR]
      exact measurable_turnR.comp (measurable_planeEval hR (fun _ => planeContinuous_cont _)
        (measurable_readTime.comp (hcut j))).1
    have h3 : Measurable fun y => ((ent j y).2.2.2 0).index 0 :=
      (IGBlueprint.Lib.N27_5.measurable_planeIndex 0).comp ((measurable_pi_apply 0).comp (hray j))
    exact (h1.add h2).sub h3
  have hF : Measurable F := by
    refine measurable_pi_iff.2 fun j => ?_
    refine Measurable.ite (hcut j measurableSet_seed) measurable_const ?_
    have h : Measurable fun p : Fin n × Reports n => H j p.1 p.2 :=
      measurable_from_prod_countable_right fun i => hH j i
    exact h.comp ((hent j).fst.prodMk measurable_id)
  refine ⟨F, hF, ae_restrict_of_ae ?_⟩
  filter_upwards [ha, ae_all_iff.2 hdiv, ae_all_iff.2 hg, ae_all_iff.2 hfacts] with x hax hdx hgx hfx
  -- the entries of the record of this sample
  have hentx : ∀ j : Fin m, ent j (r.Z x) = ((r.s x j).label, (r.s x j).atCut, false,
      if (r.s x j).atCut = RayCut.seed then default
      else Ray.addIndex ((r.s x j).atCut.sample (r.γ x (r.s x j).label))
        (-((r.s x j).index d.b.U d.z (r.γ x)))) := by
    intro j
    have h : (r.Z x)[(j : ℕ)]? = some ((r.s x j).label, (r.s x j).atCut, false,
        if (r.s x j).atCut = RayCut.seed then default
        else Ray.addIndex ((r.s x j).atCut.sample (r.γ x (r.s x j).label))
          (-((r.s x j).index d.b.U d.z (r.γ x)))) := by
      simp [SurveyRun.Z, SurveyRun.record, Schedule.record, Request.report, Request.shows]
    show ((r.Z x)[(j : ℕ)]?).elim _ id = _
    rw [h]
    rfl
  -- the full entry of each line
  have hfullx : ∀ i, full i (r.Z x) =
      Ray.addIndex (r.γ x i) (-(Ray.indices (around d.b.U (d.z i)) (r.γ x i) 0)) := by
    intro i
    refine foldr_pick (fun j => (ent j (r.Z x)).1 = i ∧ (ent j (r.Z x)).2.1 = RayCut.full)
      (fun j => (ent j (r.Z x)).2.2.2) _ _ _ (fun j _ hj => ?_) ?_
    · rw [hentx j] at hj ⊢
      obtain ⟨hl, hc⟩ := hj
      change (r.s x j).label = i at hl
      change (r.s x j).atCut = RayCut.full at hc
      show (if (r.s x j).atCut = RayCut.seed then default
        else Ray.addIndex ((r.s x j).atCut.sample (r.γ x (r.s x j).label))
          (-((r.s x j).index d.b.U d.z (r.γ x)))) = _
      rw [if_neg (by rw [hc]; simp)]
      unfold Request.index
      rw [hc, hl]
      rfl
    · obtain ⟨j, hl, hc⟩ := hax i
      refine ⟨j, List.mem_finRange j, ?_⟩
      rw [hentx j]
      exact ⟨hl, hc⟩
  funext j
  have hJ : r.J x j = if (r.s x j).atCut = RayCut.seed then 0
      else (r.s x j).index d.b.U d.z (r.γ x) := by
    have horigin : r.origin x = 0 := by
      unfold SurveyRun.origin Request.origin
      rw [if_neg hU]
    unfold SurveyRun.J SurveyRun.active
    rw [horigin, sub_zero]
    by_cases hc : (r.s x j).atCut = RayCut.seed <;> simp [hc]
  show (if (ent j (r.Z x)).2.1 = RayCut.seed then 0 else H j (ent j (r.Z x)).1 (r.Z x)) = r.J x j
  rw [hJ, hentx j]
  dsimp only
  by_cases hc : (r.s x j).atCut = RayCut.seed
  · rw [if_pos hc, if_pos hc]
  rw [if_neg hc, if_neg hc]
  set i := (r.s x j).label with hi
  obtain ⟨hpc, hgeo, -⟩ := hfx i
  set K := Ray.indices (around d.b.U (d.z i)) (r.γ x i) 0 with hK
  -- the trace of the line, and the integer of the full line
  have hΦx : Φ i (full i (r.Z x)) = Ray.geometry d.b.U (d.z i) (r.γ x i) := by
    funext l
    have hst : (r.γ x i l).addIndex (-K) ∈ Starts := by
      have hc' : (r.γ x i l).addIndex (-K) ∈ planeCont := by
        refine ⟨⟨?_, (hpc l).1.2⟩, (hpc l).2⟩
        exact (hpc l).1.1.add continuous_const
      exact starts_of (IGBlueprint.Lib.N22_1.good_of_planeCont hc') (hgeo l).2.1
    have e1 : full i (r.Z x) l = (r.γ x i l).addIndex (-K) := by rw [hfullx i]; rfl
    show (exitCurve _ (full i (r.Z x) l)).map (translate (d.z i)) = _
    rw [e1, exitCurve_eq _ hst]
    rfl
  have hKx : g i (Φ i (full i (r.Z x))) 0 = K := by
    rw [hΦx, hK, hgx i (hdx i)]
  have h0 : planeContinuous (full i (r.Z x) 0) = (r.γ x i 0).addIndex (-K) := by
    have e1 : full i (r.Z x) 0 = (r.γ x i 0).addIndex (-K) := by rw [hfullx i]; rfl
    rw [e1]
    refine if_pos ⟨⟨?_, (hpc 0).1.2⟩, (hpc 0).2⟩
    exact (hpc 0).1.1.add continuous_const
  have hv : ((Ray.addIndex ((r.s x j).atCut.sample (r.γ x i))
      (-((r.s x j).index d.b.U d.z (r.γ x))) 0)).index 0 =
      (r.γ x i 0).index (readTime (r.s x j).atCut) + -((r.s x j).index d.b.U d.z (r.γ x)) := by
    generalize (r.s x j).index d.b.U d.z (r.γ x) = J
    revert hc
    cases (r.s x j).atCut with
    | seed => exact fun h => absurd rfl h
    | cut s => exact fun _ => IGBlueprint.Lib.N26_1Fin.index_addIndex ((r.γ x i 0).absolute s) (-J) 0
    | full => exact fun _ => IGBlueprint.Lib.N26_1Fin.index_addIndex (r.γ x i 0) (-J) 0
  show g i (Φ i (full i (r.Z x))) 0 +
      (planeContinuous (full i (r.Z x) 0)).index (readTime (ent j (r.Z x)).2.1) - _ = _
  have hcutx : (ent j (r.Z x)).2.1 = (r.s x j).atCut := by rw [hentx j]
  have hrayx : (ent j (r.Z x)).2.2.2 = Ray.addIndex ((r.s x j).atCut.sample (r.γ x i))
      (-((r.s x j).index d.b.U d.z (r.γ x))) := by
    rw [hentx j]
    exact if_neg hc
  rw [hcutx, hKx, h0, hrayx, hv, IGBlueprint.Lib.N26_1Fin.index_addIndex]
  ring

/-- The conclusion of the three theorems, when every line has divergent capacity. -/
theorem paths_of (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : d.b.U ≠ ⊤) (ho : d.ordinary)
    (ha : r.allLabels P)
    (hdiv : ∀ i, ∀ᵐ x ∂P, divergent d.b.U (Ray.geometry d.b.U (d.z i) (r.γ x i))) :
    Recovers (P.restrict r.positive) r.Z r.J ∧
    ∃ M, r.marked P M ∧ r.prescriptions P M ∧ Recovers (P.restrict r.positive) r.Z M ∧
      GreenGiven (P.restrict r.positive) (readSigma (P.restrict r.positive) r.Z) r.field M
        (fun x => points (r.complement x)) ∧
      ∀ᵐ x ∂P.restrict r.positive, ∀ χ : ℂ → ℝ, smooth χ → HasCompactSupport χ →
        Disjoint (tsupport χ) (closure (Schedule.union d.b.U d.z (r.γ x) (r.s x))) →
        dirichletMember (r.complement x) (fun z => χ z * (hvalue (M x) z - d.b.m z)) := by
  have hprob : IsProbabilityMeasure P := hr.1.2.2.2.2.1
  obtain ⟨M, hM, hp, hmix, hout⟩ := IGBlueprint.PrintedIV.complete_lines_outer P r hr hU
  obtain ⟨K, N, hK, hN, hMN, hchar⟩ := hmix
  have hJ := recovers_J P r hr hU ho ha hdiv hK.1
  obtain ⟨hZ, f, hf, hfJ⟩ := id hJ
  have hMf : ∀ᵐ x ∂P.restrict r.positive, N (r.Z x, f (r.Z x)) = M x := by
    filter_upwards [hMN, hfJ] with x h1 h2
    rw [h1, h2]
  have hg' : Measurable fun z => N (z, f z) := hN.comp (measurable_id.prodMk hf)
  have hrec : Recovers (P.restrict r.positive) r.Z M := ⟨hZ, _, hg', hMf⟩
  refine ⟨hJ, M, hM, hp, hrec, ⟨?_, ?_, ?_⟩, hout⟩
  · exact (hg'.comp_aemeasurable hZ).congr hMf
  · intro B hB
    refine ⟨(fun x => N (hZ.mk r.Z x, f (hZ.mk r.Z x))) ⁻¹' B, ?_, ?_⟩
    · refine MeasurableSpace.measurableSet_generateFrom ⟨(hg'.comp hZ.measurable_mk) hB,
        r.Z ⁻¹' ((fun z => N (z, f z)) ⁻¹' B), ⟨_, hg' hB, rfl⟩, ?_⟩
      filter_upwards [hZ.ae_eq_mk] with x hx
      change N (hZ.mk r.Z x, f (hZ.mk r.Z x)) ∈ B ↔ N (r.Z x, f (r.Z x)) ∈ B
      rw [← hx]
    · filter_upwards [hZ.ae_eq_mk, hMf] with x hx h1
      change M x ∈ B ↔ N (hZ.mk r.Z x, f (hZ.mk r.Z x)) ∈ B
      rw [← hx, h1]
  · intro φ
    filter_upwards [hchar φ, IGBlueprint.Lib.PrintedP7Paths.atoms_of_recovers hK hJ, hMN] with x h1 h2 h3
    rw [h1, tsum_eq_single (r.J x)]
    · have h1' : K (r.Z x) {r.J x} = 1 := by simp [h2]
      rw [h1', ENNReal.toReal_one, Complex.ofReal_one, one_mul, ← h3]
    · intro a haJ
      have h0' : K (r.Z x) {a} = 0 := by simp [h2, haJ]
      rw [h0', ENNReal.toReal_zero, Complex.ofReal_zero, zero_mul]

end IGBlueprint.Lib.PrintedP7Proper

namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.Lib.PrintedP7Proper

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- In a legal run of ordinary lines with kappa = 2 in a proper window, each line is an `ordinarySample`. -/
theorem run_lines_ordinarySample (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : d.b.U ≠ ⊤)
    (ho : d.ordinary) (hκ : d.p.q = 2) :
    properMean d.b.U d.b.m ∧
    ∀ i, ordinarySample P (.proper d.b.U d.b.m) 2 (d.z i) (d.θ i) r.h (fun x => r.γ x i) := by
  obtain ⟨⟨-, -, -, hF⟩, -⟩ := hr
  have hp : d.p = Seed.flow 2 0 0 := by rw [← hκ]; exact ho
  obtain ⟨⟨hv, hc, ht⟩, -, hlaw, hs, -⟩ := hF
  have hv' := hv
  rcases hv with ⟨hG, -, hH, hg⟩ | ⟨h, -⟩
  swap
  · exact absurd h hU
  have key : ∀ b : Background, b.gauge = .absolute → ∀ (z : ℂ) (θ : ℝ) (h : Ω → Fld b.U) (a : Ω → Ray),
      ordinarySample P b 2 z θ h a → ordinarySample P (.proper b.U b.m) 2 z θ h a := by
    rintro ⟨U, m, g⟩ rfl z θ h a ha
    exact ha
  refine ⟨⟨hG, hU, hc, hH⟩, fun i => key d.b hg _ _ _ _ ?_⟩
  refine ⟨hp ▸ ⟨hv', hc, ht⟩, hlaw, hp ▸ hs i⟩

/-- **(b)** No punctures, and either a thick component at infinity or divergence for the sets which reach far. -/
theorem complete_lines_paths_open (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : d.b.U ≠ ⊤)
    (hP : thickInPlane d.b.U) (hI : p6cThickAtInfinity d.b.U ∨ notThinAtInfinity d.b.U)
    (ho : d.ordinary) (_hg : r.geometric P) (ha : r.allLabels P) :
    Recovers (P.restrict r.positive) r.Z r.J ∧
    ∃ M, r.marked P M ∧ r.prescriptions P M ∧ Recovers (P.restrict r.positive) r.Z M ∧
      GreenGiven (P.restrict r.positive) (readSigma (P.restrict r.positive) r.Z) r.field M
        (fun x => points (r.complement x)) ∧
      ∀ᵐ x ∂P.restrict r.positive, ∀ χ : ℂ → ℝ, smooth χ → HasCompactSupport χ →
        Disjoint (tsupport χ) (closure (Schedule.union d.b.U d.z (r.γ x) (r.s x))) →
        dirichletMember (r.complement x) (fun z => χ z * (hvalue (M x) z - d.b.m z)) := by
  refine paths_of P r hr hU ho ha fun i => ?_
  obtain ⟨hk, hf, hs⟩ := line_data P r hr ho
  obtain ⟨hE, hfacts⟩ := ray_facts hk hf hU (hs i)
  filter_upwards [hfacts] with x hx
  obtain ⟨hK, hmono, hex⟩ := trace_facts hU hE hx.2.2 hx.2.1
  exact capacity_of_no_punctures hP hI (hs i).1 hK hmono hex

/-- **(a)** Thick boundary: the integers are a function of the paths, and given the paths the field is one Gaussian
free field whose mean takes the flow line values at both banks. This contains every simply connected proper window. -/
theorem complete_lines_paths_thick (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : thickBoundary d.b.U)
    (ho : d.ordinary) (hg : r.geometric P) (ha : r.allLabels P) :
    Recovers (P.restrict r.positive) r.Z r.J ∧
    ∃ M, r.marked P M ∧ r.prescriptions P M ∧ Recovers (P.restrict r.positive) r.Z M ∧
      GreenGiven (P.restrict r.positive) (readSigma (P.restrict r.positive) r.Z) r.field M
        (fun x => points (r.complement x)) ∧
      ∀ᵐ x ∂P.restrict r.positive, ∀ χ : ℂ → ℝ, smooth χ → HasCompactSupport χ →
        Disjoint (tsupport χ) (closure (Schedule.union d.b.U d.z (r.γ x) (r.s x))) →
        dirichletMember (r.complement x) (fun z => χ z * (hvalue (M x) z - d.b.m z)) := by
  have hne : d.b.U ≠ ⊤ := by
    intro h
    have hpole : ∀ A, IsComp (onSphere d.b.U)ᶜ A → A.Nontrivial := hU
    have e : (onSphere d.b.U)ᶜ = {pole} := by
      rw [h]
      ext w
      induction w using OnePoint.rec with
      | infty => simp [onSphere, points, pole, pt]
      | coe v => simp [onSphere, points, pole, pt]
    have h1 := hpole {pole} ⟨pole, by rw [e]; rfl, by
      rw [e]
      exact (isPreconnected_singleton.connectedComponentIn (mem_singleton _)).symm⟩
    exact not_nontrivial_singleton h1
  refine complete_lines_paths_open P r hr hne ?_ (Or.inl fun A hA _ => hU A hA) ho hg ha
  intro v hv
  have h : pt v ∈ (onSphere d.b.U)ᶜ := by
    rintro ⟨w, hw, e⟩
    exact hv (OnePoint.coe_injective e ▸ hw)
  exact hU _ ⟨pt v, h, rfl⟩

/-- **(c)** Punctures allowed, kappa = 2, mean bounded at the punctures. -/
theorem complete_lines_paths_punctures (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : d.b.U ≠ ⊤)
    (hκ : d.p.q = 2) (hM : boundedAtPunctures d.b.U d.b.m)
    (hI : p6cThickAtInfinity d.b.U ∨ notThinAtInfinity d.b.U)
    (ho : d.ordinary) (_hg : r.geometric P) (ha : r.allLabels P) :
    Recovers (P.restrict r.positive) r.Z r.J ∧
    ∃ M, r.marked P M ∧ r.prescriptions P M ∧ Recovers (P.restrict r.positive) r.Z M ∧
      GreenGiven (P.restrict r.positive) (readSigma (P.restrict r.positive) r.Z) r.field M
        (fun x => points (r.complement x)) ∧
      ∀ᵐ x ∂P.restrict r.positive, ∀ χ : ℂ → ℝ, smooth χ → HasCompactSupport χ →
        Disjoint (tsupport χ) (closure (Schedule.union d.b.U d.z (r.γ x) (r.s x))) →
        dirichletMember (r.complement x) (fun z => χ z * (hvalue (M x) z - d.b.m z)) := by
  refine paths_of P r hr hU ho ha fun i => ?_
  obtain ⟨hu, hos⟩ := run_lines_ordinarySample P r hr hU ho hκ
  have h1 := IGBlueprint.Lib.P6c.lines P d.b.U d.b.m (d.θ i) r.h hu hM (d.z i) _ (hos i)
  rcases hI with hi | ht
  · filter_upwards [h1] with x hx
    rcases hx with h | ⟨-, h⟩
    · exact h
    · exact absurd (hi {pole} h (mem_singleton _)) not_nontrivial_singleton
  · have h2 := IGBlueprint.Lib.P6c.notThin_lines_of IGBlueprint.PrintedIV.Crossing.crossing
      P d.b.U d.b.m (d.θ i) r.h hu ht (d.z i) _ (hos i)
    filter_upwards [h1, h2] with x hx hx2
    rcases hx with h | ⟨h, -⟩
    · exact h
    · exact hx2 h

open IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Fin
  IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_4Fin

/-- **The hypotheses of (a), (b) and (c) hold together**: one ordinary line with kappa = 2 in the disk, zero mean,
followed to the end. -/
theorem complete_lines_paths_proper_member :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (d : Survey 1) (P : Measure Ω) (r : SurveyRun d 1 Ω),
      d.b.U ≠ ⊤ ∧ thickBoundary d.b.U ∧ thickInPlane d.b.U ∧ p6cThickAtInfinity d.b.U ∧
      boundedAtPunctures d.b.U d.b.m ∧ d.p.q = 2 ∧ d.ordinary ∧ r.legal P ∧ r.geometric P ∧ r.allLabels P ∧
      ∀ᵐ x ∂P, x ∈ r.positive := by
  have hU : properData dWin (fun _ => (0 : ℝ)) := IGBlueprint.Lib.N35_1.properData_disk 0
  set p := Seed.flow 2 0 0 with hpd
  have hp : p.good := ⟨by show (0 : ℝ) < 2; norm_num, by show (-2 : ℝ) < 2 - 2 + fullTurn * 0 / lam 2; norm_num⟩
  have hq : p.q < 4 := by show (2 : ℝ) < 4; norm_num
  have hs := IGBlueprint.Lib.N27_6Fin.samples_one hp hq hU
  have hl := IGBlueprint.Lib.N27_6Fin.legal_one hp hq hU
  have hth : thickBoundary dWin := IGBlueprint.Lib.N35_1.thick_dWin351
  have hgeo : (IGBlueprint.Lib.N27_6Fin.one p dWin fun _ => 0).geometric
      (maximal p dWin fun _ => 0) := by
    refine ⟨aemeasurable_const, fun j => ?_⟩
    fin_cases j
    have hrec : AEMeasurable (snocRun (N30_4FinCur.run0 (d := IGBlueprint.Lib.N27_6Fin.sv1 p dWin fun _ => 0)
        Prod.snd fun x _ => x.1) (fun _ => (0 : Fin 1)) fun _ => .full).Z (maximal p dWin fun _ => 0) := by
      refine N30_4FinJoi.aem_rec (r := N30_4FinCur.run0 Prod.snd fun x _ => x.1) hs ?_ aemeasurable_const
        aemeasurable_const
      exact aemeasurable_const' (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl)
    refine ⟨ae_of_all _ fun _ => trivial,
      ⟨aemeasurable_const, fun _ => (0, false), measurable_const, ae_of_all _ fun x => ?_⟩,
      ⟨hrec, fun _ => true, measurable_const, ae_of_all _ fun x => rfl⟩,
      fun t => IGBlueprint.Lib.N37_2Fin.known_live_geo hs 0 t⟩
    show ((0 : Fin 1), false) = (0, decide (RayCut.full = .seed))
    simp
  refine ⟨_, inferInstance, IGBlueprint.Lib.N27_6Fin.sv1 p dWin fun _ => 0, _,
    IGBlueprint.Lib.N27_6Fin.one p dWin fun _ => 0, hU.2.2.2.1, hth, ?_, ?_, ?_, rfl, rfl, hl, hgeo, ?_, ?_⟩
  · intro v hv
    have h : pt v ∈ (onSphere dWin)ᶜ := by
      rintro ⟨w, hw, e⟩
      exact hv (OnePoint.coe_injective e ▸ hw)
    exact hth _ ⟨pt v, h, rfl⟩
  · exact fun A hA _ => hth A hA
  · exact fun _ _ => ⟨1, 0, one_pos, fun _ _ _ => by simp [IGBlueprint.Lib.N27_6Fin.sv1, Background.proper]⟩
  · exact ae_of_all _ fun _ i => ⟨0, Subsingleton.elim _ _, rfl⟩
  · exact ae_of_all _ fun _ => ⟨0, fun h => RayCut.noConfusion h⟩

end IGBlueprint.PrintedIV

