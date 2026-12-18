import IGBlueprint.Lib.N30_2Meas
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N17_2Window

/-!
# Node 30.2: the complement window from the geometric record (K3)

`Recovers P r.Z r.complement`. The complement is `win (U \ (U ∩ closure ⋃ seen))`, so only the
closure of the observed set matters, and it is read from countably many values:

* a cut entry stores the sample `v n = (γ n).absolute s` (up to the index), whose traces at
  rational times are, from the clock index `k` on, those of `γ k` on `(-∞, s]`; the set
  `E v = ⋃ N, ⋂ n ≥ N, range (q ↦ (v n).η q)` (`q` rational) is therefore a countable dense
  subset of the stopped trace, for continuous traces (`RegCut`);
* the finite trace of the front is `z + ({0} ∪ η_k '' Iic s)` (`front_finiteTrace`);
* `readWin` is measurable for `windowSigma`, because meeting an open set is a countable condition
  (`measurableSet_readMeets`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N30_2Cpl

open IGBlueprint IGBlueprint.Lib.N2_3 IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_2Meas

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-! ## Reading traces -/

lemma measurable_rayEta (q : ℝ) : Measurable fun a : PlaneRay => a.η q :=
  (measurable_pi_apply q).comp
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_obs)))

lemma measurable_rayEtaN (k : ℕ) (q : ℝ) : Measurable fun v : Ray => (v k).η q :=
  (measurable_rayEta q).comp (measurable_pi_apply k)

/-- The traces of all levels of a sample at rational times. -/
def E (v : Ray) : Set ℂ := ⋃ k : ℕ, range fun q : ℚ => (v k).η q

/-- The observed set read from one report entry (a cut entry is read as a cut). -/
def seenR (z : Fin n → ℂ) (e : Fin n × RayCut × Bool × Ray) : Set ℂ :=
  if e.2.1 = RayCut.seed then {z e.1} else (fun w => w + z e.1) '' insert 0 (E e.2.2.2)

/-- The observed set read from a report. -/
def readSet (z : Fin n → ℂ) (rep : Reports n) : Set ℂ := ⋃ e ∈ rep, seenR z e

/-- The complement window read from a report. -/
def readWin (U : Window) (z : Fin n → ℂ) (rep : Reports n) : Window :=
  win (points U \ (points U ∩ closure (readSet z rep)))

/-- Meeting a set, as a countable condition. -/
def Meets (z : Fin n → ℂ) (O : Set ℂ) (e : Fin n × RayCut × Bool × Ray) : Prop :=
  (e.2.1 = RayCut.seed ∧ z e.1 ∈ O) ∨
  (e.2.1 ≠ RayCut.seed ∧ (z e.1 ∈ O ∨ ∃ k : ℕ, ∃ q : ℚ, (e.2.2.2 k).η q + z e.1 ∈ O))

lemma meets_iff (z : Fin n → ℂ) (O : Set ℂ) (e : Fin n × RayCut × Bool × Ray) :
    (O ∩ seenR z e).Nonempty ↔ Meets z O e := by
  unfold seenR Meets
  by_cases hs : e.2.1 = RayCut.seed
  · simp only [hs, ite_true, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro h; exact ⟨_, h, rfl⟩
  · simp only [hs, ite_false, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    constructor
    · rintro ⟨_, hO, w, hw, rfl⟩
      rcases hw with rfl | hw
      · left; simpa using hO
      · right
        obtain ⟨k, q, hq⟩ := mem_iUnion.1 hw
        exact ⟨k, q, by rw [show (e.2.2.2 k).η q = _ from hq]; exact hO⟩
    · rintro (h | ⟨k, q, hO⟩)
      · exact ⟨_, h, 0, mem_insert _ _, by simp⟩
      · exact ⟨_, hO, (e.2.2.2 k).η q, mem_insert_of_mem _ (mem_iUnion.2 ⟨k, q, rfl⟩), rfl⟩

lemma measurableSet_meets (z : Fin n → ℂ) {O : Set ℂ} (hO : MeasurableSet O) :
    MeasurableSet {e : Fin n × RayCut × Bool × Ray | Meets z O e} := by
  have hz : Measurable fun e : Fin n × RayCut × Bool × Ray => z e.1 :=
    (measurable_from_top (f := z)).comp measurable_fst
  have hseed : MeasurableSet {e : Fin n × RayCut × Bool × Ray | e.2.1 = RayCut.seed} :=
    (measurable_fst.comp measurable_snd) measurableSet_seed
  have hv : ∀ (k : ℕ) (q : ℚ), Measurable fun e : Fin n × RayCut × Bool × Ray => (e.2.2.2 k).η q :=
    fun k q => (measurable_rayEtaN k q).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have pS : Measurable fun e : Fin n × RayCut × Bool × Ray => e.2.1 = RayCut.seed :=
    measurableSet_setOfPred.1 hseed
  have pO : Measurable fun e : Fin n × RayCut × Bool × Ray => z e.1 ∈ O :=
    measurableSet_setOfPred.1 (hz hO)
  refine measurableSet_setOfPred.2 ((pS.and pO).or (pS.not.and (pO.or ?_)))
  exact Measurable.exists fun k => Measurable.exists fun q =>
    measurableSet_setOfPred.1 (((hv k q).add hz) hO)

/-- **Meeting a measurable set is a measurable condition on reports.** -/
lemma measurableSet_readMeets (z : Fin n → ℂ) {O : Set ℂ} (hO : MeasurableSet O) :
    MeasurableSet {rep : Reports n | (O ∩ readSet z rep).Nonempty} := by
  have e : {rep : Reports n | (O ∩ readSet z rep).Nonempty} =
      ⋃ i : ℕ, (fun rep : Reports n => rep[i]?) ⁻¹' (some '' {e | Meets z O e}) := by
    ext rep
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, mem_image]
    constructor
    · rintro ⟨w, hwO, hw⟩
      obtain ⟨e, he, hwe⟩ := mem_iUnion₂.1 hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact ⟨i, _, (meets_iff z O _).1 ⟨w, hwO, hwe⟩, (List.getElem?_eq_getElem hi).symm⟩
    · rintro ⟨i, e, he, h⟩
      obtain ⟨w, hwO, hw⟩ := (meets_iff z O e).2 he
      exact ⟨w, hwO, mem_iUnion₂.2 ⟨e, List.mem_of_getElem? h.symm, hw⟩⟩
  rw [e]
  refine MeasurableSet.iUnion fun i => (measurable_getElem?' i) ?_
  exact MeasurableSpace.measurableSet_generateFrom
    (mem_insert_of_mem _ ⟨_, measurableSet_meets z hO, rfl⟩)

lemma points_readWin (U : Window) (z : Fin n → ℂ) (rep : Reports n) :
    points (readWin U z rep) = points U \ closure (readSet z rep) := by
  unfold readWin win points
  have : (U : Set ℂ) \ ((U : Set ℂ) ∩ closure (readSet z rep)) = (U : Set ℂ) \ closure (readSet z rep) := by
    ext w; simp only [Set.mem_sdiff, mem_inter_iff, not_and]; tauto
  rw [this]
  exact (U.isOpen.sdiff isClosed_closure).interior_eq

/-- **The read complement window is measurable.** -/
theorem measurable_readWin (U : Window) (z : Fin n → ℂ) : Measurable (readWin U z) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨U', hU', rfl⟩
  have e : readWin U z ⁻¹' {V : Window | (U' \ points V).Nonempty} =
      if (U' \ points U).Nonempty then univ else {rep | (U' ∩ readSet z rep).Nonempty} := by
    ext rep
    simp only [mem_preimage, mem_ofPred_eq, points_readWin]
    have hsplit : U' \ (points U \ closure (readSet z rep)) =
        (U' \ points U) ∪ (U' ∩ closure (readSet z rep)) := by
      ext w; simp only [Set.mem_sdiff, mem_union, mem_inter_iff, not_and, not_not]; tauto
    rw [hsplit, union_nonempty]
    have hc : (U' ∩ closure (readSet z rep)).Nonempty ↔ (U' ∩ readSet z rep).Nonempty := by
      rw [inter_comm, closure_inter_open_nonempty_iff hU', inter_comm]
    rw [hc]
    split_ifs with h
    · simp [h]
    · simp [h]
  rw [e]
  split_ifs
  · exact MeasurableSet.univ
  · exact measurableSet_readMeets z hU'.measurableSet

/-! ## The front of a ray -/

lemma translate_pt (z u : ℂ) : translate z (pt u) = pt (u + z) := rfl

/-- The level the clock uses at a time. -/
def clockLevel (W : Window) (g : Ray) (s : ℝ) : ℕ := sInf {n | s ≤ Ray.endTime W g n}

lemma prefix_continuousOn {w : ℝ → ℂ} (hw : Continuous w) (hb : Tendsto w atBot (𝓝 0)) (s : ℝ) :
    ContinuousOn (fun t : ℝ => if t ≤ 0 then pt 0 else pt (w (s + Real.log t))) unitInterval := by
  intro t ht
  rcases (ht.1 : (0 : ℝ) ≤ t).eq_or_lt with h0 | hpos
  · subst h0
    have hF : Tendsto (fun t => pt (w (s + Real.log t))) (𝓝[>] 0) (𝓝 (pt 0)) :=
      ((OnePoint.continuous_coe (X := ℂ)).tendsto 0).comp (hb.comp (tendsto_atBot_add_const_left _ s
        (Real.tendsto_log_nhdsNE_zero.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx))))
    have hW : ContinuousWithinAt (fun t : ℝ => if t ≤ 0 then pt 0 else pt (w (s + Real.log t)))
        (Ioi 0) 0 := by
      show Tendsto _ _ (𝓝 (if (0 : ℝ) ≤ 0 then pt 0 else _))
      simp only [le_refl, ↓reduceIte]
      exact hF.congr' (eventually_nhdsWithin_of_forall fun x hx => by
        simp only [show ¬ x ≤ 0 from not_le.2 hx, ↓reduceIte])
    refine (continuousWithinAt_insert_self.2 hW).mono fun x hx => ?_
    rcases (hx.1 : (0 : ℝ) ≤ x).eq_or_lt with h | h
    · exact h ▸ mem_insert _ _
    · exact mem_insert_of_mem _ h
  · have hE : (fun t => pt (w (s + Real.log t))) =ᶠ[𝓝 t]
        (fun t : ℝ => if t ≤ 0 then pt 0 else pt (w (s + Real.log t))) :=
      Filter.mem_of_superset (Ioi_mem_nhds hpos) fun x hx => by
        show pt (w (s + Real.log x)) = if x ≤ 0 then pt 0 else pt (w (s + Real.log x))
        simp only [show ¬ x ≤ 0 from not_le.2 hx, ↓reduceIte]
    exact (((OnePoint.continuous_coe (X := ℂ)).continuousAt).comp (hw.continuousAt.comp
      (continuousAt_const.add (Real.continuousAt_log hpos.ne')))).congr hE |>.continuousWithinAt

lemma prefix_image (a : PlaneRay) (s : ℝ) :
    (fun t : ℝ => if t ≤ 0 then pt 0 else pt ((a.absolute s).η (s + Real.log t))) '' unitInterval =
      pt '' insert 0 (a.η '' Iic s) := by
  ext y
  constructor
  · rintro ⟨t, -, rfl⟩
    by_cases h : t ≤ 0
    · simp only [h, ↓reduceIte]; exact ⟨0, mem_insert _ _, rfl⟩
    · simp only [h, ↓reduceIte]
      exact ⟨_, mem_insert_of_mem _ ⟨_, min_le_left s _, rfl⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    rcases hu with rfl | ⟨v, hv, rfl⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · have hv' : v ≤ s := hv
      refine ⟨Real.exp (v - s), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩
      simp only [not_le.2 (Real.exp_pos _), ↓reduceIte, Real.log_exp]
      show pt (a.η (min s (s + (v - s)))) = pt (a.η v)
      rw [show s + (v - s) = v by ring, min_eq_right hv']

/-- **The finite trace of a front.** -/
theorem front_finiteTrace {U : Window} {z : ℂ} {g : Ray} {s : ℝ}
    (hc : Continuous (g (clockLevel (around U z) g s)).η)
    (hb : Tendsto (g (clockLevel (around U z) g s)).η atBot (𝓝 0)) :
    (Ray.front U z g s).finiteTrace =
      (· + z) '' insert 0 ((g (clockLevel (around U z) g s)).η '' Iic s) := by
  set k := clockLevel (around U z) g s with hk
  have hfront : Ray.front U z g s = (((g k).absolute s).prefixTo s).map (translate z) := rfl
  have hcont : ContinuousOn (fun t : ℝ => if t ≤ 0 then pt 0 else
      pt (((g k).absolute s).η (s + Real.log t))) unitInterval := by
    refine prefix_continuousOn (w := (g k).η ∘ min s) (hc.comp (continuous_const.min continuous_id))
      (hb.congr' ?_) s
    exact (eventually_le_atBot s).mono fun u hu => by simp [Function.comp_apply, min_eq_right hu]
  rw [hfront]
  unfold Curve.finiteTrace
  rw [N30_2Trace.trace_map _ (N30_2Trace.continuous_translate z)]
  unfold PlaneRay.prefixTo
  rw [N30_2Trace.trace_ofFun hcont, prefix_image, image_image]
  ext y
  simp only [mem_preimage, mem_image, translate_pt]
  constructor
  · rintro ⟨u, hu, he⟩
    exact ⟨u, hu, OnePoint.coe_injective he⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩

/-! ## Nested levels -/

/-- Regular levels, nested on every cut: each level, read up to the cut, is the clock level
stopped earlier. -/
def Nest (W : Window) (g : Ray) : Prop :=
  (∀ k, Continuous (g k).η ∧ Tendsto (g k).η atBot (𝓝 0)) ∧
  ∀ s, Ray.live W g s → ∀ k, ∃ τ ≤ s, ∀ u, (g k).η (min s u) = (g (clockLevel W g s)).η (min τ u)

lemma closure_iUnion_eq {ι : Type} {A B : ι → Set ℂ} (h1 : ∀ i, A i ⊆ closure (B i))
    (h2 : ∀ i, B i ⊆ closure (A i)) : closure (⋃ i, A i) = closure (⋃ i, B i) := by
  refine le_antisymm (closure_minimal (iUnion_subset fun i => (h1 i).trans
    (closure_mono (subset_iUnion _ i))) isClosed_closure) (closure_minimal (iUnion_subset fun i =>
    (h2 i).trans (closure_mono (subset_iUnion _ i))) isClosed_closure)

/-- The stored sample of a live cut has the closure of the front. -/
lemma cut_closure {U : Window} {z : ℂ} {g : Ray} {s : ℝ} (hN : Nest (around U z) g)
    (hl : Ray.live (around U z) g s) (j : ℤ) :
    (· + z) '' insert 0 (E (Ray.addIndex (fun n => (g n).absolute s) j)) ⊆
        closure ((Ray.front U z g s).finiteTrace) ∧
      (Ray.front U z g s).finiteTrace ⊆
        closure ((· + z) '' insert 0 (E (Ray.addIndex (fun n => (g n).absolute s) j))) := by
  set k := clockLevel (around U z) g s with hk
  rw [front_finiteTrace (hN.1 k).1 (hN.1 k).2]
  set w := (g k).η with hw
  set v := Ray.addIndex (fun n => (g n).absolute s) j
  have hv : ∀ k' (q : ℚ), (v k').η q = (g k').η (min s q) := fun _ _ => rfl
  have h1 : E v ⊆ w '' Iic s := by
    intro y hy
    obtain ⟨k', q, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨τ, hτ, hτeq⟩ := hN.2 s hl k'
    exact ⟨min τ q, (min_le_left _ _).trans hτ, by show _ = (g k').η (min s q); rw [hτeq]⟩
  have h2 : w '' Iic s ⊆ closure (E v) := by
    have hc : Continuous fun u : ℝ => w (min s u) := (hN.1 k).1.comp (continuous_const.min continuous_id)
    have hsub : w '' Iic s ⊆ range fun u : ℝ => w (min s u) := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, by show w (min s u) = w u; rw [min_eq_right (show u ≤ s from hu)]⟩
    refine hsub.trans ?_
    have hr : range (fun u : ℝ => w (min s u)) ⊆ closure (range fun q : ℚ => w (min s q)) := by
      rw [← image_univ, ← Rat.denseRange_cast.closure_range]
      refine (image_closure_subset_closure_image hc).trans (closure_mono ?_)
      rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨q, rfl⟩
    refine hr.trans (closure_mono ?_)
    rintro _ ⟨q, rfl⟩
    exact mem_iUnion.2 ⟨k, q, rfl⟩
  have ht : Continuous fun y : ℂ => y + z := continuous_id.add continuous_const
  refine ⟨(image_mono (insert_subset_insert h1)).trans subset_closure, ?_⟩
  refine (image_mono ?_).trans (image_closure_subset_closure_image ht)
  refine insert_subset_iff.2 ⟨subset_closure (mem_insert _ _), h2.trans (closure_mono ?_)⟩
  exact subset_insert _ _

lemma readSet_map_ofFn (z : Fin n → ℂ) (F : Request n → Fin n × RayCut × Bool × Ray)
    (s : Fin m → Request n) : readSet z ((List.ofFn s).map F) = ⋃ i, seenR z (F (s i)) := by
  ext y
  simp only [readSet, List.mem_map, List.mem_ofFn, mem_iUnion]
  constructor
  · rintro ⟨e, ⟨r, ⟨i, rfl⟩, rfl⟩, hy⟩
    exact ⟨i, hy⟩
  · rintro ⟨i, hy⟩
    exact ⟨_, ⟨s i, ⟨i, rfl⟩, rfl⟩, hy⟩

/-- One entry of a record, against the observed set of its request. -/
lemma entry_closure {U : Window} {z : Fin n → ℂ} {γ : Fin n → Ray} (r : Request n) (j : ℤ)
    (b : Bool) (hfull : r.atCut ≠ .full)
    (hval : r.atCut.valid (around U (z r.label)) (γ r.label))
    (hN : Nest (around U (z r.label)) (γ r.label)) :
    seenR z (r.label, r.atCut, b, if r.atCut = .seed then default else
        Ray.addIndex (r.atCut.sample (γ r.label)) (-j)) ⊆ closure (r.seen U z γ) ∧
      r.seen U z γ ⊆ closure (seenR z (r.label, r.atCut, b, if r.atCut = .seed then default else
        Ray.addIndex (r.atCut.sample (γ r.label)) (-j))) := by
  unfold seenR Request.seen
  rcases hc : r.atCut with _ | t | _
  · simp only [ite_true, RayCut.pointsSeen]
    exact ⟨subset_closure, subset_closure⟩
  · rw [hc] at hval
    simp only [reduceCtorEq, ite_false, RayCut.pointsSeen, RayCut.sample]
    exact cut_closure hN hval (-j)
  · exact absurd hc hfull

/-- **The closure of the read set is the closure of the observed set.** -/
theorem closure_readSet {U : Window} {z : Fin n → ℂ} {γ : Fin n → Ray} {s : Schedule n m}
    (d : Disclosure) (hfull : Schedule.noFull s)
    (hval : ∀ i, (s i).atCut.valid (around U (z (s i).label)) (γ (s i).label))
    (hN : ∀ l, Nest (around U (z l)) (γ l)) :
    closure (readSet z (Schedule.record U z γ s d)) = closure (⋃ i, (s i).seen U z γ) := by
  unfold Schedule.record Request.report
  rw [readSet_map_ofFn]
  exact closure_iUnion_eq (fun i => (entry_closure (s i) _ _ (hfull i) (hval i) (hN _)).1)
    (fun i => (entry_closure (s i) _ _ (hfull i) (hval i) (hN _)).2)

theorem outside_eq_readWin {U : Window} {z : Fin n → ℂ} {γ : Fin n → Ray} {s : Schedule n m}
    (d : Disclosure) (hfull : Schedule.noFull s)
    (hval : ∀ i, (s i).atCut.valid (around U (z (s i).label)) (γ (s i).label))
    (hN : ∀ l, Nest (around U (z l)) (γ l)) :
    Schedule.outside U z γ s = readWin U z (Schedule.record U z γ s d) := by
  unfold Schedule.outside Schedule.union readWin
  rw [closure_readSet d hfull hval hN]

/-- **K3 from nested levels.** -/
theorem recovers_outside {P : Measure Ω} {U : Window} {z : Fin n → ℂ} {γ : Ω → Fin n → Ray}
    {s : Ω → Schedule n m} (d : Disclosure)
    (hZ : AEMeasurable (fun x => Schedule.record U z (γ x) (s x) d) P)
    (hfull : ∀ᵐ x ∂P, Schedule.noFull (s x))
    (hval : ∀ᵐ x ∂P, ∀ i, (s x i).atCut.valid (around U (z (s x i).label)) (γ x (s x i).label))
    (hN : ∀ᵐ x ∂P, ∀ l, Nest (around U (z l)) (γ x l)) :
    Recovers P (fun x => Schedule.record U z (γ x) (s x) d)
      (fun x => Schedule.outside U z (γ x) (s x)) := by
  refine ⟨hZ, readWin U z, measurable_readWin U z, ?_⟩
  filter_upwards [hfull, hval, hN] with x h1 h2 h3
  exact (outside_eq_readWin d h1 h2 h3).symm

/-! ## Nesting from consistency and in the plane -/

/-- The exit time of a ray with continuous trace is fixed by stopping there. -/
lemma exitTime_absolute_self {a : PlaneRay} (hη : Continuous a.η) (W : Window) :
    (a.absolute (a.exitTime W)).exitTime W = a.exitTime W := by
  set T := a.exitTime W with hT
  set S := {t | a.η t ∉ points W} with hS
  have hTS : T = sInf S := rfl
  show sInf {t | (a.η ∘ min T) t ∉ points W} = T
  have hcl : IsClosed S := (W.isOpen.isClosed_compl).preimage hη
  rcases S.eq_empty_or_nonempty with h0 | hne
  · have hT0 : T = 0 := by rw [hTS, h0, Real.sInf_empty]
    have : {t | (a.η ∘ min T) t ∉ points W} = ∅ := by
      ext t
      simp only [mem_ofPred_eq, Function.comp_apply, mem_empty_iff_false, iff_false, not_not]
      by_contra hc
      have : min T t ∈ S := hc
      rw [h0] at this
      exact this
    rw [this, Real.sInf_empty, hT0]
  by_cases hbdd : BddBelow S
  · have hmem : T ∈ S := hcl.csInf_mem hne hbdd
    have : {t | (a.η ∘ min T) t ∉ points W} = Ici T := by
      ext t
      simp only [mem_ofPred_eq, Function.comp_apply, mem_Ici]
      constructor
      · intro ht
        by_contra hlt
        push Not at hlt
        have hmin : min T t = t := min_eq_right hlt.le
        rw [hmin] at ht
        exact absurd (csInf_le hbdd ht) (not_le.mpr hlt)
      · intro ht
        rw [min_eq_left ht]
        exact hmem
    rw [this, csInf_Ici]
  · have hT0 : T = 0 := by rw [hTS]; exact Real.sInf_of_not_bddBelow hbdd
    have hnb : ¬ BddBelow {t | (a.η ∘ min T) t ∉ points W} := by
      rintro ⟨M, hM⟩
      apply hbdd
      refine ⟨min M T, fun t ht => ?_⟩
      by_contra hlt
      push Not at hlt
      have htT : t ≤ T := hlt.le.trans (min_le_right _ _)
      have : t ∈ {t | (a.η ∘ min T) t ∉ points W} := by
        show a.η (min T t) ∉ points W
        rw [min_eq_right htT]
        exact ht
      exact absurd (hM this) (not_le.mpr (hlt.trans_le (min_le_left _ _)))
    rw [Real.sInf_of_not_bddBelow hnb, hT0]


/-- **Nesting from consistency.** -/
theorem nest_of_consistent {W : Window} {g : Ray}
    (hV : ∀ i, points (exhauster W i) ⊆ points (exhauster W (i+1)))
    (hc : Ray.consistent (exhauster W) g)
    (hreg : ∀ k, Continuous (g k).η ∧ Tendsto (g k).η atBot (𝓝 0)) : Nest W g := by
  refine ⟨hreg, fun s hl => ?_⟩
  set V := exhauster W with hVdef
  let E : ℕ → ℝ := fun i => (g i).exitTime (V i)
  let τ : ℕ → ℝ := fun i => (g (i+1)).exitTime (V i)
  have hη : ∀ i u, (g i).η u = (g (i+1)).η (min (τ i) u) := fun i u =>
    (congrArg (fun a : PlaneRay => a.η u) (hc i).2).symm
  have hA : ∀ i, E i ≤ τ i := by
    intro i
    obtain ⟨h1, h2, -⟩ := (hc i).1
    by_contra h
    push Not at h
    have m1 := h2 (τ i) h
    have : (g i).η (E i) = (g i).η (τ i) := by
      rw [hη i (E i), hη i (τ i), min_eq_left h.le, min_self]
    exact h1 (this ▸ m1)
  have hB : ∀ i, E i ≤ E (i+1) := by
    intro i
    obtain ⟨-, h2, -⟩ := (hc i).1
    obtain ⟨h1', -, -⟩ := (hc (i+1)).1
    by_contra h
    push Not at h
    have m := h2 _ h
    rw [hη i, min_eq_right (h.le.trans (hA i))] at m
    exact h1' (hV i m)
  have hC : ∀ i u, u ≤ E i → (g (i+1)).η u = (g i).η u := fun i u hu => by
    rw [hη i u, min_eq_right (hu.trans (hA i))]
  set k₀ := clockLevel W g s with hk₀def
  have hk₀ : s ≤ E k₀ := Nat.sInf_mem (s := {n | s ≤ Ray.endTime W g n}) hl
  have up : ∀ d : ℕ, s ≤ E (k₀ + d) ∧ ∀ u, (g (k₀ + d)).η (min s u) = (g k₀).η (min s u) := by
    intro d
    induction d with
    | zero => exact ⟨hk₀, fun _ => rfl⟩
    | succ d ih =>
      refine ⟨ih.1.trans (hB _), fun u => ?_⟩
      rw [← ih.2 u]
      exact hC (k₀ + d) _ ((min_le_left _ _).trans ih.1)
  have down : ∀ d k : ℕ, k + d = k₀ →
      ∃ τ' ≤ s, ∀ u, (g k).η (min s u) = (g k₀).η (min τ' u) := by
    intro d
    induction d with
    | zero => intro k hk; subst hk; exact ⟨s, le_rfl, fun _ => rfl⟩
    | succ d ih =>
      intro k hk
      obtain ⟨σ, hσ, hσeq⟩ := ih (k+1) (by omega)
      refine ⟨min σ (τ k), (min_le_left _ _).trans hσ, fun u => ?_⟩
      rw [hη k (min s u), min_left_comm (τ k) s u, hσeq, ← min_assoc]
  intro k
  by_cases hk : k₀ ≤ k
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact ⟨s, le_rfl, (up d).2⟩
  · exact down (k₀ - k) k (by omega)

/-- **Nesting in the plane.** -/
theorem nest_plane {a : PlaneRay} (hη : Continuous a.η) (hb : Tendsto a.η atBot (𝓝 0)) :
    Nest ⊤ a.sequence := by
  let T : ℕ → ℝ := fun k => a.exitTime (exhauster ⊤ k)
  have hseq : ∀ k u, (a.sequence k).η u = a.η (min (T k) u) := fun _ _ => rfl
  have hend : ∀ k, Ray.endTime ⊤ a.sequence k = T k := fun k =>
    exitTime_absolute_self hη (exhauster ⊤ k)
  refine ⟨fun k => ⟨hη.comp (continuous_const.min continuous_id), hb.congr' ?_⟩, fun s hl k => ?_⟩
  · exact (eventually_le_atBot (T k)).mono fun u hu => by
      show a.η u = a.η (min (T k) u)
      rw [min_eq_right hu]
  · have hk₀ : s ≤ T (clockLevel ⊤ a.sequence s) := by
      have : s ≤ Ray.endTime ⊤ a.sequence (clockLevel ⊤ a.sequence s) :=
        Nat.sInf_mem (s := {n | s ≤ Ray.endTime ⊤ a.sequence n}) hl
      rw [hend] at this
      exact this
    refine ⟨min s (T k), min_le_left _ _, fun u => ?_⟩
    rw [hseq, hseq, min_eq_right (((min_le_left _ _).trans (min_le_left _ _)).trans hk₀),
      min_left_comm, min_assoc]

/-! ## Nesting from the laws -/

/-- Nesting in a proper domain, from 22.1. The proper data of the translated window is a
hypothesis, as in `reg_proper`. -/
theorem nest_proper {P : Measure Ω} {b : Background} {p : Seed} {z : ℂ} {θ : ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Ray} (hp : p.good) (hU : b.U ≠ ⊤)
    (hs : RaySample b p P z θ h γ)
    (hprop : properData (around b.U z) (fun w => b.m (w + z) + θ * p.σ)) :
    ∀ᵐ x ∂P, Nest (around b.U z) (γ x) := by
  obtain ⟨-, -, hlaw⟩ := hs
  simp only [hU, ↓reduceIte] at hlaw
  set V := around b.U z with hV
  set m' := fun w => b.m (w + z) + θ * p.σ with hm'
  obtain ⟨hexit, ⟨V', hV'⟩, hmax, -⟩ := n22_1 p V m' hp hprop
  have hex : Exhausts V (exhauster V) := Classical.epsilon_spec ⟨V', hV'⟩
  have hM : Maximal p V m' (exhauster V) (maximal p V m') := by
    obtain ⟨J, hJ, -⟩ := hmax _ hex
    exact Classical.epsilon_spec ⟨J, hJ⟩
  obtain ⟨-, hcons, hlaws⟩ := hM
  have hreg : ∀ k, ∀ᵐ y ∂(maximal p V m'),
      Continuous (y.1 k).η ∧ Tendsto (y.1 k).η atBot (𝓝 0) := by
    intro k
    have hW : exitWindow (exhauster V k) V := (hex.1 k).1
    have hEP : ExitPrescription p m' (exhauster V k) (exitJoint p m' (exhauster V k) V) := by
      obtain ⟨⟨J', hJ', -⟩, -, -⟩ := hexit _ hW
      exact Classical.epsilon_spec ⟨J', hJ'⟩
    obtain ⟨hkm, hke⟩ := hlaws k
    have hA : ∀ᵐ q ∂(exitJoint p m' (exhauster V k) V),
        Continuous q.1.η ∧ Tendsto q.1.η atBot (𝓝 0) := by
      filter_upwards [hEP.2.1] with q hq
      obtain ⟨hst, hadm, -⟩ := hq
      exact ⟨(cont_of_stopped hst.2.2 hadm.1.2.1 hadm.1.2.2.1).2, hadm.1.1⟩
    rw [← hke] at hA
    exact ae_of_ae_map hkm hA
  have hmono : ∀ i, points (exhauster V i) ⊆ points (exhauster V (i+1)) := fun i =>
    subset_closure.trans (hex.1 i).2.2
  have h1 : ∀ᵐ y ∂(maximal p V m'), Nest V y.1 := by
    filter_upwards [hcons, ae_all_iff.2 hreg] with y hy1 hy2
    exact nest_of_consistent hmono hy1 hy2
  rw [← hlaw.2] at h1
  exact ae_of_ae_map hlaw.1 h1

/-- Nesting in the plane, from the entrance law (existence: 21.2). -/
theorem nest_plane_ae {P : Measure Ω} {b : Background} {p : Seed} {z : ℂ} {θ : ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Ray} (hU : b.U = ⊤)
    (hs : RaySample b p P z θ h γ) (hE : IsEntrance p (entrance p)) :
    ∀ᵐ x ∂P, Nest (around b.U z) (γ x) := by
  obtain ⟨-, -, hlaw⟩ := hs
  simp only [hU, ↓reduceIte] at hlaw
  obtain ⟨e, ⟨hem, hee⟩, hseq⟩ := hlaw
  have hA : ∀ᵐ q ∂(entrance p), Continuous q.1.η ∧ Tendsto q.1.η atBot (𝓝 0) := by
    filter_upwards [hE.2.1.2.2.1] with q hq
    exact ⟨continuous_of_forall_Iic fun T => (hq.2 T).1.2.2.1, (hq.2 0).1.1⟩
  rw [← hee] at hA
  have hB := ae_of_ae_map hem hA
  have haround : around b.U z = ⊤ := by simp [around, hU]
  rw [haround]
  filter_upwards [hB, hseq] with x hx hsx
  obtain ⟨i, -, hγ⟩ := hsx
  rw [hγ]
  exact nest_plane (a := (e x).addIndex i) hx.1 hx.2

/-- A.s. nesting of all labels of a survey (all levels of every ray). -/
theorem nest_of_samples (d : Survey n) {P : Measure Ω} {h : Ω → Fld d.b.U}
    {γ : Ω → Fin n → Ray} (hf : d.samples P h γ)
    (hprop : d.b.U ≠ ⊤ → ∀ l, properData (around d.b.U (d.z l))
      (fun w => d.b.m (w + d.z l) + d.θ l * d.p.σ)) :
    ∀ᵐ x ∂P, ∀ l, Nest (around d.b.U (d.z l)) (γ x l) := by
  obtain ⟨hp, -, -, hfam⟩ := hf
  obtain ⟨-, -, -, hsam, -⟩ := hfam
  refine ae_all_iff.2 fun l => ?_
  by_cases hU : d.b.U = ⊤
  · exact nest_plane_ae (γ := fun x => γ x l) hU (hsam l) (isEntrance_entrance hp)
  · exact nest_proper (γ := fun x => γ x l) hp hU (hsam l) (hprop hU l)

/-- A.s. continuity of lift and trace at every level of every label (the regularity of all
`γ x l k`). -/
theorem cont_all_of_samples (d : Survey n) {P : Measure Ω} {h : Ω → Fld d.b.U}
    {γ : Ω → Fin n → Ray} (hf : d.samples P h γ)
    (hprop : d.b.U ≠ ⊤ → ∀ l, properData (around d.b.U (d.z l))
      (fun w => d.b.m (w + d.z l) + d.θ l * d.p.σ)) :
    ∀ᵐ x ∂P, ∀ l k, Cont (γ x l k) := by
  obtain ⟨hp, -, -, hfam⟩ := hf
  obtain ⟨-, -, -, hsam, -⟩ := hfam
  refine ae_all_iff.2 fun l => ?_
  obtain ⟨-, -, hlaw⟩ := hsam l
  by_cases hU : d.b.U = ⊤
  · simp only [hU, ↓reduceIte] at hlaw
    obtain ⟨e, ⟨hem, hee⟩, hseq⟩ := hlaw
    have hA : ∀ᵐ q ∂(entrance d.p), Cont q.1 := by
      filter_upwards [(isEntrance_entrance hp).2.1.2.2.1] with q hq
      exact ⟨continuous_of_forall_Iic fun T => (hq.2 T).1.2.1,
        continuous_of_forall_Iic fun T => (hq.2 T).1.2.2.1⟩
    rw [← hee] at hA
    filter_upwards [ae_of_ae_map hem hA, hseq] with x hx hsx k
    obtain ⟨i, -, hγ⟩ := hsx
    rw [hγ]
    exact cont_absolute (cont_addIndex hx i) _
  · simp only [hU, ↓reduceIte] at hlaw
    set V := around d.b.U (d.z l)
    set m' := fun w => d.b.m (w + d.z l) + d.θ l * d.p.σ
    obtain ⟨hexit, ⟨V', hV'⟩, hmax, -⟩ := n22_1 d.p V m' hp (hprop hU l)
    have hex : Exhausts V (exhauster V) := Classical.epsilon_spec ⟨V', hV'⟩
    have hM : Maximal d.p V m' (exhauster V) (maximal d.p V m') := by
      obtain ⟨J, hJ, -⟩ := hmax _ hex
      exact Classical.epsilon_spec ⟨J, hJ⟩
    obtain ⟨-, -, hlaws⟩ := hM
    have hreg : ∀ k, ∀ᵐ y ∂(maximal d.p V m'), Cont (y.1 k) := by
      intro k
      have hEP : ExitPrescription d.p m' (exhauster V k) (exitJoint d.p m' (exhauster V k) V) := by
        obtain ⟨⟨J', hJ', -⟩, -, -⟩ := hexit _ (hex.1 k).1
        exact Classical.epsilon_spec ⟨J', hJ'⟩
      obtain ⟨hkm, hke⟩ := hlaws k
      have hA : ∀ᵐ q ∂(exitJoint d.p m' (exhauster V k) V), Cont q.1 := by
        filter_upwards [hEP.2.1] with q hq
        obtain ⟨hst, hadm, -⟩ := hq
        exact cont_of_stopped hst.2.2 hadm.1.2.1 hadm.1.2.2.1
      rw [← hke] at hA
      exact ae_of_ae_map hkm hA
    have h1 := ae_all_iff.2 hreg
    rw [← hlaw.2] at h1
    exact ae_of_ae_map hlaw.1 h1

/-! ## K3 -/

/-- **K3 for a survey**: the geometric record recovers the complement window. -/
theorem recovers_complement [NeZero n] (d : Survey n) {P : Measure Ω} {h : Ω → Fld d.b.U}
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m} (hf : d.samples P h γ)
    (ha : Schedule.adapted d.b.U d.z P γ s .geometric ∨ Schedule.adapted d.b.U d.z P γ s .all)
    (hc : ∀ᵐ x ∂P, Schedule.noFull (s x))
    (hprop : d.b.U ≠ ⊤ → ∀ l, properData (around d.b.U (d.z l))
      (fun w => d.b.m (w + d.z l) + d.θ l * d.p.σ)) :
    Recovers P (fun x => Schedule.record d.b.U d.z (γ x) (s x) .geometric)
      (fun x => Schedule.outside d.b.U d.z (γ x) (s x)) := by
  have hval : ∀ᵐ x ∂P, ∀ i, (s x i).atCut.valid (around d.b.U (d.z (s x i).label))
      (γ x (s x i).label) := by
    rcases ha with ha | ha
    · exact ae_all_iff.2 fun j => (ha.2 j).1
    · exact ae_all_iff.2 fun j => (ha.2 j).1
  exact recovers_outside .geometric (recovery_clauses d hf ha hc hprop).1 hc hval
    (nest_of_samples d hf hprop)

end IGBlueprint.Lib.N30_2Cpl
