import IGBlueprint.Lib.N40_2RepRead
import IGBlueprint.Lib.N40_2RepCode

/-!
# Node 40.2, repaired form: the data at an exit are read from the field near the window

`exit_read`: the data of a run at the exit from a window are a Borel function of the field, up to a null set.
`local_graph`: they do not change under the slides off the closed window (`run_slide`), so by `slidePart` they are read from
the field in any window around it. This is the clause `localGraph` of the node.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N22_1Fin (slide)
open IGBlueprint.Lib.N30_2Rec (entry measurable_entry measurable_list_of measurable_some')

variable {F : CircleWord → DiskField → Radial} {p : Seed} {K : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

instance : StandardBorelSpace Cd := by
  have h5 : StandardBorelSpace (ℕ → ℝ × ℝ × ℤ) := inferInstance
  have h6 : StandardBorelSpace (ℕ × (ℕ → ℝ × ℝ × ℤ)) := StandardBorelSpace.prod
  have h0 : StandardBorelSpace WC := StandardBorelSpace.prod
  have h1 : StandardBorelSpace (ℚ → WC) := StandardBorelSpace.pi_countable
  have h2 : StandardBorelSpace (ℕ × (ℕ → ℝ × ℝ)) := inferInstance
  have h3 : StandardBorelSpace ((ℕ × (ℕ → ℝ × ℝ)) × (ℚ → WC)) := StandardBorelSpace.prod
  have h4 : StandardBorelSpace (N22_1Fin.RayPath × (ℕ × (ℕ → ℝ × ℝ)) × (ℚ → WC)) := StandardBorelSpace.prod
  exact StandardBorelSpace.prod

/-- Evaluation of a continuous process at a measurable time. -/
theorem meas_at {β : Type} [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β] [MeasurableSpace β] [BorelSpace β]
    {h : ℝ → Ω → β} (hc : ∀ x, Continuous fun t => h t x) (hm : ∀ t, Measurable (h t)) {τ : Ω → ℝ} (hτ : Measurable τ) :
    Measurable fun x => h (τ x) x :=
  (measurable_uncurry_of_continuous_of_measurable (u := h) hc hm).comp (hτ.prodMk measurable_id)

/-- A Borel version with continuous rays. -/
theorem exists_goodray {r : Ω → PlaneRay} {E : Ω → Crd} (hE : Measurable E)
    (h : ∀ᵐ x ∂P, crd (r x) = E x ∧ r x ∈ N22_1Fin.Good) :
    ∃ f : Ω → PlaneRay, Measurable f ∧ (∀ x, f x ∈ N22_1Fin.Good) ∧ ∀ᵐ x ∂P, r x = f x := by
  classical
  let q : Ω → PlaneRay := fun x => ⟨(E x).1, (E x).2.1, (E x).2.2⟩
  have hq : ∀ᵐ x ∂P, r x = q x := h.mono fun x hx => ray_eq hx.1
  obtain ⟨G, hG, hGm, hGq⟩ := Filter.Eventually.exists_measurable_mem (h.and hq)
  let z : PlaneRay := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩
  let f : Ω → PlaneRay := fun x => if x ∈ G then q x else z
  have hf : ∀ x, f x ∈ N22_1Fin.Good := fun x => by
    by_cases hx : x ∈ G
    · rw [show f x = q x from ite_eq_left hx, ← (hGq x hx).2]; exact (hGq x hx).1.2
    · rw [show f x = z from ite_eq_right hx]; exact ⟨continuous_const, continuous_const, continuous_const⟩
  have e1 (t : ℝ) : (fun x => (f x).U t) = fun x => if x ∈ G then (E x).1 t else 0 := by
    funext x; show (if x ∈ G then q x else z).U t = _; split_ifs <;> rfl
  have e2 (t : ℝ) : (fun x => (f x).X t) = fun x => if x ∈ G then (E x).2.1 t else 0 := by
    funext x; show (if x ∈ G then q x else z).X t = _; split_ifs <;> rfl
  have e3 (t : ℝ) : (fun x => (f x).η t) = fun x => if x ∈ G then (E x).2.2 t else 0 := by
    funext x; show (if x ∈ G then q x else z).η t = _; split_ifs <;> rfl
  refine ⟨f, N22_1Fin.measurable_planeRay_of (fun t => ?_) (fun t => ?_) (fun t => ?_) ?_ ?_, hf, ?_⟩
  · rw [e1]; exact Measurable.ite hGm ((measurable_pi_apply t).comp hE.fst) measurable_const
  · rw [e2]; exact Measurable.ite hGm ((measurable_pi_apply t).comp hE.snd.fst) measurable_const
  · rw [e3]; exact Measurable.ite hGm ((measurable_pi_apply t).comp hE.snd.snd) measurable_const
  · have : (fun x => decide (Continuous (f x).U ∧ Continuous (f x).η)) = fun _ => true :=
      funext fun x => decide_eq_true ⟨(hf x).1, (hf x).2.1⟩
    rw [this]; exact measurable_const
  · have : (fun x => decide (Continuous (f x).X)) = fun _ => true := funext fun x => decide_eq_true (hf x).2.2
    rw [this]; exact measurable_const
  · filter_upwards [hG] with x hx
    rw [show f x = q x from ite_eq_left hx]; exact (hGq x hx).2

/-! ### The pieces of the data -/

theorem index_mul (e : PlaneRay) (t : ℝ) : (e.index t : ℝ) * fullTurn = e.U t - fracTurn (e.U t) := by
  have : e.U t = fracTurn (e.U t) + e.index t * fullTurn :=
    Classical.epsilon_spec (p := fun n : ℤ => e.U t = fracTurn (e.U t) + n * fullTurn) (N22_1Fin.exists_turn (e.U t))
  linarith

theorem good_noLift {e : PlaneRay} (h : e ∈ N22_1Fin.Good) (t : ℝ) : e.noLift t ∈ N22_1Fin.Good :=
  ⟨continuous_const.add ((h.1.comp (continuous_id.min continuous_const)).sub continuous_const),
    h.2.1.comp (continuous_const.min continuous_id), h.2.2.comp (continuous_const.min continuous_id)⟩

theorem measurable_noLift {f : Ω → PlaneRay} (hf : Measurable f) (hg : ∀ x, f x ∈ N22_1Fin.Good) {T : Ω → ℝ}
    (hT : Measurable T) : Measurable fun x => (f x).noLift (T x) := by
  classical
  have hU : Measurable fun x => (f x).U (T x) :=
    meas_at (h := fun t x => (f x).U t) (fun x => (hg x).1) (fun t => (N22_1Fin.measurable_rayU t).comp hf) hT
  refine N22_1Fin.measurable_planeRay_of (fun t => ?_) (fun t => ?_) (fun t => ?_) ?_ ?_
  · refine (N21_2Fin.measurable_fracTurn.comp hU).add (Measurable.sub ?_ hU)
    exact meas_at (h := fun t x => (f x).U t) (fun x => (hg x).1) (fun t => (N22_1Fin.measurable_rayU t).comp hf)
      (measurable_const.min hT)
  · exact meas_at (h := fun t x => (f x).X t) (fun x => (hg x).2.2) (fun t => (N22_1Fin.measurable_rayX t).comp hf)
      (hT.min measurable_const)
  · exact meas_at (h := fun t x => (f x).η t) (fun x => (hg x).2.1) (fun t => (N22_1Fin.measurable_rayη t).comp hf)
      (hT.min measurable_const)
  · have : (fun x => decide (Continuous ((f x).noLift (T x)).U ∧ Continuous ((f x).noLift (T x)).η)) = fun _ => true :=
      funext fun x => decide_eq_true ⟨(good_noLift (hg x) _).1, (good_noLift (hg x) _).2.1⟩
    rw [this]; exact measurable_const
  · have : (fun x => decide (Continuous ((f x).noLift (T x)).X)) = fun _ => true :=
      funext fun x => decide_eq_true (good_noLift (hg x) _).2.2
    rw [this]; exact measurable_const

theorem filter_eq (l : Instructions) (T : ℝ) : l.filter (fun i => decide (i.2 ≤ T)) =
    ((List.range l.length).filter fun i => decide (i ∈ (Finset.range l.length).filter fun i => (entry l i).2 ≤ T)).map
      (entry l) := by
  have h1 : l = (List.range l.length).map (entry l) :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp [entry, h1]
  conv_lhs => rw [h1, List.filter_map]
  congr 1
  refine List.filter_congr fun i hi => ?_
  simp [List.mem_range.1 hi]

theorem measurable_flt {l : Ω → Instructions} (hl : Measurable l) {T : Ω → ℝ} (hT : Measurable T) :
    Measurable fun x => (l x).filter fun i => decide (i.2 ≤ T x) := by
  let _ : MeasurableSpace (Finset ℕ) := ⊤
  have : MeasurableSingletonClass (Finset ℕ) := ⟨fun _ => trivial⟩
  have hn : Measurable fun x => (l x).length := N42_1Fin.measurable_length.comp hl
  have hs : Measurable fun x => (Finset.range (l x).length).filter fun i => (entry (l x) i).2 ≤ T x := by
    refine measurable_to_countable' fun s => ?_
    have e : (fun x => (Finset.range (l x).length).filter fun i => (entry (l x) i).2 ≤ T x) ⁻¹' {s} =
        {x | ∀ i, (i < (l x).length ∧ (entry (l x) i).2 ≤ T x) ↔ i ∈ s} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, Finset.ext_iff, Finset.mem_filter, Finset.mem_range, mem_ofPred_eq]
    rw [e]
    refine measurableSet_setOfPred.2 (Measurable.forall fun i => Measurable.iff (Measurable.and ?_ ?_) measurable_const)
    · exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const hn)
    · exact measurableSet_setOfPred.1 (measurableSet_le ((measurable_entry i).comp hl).snd hT)
  simp only [filter_eq]
  refine meas_index (n := fun x => ((l x).length, (Finset.range (l x).length).filter fun i => (entry (l x) i).2 ≤ T x))
    (y := fun k x => ((List.range k.1).filter fun i => decide (i ∈ k.2)).map (entry (l x))) (hn.prodMk hs) fun k => ?_
  refine measurable_list_of fun m => ?_
  simp only [List.getElem?_map]
  rcases ((List.range k.1).filter fun i => decide (i ∈ k.2))[m]? with _ | i
  · exact measurable_const
  · exact measurable_some'.comp ((measurable_entry i).comp hl)

theorem measurable_sh : Measurable fun z : ℝ × CircleWord => sh z.1 z.2 := by
  have e : (fun z : ℝ × CircleWord => sh z.1 z.2) = fun z => dec (z.2.w + z.1, z.2.data.length,
      fun i => ((entry z.2.data i).1 + z.1, (entry z.2.data i).2)) := by
    funext z
    refine Prod.ext rfl ?_
    show z.2.data.map _ = ld _
    conv_lhs => rw [← ld_lc (z.2.data.map _)]
    unfold lc
    rw [List.length_map]
    refine ld_congr fun i hi => ?_
    simp [entry, hi]
  rw [e]
  have h : Measurable fun z : ℝ × CircleWord => (z.2.w, z.2.data) := RMk.measurable_word.comp measurable_snd
  refine measurable_dec.comp ((h.fst.add measurable_fst).prodMk ((N42_1Fin.measurable_length.comp h.snd).prodMk
    (Measurable.of_eval fun i => ?_)))
  have h1 := (measurable_entry i).comp h.snd
  exact (h1.fst.add measurable_fst).prodMk h1.snd

/-! ### The data at an exit -/

/-- **The data at the exit are a Borel function of the field**, up to a null set. -/
theorem exit_read (hp : p.sector K) (hF : Choice p F) {u : StrictPlan} (hu : u.valid) (V : Window) :
    AEMeasurable (fun x : WPField p.r => (runF F u p x.rep).e) (wpField p.r) ∧
    AEMeasurable (fun x : WPField p.r => (runF F u p x.rep).atExit V) (wpField p.r) := by
  obtain ⟨E, A, M, hE, hA, hM, h0⟩ := run_read hp hF hu
  obtain ⟨f, hf, hg, hfe⟩ := exists_goodray (P := wpField p.r) (r := fun x => (runF F u p x.rep).e) hE (by
    filter_upwards [h0, run_good hp hF hu] with x h1 ⟨_, S, j, θ, y, hs, hy⟩
    exact ⟨h1.1, hy.good hs⟩)
  refine ⟨⟨f, hf, hfe⟩, ?_⟩
  have hT : Measurable fun x => (f x).exitTime V :=
    (N22_1Fin.measurable_exitTime V).comp (g := fun e : N22_1Fin.Good => e.1.exitTime V)
      (f := fun x => (⟨f x, hg x⟩ : N22_1Fin.Good)) (Measurable.subtype_mk hf)
  have hU : Measurable fun x => (f x).U ((f x).exitTime V) :=
    meas_at (h := fun t x => (f x).U t) (fun x => (hg x).1) (fun t => (N22_1Fin.measurable_rayU t).comp hf) hT
  refine ⟨fun x => ((f x).exitTime V, (f x).noLift ((f x).exitTime V),
    (A x).filter (fun i => decide (i.2 ≤ (f x).exitTime V)), fun t =>
      sh ((f x).U ((f x).exitTime V) - fracTurn ((f x).U ((f x).exitTime V))) (M (x, min t ((f x).exitTime V)))),
    hT.prodMk ((measurable_noLift hf hg hT).prodMk ((measurable_flt hA hT).prodMk (Measurable.of_eval fun t => ?_))), ?_⟩
  · exact measurable_sh.comp ((hU.sub (N21_2Fin.measurable_fracTurn.comp hU)).prodMk
      (hM.comp (measurable_id.prodMk (measurable_const.min hT))))
  · filter_upwards [h0, hfe] with x ⟨_, h2, h3⟩ h4
    show ((runF F u p x.rep).e.exitTime V, (runF F u p x.rep).e.noLift _, (runF F u p x.rep).stages.filter _, fun t =>
      sh ((runF F u p x.rep).e.index ((runF F u p x.rep).e.exitTime V) * fullTurn)
        ((runF F u p x.rep).marks (min t ((runF F u p x.rep).e.exitTime V)))) = _
    simp only [index_mul, h2, h3]
    rw [show (runF F u p x.rep).e = f x from h4]

/-- **The clause `localGraph`.** -/
theorem local_graph (hp : p.sector K) (hF : Choice p F) {u : StrictPlan} (hu : u.valid) :
    AEMeasurable (fun x : WPField p.r => (runF F u p x.rep).e) (wpField p.r) ∧
    ∀ V O, exitWindow V ⊤ → exitWindow O ⊤ → insideCompactly V O →
      Recovers (wpField p.r) (fun x => x.part O) (fun x => (runF F u p x.rep).atExit V) := by
  refine ⟨(exit_read hp hF hu ⊤).1, fun V O hV hO hVO => ?_⟩
  have hr : 0 < p.r := N21_3Fin.r_pos hp.2.2.1
  have hVi : (interior (closure (points V))).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.2 (mem_of_superset (V.isOpen.mem_nhds hV.1) subset_closure)⟩
  have h1 := slidePart p.r Cd (closure (points V)) O (fun x => cd ((runF F u p x.rep).atExit V)) hr hVO.1 hVi hVO.2
    (measurable_cd.comp_aemeasurable (exit_read hp hF hu V).2) fun f => by
      filter_upwards [run_slide hp hF hu hV f] with x hx
      obtain ⟨m, hm⟩ := slide_rep f.1 hr x
      exact congrArg cd (hx m hm).2.2
  obtain ⟨h2, G, hG, h3⟩ := h1
  refine ⟨h2, uncd ∘ G, measurable_uncd.comp hG, ?_⟩
  filter_upwards [h3, run_good hp hF hu, run_rc hp hF hu] with x h4 ⟨_, S, j, θ, y, hs, hy⟩ h5
  show uncd (G _) = _
  rw [h4]
  exact uncd_cd (good_noLift (hy.good hs) _) (h5.re _ _)

end IGBlueprint.Lib.N40_2Rep
