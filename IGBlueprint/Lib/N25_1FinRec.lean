import IGBlueprint.Lib.N25_1FinKnown

/-!
# Node 25.1: the wall is read from the record

`outside_eq_readWin'`: also with full requests, the complement of the observed sets is read from
the record. `known_wall`: the record is known locally on the event that the wall lies in `O`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N25_1Fin

open N22_1Fin N30_2Rec N30_2Meas N30_2Cpl

variable {n l : ℕ} {p : Seed} {U O : Window} {z : Fin n → ℂ}

theorem Rg.nest {V : Window} {g : Ray} (h : Rg p V g) : N30_2Cpl.Nest V g :=
  nest_of_consistent (fun i => exhausts_mono h.ex i.le_succ) h.cons
    fun k => ⟨(h.adm k).continuous_η, (h.adm k).tendsto⟩

/-- The stored full ray has the closure of the whole path. -/
theorem full_closure {w : ℂ} {g : Ray} (h : Rg p (around U w) g) (j : ℤ) :
    (· + w) '' insert 0 (E (Ray.addIndex g j)) ⊆ closure (Ray.rangeAt U w g) ∧
      Ray.rangeAt U w g ⊆ closure ((· + w) '' insert 0 (E (Ray.addIndex g j))) := by
  have hstop : ∀ m u, (g m).η u = (g m).η (min (Ray.endTime (around U w) g m) u) := fun m u =>
    (congrFun (congrArg PlaneRay.η (h.adm m).fixed) u).symm
  constructor
  · refine Subset.trans ?_ subset_closure
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with rfl | hy
    · refine mem_iUnion.2 ⟨0, ?_⟩
      rw [h.geometry_trace]; exact ⟨0, mem_insert _ _, rfl⟩
    · obtain ⟨m, q, rfl⟩ := mem_iUnion.1 hy
      refine mem_iUnion.2 ⟨m, ?_⟩
      rw [h.geometry_trace]
      refine ⟨_, mem_insert_of_mem _ ⟨min (Ray.endTime (around U w) g m) q,
        mem_Iic.2 (min_le_left _ _), rfl⟩, ?_⟩
      show (g m).η _ + w = (g m).η q + w
      rw [← hstop]
  · refine iUnion_subset fun m => ?_
    rw [h.geometry_trace]
    have ht : Continuous fun y : ℂ => y + w := continuous_id.add continuous_const
    refine (image_mono ?_).trans (image_closure_subset_closure_image ht)
    refine insert_subset_iff.2 ⟨subset_closure (mem_insert _ _), ?_⟩
    have hr : range (g m).η ⊆ closure (range fun q : ℚ => (g m).η q) := by
      rw [← image_univ, ← Rat.denseRange_cast.closure_range]
      refine (image_closure_subset_closure_image (h.adm m).continuous_η).trans (closure_mono ?_)
      rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨q, rfl⟩
    refine (image_subset_range _ _).trans (hr.trans (closure_mono ?_))
    rintro _ ⟨q, rfl⟩
    exact mem_insert_of_mem _ (mem_iUnion.2 ⟨m, q, rfl⟩)

theorem closure_readSet' {γ : Fin n → Ray} {s : Schedule n l} (d : Disclosure)
    (hval : ∀ i, (s i).atCut.valid (around U (z (s i).label)) (γ (s i).label))
    (hN : ∀ i, Rg p (around U (z i)) (γ i)) :
    closure (readSet z (Schedule.record U z γ s d)) = closure (⋃ i, (s i).seen U z γ) := by
  unfold Schedule.record Request.report
  rw [readSet_map_ofFn]
  have key : ∀ i (j : ℤ) (b : Bool), seenR z ((s i).label, (s i).atCut, b,
        if (s i).atCut = .seed then default else
          Ray.addIndex ((s i).atCut.sample (γ (s i).label)) (-j)) ⊆ closure ((s i).seen U z γ) ∧
      (s i).seen U z γ ⊆ closure (seenR z ((s i).label, (s i).atCut, b,
        if (s i).atCut = .seed then default else
          Ray.addIndex ((s i).atCut.sample (γ (s i).label)) (-j))) := by
    intro i j b
    by_cases hf : (s i).atCut = .full
    · unfold seenR Request.seen
      rw [hf]
      simp only [reduceCtorEq, ite_false, RayCut.pointsSeen, RayCut.sample]
      exact full_closure (hN _) (-j)
    · exact entry_closure (s i) j b hf (hval i) (hN _).nest
  exact closure_iUnion_eq (fun i => (key i _ _).1) (fun i => (key i _ _).2)

theorem outside_eq_readWin' {γ : Fin n → Ray} {s : Schedule n l} (d : Disclosure)
    (hval : ∀ i, (s i).atCut.valid (around U (z (s i).label)) (γ (s i).label))
    (hN : ∀ i, Rg p (around U (z i)) (γ i)) :
    Schedule.outside U z γ s = readWin U z (Schedule.record U z γ s d) := by
  unfold Schedule.outside Schedule.union readWin
  rw [closure_readSet' d hval hN]

/-- Observed sets lie in the window of the field. -/
theorem seen_sub {w : ℂ} {g : Ray} (h : Rg p (around U w) g) (hw : w ∈ points U) {c : RayCut}
    (hc : c.valid (around U w) g) : c.pointsSeen U w g ⊆ points U := by
  have key : ∀ m s, s ≤ Ray.endTime (around U w) g m → (· + w) '' (g m).trace s ⊆ points U := by
    rintro m s hs _ ⟨y, hy, rfl⟩
    have h1 := (h.adm m).trace_subset (h.ex.1 m).1.1 hs hy
    exact mem_around.1 ((h.ex.1 m).1.2.2.2 h1)
  rcases c with _ | t | _
  · exact singleton_subset_iff.2 hw
  · show (Ray.front U w g t).finiteTrace ⊆ _
    rw [front_finiteTrace (h.adm _).continuous_η (h.adm _).tendsto]
    exact key _ _ (Rg.clock_le hc)
  · refine iUnion_subset fun m => ?_
    rw [h.geometry_trace]; exact key _ _ le_rfl

theorem points_outside (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (s : Schedule n l) :
    points (Schedule.outside U z γ s) = points U \ closure (⋃ i, (s i).seen U z γ) := by
  unfold Schedule.outside Schedule.union win points
  have : (U : Set ℂ) \ ((U : Set ℂ) ∩ closure (⋃ i, (s i).seen U z γ)) =
      (U : Set ℂ) \ closure (⋃ i, (s i).seen U z γ) := by
    ext w; simp only [Set.mem_sdiff, mem_inter_iff, not_and]; tauto
  rw [this]
  exact (U.isOpen.sdiff isClosed_closure).interior_eq

/-- The wall lies in `O` if and only if all observed sets do. -/
theorem wall_sub_imp {γ : Fin n → Ray} {s : Schedule n l}
    (hval : ∀ i, (s i).atCut.valid (around U (z (s i).label)) (γ (s i).label))
    (hN : ∀ i, Rg p (around U (z i)) (γ i)) (hz : ∀ i, z i ∈ points U)
    (h : points U \ points (Schedule.outside U z γ s) ⊆ points O) (i : Fin l) :
    (s i).seen U z γ ⊆ points O := by
  intro w hw
  have h1 := seen_sub (hN _) (hz _) (hval i) hw
  refine h ⟨h1, ?_⟩
  rw [points_outside]
  exact fun hh => hh.2 (subset_closure (mem_iUnion.2 ⟨i, hw⟩))

/-- The windows whose complement lies in `O`. -/
theorem measurableSet_wall_sub (U O : Window) :
    MeasurableSet {V : Window | points U \ points V ⊆ points O} := by
  have hK : IsClosed (points O)ᶜ := O.isOpen.isClosed_compl
  obtain ⟨K, hKc, -, hKU⟩ := U.isOpen.exists_iUnion_isClosed
  have hKU' : ⋃ k, K k = points U := hKU.1
  have e : {V : Window | points U \ points V ⊆ points O} =
      ⋂ a : ℕ × ℕ, {V : Window | K a.1 ∩ (points O)ᶜ ∩ closedBall 0 a.2 ⊆ points V} := by
    ext V
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · rintro h ⟨a, b⟩ w ⟨⟨h1, h2⟩, -⟩
      by_contra h3
      exact h2 (h ⟨hKU' ▸ mem_iUnion.2 ⟨a, h1⟩, h3⟩)
    · rintro h w ⟨h1, h2⟩
      by_contra h3
      rw [← hKU'] at h1
      obtain ⟨a, ha⟩ := mem_iUnion.1 h1
      obtain ⟨b, hb⟩ := exists_nat_ge ‖w‖
      exact h2 (h (a, b) ⟨⟨ha, h3⟩, by rw [mem_closedBall, dist_zero_right]; exact hb⟩)
  rw [e]
  exact MeasurableSet.iInter fun a => N2_3.measurableSet_subset_window
    ((isCompact_closedBall (0 : ℂ) (a.2 : ℝ)).inter_left ((hKc a.1).inter hK))

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {γ : Ω → Fin n → Ray} {s : Ω → Schedule n l}

theorem ae_valid (ha : Schedule.adapted U z P γ s .all) :
    ∀ᵐ x ∂P, ∀ j, (s x j).atCut.valid (around U (z (s x j).label)) (γ x (s x j).label) :=
  ae_all_iff.2 fun j => (ha.2 j).1

/-- The report with all integers does not use the marks. -/
theorem report_all_mark (γ : Fin n → Ray) (L : RequestList n) (r : Request n) (b : Bool) :
    Request.report U z γ (L ++ [⟨r.label, r.atCut, b⟩]) .all =
      Request.report U z γ (L ++ [r]) .all := by
  rw [report_append, report_append]
  rfl

theorem record_all_last (γ : Fin n → Ray) (s : Schedule n l) (j : Fin l) (hj : (j : ℕ) + 1 = l) :
    Schedule.record U z γ s .all = Request.report U z γ
      ((List.ofFn s).take j ++ [⟨(s j).label, (s j).atCut, true⟩]) .all := by
  rw [report_all_mark, ← take_succ_ofFn]
  unfold Schedule.record
  congr 1
  exact (List.take_of_length_le (by simp; omega)).symm

theorem aemeasurable_record_all (ha : Schedule.adapted U z P γ s .all) :
    AEMeasurable (fun x => Schedule.record U z (γ x) (s x) .all) P := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have : (fun x => Schedule.record U z (γ x) (s x) .all) = fun _ => [] := by
      funext x
      simp [Schedule.record, Request.report]
    rw [this]
    exact aemeasurable_const
  have hj : (⟨l - 1, by omega⟩ : Fin l).val + 1 = l := by show l - 1 + 1 = l; omega
  have h1 := (ha.2 ⟨l - 1, by omega⟩).2.2.1.1
  have h2 := funext fun x => record_all_last (U := U) (z := z) (γ x) (s x) _ hj
  rw [h2]
  exact h1

/-- **The record is known locally when the wall lies in `O`.** -/
theorem known_wall {Ω : Type} {L : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n l} {W : Fin n → ℕ → Window} {N : Ω → ℤ}
    (hrg : ∀ᵐ x ∂P, ∀ i, Rg p (around U (z i)) (γ x i)) (hz : ∀ i, z i ∈ points U)
    (hN : U ≠ ⊤ → ∀ x, N x = 0)
    (hW : ∀ i, z i ∈ points O → Wins O (z i) (W i))
    (hin : ∀ i, z i ∈ points O → ∀ k, insideCompactly (W i k) (around U (z i)))
    (hm : ∀ i, z i ∈ points O → ∀ k, Measurable[Com L P] fun x =>
      (Ray.stop (around U (z i)) (W i k) (γ x i)).addIndex (N x))
    (ha : Schedule.adapted U z P γ s .all) {B : Set (Reports n)} (hB : MeasurableSet B) :
    Known P L {x | points U \ points (Schedule.outside U z (γ x) (s x)) ⊆ points O ∧
      Schedule.record U z (γ x) (s x) .all ∈ B} := by
  have hB' := (measurable_readWin U z) (measurableSet_wall_sub U O)
  refine known_congr ?_ (known_inn hrg hN hW hin hm ha (hB.inter hB'))
  filter_upwards [hrg, ae_valid ha] with x h1 h2
  have h3 := outside_eq_readWin' (p := p) .all h2 h1
  constructor
  · rintro ⟨h4, h5⟩
    refine ⟨wall_sub_imp h2 h1 hz h4, h5, ?_⟩
    rw [h3] at h4; exact h4
  · rintro ⟨-, h5, h6⟩
    refine ⟨?_, h5⟩
    rw [h3]; exact h6

end IGBlueprint.Lib.N25_1Fin
