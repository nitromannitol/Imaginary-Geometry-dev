import IGBlueprint.Lib.N11_4AwtDefs
import IGBlueprint.Lib.N11_4AvtTop
import IGBlueprint.Lib.N11_4WlkRbaKey

/-!
# Node 11.4, B4: the cut of a key (`conn`, `loc`, `punct`, `tip`)

A side without a shield adds nothing to the cut; the shore of a side with a shield is an arc from the end to the far levels. So the
cut is the outside of the half disc with the slit and with arcs which begin and end there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint
namespace Lib.N11_4Awt

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf FlankFacts)
open IGBlueprint.Lib.N11_4Wlk (Fit)
open IGBlueprint.Lib.N11_4Wlk.Rba (Sh finite_sh)

variable {J : Junction} {P : Set Sph} {x : ArrChord}

/-- The outside of the half disc, with the slit. -/
def base (J : Junction) (k : Key) : Set Sph := halfᶜ ∪ ((Win J)ᶜ ∪ k.2.trace)

theorem dep_key (J : Junction) (x : ArrChord) (t : Side) : bar J ((dep x).key J) t = bar J (x.key J .redraw) t := rfl

theorem gcut_eq (J : Junction) (k : Key) : gcut J k = base J k ∪ ⋃ i : Sh J, bar J k i.1 := by
  unfold gcut base
  rw [← union_assoc]
  refine Subset.antisymm (union_subset subset_union_left (iUnion_subset fun t => ?_))
    (union_subset subset_union_left (iUnion_subset fun i => ?_))
  · by_cases h : J.e.wallValue (J.p.wall t) = 0
    · unfold shoreOf
      rw [ite_eq_left h]
      exact fun p hp => Or.inl (Or.inl (Or.inl (physicalRay_compl_half t hp)))
    · unfold shoreOf
      rw [ite_eq_right h]
      exact (subset_iUnion (fun i : Sh J => bar J k i.1) ⟨t, h⟩).trans subset_union_right
  · refine Subset.trans ?_ ((subset_iUnion (fun t => shoreOf J k t) i.1).trans subset_union_right)
    show bar J k i.1 ⊆ shoreOf J k i.1
    unfold shoreOf
    rw [ite_eq_right i.2]

/-- The arcs of the shields begin and end on the outside of the half disc. -/
theorem bar_arcs (hJ : Fit J) (F : FlankFacts J P (dep x)) : ∃ g : Sh J → ℝ → Sph, (∀ i, ContinuousOn (g i) (Icc 0 1)) ∧
    (∀ i, InjOn (g i) (Icc 0 1)) ∧ (∀ i, g i '' Icc 0 1 = bar J (x.key J .redraw) i.1) ∧
      (∀ i, g i 0 ∈ base J (x.key J .redraw)) ∧ ∀ i, g i 1 ∈ base J (x.key J .redraw) := by
  have h : ∀ i : Sh J, ∃ g : ℝ → Sph, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ g '' Icc 0 1 = bar J (x.key J .redraw) i.1 ∧
      g 0 ∈ base J (x.key J .redraw) ∧ g 1 ∈ base J (x.key J .redraw) := fun i => by
    obtain ⟨-, -, g, g1, g2, g3, g4, g5, -⟩ := F.arc i.1 i.2
    exact ⟨g, g1, g2, g3, Or.inl (g4 ▸ N11_4FrC.turn_ne J.e),
      Or.inr (Or.inl fun h => g5 (near_sub _ (by linarith [hJ.pos]) h))⟩
  choose g h1 h2 h3 h4 h5 using h
  exact ⟨g, h1, h2, h3, h4, h5⟩

theorem fin_win (hJ : Fit J) {k : Key} (hk : SlitA J k) : k.2.finish ∈ (Win J)ᶜ := fun h =>
  hk.finish (near_sub J.e (by linarith [hJ.pos]) h)

theorem out_conn (hJ : Fit J) {k : Key} (hk : SlitA J k) : IsPreconnected ((Win J)ᶜ ∪ k.2.trace) :=
  (N11_4FrD.far_conn J.e _).isPreconnected.union _ (fin_win hJ hk) (finish_mem _) (N11_4Avt.slit_conn _)

theorem pole_win (J : Junction) : J.e.turn pole ∈ (Win J)ᶜ := goal_out J.e _

theorem base_conn (hJ : Fit J) {k : Key} (hk : SlitA J k) : IsPreconnected (base J k) :=
  IsPreconnected.union (J.e.turn pole) (turn_pole_notMem _) (Or.inl (pole_win J))
    N15_3Acc.isConnected_compl_half.isPreconnected (out_conn hJ hk)

theorem base_loc (J : Junction) (k : Key) : SphereRiemann.LocConn (base J k) := by
  unfold base
  rw [← union_assoc]
  have h1 : SphereRiemann.LocConn (halfᶜ ∪ (Win J)ᶜ) := HydroTrack.locConn_union N15_3Acc.isClosed_compl_half
    (N11_4FrD.far_closed J.e _) N15_3Acc.locConn_compl_half (N11_4FrD.far_loc J.e _)
  exact HydroTrack.locConn_union (N15_3Acc.isClosed_compl_half.union (N11_4FrD.far_closed J.e _)) (N11_4Avt.slit_closed _) h1
    (N77_4Narrow.locConn_image (N11_3Fin.run_cont k.2))

theorem base_closed (J : Junction) (k : Key) : IsClosed (base J k) :=
  N15_3Acc.isClosed_compl_half.union ((N11_4FrD.far_closed J.e _).union (N11_4Avt.slit_closed _))

/-- The cut of a key without a point which leaves the base connected. -/
theorem gcut_hang (hJ : Fit J) (F : FlankFacts J P (dep x)) {p : Sph} (hp : IsPreconnected (base J (x.key J .redraw) \ {p})) :
    IsPreconnected (gcut J (x.key J .redraw) \ {p}) := by
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := bar_arcs hJ F
  have h := N11_4Rba.hang hp g g1 g2 g4 g5
  rwa [iUnion_congr g3, ← gcut_eq] at h

theorem gcut_punct (hJ : Fit J) (F : FlankFacts J P (dep x)) (hk : SlitA J (x.key J .redraw)) {p : Sph} (hp : p ∈ closure half)
    (hw : p ∈ Win J) (hs : p ∉ (x.key J .redraw).2.trace) : IsPreconnected (gcut J (x.key J .redraw) \ {p}) := by
  refine gcut_hang hJ F (N11_4Avt.punct hp fun y hy _ => ⟨_, fun z hz => ⟨hz, ?_⟩, out_conn hJ hk, hy, _, Or.inl (pole_win J),
    turn_pole_notMem J.e⟩)
  rintro rfl
  exact hz.elim (fun h => h hw) hs

theorem start_half (hJ : Fit J) {k : Key} (hk : SlitA J k) : k.2.start ∈ half := by
  obtain ⟨z, hz, e⟩ := hk.start
  exact e ▸ (fit_vband hJ).2.2 ⟨z, hz.1, rfl⟩
where
  fit_vband {J : Junction} (hJ : Fit J) : (J.box .free).F.box.valid := hJ.box.valid.1

theorem gcut_tip (hJ : Fit J) (F : FlankFacts J P (dep x)) (hk : SlitA J (x.key J .redraw)) :
    IsPreconnected (gcut J (x.key J .redraw) \ {(x.key J .redraw).2.start}) := by
  refine gcut_hang hJ F ?_
  set k := x.key J .redraw
  have h0 : k.2.start ∈ half := start_half hJ hk
  have hL := hJ.pos
  have h1 : k.2.start ∉ (Win J)ᶜ := by
    obtain ⟨z, hz, e⟩ := hk.start
    exact fun h => h (N11_4Wlk.Rba.area_near hJ (by linarith) ⟨z, hz.1, e⟩)
  have hrun := N11_3Fin.run_cont k.2
  have e : k.2.trace \ {k.2.start} = k.2.run '' Ioc 0 1 := by
    ext p
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, h⟩
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 fun h' => h (by rw [← h']; rfl), ht.2⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩, fun h => ht.1.ne' (hk.simple ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ h)⟩
  refine N11_4Avt.punct (subset_closure h0) fun y hy hne => ⟨(Win J)ᶜ ∪ k.2.run '' Ioc 0 1, ?_, ?_, ?_, _,
    Or.inl (pole_win J), turn_pole_notMem J.e⟩
  · rw [← e]
    rintro z (hz | hz)
    · exact ⟨Or.inl hz, fun h => h1 (mem_singleton_iff.1 h ▸ hz)⟩
    · exact ⟨Or.inr hz.1, hz.2⟩
  · exact (N11_4FrD.far_conn J.e _).isPreconnected.union _ (fin_win hJ hk) (mem_image_of_mem _ ⟨one_pos, le_rfl⟩)
      (isPreconnected_Ioc.image _ (hrun.mono Ioc_subset_Icc_self))
  · rw [← e]
    exact hy.imp id fun h => ⟨h, hne⟩

theorem gcut_conn (hJ : Fit J) (F : FlankFacts J P (dep x)) (hk : SlitA J (x.key J .redraw)) :
    IsConnected (gcut J (x.key J .redraw)) := by
  refine ⟨⟨J.e.turn pole, Or.inl (Or.inl (Or.inl (turn_pole_notMem _)))⟩, ?_⟩
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := bar_arcs hJ F
  rw [gcut_eq, ← iUnion_congr g3]
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine isPreconnected_of_forall (J.e.turn pole) fun q hq => ?_
  have h0 : J.e.turn pole ∈ base J (x.key J .redraw) := Or.inl (turn_pole_notMem _)
  rcases hq with hq | hq
  · exact ⟨_, subset_union_left, h0, hq, base_conn hJ hk⟩
  · obtain ⟨i, hq⟩ := mem_iUnion.1 hq
    exact ⟨_, union_subset_union_right _ (subset_iUnion (fun i => g i '' Icc 0 1) i), Or.inl h0, Or.inr hq,
      IsPreconnected.union (g i 0) (g4 i) (mem_image_of_mem _ I0) (base_conn hJ hk) (isPreconnected_Icc.image _ (g1 i))⟩

theorem gcut_loc (hJ : Fit J) (F : FlankFacts J P (dep x)) : SphereRiemann.LocConn (gcut J (x.key J .redraw)) := by
  obtain ⟨g, g1, -, g3, -, -⟩ := bar_arcs hJ F
  rw [gcut_eq, ← iUnion_congr g3]
  have := finite_sh J
  have hc : ∀ i, IsClosed (g i '' Icc 0 1) := fun i => (isCompact_Icc.image_of_continuousOn (g1 i)).isClosed
  have key : ∀ s : Set (Sh J), s.Finite → SphereRiemann.LocConn (base J (x.key J .redraw) ∪ ⋃ i ∈ s, g i '' Icc 0 1) := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty => simpa using base_loc J _
    | @insert a s _ hs ih =>
      rw [biUnion_insert, union_comm (g a '' _), ← union_assoc]
      exact HydroTrack.locConn_union ((base_closed J _).union
        (hs.isClosed_biUnion fun i _ => hc i)) (hc a) ih (N77_4Narrow.locConn_image (g1 a))
  have h := key univ finite_univ
  simpa using h

end Lib.N11_4Awt
end IGBlueprint
