import IGBlueprint.Lib.N30_3FinKern
import IGBlueprint.Lib.N27_3K8Ref
import IGBlueprint.Lib.N27_5Cap

/-!
# Node 30.3: the geometry of the observed sets (`StageGeo`)

`cut_seen`: the observed set of a request with a finite cut is a continuum in the domain which contains the seed and
another point. `stage_geo`: for a compact geometric run with a positive request the observed sets of the positive
requests are such continua, the domain without them is an admissible window (`N25_1Fin.reg_outside`), and the good event
is read from the union of the observed sets and from the charges.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3Fin

open IGBlueprint IGBlueprint.Lib.N25_1Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB
  QuantumZipper.K3

/-- A stopped ray is off the origin at arbitrarily early times. -/
theorem adm_moves {p : Seed} {V : Window} {e : PlaneRay} (h : N22_1Fin.Adm p V e) (t : ℝ) : ∃ z ∈ e.trace t, z ≠ 0 := by
  set u := min (e.exitTime V) t with hu
  obtain ⟨v, hv, hne⟩ := N27_5Cap.no_pause h.2.1.1 (show u - 1 < u by linarith) (min_le_left _ _)
  have hut : u ≤ t := min_le_right _ _
  by_cases h0 : e.η v = 0
  · exact ⟨e.η (u - 1), mem_insert_of_mem _ ⟨u - 1, mem_Iic.2 (by linarith), rfl⟩, fun h1 => hne (h0.trans h1.symm)⟩
  · exact ⟨e.η v, mem_insert_of_mem _ ⟨v, mem_Iic.2 (hv.2.trans hut), rfl⟩, h0⟩

/-- The observed set of a finite cut is a nontrivial continuum through the seed. -/
theorem cut_seen {p : Seed} {U : Window} {w : ℂ} {g : Ray} (h : Rg p (around U w) g) (t : ℝ) :
    IsCompact ((RayCut.cut t).pointsSeen U w g) ∧ IsConnected ((RayCut.cut t).pointsSeen U w g) ∧
      w ∈ (RayCut.cut t).pointsSeen U w g ∧ ∃ y ∈ (RayCut.cut t).pointsSeen U w g, y ≠ w := by
  have hc : Continuous fun z : ℂ => z + w := continuous_id.add continuous_const
  have e : (RayCut.cut t).pointsSeen U w g =
      (· + w) '' (g (N30_2Cpl.clockLevel (around U w) g t)).trace t :=
    N30_2Cpl.front_finiteTrace (h.adm _).continuous_η (h.adm _).tendsto
  rw [e]
  refine ⟨(isCompact_trace' (h.adm _).continuous_η (h.adm _).tendsto t).image hc,
    (N22_1Fin.trace_isConnected (h.adm _).tendsto (h.adm _).continuous_η.continuousOn).image _ hc.continuousOn,
    ⟨0, mem_insert _ _, zero_add w⟩, ?_⟩
  obtain ⟨z, hz, h0⟩ := adm_moves (h.adm (N30_2Cpl.clockLevel (around U w) g t)) t
  exact ⟨z + w, ⟨z, hz, rfl⟩, fun h2 => h0 (by simpa using h2)⟩

/-- **Geometry of the observed sets** of a compact geometric run. -/
theorem stage_geo : StageGeo := by
  intro n m Ω _ d P r hs hg hc hpos
  have hf := hs.2.2.2
  have hz : ∀ l, d.z l ∈ points d.b.U := fun l => (hf.2.2.2.1 l).1
  have hreg := reg_outside N27_3K8.h21 N27_3K8.h22 hs.1 hf hpos
  filter_upwards [ae_rg N27_3K8.h21 N27_3K8.h22 hs.1 hf, ae_all_iff.2 fun j => (hg.2 j).1, hc, hpos, hreg.adm]
    with x h1 h2 h3 h4 h5
  -- the positive requests
  have key : ∀ i, r.active x i → IsCompact (r.pieces x i) ∧ IsConnected (r.pieces x i) ∧
      r.anchor x i ∈ r.pieces x i ∧ r.pieces x i ⊆ points d.b.U ∧ ∃ y ∈ r.pieces x i, y ≠ r.anchor x i := by
    intro i hi
    have e : r.pieces x i = (r.s x i).seen d.b.U d.z (r.γ x) := ite_eq_left hi
    have hsub := seen_sub (h1 _) (hz _) (h2 i)
    rw [e]
    unfold Request.seen SurveyRun.anchor
    rcases hcut : (r.s x i).atCut with _ | t | _
    · exact absurd hcut hi
    · obtain ⟨g1, g2, g3, g4⟩ := cut_seen (h1 (r.s x i).label) t
      rw [hcut] at hsub
      exact ⟨g1, g2, g3, hsub, g4⟩
    · exact absurd hcut (h3 i)
  have hno : ∀ i, ¬ r.active x i → r.pieces x i = ∅ := fun i hi => ite_eq_right hi
  have hclosed : IsClosed (hole r x) := by
    refine isClosed_iUnion_of_finite fun i => ?_
    by_cases hi : r.active x i
    · exact (key i hi).1.isClosed
    · rw [hno i hi]; exact isClosed_empty
  refine ⟨key, hno, ?_, fun v hv => and_congr_left fun _ => ?_⟩
  · -- the window outside the seeds and the pieces lies in the window outside the pieces
    rcases bg_cases hf.1 with ⟨-, U, m₀, hb, hU, -⟩ | ⟨hU, -⟩
    · have hU' : ZBAdmissible d.b.U := by rw [hb]; exact hU.2
      exact ⟨⟨points d.b.U \ hole r x, d.b.U.isOpen.sdiff hclosed⟩, rfl,
        InteractingSLE.GFF.zbAdmissible_mono (fun w hw => hw.1) hU'⟩
    · obtain ⟨i, hi⟩ := h4
      obtain ⟨g1, g2, g3, -, g4⟩ := key i hi
      refine ⟨⟨points d.b.U \ hole r x, d.b.U.isOpen.sdiff hclosed⟩, rfl, N25_3Fin.adm_of_anch
        ((anch_compl_at g1.isClosed g2 g3 g4).mono fun w hw hwK => hw.2 (mem_iUnion.2 ⟨i, hwK⟩))⟩
  · constructor
    · intro h w hw
      obtain ⟨i, hi⟩ := mem_iUnion.1 hw
      by_cases ha : r.active x i
      · rw [show r.pieces x i = (r.s x i).seen d.b.U d.z (r.γ x) from ite_eq_left ha] at hi
        exact h i hi
      · rw [hno i ha] at hi; exact absurd hi (notMem_empty w)
    · intro h i
      by_cases ha : r.active x i
      · rw [← show r.pieces x i = (r.s x i).seen d.b.U d.z (r.γ x) from ite_eq_left ha]
        exact (subset_iUnion (r.pieces x) i).trans h
      · have h0 : (r.s x i).atCut = .seed := not_not.1 ha
        unfold Request.seen
        rw [h0]
        exact singleton_subset_iff.2 (hv _)

end IGBlueprint.Lib.N30_3Fin
