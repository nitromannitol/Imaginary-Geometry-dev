import IGBlueprint.Lib.N30_5FinAsm
import IGBlueprint.Lib.N24_5Closed
import IGBlueprint.Lib.N29_1

/-!
# Node 30.5: complete rays on compact sets

`escapes_plane`: in the plane every sampled ray leaves every compact set (node 20.1). `range_local`: a ray which leaves
every compact set is a finite stage on each of them. `rangeLocal`, `closedFull`: the steps `RangeLocal` and `ClosedFull`
of `N30_5FinDefs.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_5Fin
open IGBlueprint N22_1Fin N25_1Fin

/-! ### One ray -/

section Ray

variable {p : Seed} {U : Window} {z : ℂ} {g : Ray}

/-- On a compact set a ray which leaves it for good is a finite stage. -/
theorem range_local (h : Rg p (around U z) g) (he : Ray.escapes U z g) {L : Set ℂ} (hL : L ⊆ points U)
    (hc : IsCompact L) : ∃ k, Ray.rangeAt U z g ∩ L ⊆ (Ray.geometry U z g k).finiteTrace := by
  obtain ⟨k, hk⟩ := he L hL hc
  have hw := N28_2Fin.walks_of_rg h
  refine ⟨k, ?_⟩
  rintro y ⟨hy, hyL⟩
  obtain ⟨m, hm⟩ := mem_iUnion.1 hy
  rw [h.geometry_trace] at hm ⊢
  obtain ⟨w, hw', rfl⟩ := hm
  rcases hw' with rfl | ⟨t, ht, rfl⟩
  · exact ⟨0, mem_insert _ _, rfl⟩
  have ht : t ≤ Ray.endTime (around U z) g m := ht
  have e := (hw.read ht).2
  by_cases h1 : t ≤ Ray.endTime (around U z) g k
  · refine ⟨_, mem_insert_of_mem _ ⟨t, h1, rfl⟩, ?_⟩
    show (g k).η t + z = (g m).η t + z
    rw [← (hw.read h1).2, e]
  · refine absurd ?_ (hk t ⟨m, ht⟩ (not_le.1 h1))
    show N25_6Fin.posAt (around U z) g t + z ∈ L
    rw [e]; exact hyL

/-- The range of such a ray is relatively closed. -/
theorem range_closed (hloc : ∀ L ⊆ points U, IsCompact L →
      ∃ k, Ray.rangeAt U z g ∩ L ⊆ (Ray.geometry U z g k).finiteTrace) :
    points U ∩ closure (Ray.rangeAt U z g) ⊆ Ray.rangeAt U z g := by
  rintro y ⟨hy, hyc⟩
  obtain ⟨L, hLc, hyL, hLU⟩ := exists_compact_subset U.isOpen hy
  obtain ⟨k, hk⟩ := hloc L hLU hLc
  refine mem_iUnion.2 ⟨k, ?_⟩
  rw [← (N30_1SurveyUnion.isClosed_finiteTrace (Ray.geometry U z g k)).closure_eq]
  refine closure_mono ?_ (mem_closure_iff_nhds.2 fun t ht => ?_ : y ∈ closure (Ray.rangeAt U z g ∩ L))
  · exact hk
  · obtain ⟨w, hw, hwr⟩ := mem_closure_iff_nhds.1 hyc _ (inter_mem ht (mem_interior_iff_mem_nhds.1 hyL))
    exact ⟨w, hw.1, hwr, hw.2⟩

end Ray

/-! ### The plane -/

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}

/-- In the plane the sampled rays are transient rays, up to whole turns. -/
theorem ae_plane {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray} (hs : d.samples P h γ) (hU : d.b.U = ⊤) :
    ∀ᵐ x ∂P, ∀ i, ∃ e : PlaneRay, N29_1.TipProps e ∧ ∃ j : ℤ, γ x i = (e.addIndex j).sequence := by
  have hp := hs.1
  have hQ : ∀ᵐ e ∂d.p.rayLaw, N29_1.TipProps e := by
    filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1, (n20_1 d.p.q d.p.ρ d.p.μ hp.1 hp.2).2] with e he ht
    exact ⟨N24_5.continuous_η_of_generated he.1, (he.1 0).1, N24_5.tendsto_cobounded_of_pt ht⟩
  refine ae_all_iff.2 fun i => ?_
  have h1 := (hs.2.2.2.2.2.2.1 i).2.2
  simp only [hU, ite_true] at h1
  obtain ⟨e, hlaw, hal⟩ := h1
  have h2 : ∀ᵐ x ∂P, N29_1.TipProps (e x) := by
    rw [← N24_5.Closed.map_fst_entrance hp] at hQ
    have := ae_of_ae_map measurable_fst.aemeasurable hQ
    rw [← hlaw.2] at this
    exact ae_of_ae_map hlaw.1 this
  filter_upwards [h2, hal] with x h3 h4
  obtain ⟨j, -, hj⟩ := h4
  exact ⟨e x, h3, j, hj⟩

/-- **A transient ray leaves every compact set.** -/
theorem escapes_plane {U : Window} (hU : U = ⊤) (z : ℂ) {e : PlaneRay} (he : N29_1.TipProps e) (j : ℤ) :
    Ray.escapes U z (e.addIndex j).sequence := by
  intro L _ hL
  have hc : IsCompact ((fun y => y - z) '' L) := hL.image (continuous_id.sub continuous_const)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (he.infty (Bornology.isBounded_def.1 hc.isBounded))
  obtain ⟨k, hk⟩ := N29_1.exists_lt_exitTime he T
  refine ⟨k, fun t _ ht hmem => ?_⟩
  rw [around_top hU, N29_1.endTime_sequence he] at ht
  refine hT t (hk.trans ht).le ⟨_, hmem, ?_⟩
  show (Ray.atClock (around U z) (e.addIndex j).sequence t).η t + z - z = e.η t
  rw [add_sub_cancel_right, around_top hU]
  obtain ⟨l, hl⟩ := N29_1.live_sequence he j t
  have h1 : t ≤ e.exitTime (exhauster ⊤ (sInf {l | t ≤ Ray.endTime ⊤ (e.addIndex j).sequence l})) := by
    rw [← N29_1.endTime_sequence he j]
    exact Nat.sInf_mem (s := {l | t ≤ Ray.endTime ⊤ (e.addIndex j).sequence l}) ⟨l, hl⟩
  show e.η (min (e.exitTime _) (min t t)) = _
  rw [min_self, min_eq_right h1]

/-! ### The two steps -/

/-- **A complete ray is a finite path on every compact set.** -/
theorem rangeLocal (d : Survey n) : RangeLocal d := by
  intro Ω _ P h γ hs
  have hpl : ∀ᵐ x ∂P, d.b.U = ⊤ → ∀ i, Ray.escapes d.b.U (d.z i) (γ x i) := by
    by_cases hU : d.b.U = ⊤
    · filter_upwards [ae_plane hs hU] with x hx _ i
      obtain ⟨e, he, j, hj⟩ := hx i
      rw [hj]; exact escapes_plane hU _ he j
    · exact ae_of_all _ fun _ h => absurd h hU
  filter_upwards [(N30_2FinG.ae_rays hs).2, hpl] with x h1 h2 i h3 L hL hc
  exact range_local (h1 i) (h3.elim (fun h => h2 h i) id) hL hc

/-- **The observed set is relatively closed.** -/
theorem closedFull (d : Survey n) (m : ℕ) : ClosedFull d m := by
  intro Ω _ P r hr
  have hz : ∀ i, d.z i ∈ points d.b.U := fun i => (hr.1.2.2.2.2.2.2.1 i).1
  filter_upwards [(N30_2FinG.ae_rays hr.1).2, rangeLocal d P r.h r.γ hr.1, ae_esc hr.2.2,
    ae_all_iff.2 fun j => (hr.2.1.2 j).1] with x h1 h2 h3 h4
  have key : ∀ j, (r.s x j).seen d.b.U d.z (r.γ x) ⊆ points d.b.U ∧
      points d.b.U ∩ closure ((r.s x j).seen d.b.U d.z (r.γ x)) ⊆ (r.s x j).seen d.b.U d.z (r.γ x) := by
    refine fun j => ⟨seen_sub (h1 _) (hz _) (h4 j), ?_⟩
    by_cases hf : (r.s x j).atCut = .full
    · unfold Request.seen
      rw [hf]
      exact range_closed fun L hL hc => h2 _ (h3.imp id fun h => h j hf) L hL hc
    · exact inter_subset_right.trans (N30_2FinE.seen_compact (h1 _) (h4 j) hf).isClosed.closure_subset
  refine ⟨key, ?_⟩
  rw [show r.complement x = Schedule.outside d.b.U d.z (r.γ x) (r.s x) from rfl, points_outside,
    closure_iUnion_of_finite]
  refine subset_antisymm (sdiff_subset_sdiff_right (iUnion_mono fun j => subset_closure)) ?_
  rintro y ⟨hy, hn⟩
  refine ⟨hy, fun h => hn ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  exact mem_iUnion.2 ⟨j, (key j).2 ⟨hy, hj⟩⟩

end IGBlueprint.Lib.N30_5Fin
