import IGBlueprint.Lib.N30_5FinMovPl
import IGBlueprint.Lib.N30_5FinAsm
import IGBlueprint.Lib.N30_1FinAsm
import IGBlueprint.Lib.N30_4FinJoiC

/-!
# Node 30.5: the pieces of a run with complete requests, at one sample

`Smp r x`: the sample is regular. The stages of a complete ray are increasing continua through the seed
(`geo_mono`, `geo_cont`), and a cut lies in all late stages of its ray (`cut_geo`). `stage_mono`, `stage_geom`: the same
for the plates `r.stages x`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMov

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_5Fin

/-! ### One ray -/

section Ray

variable {p : Seed} {U : Window} {z : ℂ} {g : Ray}

theorem geo_eq (h : Rg p (around U z) g) (k : ℕ) : (Ray.geometry U z g k).finiteTrace =
    (RayCut.cut (Ray.endTime (around U z) g k)).pointsSeen U z g := by
  rw [h.geometry_trace]; exact (N30_4FinJoi.sn_level h le_rfl).symm

/-- The stages increase. -/
theorem geo_mono (h : Rg p (around U z) g) : Monotone fun k => (Ray.geometry U z g k).finiteTrace := fun i j hij => by
  show (Ray.geometry U z g i).finiteTrace ⊆ (Ray.geometry U z g j).finiteTrace
  rw [geo_eq h, geo_eq h]
  exact N30_4FinJoi.sn_mono h ⟨j, le_rfl⟩ (N30_1Fin.endTime_mono (N28_2Fin.walks_of_rg h) hij)

/-- Each stage is a continuum through the seed. -/
theorem geo_cont (h : Rg p (around U z) g) (hz : z ∈ points U) (k : ℕ) :
    IsCompact (Ray.geometry U z g k).finiteTrace ∧ IsConnected (Ray.geometry U z g k).finiteTrace ∧
      z ∈ (Ray.geometry U z g k).finiteTrace ∧ (Ray.geometry U z g k).finiteTrace ⊆ points U := by
  rw [geo_eq h]
  obtain ⟨h1, h2, h3⟩ := N30_4FinJoi.sn_geo h (Ray.endTime (around U z) g k)
  exact ⟨h1, h2, h3, N30_4FinJoi.sn_sub h hz ⟨k, le_rfl⟩⟩

/-- A cut lies in all late stages. -/
theorem cut_geo (h : Rg p (around U z) g) {t : ℝ} (ht : Ray.live (around U z) g t) :
    ∃ N, ∀ j ≥ N, (RayCut.cut t).pointsSeen U z g ⊆ (Ray.geometry U z g j).finiteTrace := by
  obtain ⟨N, hN⟩ := ht
  refine ⟨N, fun j hj => ?_⟩
  rw [geo_eq h]
  exact N30_4FinJoi.sn_mono h ⟨j, le_rfl⟩ (hN.trans (N30_1Fin.endTime_mono (N28_2Fin.walks_of_rg h) hj))

theorem geo_range (k : ℕ) : (Ray.geometry U z g k).finiteTrace ⊆ Ray.rangeAt U z g :=
  subset_iUnion (fun i => (Ray.geometry U z g i).finiteTrace) k

end Ray

/-! ### The plates of a run -/

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {r : SurveyRun d m Ω} {x : Ω}

/-- A regular sample. -/
structure Smp (r : SurveyRun d m Ω) (x : Ω) : Prop where
  rg : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)
  val : ∀ j, (r.s x j).atCut.valid (around d.b.U (d.z (r.s x j).label)) (r.γ x (r.s x j).label)
  seeds : ∀ i, d.z i ∈ points d.b.U

theorem ae_smp (h : Obs P r) : ∀ᵐ x ∂P, Smp r x := by
  filter_upwards [(N30_2FinG.ae_rays h.1).2, ae_all_iff.2 fun j => (h.2.1.2 j).1] with x h1 h2
  exact ⟨h1, h2, fun i => (h.1.2.2.2.2.2.2.1 i).1⟩

omit [MeasurableSpace Ω]

theorem piece_eq {i : Fin m} (hi : r.active x i) : r.pieces x i = (r.s x i).seen d.b.U d.z (r.γ x) := ite_eq_left hi

theorem piece_off {i : Fin m} (hi : ¬ r.active x i) : r.pieces x i = ∅ := ite_eq_right hi

theorem stage_full {i : Fin m} (hi : (r.s x i).atCut = .full) (j : ℕ) : r.stages x j i =
    (Ray.geometry d.b.U (d.z (r.s x i).label) (r.γ x (r.s x i).label) j).finiteTrace := ite_eq_left hi

theorem stage_cut {i : Fin m} (hi : (r.s x i).atCut ≠ .full) (j : ℕ) : r.stages x j i = r.pieces x i := ite_eq_right hi

theorem active_full {i : Fin m} (hi : (r.s x i).atCut = .full) : r.active x i := by
  unfold SurveyRun.active; rw [hi]; simp

theorem piece_full {i : Fin m} (hi : (r.s x i).atCut = .full) :
    r.pieces x i = Ray.rangeAt d.b.U (d.z (r.s x i).label) (r.γ x (r.s x i).label) := by
  rw [piece_eq (active_full hi)]; unfold Request.seen; rw [hi]; rfl

theorem stage_mono (H : Smp r x) (i : Fin m) : Monotone fun j => r.stages x j i := fun j k hjk => by
  show r.stages x j i ⊆ r.stages x k i
  by_cases hi : (r.s x i).atCut = .full
  · rw [stage_full hi, stage_full hi]; exact geo_mono (H.rg _) hjk
  · rw [stage_cut hi, stage_cut hi]

theorem stage_off {i : Fin m} (hi : ¬ r.active x i) (j : ℕ) : r.stages x j i = ∅ := by
  rw [stage_cut fun h => hi (active_full h), piece_off hi]

theorem stage_sub (j : ℕ) (i : Fin m) : r.stages x j i ⊆ r.pieces x i := by
  by_cases hi : (r.s x i).atCut = .full
  · rw [stage_full hi, piece_full hi]; exact geo_range j
  · rw [stage_cut hi]

/-- The stage of an active request is a continuum through its seed. -/
theorem stage_geom (H : Smp r x) {i : Fin m} (hi : r.active x i) (j : ℕ) : IsCompact (r.stages x j i) ∧
    IsConnected (r.stages x j i) ∧ r.anchor x i ∈ r.stages x j i ∧ r.stages x j i ⊆ points d.b.U := by
  by_cases hf : (r.s x i).atCut = .full
  · rw [stage_full hf]; exact geo_cont (H.rg _) (H.seeds _) j
  · rw [stage_cut hf, piece_eq hi]
    obtain ⟨h1, h2, -⟩ := N30_2FinE.seen_connected (H.rg _) (H.val i) hi hf
    exact ⟨N30_2FinE.seen_compact (H.rg _) (H.val i) hf, h1, h2, seen_sub (H.rg _) (H.seeds _) (H.val i)⟩

theorem stage_cpt (H : Smp r x) (j : ℕ) (i : Fin m) : IsCompact (r.stages x j i) := by
  by_cases hi : r.active x i
  · exact (stage_geom H hi j).1
  · rw [stage_off hi]; exact isCompact_empty

theorem anchor_mem (H : Smp r x) {i : Fin m} (hi : r.active x i) : r.anchor x i ∈ r.pieces x i :=
  stage_sub 0 i (stage_geom H hi 0).2.2.1

/-- Stages with a common point belong to one component. -/
theorem same_of_meet {i i' : Fin m} (hi : r.active x i) (hi' : r.active x i') (j : ℕ)
    (h : r.anchor x i ∈ connectedComponentIn (⋃ l, r.stages x j l) (r.anchor x i')) : r.sameComponent x i i' := by
  refine ⟨hi, hi', connectedComponentIn_mono _ (iUnion_mono fun l => stage_sub j l) h⟩

/-- **Plates exist for all free displacements** at each stage. -/
theorem exists_plate (H : Smp r x) {a : Charges m} (ha : a ∈ r.free x) (j : ℕ) :
    ∃ g, plateValues d.b.U (r.stages x j) a g :=
  ((N30_3Fin.plateTopo d.b.U (r.stages x j) (r.anchor x) (r.active x) (fun _ hi => stage_geom H hi j)
    fun _ hi => stage_off hi j).1 a).2 fun i i' hi hi' h => ha.2.1 i i' (same_of_meet hi hi' j h)

/-- Active requests of one ray belong to one component. -/
theorem same_label (H : Smp r x) {i i' : Fin m} (hi : r.active x i) (hi' : r.active x i')
    (h : (r.s x i).label = (r.s x i').label) : r.sameComponent x i i' := by
  refine ⟨hi, hi', ?_⟩
  have e : r.anchor x i = r.anchor x i' := by unfold SurveyRun.anchor; rw [h]
  rw [e]
  exact mem_connectedComponentIn (mem_iUnion.2 ⟨i', anchor_mem H hi'⟩)

end IGBlueprint.Lib.N30_5FinMov
