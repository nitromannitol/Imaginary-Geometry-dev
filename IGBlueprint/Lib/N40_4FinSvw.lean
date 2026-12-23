import IGBlueprint.Lib.N40_4FinTri
import IGBlueprint.Lib.N40_4FinLsw
import IGBlueprint.Lib.N73_1FinTwo
import IGBlueprint.Lib.N40_3FinRecHit

/-!
# Node 40.4: the two walls and the switched ray are read locally from the field

`exists_tri`: the two walls and the ray of a plan as three paths of the plane field, each of which is read locally, with the
common index of the field of the sector.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N40_3Fin (of_plaw)
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N40_2Rep (runF sector_q_lt choice_jointDisk)

variable {p : Seed} {K : ℝ}

theorem map_rep (hp : p.good) : (wpField p.r).map (fun x => x.rep) = plaw p := by
  unfold plaw; rw [N28_3.plane_background_law hp]

/-- A sample over the law of the plane field gives a sample over the field modulo the period. -/
theorem smp_rep (hp : p.good) {θ : Fin 2 → ℝ} {γ : PlaneField → Fin 2 → Ray} {e : PlaneField → Fin 2 → PlaneRay}
    {j : PlaneField → Fin 2 → ℤ} (S : N29_8Fin.Smp (plaw p) p θ id γ e j) :
    N29_8Fin.Smp (wpField p.r) p θ (fun x => x.rep) (fun x => γ x.rep) (fun x => e x.rep) fun x => j x.rep := by
  have hr := N21_2.seed_r_pos hp
  have hm := N21_2.measurable_rep hr
  have hmap := map_rep hp
  have hq : Measure.QuasiMeasurePreserving (fun x : WPField p.r => x.rep) (wpField p.r) (plaw p) :=
    ⟨hm, by rw [← hmap]⟩
  have pull : ∀ {X : Type} [MeasurableSpace X] {f : PlaneField → X} {ν : Measure X}, HasLawOn (plaw p) f ν →
      HasLawOn (wpField p.r) (fun x => f x.rep) ν := fun {X} _ {f} {ν} h =>
    ⟨h.1.comp_quasiMeasurePreserving hq, by
      rw [← h.2, ← hmap]
      exact (AEMeasurable.map_map_of_aemeasurable (by rw [hmap]; exact h.1) hm.aemeasurable).symm⟩
  obtain ⟨f1, f2, f3, f4, k, f5, f6⟩ := S.fam
  refine ⟨S.good, S.lt, ⟨f1, (N22_1Fin.isWPField_wpField hr).1, pull f3, fun i => ?_, k, ?_, ?_⟩, fun i => pull (S.law i), of_plaw hp S.nice,
    fun i => (S.int i).comp_quasiMeasurePreserving hq, of_plaw hp S.al, of_plaw hp S.seq⟩
  · obtain ⟨a1, a2, a3⟩ := f4 i
    refine ⟨a1, a2.comp_quasiMeasurePreserving hq, ?_⟩
    have a4 := (ite_eq_left (show (Background.plane p.r).U = ⊤ from rfl) ▸ a3 : ∃ e : PlaneField → PlaneRay, _)
    obtain ⟨e', b1, b2⟩ := a4
    exact (ite_eq_left (show (Background.plane p.r).U = ⊤ from rfl)).symm ▸
      (⟨fun x => e' x.rep, pull b1, of_plaw hp b2⟩ : ∃ e : WPField p.r → PlaneRay, _)
  · exact N73_1Fin.given_pull (P := wpField p.r) (f := fun x => x.rep) hm.aemeasurable (by rw [hmap]; exact f5)
  · have e1 : (wpField p.r).map (fun x => id x.rep) = (plaw p).map id := by rw [Measure.map_id]; exact hmap
    exact e1.symm ▸ f6

/-- The rays of a sample are read locally from the field. -/
theorem local_smp {θ : Fin 2 → ℝ} {γ : WPField p.r → Fin 2 → Ray} {e : WPField p.r → Fin 2 → PlaneRay}
    {j : WPField p.r → Fin 2 → ℤ} (S : N29_8Fin.Smp (wpField p.r) p θ (fun x => x.rep) γ e j) (k : Fin 2) :
    N40_2RepGrm.Local fun x => γ x k := by
  intro O W N h0 hW hN
  have hp := S.good
  have hr := N21_2.seed_r_pos hp
  have hprob : IsProbabilityMeasure (wpField p.r) := (N22_1Fin.isWPField_wpField hr).1
  have hJ := (N24_5.Closed.isEntrance hp).2.1
  have hn := N28_4Fin.Rk.ae_entrance_fst hp (ae_ray_nice hp S.lt)
  obtain ⟨-, hγ, -⟩ := S.fam.2.2.2.1 k
  refine N25_1Fin.rayLoc_plane (e := fun x => e x k) hp hJ (hn.mono fun y h => h.1.full) (fun W h0 hW => ?_)
    (N25_1Fin.fdPlane hr (N21_2.measurable_rep hr) (N30_3FinSh.plane_law hr).symm) hγ (S.law k) ?_ h0 hW hN
  · rw [N24_5.Closed.map_fst_entrance hp]
    exact (ae_ray_nice hp S.lt).mono fun a h => ⟨h.1.full.st, h.1.full.lv W h0 hW⟩
  · filter_upwards [S.al, S.seq] with x h1 h2
    exact ⟨j x k, h1 k, h2 k⟩

theorem thr_add {c : PlaneRay} (h : Thr c) (m : ℤ) : Thr (c.addIndex m) := by
  refine ⟨fun T => N26_1Fin.geometricTo_addIndex c m (h.gen T), ?_, fun W h0 hW => h.lv W h0 hW, h.rg.addIndex m⟩
  exact N22_1Fin.starts_of (N26_1Fin.good_addIndex h.st.1 m) (show Tendsto c.η atBot (𝓝 0) from N22_1Fin.Starts.tendsto h.st)

/-- **The walls and the ray of a plan as three paths of the plane field.** -/
theorem exists_tri (hp : p.sector K) {u : StrictPlan} (hu : u.valid) :
    ∃ (γ : WPField p.r → Fin 3 → Ray) (e : WPField p.r → Fin 2 → PlaneRay) (j : WPField p.r → Fin 2 → ℤ) (γ₂ : WPField p.r → Fin 2 → Ray),
      N29_8Fin.Smp (wpField p.r) p ![π / 2, 3 * π / 2] (fun x => x.rep) γ₂ e j ∧
      Tri (wpField p.r) p γ (fun x => e x 0) (nu e j) (fun x => (run u p (sectorField p x)).e) (fun x => j x 0) ∧
      (∀ k, N40_2RepGrm.Local fun x => γ x k) ∧ (∀ᵐ x ∂wpField p.r, ∀ k, N25_1Fin.Rg p ⊤ (γ x k)) ∧
      (∀ᵐ x ∂wpField p.r, ∀ k m t, ∃ w ∈ (γ x k m).trace t, w ≠ 0) ∧
      ∀ᵐ x ∂wpField p.r, sectorField p x = gr p (fun x => x.rep) j x ∧ walls p x = ((e x 0).sequence, (nu e j x).sequence) := by
  have hg := hp.2.2.1
  have hk := sector_q_lt hp
  have hr := N21_2.seed_r_pos hg
  have hF := choice_jointDisk (p := p) hg.1
  obtain ⟨γ₀, e₀, j₀, S₀, hw⟩ := exists_walls_smp hp (3 * π / 2)
  have S := smp_rep hg S₀
  set e : WPField p.r → Fin 2 → PlaneRay := fun x => e₀ x.rep
  set j : WPField p.r → Fin 2 → ℤ := fun x => j₀ x.rep
  let R : WPField p.r → PlaneRay := fun x => (run u p x.rep).e
  have hfl : ∀ᵐ x ∂wpField p.r, N40_2RepGrm.Fl (R x) := N40_3Fin.ae_fl hp hF hu
  have hsf : ∀ᵐ x ∂wpField p.r, sectorField p x = gr p (fun x => x.rep) j x ∧
      walls p x = ((e x 0).sequence, (nu e j x).sequence) ∧ (run u p (sectorField p x)).e = (R x).addIndex (-(j x 0)) := by
    filter_upwards [hw, shiftStep K p u hp hu] with x h1 h2
    refine ⟨h1.1, Prod.ext h1.2.1 h1.2.2, ?_⟩
    have e1 : sectorField p x = shift x.rep (((-(j x 0) : ℤ) : ℝ) * p.r) := by
      rw [h1.1]; show shift x.rep _ = _; push_cast; rfl
    rw [e1, h2]; rfl
  obtain ⟨f, hf, hfg, hfe⟩ := N40_3Fin.exists_runM hp hF hu
  have hRm : AEMeasurable R (wpField p.r) := ⟨f, hf, hfe⟩
  let γ : WPField p.r → Fin 3 → Ray := fun x => ![γ₀ x.rep 0, γ₀ x.rep 1, (R x).sequence]
  have hloc : ∀ k, N40_2RepGrm.Local fun x => γ x k := fun k => by
    fin_cases k
    · exact local_smp S 0
    · exact local_smp S 1
    · exact fun O W N h0 hW hN => N40_2Rep.ray_loc hp hF hu hfl h0 hW hN
  refine ⟨γ, e, j, fun x => γ₀ x.rep, S, ⟨hg, hk, S.map_e 0, S.meas_e 0, S.aem_nu, ?_, ?_, ?_, ?_, ?_⟩, hloc, ?_, ?_,
    hsf.mono fun x h => ⟨h.1, h.2.1⟩⟩
  · exact (aem_add hRm (S.int 0).neg).congr (hsf.mono fun x h => h.2.2.symm)
  · exact S.nice.mono fun x h => h 0
  · filter_upwards [S.nice] with x h
    exact ⟨e x 1, _, rfl, h 1⟩
  · filter_upwards [hfl, hsf] with x h1 h2
    rw [h2.2.2]; exact thr_add (thr_of_fl h1) _
  · filter_upwards [S.seq, hsf] with x h1 h2
    refine ⟨h1 0, ?_, ?_⟩
    · show γ₀ x.rep 1 = _
      rw [show γ₀ x.rep 1 = _ from h1 1]
      unfold nu; rw [PlaneTurn.addIndex_addIndex]; congr 2; ring
    · show (R x).sequence = _
      rw [h2.2.2, PlaneTurn.addIndex_addIndex, neg_add_cancel, N26_1Fin.addIndex_zero]
  · filter_upwards [S.nice, S.seq, hfl] with x h1 h2 h3 k
    fin_cases k
    · show N25_1Fin.Rg p ⊤ (γ₀ x.rep 0)
      rw [show γ₀ x.rep 0 = _ from h2 0]; exact N25_1Fin.rg_plane (h1 0).1.full _
    · show N25_1Fin.Rg p ⊤ (γ₀ x.rep 1)
      rw [show γ₀ x.rep 1 = _ from h2 1]; exact N25_1Fin.rg_plane (h1 1).1.full _
    · exact h3.rg
  · have nt : ∀ {a : PlaneRay} (i : ℤ), Fine a → ∀ m t, ∃ w ∈ ((a.addIndex i).sequence m).trace t, w ≠ 0 := fun i ha m t =>
      ⟨_, mem_insert_of_mem _ ⟨t, mem_Iic.2 le_rfl, rfl⟩, ha.ne _⟩
    filter_upwards [S.nice, S.seq, hfl] with x h1 h2 h3 k
    fin_cases k
    · show ∀ m t, ∃ w ∈ (γ₀ x.rep 0 m).trace t, w ≠ 0
      rw [show γ₀ x.rep 0 = _ from h2 0]; exact nt _ (h1 0).2
    · show ∀ m t, ∃ w ∈ (γ₀ x.rep 1 m).trace t, w ≠ 0
      rw [show γ₀ x.rep 1 = _ from h2 1]; exact nt _ (h1 1).2
    · exact h3.nontrivial

end IGBlueprint.Lib.N40_4Fin
