import IGBlueprint.Lib.N46_3FinPck
import IGBlueprint.Lib.N46_3FinAsm
import IGBlueprint.Lib.N48_4FinEnt
import IGBlueprint.Lib.N41_1FinDefs

/-!
# Node 46.3: the entrance in the strip

`endStep`: from the whole-plane ray of 34.2 and node 45.1 one gets every clause of `inwardGraph`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {p : Seed} {z : ℕ → ℂ} {g : WPField p.r}

/-- The entrance rays are generated and transient. -/
theorem ent_facts {q : Seed} (hq : q.good) : ∀ᵐ x ∂entrance q, x.1.generated ∧ N29_1.TipProps x.1 := by
  have hQ : ∀ᵐ e ∂q.rayLaw, e.generated ∧ N29_1.TipProps e := by
    filter_upwards [(N24_5.planeLaw_rayLaw hq).2.1, (N20_1.n20_1_from_planeLaw q.q q.ρ q.μ hq.1 hq.2 (N20_0.exists_planeLaw hq.1 hq.2)).2] with e he ht
    exact ⟨he.1, N24_5.continuous_η_of_generated he.1, (he.1 0).1, N24_5.tendsto_cobounded_of_pt ht⟩
  rw [← N24_5.Closed.map_fst_entrance hq] at hQ
  exact ae_of_ae_map measurable_fst.aemeasurable hQ

theorem graph_of_version {q : Seed} (hq : q.good) (h : PlaneVersion q (planeVersion q)) : PlaneGraph q := by
  refine ⟨measurable_snd.aemeasurable, N24_5.pathM ∘ planeVersion q, N24_5.measurable_pathM.comp h.1, ?_⟩
  filter_upwards [h.2, ent_facts hq] with x h1 h2
  show N24_5.pathM (planeVersion q x.2) = x.1.path
  rw [h1]
  exact (N24_5.path_eq_pathM (N24_5.mem_regSet h2.1 h2.2.infty)).symm

theorem reduce_back {r r' : ℝ} (hr : 0 < r) (h : r = r') (x : WPField r) : reduceField r (reduceField r' x.rep).rep = x := by
  subst h
  rw [N21_2.reduce_rep hr, N21_2.reduce_rep hr]

/-- **The canonical version is the ray.** -/
theorem version_ae (hp : p.sector K) {X : WPField p.r → PlaneRay}
    (hX : HasLawOn (wpField p.r) (fun g => (X g, exteriorCoordinate p K g)) (entrance (p.exteriorSeed K))) :
    PlaneVersion (p.exteriorSeed K) (planeVersion (p.exteriorSeed K)) ∧
    ∀ᵐ g ∂wpField p.r, planeVersion (p.exteriorSeed K) (exteriorCoordinate p K g) = X g := by
  have hr := r_pos hp
  have hpr : IsProbabilityMeasure (wpField p.r) := (N22_1Fin.isWPField_wpField hr).1
  have hF := N48_4Fin.reduce_law hr (ext_r hp).symm
  have hXm : AEMeasurable X (wpField p.r) := measurable_fst.comp_aemeasurable hX.1
  have hR : Recovers (wpField p.r) (fun g : WPField p.r => reduceField (p.exteriorSeed K).r g.rep) X := by
    refine ⟨hF.1, hXm.mk X ∘ fun y => reduceField p.r y.rep, hXm.measurable_mk.comp ((N21_2.measurable_reduce _).comp
      (N21_2.measurable_rep (by rw [ext_r hp]; exact hr))), ?_⟩
    filter_upwards [hXm.ae_eq_mk] with g h
    show hXm.mk X (reduceField p.r (reduceField _ g.rep).rep) = X g
    rw [reduce_back hr (ext_r hp).symm, h]
  have hV := N48_4Fin.version_of (ext_good hp) hX hF hR
  refine ⟨hV, ?_⟩
  have h4 := hV.2
  rw [← hX.2] at h4
  exact ae_of_ae_map hX.1 h4

/-- The driver and the separator of one field. -/
theorem Geo.marks (h : Geo K p z g) : (strp K p g).drives (drv (strp K p g)) ∧
    (strp K p g).separator (drv (strp K p g)) (sep (strp K p g)) := by
  obtain ⟨-, ⟨w, hw, -⟩, h3⟩ := N45_1Fin.n45_1 _ h.valid
  have h1 : (strp K p g).drives (drv (strp K p g)) := Classical.epsilon_spec ⟨w, hw⟩
  obtain ⟨v, hv, -⟩ := (h3 _ h1).2 (h.mark _ h1)
  exact ⟨h1, Classical.epsilon_spec (p := (strp K p g).separator (drv (strp K p g))) ⟨v, hv⟩⟩

/-- **The marks of one ray.** -/
theorem Geo.ray (h : Geo K p z g) {x : PlaneRay} (hx : (chn K p g).inverts x) (hg : x.generated) :
    x.marksInward (highStrip K p g.rep) ∧ (highStrip K p g.rep).map expPacked = x.path.map invert := by
  obtain ⟨hw, hv⟩ := h.marks
  have hc := hw.1
  obtain ⟨j, h1, h2, h3⟩ := ray_eq h.valid hw hv hx hg
  have h4 : (rpt (strp K p g)).packedPath = highStrip K p g.rep := packed_lin h.ends hc
  refine ⟨⟨j, ?_⟩, ?_⟩
  · dsimp only
    rw [h1, h2, h3]
    exact ⟨h4, rpt_valid h.valid hc, rpt_time hc, rpt_drives hw, rpt_separator hc hv⟩
  · rw [← h4]; exact phys_lin h.valid hc h1

/-- **The entrance in the strip.** -/
theorem endStep : EndStep := by
  intro K p z hK hp hM hG X hX hXi
  have hq := ext_good hp
  obtain ⟨hV, hVe⟩ := version_ae hp hX
  have hPG := graph_of_version hq hV
  have hgen : ∀ᵐ g ∂wpField p.r, (X g).generated := by
    have := ent_facts hq
    rw [← hX.2] at this
    exact (ae_of_ae_map hX.1 this).mono fun g h => h.1
  refine ⟨hq, ?_, ext_r hp, ?_, hV, hPG, ⟨aemeasurable_id, ?_⟩, ?_, ?_, fun U m hU => ?_⟩
  · have h1 : chi p.q = -chi K := by rw [hp.2.1]; exact N41_1Fin.chi_dual (by linarith [hp.1])
    show 2 * chi K + ((p.exteriorSeed K).r / fullTurn - chi K) = p.r / fullTurn - chi p.q
    rw [ext_r hp, h1]; ring
  · rfl
  · exact ⟨hM.curve.mk _, hM.curve.measurable_mk, hM.curve.ae_eq_mk.mono fun g h => h.symm⟩
  · exact ⟨hX.1.congr (hVe.mono fun g e => Prod.ext e.symm rfl), by
      rw [← hX.2]; exact Measure.map_congr (hVe.mono fun g e => Prod.ext e rfl)⟩
  · filter_upwards [hVe, hgen, hXi, hG] with g h1 h2 h3 h4
    rw [h1]; exact h4.ray h3 h2
  · obtain ⟨n1, -, -, n2⟩ := N22_1Fin.n22_1_of (p.exteriorSeed K) U m hq hU
    exact ⟨n2 hPG, fun V O hV' hO hVO => ((n1 V hV').2.2 O hO hVO).2 hPG⟩

end IGBlueprint.Lib.N46_3Fin
