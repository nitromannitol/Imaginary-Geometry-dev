import IGBlueprint.Lib.N40_3FinRecTra
import IGBlueprint.Lib.N40_3FinRecCor

/-!
# Node 40.3: the pair of a run at a later time continues every ray with the same state

`sums_of`: the words of a stage have the sums which `core` needs. `Held.same`: two rays with one state have one past.
`Inv.later`, `Inv.cnt`: the state and the disk pair of a run at a time after its last change; they continue every ray which
holds this state.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N29_1 (cutExteriorField)
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem)
open IGBlueprint.Lib.N22_1Fin (SamePast)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {g : PlaneField} {S : List (ℝ × ℤ)} {j : ℕ} {θ K : ℝ}
  {c : HeldRay} {x : St × DiskField} {y : St} {e e' : PlaneRay}

theorem sums_of (hs : N40_2Rep.Stage p S j θ) (hp : p.sector K) (hq : turnSum S = p.ρ) {a : CircleWord} (hS : shape a = S)
    (ho : a.ordered) : Sums p a := by
  refine ⟨(hs.strict hp hS ho).legal, hs.shp.total hS, ?_⟩
  have h1 : ∑ i, a.ρ i * a.offset i = 2 * π * turnSum S := by
    subst hS
    unfold turnSum shape
    rw [List.map_map, ← Fin.sum_univ_getElem, Finset.mul_sum]
    refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => ?_
    simp [CircleWord.ρ, CircleWord.offset, CircleWord.turns]
    ring
  rw [h1, hq]; ring

/-- Two rays with one state have one past. -/
theorem Held.same (h : Held S j y e) (h' : Held S j y e') : SamePast e' e y.2.2.1 := by
  have hU : EqOn e'.U e.U (Iic y.2.2.1) := fun t ht => by
    have h1 := h.U t; have h2 := h'.U t
    rw [min_eq_left ht] at h1 h2; rw [← h1, ← h2]
  refine ⟨hU, fun t ht => ?_, fun t ht => ?_⟩
  · have h1 := h.X t; have h2 := h'.X t
    rw [min_eq_left ht] at h1 h2; rw [← h1, ← h2]
  · rw [← N20_0.exteriorTipM_eq_generated h'.gen]
    exact N20_0.exteriorTipM_of_prefix h.gen (N20_0.continuous_of_generated h'.gen).1 fun r hr => congrArg cis (hU (hr.trans ht))

/-- The state of the run at the time `v` after its last change. -/
theorem Inv.later (h : Inv F p g S j θ c x) (hs : N40_2Rep.Stage p S j θ) (v : ℝ≥0) :
    Held S j (ctS S j v x.1 (rd F x)) c.e := by
  have h1 := Held.cut h.held hs.shp.lt h.ok.frm v
  rwa [h.ext] at h1

/-- **The pair of the run at a later time** continues every ray with the state of the run at this time. -/
theorem Inv.cnt (h : Inv F p g S j θ c x) (hs : N40_2Rep.Stage p S j θ) (v : ℝ≥0)
    (he : Held S j (ctS S j v x.1 (rd F x)) e) :
    Cnt p e (x.1.2.2.1 + v) (ctD p v (rd F x, x.2)) c.e (shift g (θ * p.σ)) := by
  have hr : radC (rd F x) = rd F x := radC_of_mem h.ok.frm.reg.cont
  have hl := Inv.later h hs v
  refine ⟨h.held.gen, Held.same he hl, fun u => ?_, ?_⟩
  · show ((radC (rd F x)).rest v).tip u = _
    rw [hr]
    have h1 : ∀ u : ℝ≥0, c.e.U ((ctS S j v x.1 (rd F x)).2.2.1 + u) = -((rd F x).rest v).W u := fun u => by
      show c.e.U (x.1.2.2.1 + v + u) = -(rd F x).W (v + u)
      rw [← h.driver, NNReal.coe_add, add_assoc]
    exact congrFun (N20_0.radial_geometry_of_cis (cis_inward h1)).2.2.2 u
  · show _ = restrictField punctured ((radC (rd F x)).rechart p.a p.σ p.b v x.2)
    rw [hr]
    exact cut_rechart h.held.gen p _ v _ h.fld (cis_inward h.driver)

end IGBlueprint.Lib.N40_3Fin
