import IGBlueprint.Lib.N27_3PanelTips
import IGBlueprint.Lib.N26_3_ProperSample
import IGBlueprint.Lib.N26_1GeometricRead

/-!
Every stage of each receiver ray is geometric up to its exit.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items
  IGBlueprint.Lib.N27_1.Q025.Items.Versions

variable {k : ℝ}
variable {Ω : Type} [MeasurableSpace Ω]

theorem rayGeometry (d : Background) (P : Measure Ω) [IsProbabilityMeasure P]
    {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {h : Ω → Fld d.U} {γ : Ω → Fin 2 → Ray}
    (hf : OrdinaryFamily d k P z θ h γ) :
    ∀ᵐ x ∂P, ∀ (i : Fin 2) (n : ℕ),
      (γ x i n).geometricTo (Ray.endTime (around d.U (z i)) (γ x i) n) := by
  refine ae_all_iff.2 fun i => ?_
  obtain ⟨hk, hfits, _, _, hSam, _⟩ := hf
  set p : Seed := .flow k 0 0 with hpd
  have hp : p.good := ⟨hk.1, by
    simp [p, Seed.flow]
    linarith [hk.2]⟩
  by_cases htop : d.U = ⊤
  · have hS := hSam i
    simp only [RaySample, htop, ↓reduceIte] at hS
    obtain ⟨_, _, e, heLaw, hseq⟩ := hS
    have hfst : HasLawOn P e p.rayLaw := by
      refine ⟨heLaw.1.fst, ?_⟩
      have h := congrArg (fun m => m.map Prod.fst) heLaw.2
      rw [N24_5.map_fst_entrance hp,
        AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable heLaw.1] at h
      exact h
    have har : around d.U (z i) = ⊤ := by simp [around, htop]
    rw [har]
    have h3 : ∀ᵐ x ∂P, (e x).generated ∧ e x ∈ N20_0.planeCont :=
      ae_of_ae_map (p := fun a : PlaneRay => a.generated ∧ a ∈ N20_0.planeCont) hfst.1
        (hfst.2.symm ▸ (N24_5.planeLaw_rayLaw hp).2.1.mono fun a ha => by
          have hl : Continuous a.U := by
            refine continuous_iff_continuousAt.2 fun t => ?_
            exact (ha.1 (t + 1)).2.1.continuousAt (Iic_mem_nhds (by linarith))
          exact ⟨ha.1, ⟨hl, by
            exact continuous_iff_continuousAt.2 fun t =>
              (ha.1 (t + 1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith))⟩, ha.2.1⟩)
    filter_upwards [h3, hseq] with x hx hs n
    obtain ⟨j, _, hγx⟩ := hs
    change γ x i = _ at hγx
    have hc := hx.2
    have he : γ x i = turnedRay j (e x) := by
      rw [hγx]
      funext m
      show ((e x).addIndex j).exitRay (exhauster ⊤ m)
        = (N20_0.planeContinuous ((e x).addIndex j)).exitRay (exhauster ⊤ m)
      rw [N25_1.planeContinuous_eq_of_cont (turned_cont hc j)]
    have hη : Continuous ((e x).addIndex j).η := (turned_cont hc j).1.2
    rw [he]
    have hb : turnedRay j (e x) n
        = ((e x).addIndex j).absolute (((e x).addIndex j).exitTime (exhauster ⊤ n)) := by
      show (N20_0.planeContinuous ((e x).addIndex j)).exitRay (exhauster ⊤ n) = _
      rw [N25_1.planeContinuous_eq_of_cont (turned_cont hc j)]
      rfl
    have hT : Ray.endTime ⊤ (turnedRay j (e x)) n
        = ((e x).addIndex j).exitTime (exhauster ⊤ n) := by
      show (turnedRay j (e x) n).exitTime (exhauster ⊤ n) = _
      rw [hb]
      exact N30_2Cpl.exitTime_absolute_self hη _
    rw [hT, hb]
    exact N26_1.geometricTo_absolute (N26_1.geometricTo_addIndex (hx.1 _) j)
  · have hu : d.U ≠ ⊤ := htop
    obtain ⟨_, _, _, h⟩ := N26_3.proper_sample hk hfits hu (hSam i)
    filter_upwards [h] with x hx n
    exact (hx n).2

end IGBlueprint.Lib.N27_3
