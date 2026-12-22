import IGBlueprint.Lib.N27_3RaySupport
import IGBlueprint.Lib.N25_6SeparatedCuts
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N30_2Cpl
import IGBlueprint.Lib.N27_1_RegularPairs

/-!
The tip of each receiver ray is not on the frame at rational times.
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

theorem interiorTips (d : Background) (P : Measure Ω) [IsProbabilityMeasure P]
    {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {h : Ω → Fld d.U} {γ : Ω → Fin 2 → Ray}
    (hf : OrdinaryFamily d k P z θ h γ) :
    ∀ᵐ x ∂P, ∀ (i : Fin 2) (n : ℕ) (q : ℚ),
      (q : ℝ) ≤ Ray.endTime (around d.U (z i)) (γ x i) n →
      (γ x i n).X q ∈ Ioo 0 fullTurn := by
  refine ae_all_iff.2 fun i => ?_
  have hE := (N25_1.ordinaryFamily_ray_regularity hf N25_1.n22_1_hyp).2.2 i
  obtain ⟨hk, hfits, _, _, hSam, _⟩ := hf
  set p : Seed := .flow k 0 0 with hpd
  have hp : p.good := ⟨hk.1, by
    simp [p, Seed.flow]
    linarith [hk.2]⟩
  have hq : p.q < 4 := by
    change k < 4
    exact hk.2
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
    have h3 : ∀ᵐ x ∂P, e x ∈ N20_0.planeCont :=
      ae_of_ae_map (p := fun a : PlaneRay => a ∈ N20_0.planeCont) hfst.1
        (hfst.2.symm ▸ (N24_5.planeLaw_rayLaw hp).2.1.mono fun a ha => by
          have hl : Continuous a.U := by
            refine continuous_iff_continuousAt.2 fun t => ?_
            exact (ha.1 (t + 1)).2.1.continuousAt (Iic_mem_nhds (by linarith))
          exact ⟨⟨hl, by
            exact continuous_iff_continuousAt.2 fun t =>
              (ha.1 (t + 1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith))⟩, ha.2.1⟩)
    have h4 : ∀ᵐ x ∂P, ∀ s : ℚ, (e x).X s ∈ Ioo 0 (2 * π) :=
      ae_of_ae_map (p := fun a : PlaneRay => ∀ s : ℚ, a.X s ∈ Ioo 0 (2 * π)) hfst.1
        (hfst.2.symm ▸ rayLaw_rational_separated p hp)
    filter_upwards [h3, h4, hseq] with x hc hx hs n q hqn
    obtain ⟨j, _, hγx⟩ := hs
    change γ x i = _ at hγx
    have he : γ x i = turnedRay j (e x) := by
      rw [hγx]
      funext m
      show ((e x).addIndex j).exitRay (exhauster ⊤ m)
        = (N20_0.planeContinuous ((e x).addIndex j)).exitRay (exhauster ⊤ m)
      rw [N25_1.planeContinuous_eq_of_cont (turned_cont hc j)]
    have hη : Continuous ((e x).addIndex j).η := (turned_cont hc j).1.2
    rw [he] at hqn ⊢
    have hb : turnedRay j (e x) n
        = ((e x).addIndex j).absolute (((e x).addIndex j).exitTime (exhauster ⊤ n)) := by
      show (N20_0.planeContinuous ((e x).addIndex j)).exitRay (exhauster ⊤ n) = _
      rw [N25_1.planeContinuous_eq_of_cont (turned_cont hc j)]
      rfl
    have hT : (turnedRay j (e x) n).exitTime (exhauster ⊤ n)
        = ((e x).addIndex j).exitTime (exhauster ⊤ n) := by
      rw [hb]
      exact N30_2Cpl.exitTime_absolute_self hη _
    replace hqn : (q : ℝ) ≤ ((e x).addIndex j).exitTime (exhauster ⊤ n) := hT ▸ hqn
    rw [hb]
    show (e x).X (min (((e x).addIndex j).exitTime (exhauster ⊤ n)) q) ∈ Ioo 0 (2 * π)
    rw [min_eq_right hqn]
    exact hx q
  · have hS := hSam i
    simp only [RaySample, htop, ↓reduceIte] at hS
    obtain ⟨hzU, _, hLaw⟩ := hS
    have hprop : properData (around d.U (z i)) (fun w => d.m (w + z i) + θ i * p.σ) :=
      N25_1.properData_around hfits.1 hfits.2.1 htop hzU (θ i * p.σ)
    refine ae_all_iff.2 fun n => ?_
    have hv := ((N27_1.exhausts_exhauster N25_1.n22_1_hyp hp hprop).1 n).1
    have hl := N27_1.hasLawOn_maximal N25_1.n22_1_hyp hp hprop n
    have h2 : ∀ᵐ y ∂(maximal p (around d.U (z i))
          (fun w => d.m (w + z i) + θ i * p.σ)).map (fun x => (x.1 n, x.2)),
        ∀ s : ℚ, (s : ℝ) ≤ y.1.exitTime (exhauster (around d.U (z i)) n) →
          y.1.X s ∈ Ioo 0 (2 * π) := by
      rw [hl.2]
      exact proper_rational_separated _ hp hprop hv
    have h5 := ae_of_ae_map (p := fun v => ∀ s : ℚ,
        (s : ℝ) ≤ (v.1 n).exitTime (exhauster (around d.U (z i)) n) →
          (v.1 n).X s ∈ Ioo 0 (2 * π)) hLaw.1
      (hLaw.2.symm ▸ (ae_of_ae_map hl.1 h2))
    filter_upwards [h5] with x hx q hqn
    exact hx q hqn

end IGBlueprint.Lib.N27_3
