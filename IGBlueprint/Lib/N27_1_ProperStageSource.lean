import IGBlueprint.S22
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N27_1_ReadFinal
import IGBlueprint.Lib.N27_1_ProperPicture
import IGBlueprint.Lib.N27_1History
import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N26_1GeometricRead

/-! Node 27.1, piece 9.05: a proper stage source on a proper domain. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items

variable {Ω : Type} [MeasurableSpace Ω] {k : ℝ} {d : Exp Ω}

theorem properStageSource (hk : flowing k) (seven : I7 k) (eight : I8 k)
    (hd : d.valid k) (hu : d.b.U ≠ ⊤) (n : ℕ) :
    ∃ J, StageSource d k n J := by
  have hfam := hd.1.2
  obtain ⟨hzU, hγ, hlaw⟩ := hfam.2.2.2.1 0
  rw [if_neg hu] at hlaw
  set p := Seed.flow k 0 0 with hp
  set V := ctr d with hV
  set c := d.θ * p.σ with hc
  set m : ℂ → ℝ := fun w => d.b.m (w + d.z 0) + c with hm
  have hgood : p.good := N26_1.flow_seed_good hk
  have hprop : properData V m :=
    N25_1.properData_around hfam.1.1 hfam.1.2.1 hu hzU c
  have h22 := n22_1 p V m hgood hprop
  obtain ⟨hex, hmax, -⟩ := h22.2
  have hexh : Exhausts V (exhauster V) := Classical.epsilon_spec hex
  have hM : Maximal p V m (exhauster V) (maximal p V m) :=
    Classical.epsilon_spec (hmax _ hexh).exists
  have hwin : exitWindow (exhauster V n) V := (hexh.1 n).1
  set J := exitJoint p m (exhauster V n) V with hJ
  have hpres : ExitPrescription p m (exhauster V n) J :=
    Classical.epsilon_spec (h22.1 _ hwin).1.exists
  have hn := hM.2.2 n
  have hlaw' : HasLawOn d.P (fun x => (d.γ x 0, centred d k (d.h x))) (maximal p V m) := hlaw
  have heval : Measurable fun x : Ray × Fld V => (x.1 n, x.2) :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk measurable_snd
  have hJmap : d.P.map (fun x => (d.γ x 0 n, centred d k (d.h x))) = J := by
    rw [hJ, ← hn.2, ← hlaw'.2, AEMeasurable.map_map_of_aemeasurable heval.aemeasurable hlaw'.1]
    rfl
  refine ⟨J, ⟨?_, ?_⟩, fun τ hτ => ?_⟩
  · rw [hJmap]
  · have hpair : AEMeasurable (fun x => (d.γ x 0 n, centred d k (d.h x))) d.P :=
      (heval.comp_aemeasurable hlaw'.1 :)
    have horb : orbitStage d n 0 = fun x => d.γ x 0 n := by
      funext x
      unfold orbitStage
      rw [ite_self, planeRay_addIndex_zero]
    have hfst : J.map Prod.fst = d.P.map (orbitStage d n 0) := by
      rw [← hJmap, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair, horb]
      rfl
    rw [hfst]
    exact Measure.absolutelyContinuous_of_le
      (Measure.le_sum (fun l : ℤ => d.P.map (orbitStage d n l)) 0)
  · have hread := (readFinal hk seven eight).1 V (exhauster V n) m J τ hprop hwin hpres hτ
    exact properPicture hk hprop hwin hpres hτ hread

end Items

end IGBlueprint.Lib.N27_1.Q025
