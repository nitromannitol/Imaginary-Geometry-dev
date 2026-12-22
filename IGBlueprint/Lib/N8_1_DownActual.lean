import IGBlueprint.Lib.N8_1_DownMeas
import IGBlueprint.Lib.N8_1_DownChart
import IGBlueprint.Lib.N8_1_FullChart
import IGBlueprint.Lib.N8_2From73
import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N8_2CodeCont

/-! 8.1/123: the coded downward arc is the actual one -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem DownActual {k : ℝ} (hk : ordinary k) (s : Side) {u : Wall} (hu : u.valid) (φ : Curve → ℝ) :
    let A := upPass k s u
    ∀ᵐ h ∂(passWord k s u).field k,
      downPay8 k s φ (((A h).arc,(A h).remaining),(A h).noise) = φ (A h).downArc := by
  intro A
  obtain ⟨-, hP, hgood, -, hfresh, -⟩ := N7_3.n7_3_strict k s u hk hu
  haveI := hP
  have hv : ∀ᵐ h ∂(passWord k s u).field k, (upPass k s u h).down.data.valid :=
    hgood.mono fun h hh => N7_2Algebra.Wall.valid_flip hh.1.2.2.2.2.2.2.1.1
  have hpass := N8_2From73.ae_codedArc_pass hk s.opp
    (prior := fun h => (upPass k s u h).endHistory) (fun h => (upPass k s u h).down)
    (fun _ => rfl) (fun _ => rfl) hv hfresh
  filter_upwards [hgood, hpass] with h hh hp
  have harc : N8_2From73.arcCode k ((s, (A h).remaining), (A h).noise) = (A h).down.arc :=
    hp _ (Nat.lt_succ_self _)
  unfold downPay8
  rw [harc]
  apply congrArg φ
  unfold Pass.downArc
  refine curve_map_congr_trace fun z hz => ?_
  have hz' : z ∈ closure half := hh.2.1.2.1.2.2 hz
  have hfree : Free8 s (A h).arc := ⟨hh.1.2.2.1, hh.1.2.1, hh.1.2.2.2.1⟩
  change N42_1ChartRead.eval (downCode8 s (A h).arc) (N6_3Inv.foldS z)
    = (A h).retained.chart (exchange z)
  rw [foldS_eqOn hz', id_eq]
  unfold N42_1ChartRead.eval
  rw [dif_pos hz']
  exact (DownChart s).2 _ hfree _

end IGBlueprint.Lib.N8_1StageAlign
