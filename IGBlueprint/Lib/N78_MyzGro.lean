import IGBlueprint.Lib.N78_MyzTxt
import IGBlueprint.Lib.N78_MysTop
import IGBlueprint.Lib.N43_5FinWnd
import IGBlueprint.Lib.N29_8FinGro
import IGBlueprint.Lib.N26_2Hvalue

/-!
# Node 78.1, `WordStepT`: growth of the harmonic part

`growStep : GrowStep`. By `repStep` the conditional mean of the field is the function `g`; by node 26.2 (`N29_8Fin.chart_log`) it grows at most logarithmically along every bank
chart, and a chart of a component is a bank chart in every half disc, about every real point and at infinity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Myz
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxw

attribute [-instance] IGBlueprint.curveTopology

theorem bound_congr {f f' : ℂ → ℝ} {r : ℝ} (h : ∀ z ∈ halfDisk r, f z = f' z) (hf : N26_2.chartBound f r) : N26_2.chartBound f' r := fun u hu => by
  obtain ⟨C, hC, h1⟩ := hf u hu
  exact ⟨C, hC, fun z hz => h z ⟨hz.1, Metric.ball_subset_ball hu.2.le hz.2⟩ ▸ h1 z hz⟩

/-- **The mean grows slowly in every chart.** -/
theorem growStep : GrowStep := by
  intro p hp j σ zm zh hzm hzh Cn hCn S hS g hg
  have hrep := N78_Mys.repStep p hp j σ zm zh hzm hzh Cn hCn S hS g hg
  obtain ⟨⟨hharm, L', hL', hLe, hG⟩, -⟩ := hg
  set w := movingWord p j with hw
  have hm : Harmonic H (w.mean p.q) := N78_Msp.mean_harmonic p.q w
  have hP : IsProbabilityMeasure (w.field p.q) := N78_Mli.gff_prob hm
  have hA : ∀ᵐ h ∂w.field p.q, IsOpen (H \ recSet zm zh (L' h)) ∧ H \ recSet zm zh (L' h) ⊆ QuantumZipper.H :=
    Eventually.of_forall fun h => ⟨QuantumZipper.isOpen_H.sdiff (N78_Mys.closed_rec zm zh _), sdiff_subset⟩
  have hC : N26_2.ConditionalField (MeasurableSpace.comap L' inferInstance) (w.field p.q) (fun h : HField => h)
      (fun h => regular hWin (g (L' h))) := ⟨hL'.comap_le, ⟨hG.1, hG.2.1⟩, fun φ => N4_5M.condExp_of_greenGiven hG hA φ (N78_Mli.gff_int hm φ)⟩
  have hR : ∀ᵐ h ∂w.field p.q, Harmonic (H \ recSet zm zh (L' h)) (g (L' h)) ∧ Represents (regular hWin (g (L' h))) (H \ recSet zm zh (L' h)) (g (L' h)) := by
    filter_upwards [hLe, hharm, hrep] with h e h1 h2
    rw [e]
    exact ⟨h1, fun φ _ => h2 φ⟩
  have hgff : GFF (w.field p.q) (fun h : HField => h) (w.mean p.q) := N25_2.gff_gffLaw N37_3.hWin_adm (N78_Mli.loc_int hm)
  have key := N29_8Fin.chart_log (K := fun h => recSet zm zh (L' h)) (MeasurableSpace.comap L' inferInstance) ⟨⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩, N37_3.hWin_adm⟩ hm hgff hC
    (hR.mono fun h h1 => ⟨N78_Mys.closed_rec zm zh _, _, h1.1, h1.2⟩) (N37_3.mean_spec p.q w).2.1
  filter_upwards [key, hR, hLe] with h h1 h2 e
  rw [e] at h1 h2
  intro r F ⟨z₀, hz₀, hF⟩ s
  have hO : IsOpen (H \ recSet zm zh r) := QuantumZipper.isOpen_H.sdiff (N78_Mys.closed_rec zm zh _)
  have hV : IsComp (H \ recSet zm zh r) (connectedComponentIn (H \ recSet zm zh r) z₀) := ⟨z₀, hz₀, rfl⟩
  have hc := N43_5Fin.conf_of_ext hF
  have hv : ∀ f : ℂ → ℂ, SupercriticalConformalCovariance.IsConformalBijection f H (connectedComponentIn (H \ recSet zm zh r) z₀) →
      N26_2.chartBound (fun z => g r (f z)) s := fun f hf => by
    rcases le_or_gt s 0 with hs | hs
    · exact fun u hu => absurd (hu.1.trans hu.2) (not_lt.2 hs)
    · refine bound_congr (fun z hz => ?_) (h1 f s (N43_5Fin.bank_conf hO hV hf hs))
      exact N26_2.hvalue_eq (U := hWin) hO sdiff_subset h2.1 h2.2 (connectedComponentIn_subset _ _ (hf.2.mapsTo hz.1))
  exact ⟨hv _ hc, hv _ (N43_5Fin.conf_ivt hc)⟩

end IGBlueprint.Lib.N78_Myz
