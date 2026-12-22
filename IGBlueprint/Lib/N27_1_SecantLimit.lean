import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_2Turn

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem SecantLimit {b : Passage} {t : ℝ} (hb : b.localArc t) :
    ∀ᶠ v in 𝓝[<] t, Tendsto (b.arg v) (𝓝[<] t) (𝓝 (b.arg v t)) := by
  obtain ⟨d, hd, _, _, _, hlift⟩ := hb
  have hI : Ioo (t-d) t ∈ 𝓝[<] t := Ioo_mem_nhdsLT (by linarith)
  filter_upwards [hI] with v hv
  have hvI : v ∈ Icc (t-d) (t+d) := ⟨hv.1.le, by linarith [hv.2]⟩
  have htI : t ∈ Icc (t-d) (t+d) := ⟨by linarith, by linarith⟩
  have hp : (v, t) ∈ secantDomain (Icc (t-d) (t+d)) := ⟨hvI, htI, hv.2⟩
  have hmap : Tendsto (fun u => (v, u)) (𝓝[<] t)
      (𝓝[secantDomain (Icc (t-d) (t+d))] (v, t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (tendsto_const_nhds.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hv.2] with u hu
      exact ⟨hvI, ⟨le_trans hv.1.le hu.1.le, by linarith [hu.2]⟩, hu.1⟩
  exact (hlift.1 (v, t) hp).tendsto.comp hmap

end IGBlueprint.Lib.N27_1
