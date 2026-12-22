import IGBlueprint.Lib.N30_1DiskEmbedding
import IGBlueprint.Lib.N25_6JordanEnds
import IGBlueprint.Lib.N5_4ChartCollar
import IGBlueprint.Lib.N27_3_RealWindow
import IGBlueprint.Lib.N27_1_FlatFace
import IGBlueprint.Lib.N27_1_FaceMap
import IGBlueprint.Lib.N27_1_FaceAccess

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open InteractingSLE.WangWu (jordanIn)
open N30_1Arc

theorem AccessExists {a : Passage} {s T : ℝ} {e : Side}
    (ha : a.isolatedIn (a.I ∩ Iic T) s) (ht : s < T)
    {z : ℕ → ℂ} (hz : a.approaching s e z) :
    ∃ (F : ℂ → ℂ) (xs ys : ℕ → ℝ), accessAt F (a.earlier T) (a.pos s) ∧
      Tendsto xs atTop (𝓝 0) ∧ Tendsto ys atTop (𝓝 0) ∧ (∀ n, 0 < ys n) ∧
      ∀ᶠ n in atTop, F ((xs n : ℂ) + ys n * Complex.I) = z n := by
  obtain ⟨hzt, f, hf, hs⟩ := hz
  obtain ⟨Γ, U, hJ, hU, hp, ⟨b, hb, hpb⟩, hmem⟩ := FlatFace f e
  have hfs : f.F (a.pos s) = 0 := hf.2.1
  have hsymm : f.F.symm 0 = a.pos s := by rw [← hfs, Homeomorph.symm_apply_apply]
  rw [hsymm] at hp hpb
  obtain ⟨F, hF⟩ := FaceMap hJ hU hp hb hpb
  have hacc := FaceAccess (K := a.earlier T) hfs hmem hF (N27_3.real_window ha ht hf)
  have hnear : ∀ᶠ n in atTop, ‖f.F (z n)‖ < 1 := by
    have h : Tendsto (fun n => ‖f.F (z n)‖) atTop (𝓝 ‖f.F (a.pos s)‖) :=
      ((f.F.continuous.tendsto _).comp hzt).norm
    rw [hfs, norm_zero] at h
    exact h.eventually (gt_mem_nhds one_pos)
  have hzU : ∀ᶠ n in atTop, z n ∈ U := (hs.and hnear).mono fun n h => (hmem _).2 h
  obtain ⟨w, hw0, hwpos, hwF⟩ := hF.2.2.2.2.2 z hzt hzU
  refine ⟨F, fun n => (w n).re, fun n => (w n).im, hacc, ?_, ?_, hwpos,
    hwF.mono fun n h => by rw [Complex.re_add_im]; exact h⟩
  · have h := (Complex.continuous_re.tendsto 0).comp hw0
    simpa [Function.comp_def] using h
  · have h := (Complex.continuous_im.tendsto 0).comp hw0
    simpa [Function.comp_def] using h

end IGBlueprint.Lib.N27_1
