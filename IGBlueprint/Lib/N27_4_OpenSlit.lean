import IGBlueprint.Lib.N27_4_HullEscape
import IGBlueprint.Lib.N27_4_SlitInverse
import IGBlueprint.Lib.N27_4Hull
import IGBlueprint.S25Bank

/-! The inverse slit map as a chart of the open bank (Node 27.4, card 123). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem open_slit {a : Stage} (ha : InnerStage a) {s : ℝ≥0} (hs : 0 < s)
    {F : ℂ → ℂ} (he : EqOn F (a.unzip s) H) {r : ℝ} (hr : 0 < r) :
    bankChart (H \ a.track s) r F := by
  obtain ⟨d1, d2, d3, d4, d5, -, -, -⟩ := slit_inverse ha hs
  have hsub : halfDisk r ⊆ H := inter_subset_left
  have hK : IsCompact (a.track s) :=
    isCompact_Icc.image_of_continuousOn (N2_5.continuous_eta_of_generated ha.1).continuousOn
  refine ⟨hr, (d1.mono hsub).congr (he.mono hsub),
    (d2.injOn.mono hsub).congr (he.mono hsub).symm, fun z hz => ?_, fun x _ L hL hc => ?_⟩
  · have h1 := d2.mapsTo (hsub hz)
    rw [he (hsub hz)]
    exact ⟨h1.1, fun h2 => h1.2 (inter_subset_fillH ⟨h1.1, h2⟩)⟩
  · have h1 := escape_hull hK d2.mapsTo d3 d4 d5 x hL hc
    filter_upwards [nhdsWithin_mono _ hsub h1, eventually_mem_nhdsWithin] with w h2 hw
    rw [he (hsub hw)]
    exact h2

theorem slit_in_window {a : Stage} (ha : InnerStage a) {s : ℝ≥0} (hs : 0 < s)
    {V : Window} (hv : a.η s ∈ points V) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ MapsTo (a.unzip s) (halfDisk q) ((H \ a.track s) ∩ points V) := by
  obtain ⟨-, d2, -, -, -, -, d7, -⟩ := slit_inverse ha hs
  have h1 : a.unzip s ⁻¹' points V ∈ 𝓝[H] (0 : ℂ) := d7 (V.isOpen.mem_nhds hv)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 h1
  obtain ⟨q, hq0, hq⟩ := exists_rat_btwn hε
  refine ⟨q, hq0, fun z hz => ⟨?_, hb ⟨ball_subset_ball hq.le hz.2, hz.1⟩⟩⟩
  have h2 := d2.mapsTo hz.1
  exact ⟨h2.1, fun h3 => h2.2 (inter_subset_fillH ⟨h2.1, h3⟩)⟩

end IGBlueprint.Lib.N27_4
