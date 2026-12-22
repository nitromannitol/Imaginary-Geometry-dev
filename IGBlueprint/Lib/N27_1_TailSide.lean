import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_3_RealWindow
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_1_StrictSide

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem TailSide {a : Passage} {s T : ℝ} {e : Side} {f : Flattening}
    (ha : a.isolatedIn (a.I ∩ Iic T) s) (ht : s < T) (hf : f.straight a s)
    {z : ℕ → ℂ} (hs : ∀ᶠ n in atTop, e.sign * (f.F (z n)).im < 0)
    {K : Set ℂ} (hv : Convex ℝ K) (hI : Complex.I ∈ K) {g : ℕ → ℂ → ℂ}
    (hsh : ∀ V ∈ 𝓝 (a.pos s), ∀ᶠ n in atTop, MapsTo (g n) K V)
    (hc : ∀ᶠ n in atTop, ContinuousOn (g n) K ∧ g n Complex.I = z n ∧
      ∀ w ∈ K, 0 < w.im → g n w ∉ a.earlier T) :
    ∀ᶠ n in atTop, ∀ w ∈ K, 0 < w.im → 0 < e.sign * (-f.F (g n w)).im := by
  have h1 := N27_3.real_window ha ht hf
  filter_upwards [hsh _ h1, hc, hs] with n hm hcn hsn
  obtain ⟨hcg, hgI, hd⟩ := hcn
  exact StrictSide hv hI hcg (by rw [hgI]; exact hsn) (fun w hw => hm hw) hd

end IGBlueprint.Lib.N27_1
