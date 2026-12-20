import IGBlueprint.Lib.N4_1ItoChart
import IGBlueprint.Lib.N4_1ItoMartingale

/-! Itô's formula for a stopped random chart, in martingale form.
Absolute integrability of the path drift and a bound on its total
variation suffice. The chart may depend on the driving signal. -/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {M Q G D H : ℝ≥0 → Ω → ℝ} {K C : ℝ}

theorem ChartPathData.trades {ω : Ω}
    (p : ChartPathData (M · ω) (Q · ω) (G · ω) (D · ω) (H · ω) K C)
    (hk : 0 ≤ K) (hc : 0 ≤ C) (hm : ∀ t, |M t ω| ≤ K)
    (hd : ∀ t, |D t ω| ≤ K) (hh : ∀ t, |H t ω| ≤ K) :
    ControlledTrades M Q (fun t x => D t x - 2*H t x*M t x) H G (4*(2*C))
      (4*(2*C)*(K+K)^2 + (K+K)*((K+K)+(K+K)) + (K+K)) ω := by
  refine chart_path_trades (L := p.L) (Z := fun u v => p.f u (p.X v))
    (add_nonneg hk hk) (by positivity) p.driver p.bracket p.value
    (fun u => (hh u).trans (le_add_of_nonneg_right hk))
    (fun u v hu => ⟨p.density.drift_le hu,(p.total u v hu).trans (le_add_of_nonneg_right hk)⟩)
    (fun u v hu => p.spatial hc hu) ?_ ?_
  · exact fun u v hu => p.density.estimate hu
      (cell_bounds_of_bounded p.Xbound hm p.Bbound hd hh p.Rbound u v)
  · intro e he
    obtain ⟨δ,hδ,hstep⟩ := cell_bounds_of_uniform p.Xcont p.Mcont p.Bcont p.Dcont
      p.Hcont p.Rcont e he
    exact ⟨δ,hδ,fun u v hu hv => p.density.estimate hu (hstep u v hu hv)⟩

theorem moving_ito {α : ℝ → Ω → ℝ} (hk : 0 ≤ K) (hc : 0 ≤ C)
    (hm : Martingale M 𝓕 P) (hb : ∀ t ω, |M t ω| ≤ K)
    (hm' : ∀ ω, Continuous (M · ω))
    (he : Q = fun t ω => M t ω ^ 2 - ∫ u in (0 : ℝ)..t, α u ω)
    (hq : Martingale Q 𝓕 P) (hα0 : ∀ u ω, 0 ≤ α u ω) (hαK : ∀ u ω, α u ω ≤ K)
    (hαm : ∀ ω, Measurable (α · ω))
    (hd : StronglyAdapted 𝓕 D) (hh : StronglyAdapted 𝓕 H) (hg : StronglyAdapted 𝓕 G)
    (hdK : ∀ t ω, |D t ω| ≤ K) (hhK : ∀ t ω, |H t ω| ≤ K) (hgK : ∀ t ω, |G t ω| ≤ K)
    (hp : ∀ᵐ ω ∂P, Nonempty (ChartPathData (M · ω) (Q · ω) (G · ω) (D · ω) (H · ω) K C)) :
    Martingale G 𝓕 P := by
  let F := fun t ω => D t ω - 2*H t ω*M t ω
  have hf : StronglyAdapted 𝓕 F := fun t =>
    (hd t).sub ((stronglyMeasurable_const.mul (hh t)).mul (hm.stronglyAdapted t))
  have hfK (t ω) : |F t ω| ≤ K + 2*K*K := by
    refine (abs_sub _ _).trans (add_le_add (hdK t ω) ?_)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hhK t ω) (by norm_num)) (hb t ω)
      (abs_nonneg _) (by positivity)
  refine martingale_of_controlled_trades (C := 4*(2*C))
    (B := 4*(2*C)*(K+K)^2 + (K+K)*((K+K)+(K+K)) + (K+K))
    hm hb hm' he hq hα0 hαK hαm hf hh hfK hhK hg hk hgK (by positivity) ?_
  filter_upwards [hp] with ω hω
  obtain ⟨p⟩ := hω
  exact p.trades (M := M) (Q := Q) (D := D) (G := G) (H := H) (ω := ω) hk hc
    (fun t => hb t ω) (fun t => hdK t ω) (fun t => hhK t ω)

end IGBlueprint.Lib.N4_1
