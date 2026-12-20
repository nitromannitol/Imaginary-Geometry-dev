import IGBlueprint.Lib.N6_4TwoTurn
import InteractingSLE.Spec.Sec6.Aux39Fresh

/-! Node 6.4, interior tips. When the chart sends the first tip to a fresh
interior second tip, the comparison chart of the two post-stop coordinates
tends to zero at the tip: its real boundary value there lands at the second
tip, and only the driver lands at a fresh interior tip. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open QuantumZipper (Hbar fwdMap fwdMapInv fwdHull)

namespace IGBlueprint.Lib.N6_4

open InteractingSLE

namespace TwoChart

variable {T : TwoChart}

/-- **The comparison chart sends the tip to the tip.** -/
theorem tip_limit (hq0 : 0 < T.q) (htip : T.f (T.η₁ T.t) = T.η₂ T.q)
    (hH : T.η₂ T.q ∈ QuantumZipper.H) (hfresh : T.η₂ T.q ∉ T.η₂ '' Ico 0 T.q) :
    Tendsto T.ψ (𝓝[QuantumZipper.H] (0 : ℂ)) (𝓝 0) := by
  obtain ⟨l, r, hl, hr, hlive⟩ := T.live_interval
  have h0 : (0 : ℝ) ∈ Ioo l r := ⟨hl, lt_trans T.xi_pos hr⟩
  obtain ⟨hp, δ, hδ, hδs⟩ := hlive 0 h0
  have hL : T.Live (ball ((0 : ℝ) : ℂ) δ ∩ QuantumZipper.H) :=
    ⟨fun ζ hζ => hζ.2, fun ζ hζ => hδs ζ hζ⟩
  obtain ⟨x, hx⟩ := real_limit hp hδ hL
  have hchart := tendsto_chart hp hδ hL
  have hp0 : extendFrom QuantumZipper.H (fwdMapInv T.W₁ T.t) ((0 : ℝ) : ℂ) = T.η₁ T.t := by
    rw [Complex.ofReal_zero]
    exact T.hη₁.loewnerTip_eq T.hW₁ T.hW₁0 T.ht.le
  rw [hp0, htip] at hchart
  obtain ⟨hFd, hFc, hFi, hFR⟩ := T.hη₂.fiber_hyps T.hW₂ T.hW₂0 T.hq
  have hxH : (x : ℂ) ∈ Hbar := ofReal_mem_Hbar x
  -- the second inverse extension along the comparison chart
  have hfib : Tendsto (extendFrom QuantumZipper.H (fwdMapInv T.W₂ T.q) ∘ T.ψ)
      (𝓝[QuantumZipper.H] ((0 : ℝ) : ℂ)) (𝓝 (T.η₂ T.q)) := by
    refine hchart.congr' ?_
    filter_upwards [halfBall_mem hδ] with ζ hζ
    exact (hL.fibre hζ).symm
  have hψH : Tendsto T.ψ (𝓝[QuantumZipper.H] ((0 : ℝ) : ℂ)) (𝓝[Hbar] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hx, ?_⟩
    filter_upwards [halfBall_mem hδ] with ζ hζ
    exact le_of_lt (show 0 < (T.ψ ζ).im from hL.maps hζ)
  have hlim2 : Tendsto (extendFrom QuantumZipper.H (fwdMapInv T.W₂ T.q) ∘ T.ψ)
      (𝓝[QuantumZipper.H] ((0 : ℝ) : ℂ)) (𝓝 (extendFrom QuantumZipper.H (fwdMapInv T.W₂ T.q) (x : ℂ))) :=
    ((hFc _ hxH).tendsto).comp hψH
  haveI : (𝓝[QuantumZipper.H] ((0 : ℝ) : ℂ)).NeBot := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot 0
  have hval : extendFrom QuantumZipper.H (fwdMapInv T.W₂ T.q) (x : ℂ) = T.η₂ T.q :=
    tendsto_nhds_unique hlim2 hfib
  have hx0 : x = 0 := by
    refine Sec6.fresh_tip_fibre T.hη₂ T.hW₂ T.hW₂0 hq0 hH hfresh ?_
    rw [YuanSimpleApprox.trMap_zero_left T.hW₂0]
    exact hval
  rw [hx0] at hx
  simpa only [Complex.ofReal_zero] using hx

end TwoChart

end IGBlueprint.Lib.N6_4
