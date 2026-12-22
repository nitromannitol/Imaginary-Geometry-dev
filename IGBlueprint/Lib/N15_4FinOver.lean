import IGBlueprint.Lib.N15_4FinFollow
import IGBlueprint.Lib.N6_3FinCover

/-!
# Node 15.4: the pocket over a real point on the left

**`exists_left`**: a good chord which has no point of `[-x₀, 0]` after the time `T` and does not
visit `-x₀` has a pocket on the left side with `-x₀` in its base, whose opening is before `T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4Fin

open IGBlueprint IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Fin

local notation "I" => unitInterval

theorem exists_left {c : Curve} (hc : N4_5I.Good c) {x₀ T : ℝ} (hx₀ : 0 < x₀)
    (hav : ∀ t ∈ Icc T 1, c.run t ∉ realPt '' Icc (-x₀) 0) (hxc : realPt (-x₀) ∉ c.trace) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = .left ∧ realPt (-x₀) ∈ p.base ∧ p.first < T := by
  obtain ⟨hs, h0, h1, hin, hrec⟩ := hc
  obtain ⟨A, hA, hw⟩ := N14_1.exists_comp_near hxc
  obtain ⟨p, hp, rfl⟩ := N4_5H.all_pocket hs h0 h1 hin hrec hA
  have hside : p.side = .left :=
    N14_1.side_eq_of_ray (N14_1.side_of_near hp hxc hw) (by
      show 0 < (-1 : ℝ) * (-x₀); linarith)
  have hclo : realPt (-x₀) ∈ closure (onSphere p.dom) := by
    rw [mem_closure_iff_nhds]
    intro t ht'
    have hpre : ((↑) : ℂ → Sph) ⁻¹' t ∈ 𝓝 (((-x₀ : ℝ)) : ℂ) :=
      OnePoint.continuous_coe.continuousAt.preimage_mem_nhds ht'
    obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 hpre
    obtain ⟨w, hwb, -, hwd⟩ := hw r hr
    exact ⟨pt w, hrt hwb, w, hwd, rfl⟩
  have hbase : realPt (-x₀) ∈ p.base := by
    rcases N6_6Region.closed_cases hp hclo with h | h | ⟨t, ht', h⟩
    · exact absurd (N6_6Region.dom_in hp h).1 (N4_5B.realPt_mem_frontier (-x₀)).2
    · exact h
    · exact absurd ⟨t, ⟨hp.1.trans ht'.1, ht'.2.trans hp.2.2.1⟩, h⟩ hxc
  refine ⟨p, hp, hside, hbase, ?_⟩
  -- the entry is a real point of `[-x₀, 0]`
  obtain ⟨_, ⟨ρ, hρ, rfl⟩, he⟩ := hbase
  obtain ⟨hcont, -, -, -, hreal⟩ := N5_2L.pocket_chart hp
  have hρ0 : ρ < 0 := by
    rw [hside] at hρ
    have : 0 < (-1 : ℝ) * ρ := hρ
    linarith
  have hray : ∀ x : ℝ, x < 0 → x ∈ p.side.ray := fun x hx => by
    rw [hside]; show 0 < (-1 : ℝ) * x; linarith
  have hyρ : p.atReal ρ = -x₀ :=
    Complex.ofReal_injective (OnePoint.coe_injective ((hreal ρ hρ).symm.trans he))
  have hm := atReal_mono hp
  have hneg : ∀ x : ℝ, x < 0 → p.atReal x < 0 := fun x hx => by
    have h2 : p.chart (realPt x) ∈ p.base := ⟨realPt x, ⟨x, hray x hx, rfl⟩, rfl⟩
    obtain ⟨z, hz, hze⟩ := hp.2.2.2.2.2.1 h2
    rw [hreal x (hray x hx)] at hze
    have e : z = p.atReal x := Complex.ofReal_injective (OnePoint.coe_injective hze)
    rw [hside] at hz
    have h3 : 0 < (-1 : ℝ) * z := hz
    rw [← e]; linarith
  have hg : Continuous fun x : ℝ => p.chart (realPt x) :=
    hcont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
      N9_8.realPt_mem_closure_half
  have hcl : IsClosed (realPt '' Icc (-x₀) 0) :=
    (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed
  have hlim : Tendsto (fun x : ℝ => p.chart (realPt x)) (𝓝[<] 0) (𝓝 (p.chart (realPt 0))) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hentry : p.chart (realPt 0) ∈ realPt '' Icc (-x₀) 0 := by
    refine hcl.mem_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hρ0] with x hx
    rw [hreal x (hray x hx.2)]
    refine ⟨p.atReal x, ⟨?_, (hneg x hx.2).le⟩, rfl⟩
    rw [← hyρ]
    exact hm.monotoneOn hρ (hray x hx.2) hx.1.le
  rw [show realPt 0 = pt 0 by simp [realPt],
    show p.chart (pt 0) = c.run p.first from hp.2.2.2.2.1.1.2.1] at hentry
  by_contra hle
  exact hav p.first ⟨not_lt.1 hle, hp.2.1.le.trans hp.2.2.1⟩ hentry

end IGBlueprint.Lib.N15_4Fin
