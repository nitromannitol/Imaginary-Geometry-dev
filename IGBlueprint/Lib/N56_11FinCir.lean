import IGBlueprint.Lib.N56_11FinDefs
import IGBlueprint.Lib.N38_3FinTop
import IGBlueprint.Lib.N66_2FinMir
import IGBlueprint.Lib.N38_6FinDC

/-!
# Node 56.11: the visits to the circle and the count

`circStep`: 38.3 gives the dimension of the first visits to the circle from the full turn; the reflection of the angle gives the start `0`.
`countStep`: the level two of the completed path from the visits in time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N56_11Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_6Fin (Vis le_visits_disk radFun continuous_radFun radFun_tau exists_tau)
open IGBlueprint.Lib.N23_1Fin (AllGen)

theorem countStep : CountStep := by
  intro a hA hl h
  obtain ⟨z, hz, hz0, h2⟩ := h.some
  refine ⟨z, ⟨hz, hz0⟩, le_antisymm (not_lt.1 fun hlt => ?_) ((le_visits_disk hA hl hz0 2).2 h2)⟩
  refine h.none z hz ((le_visits_disk hA hl hz0 3).1 ?_)
  have := Order.add_one_le_of_lt hlt
  exact (by norm_num : ((3 : ℕ) : ℕ∞) = 2 + 1).le.trans this

/-- The points of the circle other than the start on the path of a driver. -/
def Met (W : Angle) : Set ℂ := {z | z ∈ circle ∧ z ≠ cis (W 0) ∧ ∃ t, radialTip W t = z}

theorem met_eq {r : Radial} (hA : AllGen r.W) (hl : Tendsto r.tip atTop (𝓝 0)) : r.path.finiteTrace ∩ r.original = Met r.W := by
  let p : RawCurve := ⟨fun u => radFun r u, continuous_radFun hA.tip0 hl⟩
  have hp : r.path = Curve.ofRaw p := N17_2Chart.ofFun_eq fun u => rfl
  ext z
  have h1 : z ∈ r.path.finiteTrace ↔ pt z ∈ range p := by
    show pt z ∈ r.path.trace ↔ _
    rw [hp, N4_7Dim.trace_ofRaw]
  rw [mem_inter_iff, h1]
  constructor
  · rintro ⟨⟨u, hu⟩, hz, hz'⟩
    have h0 : z ≠ 0 := fun h => by
      have := mem_sphere_zero_iff_norm.1 hz
      rw [h, norm_zero] at this
      exact zero_ne_one this
    obtain ⟨t, -, ht⟩ := exists_tau h0 hu
    exact ⟨hz, hz', t, ht⟩
  · rintro ⟨hz, hz', t, ht⟩
    exact ⟨⟨N15_1.tauI t, (radFun_tau r t).trans (congrArg pt ht)⟩, hz, hz'⟩

theorem met_first {r : Radial} (hA : AllGen r.W) : Met r.W = r.firstCircle true ∪ r.firstCircle false := by
  ext z
  constructor
  · rintro ⟨hz, hz', t, ht⟩
    have hc : IsClosed {s : ℝ≥0 | r.tip s = z} := isClosed_singleton.preimage hA.tip0
    have hm : r.tip (sInf {s : ℝ≥0 | r.tip s = z}) = z := hc.csInf_mem ⟨t, ht⟩ (OrderBot.bddBelow _)
    have hf : ∀ s < sInf {s : ℝ≥0 | r.tip s = z}, r.tip s ≠ z := fun s hs h => (notMem_of_lt_csInf hs (OrderBot.bddBelow _)) h
    by_cases h : r.oneGap (sInf {s : ℝ≥0 | r.tip s = z}) = 0 ∨ r.oneGap (sInf {s : ℝ≥0 | r.tip s = z}) = fullTurn
    · exact Or.inl ⟨hz, hz', _, hm, hf, iff_of_true rfl h⟩
    · exact Or.inr ⟨hz, hz', _, hm, hf, iff_of_false Bool.false_ne_true h⟩
  · rintro (⟨hz, hz', t, ht, -⟩ | ⟨hz, hz', t, ht, -⟩) <;> exact ⟨hz, hz', t, ht⟩

theorem met_neg {W : Angle} (hA : AllGen W) : dimH (Met fun t => -W t) = dimH (Met W) := by
  have hA' : AllGen fun t => -W t := N66_2Fin.allGen_neg hA
  have ht : ∀ t, radialTip (fun t => -W t) t = conj (radialTip W t) := fun t => N20_2.radialTip_neg (hA.gen0 t) (hA'.gen0 t)
  have hinj : Function.Injective (conj : ℂ → ℂ) := (starRingEnd ℂ).injective
  have hf : (Met fun t => -W t) = conj '' Met W := by
    ext z
    rw [show z ∈ conj '' Met W ↔ conj z ∈ Met W from
      ⟨by rintro ⟨u, hu, rfl⟩; rwa [Complex.conj_conj], fun h => ⟨_, h, Complex.conj_conj z⟩⟩]
    refine and_congr ?_ (and_congr ?_ (exists_congr fun t => ?_))
    · rw [show circle = Metric.sphere (0 : ℂ) 1 from rfl, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, N20_2.norm_conj']
    · show z ≠ cis (-W 0) ↔ _
      rw [N20_2.cis_neg_eq_conj, not_iff_not]
      exact ⟨fun h => by rw [h, Complex.conj_conj], fun h => by rw [← h, Complex.conj_conj]⟩
    · rw [ht]
      exact ⟨fun h => by rw [← h, Complex.conj_conj], fun h => by rw [h, Complex.conj_conj]⟩
  rw [hf]
  exact Complex.isometry_conj.dimH_image _

theorem circStep : CircStep := by
  intro K ρ μ w v hK ha hv
  have hK4 : 4 < K := hK.1
  have hK0 : 0 < K := by linarith
  have hr : crit K < ρ := by unfold avoid at ha; unfold crit; linarith
  have hρ : -2 < ρ := by unfold crit at hr; linarith
  have hp := Real.pi_pos
  have h2 : (2 * π) ∈ Icc 0 (2 * π) := ⟨by positivity, le_rfl⟩
  have full : ∀ μ w, ∀ᵐ r ∂OneRadial K ρ μ w (2 * π), dimH (Met r.W) = ENNReal.ofReal (2 - 8 / K) := fun μ w => by
    filter_upwards [N38_3Fin.n38_3 K ρ μ w hK4 hr, N23_1Fin.ae_allGen (w := w) (μ := μ) hK0 hρ h2] with r h hA
    rw [met_first hA, h.1 ha, empty_union]
    exact h.2.2.1 hK.2
  have hx : v ∈ Icc 0 (2 * π) := by rcases hv with rfl | rfl; exacts [h2, ⟨le_rfl, by positivity⟩]
  have hmet : ∀ᵐ r ∂OneRadial K ρ μ w v, dimH (Met r.W) = ENNReal.ofReal (2 - 8 / K) := by
    rcases hv with rfl | rfl
    · exact full μ w
    · have h1 : ∀ᵐ r ∂OneRadial K ρ (-μ) (-w) (2 * π - 0), dimH (Met r.W) = ENNReal.ofReal (2 - 8 / K) := by
        rw [sub_zero]; exact full _ _
      filter_upwards [N56_7Fin.ae_reflect (p := fun W => dimH (Met W) = ENNReal.ofReal (2 - 8 / K)) hK0 hρ hx h1,
        N23_1Fin.ae_allGen (w := w) (μ := μ) hK0 hρ hx] with r a1 a2
      rwa [met_neg a2] at a1
  filter_upwards [hmet, N23_1Fin.ae_allGen (w := w) (μ := μ) hK0 hρ hx,
    (N20_1.n20_1_from_planeLaw K ρ μ hK0 hρ (N20_0.exists_planeLaw hK0 hρ)).1 w v hx] with r a1 a2 a3
  rw [met_eq a2 a3.1, a1]

end IGBlueprint.Lib.N56_11Fin
