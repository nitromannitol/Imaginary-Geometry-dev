import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N9_2Track

/-!
# Node 9.2: from the path of a stage to its track

If the path of a generated stage enters `B(x, h x)` with `x > 0` and `h ≤ 1`, then some track
`η[0, t]` with `t < life` does too (`track_near`). The path is `η` read on `[0, 1)` plus its end
point; the end point at a finite lifetime is a limit of earlier trace points (`near_end`), and it
is not `0` inside the ball.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N9_2Path

open IGBlueprint

theorem trace_path {a : Stage} (hg : a.generated) :
    a.path.trace = a.fromTime '' unitInterval := by
  unfold Stage.path
  rw [N1_1.ofFun_eq_rawOf (N4_3Start.fromTime_continuousOn hg), N15_3G1Cut.trace_ofRaw]
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.2, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩

theorem pt_injective : Function.Injective pt := fun _ _ h => OnePoint.coe_injective h

/-- The point at a finite lifetime is a limit of trace points at earlier times. -/
theorem near_end {a : Stage} (hg : a.generated) (hl : a.life ≠ ⊤) {U : Set ℂ} (hU : IsOpen U)
    (hz : a.η a.life.toNNReal ∈ U) (h0 : (0 : ℂ) ∉ U) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ a.η t ∈ U := by
  set L := a.life.toNNReal with hL
  have hη := N4_3Start.eta_continuous hg
  have hL0 : 0 < L := by
    refine pos_iff_ne_zero.2 fun h => h0 ?_
    rw [h, hg.1.1] at hz
    exact hz
  have : (𝓝[<] L).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hL0⟩
  have hev : ∀ᶠ t in 𝓝[<] L, a.η t ∈ U :=
    ((hη.tendsto L).mono_left nhdsWithin_le_nhds).eventually (hU.mem_nhds hz)
  obtain ⟨t, htU, htL⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨t, ?_, htU⟩
  rw [← ENNReal.coe_toNNReal hl]
  exact_mod_cast htL

/-- If the path of a generated stage meets an open set `U ⊆ ℂ` missing `0`, some track
`η[0, t]` with `t < life` meets `U`. -/
theorem track_meets {a : Stage} (hg : a.generated) {U : Set ℂ} (hU : IsOpen U)
    (h0 : (0 : ℂ) ∉ U) (hc : (a.path.finiteTrace ∩ U).Nonempty) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ (a.track t ∩ U).Nonempty := by
  obtain ⟨z, hz, hzU⟩ := hc
  have hz' : pt z ∈ a.path.trace := hz
  rw [trace_path hg] at hz'
  obtain ⟨u, -, hzu⟩ := hz'
  have hend : a.life ≠ ⊤ → a.η a.life.toNNReal = z →
      ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ (a.track t ∩ U).Nonempty := by
    intro hl he
    obtain ⟨t, ht, htU⟩ := near_end hg hl hU (by rw [he]; exact hzU) h0
    exact ⟨t, ht, a.η t, ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩, htU⟩
  by_cases hu1 : u < 1
  · set s := (u / (1 - u)).toNNReal with hs_def
    have hzs : a.η s = z := by
      apply pt_injective
      rw [← hzu]
      simp only [Stage.fromTime, if_pos hu1, hs_def]
    by_cases hs : (s : ℝ≥0∞) < a.life
    · exact ⟨s, hs, z, ⟨s, ⟨bot_le, le_rfl⟩, hzs⟩, hzU⟩
    · rw [not_lt] at hs
      have hl : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hs
      exact hend hl (by rw [← hg.2.2.1 s hs]; exact hzs)
  · have he : a.fromTime u = a.endPoint := by simp only [Stage.fromTime, if_neg hu1]
    rw [he] at hzu
    unfold Stage.endPoint at hzu
    split_ifs at hzu with hl
    · exact absurd hzu.symm (OnePoint.coe_ne_infty z)
    · exact hend hl (pt_injective hzu)

/-- The path entering `B(x, h x)` (the set `N9_2.approaches x h`) gives a track at a time before
the lifetime within distance `h x` of `x`. -/
theorem track_near {a : Stage} (hg : a.generated) {x h : ℝ} (hx : 0 < x) (hh1 : h ≤ 1)
    (hc : (a.path.finiteTrace ∩ ball (x : ℂ) (h * |x|)).Nonempty) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ infDist (x : ℂ) (a.track t) < h * x := by
  have h0 : (0 : ℂ) ∉ ball (x : ℂ) (h * |x|) := by
    intro hm
    rw [mem_ball, dist_comm, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at hm
    nlinarith [abs_pos.2 hx.ne']
  obtain ⟨t, ht, w, hw, hwU⟩ := track_meets hg isOpen_ball h0 hc
  refine ⟨t, ht, ?_⟩
  rw [abs_of_pos hx] at hwU
  exact (infDist_le_dist_of_mem hw).trans_lt (by rw [dist_comm]; exact hwU)

/-- The Koebe step on the approach event (IG.tex 3594-3597): if the path enters `B(x, h x)`,
then at some time `t < life` every pair of unswallowed real points `0 < y < x` has
`c₀ (g_t(x) - g_t(y)) / g_t'(x) < h x`. -/
theorem approach_koebe {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {x h : ℝ} (hx : 0 < x) (hh1 : h ≤ 1)
    (hc : (a.path.finiteTrace ∩ ball (x : ℂ) (h * |x|)).Nonempty) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ ∀ (y : ℝ) (vx vy : ℝ → ℂ), 0 < y → y < x →
      QuantumZipper.IsForwardSol a.realDriver (x : ℂ) t vx →
      QuantumZipper.IsForwardSol a.realDriver (y : ℂ) t vy →
      QuantumZipper.CA.Koebe.koebeCovConst * ((vx t).re - (vy t).re) *
        Real.exp (∫ s in (0 : ℝ)..t, 2 / ((vx s).re) ^ 2) < h * x := by
  obtain ⟨t, ht, hd⟩ := track_near hg hx hh1 hc
  exact ⟨t, ht, fun y vx vy hy0 hyx hvx hvy =>
    (N9_2Track.koebe_track hg hW hW0 ht hy0 hyx hvx hvy).trans_lt hd⟩

end IGBlueprint.Lib.N9_2Path
