import IGBlueprint.Lib.PrintedP8dArcGlobal
import IGBlueprint.Lib.PrintedP8dArcRemov
import IGBlueprint.Lib.PrintedP8dPocket

/-!
The mean of the whole ray in an arbitrary chart along one side of a simple arc of it. The mean of
the ray and the mean of the canonical ray of the arc are each harmonic in the chart, with boundary
values which are constant on each side of every point. So it is enough to know their difference at
a dense set of boundary points, where it is the multiple of the period found for the arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d
open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3 N29_1 N25_6 N27_5
  N29_7 IGBlueprint.PrintedP5

/-! ## Harmonic functions with one-sided constant boundary values -/

structure StepBdry (h : ℂ → ℝ) : Prop where
  harm : InnerProductSpace.HarmonicOnNhd h (halfDisk 1)
  bdd : ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ M : ℝ, ∀ᶠ w in 𝓝[halfDisk 1] (x : ℂ), |h w| ≤ M
  step : ∀ x0 ∈ Ioo (-1 : ℝ) 1, ∃ ρ > 0, ∃ L R : ℝ,
    (∀ y ∈ Ioo (x0 - ρ) x0, Tendsto h (𝓝[halfDisk 1] (y : ℂ)) (𝓝 L)) ∧
    ∀ y ∈ Ioo x0 (x0 + ρ), Tendsto h (𝓝[halfDisk 1] (y : ℂ)) (𝓝 R)

theorem StepBdry.sub {h1 h2 : ℂ → ℝ} (a : StepBdry h1) (b : StepBdry h2) :
    StepBdry (fun w => h1 w - h2 w) where
  harm := a.harm.sub b.harm
  bdd x hx := by
    obtain ⟨M1, m1⟩ := a.bdd x hx
    obtain ⟨M2, m2⟩ := b.bdd x hx
    refine ⟨M1 + M2, ?_⟩
    filter_upwards [m1, m2] with w u v
    exact (abs_sub _ _).trans (add_le_add u v)
  step x0 hx0 := by
    obtain ⟨r1, hr1, L1, R1, l1, q1⟩ := a.step x0 hx0
    obtain ⟨r2, hr2, L2, R2, l2, q2⟩ := b.step x0 hx0
    have e1 := min_le_left r1 r2
    have e2 := min_le_right r1 r2
    refine ⟨min r1 r2, lt_min hr1 hr2, L1 - L2, R1 - R2, fun y hy => ?_, fun y hy => ?_⟩
    · exact (l1 y ⟨by linarith [hy.1], hy.2⟩).sub (l2 y ⟨by linarith [hy.1], hy.2⟩)
    · exact (q1 y ⟨hy.1, by linarith [hy.2]⟩).sub (q2 y ⟨hy.1, by linarith [hy.2]⟩)

/-- Zero on a dense set of boundary points is zero at every boundary point. -/
theorem StepBdry.zero {h : ℂ → ℝ} (a : StepBdry h) {D : Set ℝ}
    (hD : ∀ α β : ℝ, -1 < α → α < β → β < 1 → ∃ x ∈ Ioo α β, x ∈ D)
    (h0 : ∀ x ∈ D, x ∈ Ioo (-1 : ℝ) 1 → Tendsto h (𝓝[halfDisk 1] (x : ℂ)) (𝓝 0)) :
    ∀ x0 ∈ Ioo (-1 : ℝ) 1, Tendsto h (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 0) := by
  intro x0 hx0
  obtain ⟨ρ, hρ, L, R, hL, hR⟩ := a.step x0 hx0
  set ρ' : ℝ := min ρ (min ((x0 + 1) / 2) ((1 - x0) / 2)) with hρ'
  have hρ'0 : 0 < ρ' :=
    lt_min hρ (lt_min (by linarith [hx0.1]) (by linarith [hx0.2]))
  have e1 : ρ' ≤ ρ := min_le_left _ _
  have e2 : ρ' ≤ (x0 + 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ρ' ≤ (1 - x0) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hzero : ∀ (α β C : ℝ), -1 < α → α < β → β < 1 →
      (∀ y ∈ Ioo α β, Tendsto h (𝓝[halfDisk 1] (y : ℂ)) (𝓝 C)) → C = 0 := by
    intro α β C hα hαβ hβ hC
    obtain ⟨x, hx, hxD⟩ := hD α β hα hαβ hβ
    have hxI : x ∈ Ioo (-1 : ℝ) 1 := ⟨hα.trans hx.1, hx.2.trans hβ⟩
    haveI := halfDisk_one_neBot hxI
    exact tendsto_nhds_unique (hC x hx) (h0 x hxD hxI)
  have hL0 : L = 0 := hzero (x0 - ρ') x0 L (by linarith [hx0.1]) (by linarith) hx0.2
    fun y hy => hL y ⟨by linarith [hy.1], hy.2⟩
  have hR0 : R = 0 := hzero x0 (x0 + ρ') R hx0.1 (by linarith) (by linarith [hx0.2])
    fun y hy => hR y ⟨hy.1, by linarith [hy.2]⟩
  obtain ⟨M, hM⟩ := a.bdd x0 hx0
  refine removable_one a.harm hx0 hM ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Ioo_mem_nhds (by linarith : x0 - ρ' < x0) (by linarith : x0 < x0 + ρ')]
    with y hy hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [← hL0]; exact hL y ⟨by linarith [hy.1], hlt⟩
  · rw [← hR0]; exact hR y ⟨hgt, by linarith [hy.2]⟩

/-- The floor of a strictly increasing function is constant on each side of every point, and the
function takes no integer value there. -/
theorem floor_sides {g : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hgc : ContinuousOn g S)
    (hgm : StrictMonoOn g S) {x0 : ℝ} (hx0 : x0 ∈ S) :
    ∃ ρ > 0, (∀ y ∈ Ioo (x0 - ρ) x0, ⌊g y⌋ = ⌈g x0⌉ - 1 ∧ ∀ j : ℤ, g y ≠ j) ∧
      ∀ y ∈ Ioo x0 (x0 + ρ), ⌊g y⌋ = ⌊g x0⌋ ∧ ∀ j : ℤ, g y ≠ j := by
  have hc := hgc.continuousAt (hS.mem_nhds hx0)
  have h1 : ((⌈g x0⌉ - 1 : ℤ) : ℝ) < g x0 := by
    push_cast; linarith [Int.ceil_lt_add_one (g x0)]
  have h2 : g x0 < ((⌊g x0⌋ + 1 : ℤ) : ℝ) := by
    push_cast; exact Int.lt_floor_add_one _
  have hev : ∀ᶠ y in 𝓝 x0, y ∈ S ∧ ((⌈g x0⌉ - 1 : ℤ) : ℝ) < g y
      ∧ g y < ((⌊g x0⌋ + 1 : ℤ) : ℝ) :=
    (hS.eventually_mem hx0).and ((hc.eventually (lt_mem_nhds h1)).and
      (hc.eventually (gt_mem_nhds h2)))
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff.1 hev
  have nonint : ∀ (v : ℝ) (m : ℤ), (m:ℝ) < v → v < m + 1 → ⌊v⌋ = m ∧ ∀ j : ℤ, v ≠ j := by
    intro v m a b
    refine ⟨Int.floor_eq_iff.2 ⟨a.le, b⟩, fun j hj => ?_⟩
    rw [hj] at a b
    have a' : m < j := by exact_mod_cast a
    have b' : j < m + 1 := by exact_mod_cast b
    omega
  refine ⟨ρ, hρ, fun y hy => ?_, fun y hy => ?_⟩
  · have h4 := h3 (y := y) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    have h5 := hgm h4.1 hx0 hy.2
    refine nonint _ _ h4.2.1 (h5.trans_le ?_)
    push_cast; linarith [Int.le_ceil (g x0)]
  · have h4 := h3 (y := y) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    have h5 := hgm hx0 h4.1 hy.1
    refine nonint _ _ ((Int.floor_le _).trans_lt h5) ?_
    have h6 := h4.2.2
    push_cast at h6
    exact h6

/-- The mean of a ray at a time, in a chart whose boundary is on the trace at that time. -/
theorem stepBdry_mean (pd : Seed) (hq : 0 < pd.q) {e : PlaneRay} {u : ℝ}
    (hu : reciprocalDisk (e.trace u) u (e.inv u)) {F G Φ : ℂ → ℂ} {z0 : ℂ}
    (hFd : DifferentiableOn ℂ F (halfDisk 1)) (hFi : InjOn F (halfDisk 1))
    (hFm : ∀ w ∈ halfDisk 1, F w - z0 ∈ e.exterior u)
    (hnear : ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ y ∈ e.trace u,
      Tendsto (fun w => F w - z0) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 y))
    (hGd : DifferentiableOn ℂ G (halfDisk 1)) (hG : ∀ w ∈ halfDisk 1, exp (G w) = F w - z0)
    (hΦd : DifferentiableOn ℂ Φ (halfDisk 1))
    (hΦ : ∀ w ∈ halfDisk 1, exp (Φ w) = deriv F w) :
    StepBdry (chartRest e pd u F G Φ z0) := by
  obtain ⟨P, θ, hP⟩ := chart_coord hu hFd hFi hFm fun x hx => by
    obtain ⟨y, hy, hl⟩ := hnear x hx
    exact ⟨y, fun hc => N21_3.exterior_subset_outside hu hc hy, hl⟩
  obtain ⟨Ψ, c, hΨd, hΨ, hbdd, hlim⟩ := chart_bdry pd hq hu hFd hFm hP hGd hG hΦd hΦ
  have hharm : InnerProductSpace.HarmonicOnNhd (chartRest e pd u F G Φ z0) (halfDisk 1) := by
    intro w hw
    have h1 : AnalyticAt ℂ Ψ w := (hΨd.analyticOnNhd isOpen_halfDisk_one) w hw
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 h1.harmonicAt_re
    filter_upwards [isOpen_halfDisk_one.mem_nhds hw] with v hv
    exact hΨ v hv
  refine ⟨hharm, hbdd, fun x0 hx0 => ?_⟩
  have side : ∀ a : ℝ, ∃ ρ > 0, ∃ kl kr : ℤ,
      (∀ y ∈ Ioo (x0 - ρ) x0, ⌊(θ y + a) / (2 * π)⌋ = kl ∧ cis (θ y + a) ≠ 1) ∧
      ∀ y ∈ Ioo x0 (x0 + ρ), ⌊(θ y + a) / (2 * π)⌋ = kr ∧ cis (θ y + a) ≠ 1 := by
    intro a
    obtain ⟨ρ, hρ, hl, hr⟩ := floor_sides (g := fun y => (θ y + a) / (2 * π)) isOpen_Ioo
      ((hP.cont.add continuousOn_const).div_const _)
      (fun b hb c hc hbc => div_lt_div_of_pos_right (by linarith [hP.mono hb hc hbc])
        Real.two_pi_pos) hx0
    refine ⟨ρ, hρ, _, _, fun y hy => ⟨(hl y hy).1, fun hc => ?_⟩,
      fun y hy => ⟨(hr y hy).1, fun hc => ?_⟩⟩
    · obtain ⟨j, hj⟩ := (cis_eq_one_iff_int _).1 hc
      exact (hl y hy).2 j hj
    · obtain ⟨j, hj⟩ := (cis_eq_one_iff_int _).1 hc
      exact (hr y hy).2 j hj
  obtain ⟨r1, hr1, l1, q1, h1l, h1r⟩ := side (e.U u)
  obtain ⟨r2, hr2, l2, q2, h2l, h2r⟩ := side (e.V u)
  set ρ : ℝ := min (min r1 r2) (min ((x0 + 1) / 2) ((1 - x0) / 2)) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hr1 hr2) (lt_min (by linarith [hx0.1]) (by linarith [hx0.2]))
  have e1 : ρ ≤ r1 := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ρ ≤ r2 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : ρ ≤ (x0 + 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e4 : ρ ≤ (1 - x0) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set val : ℤ → ℤ → ℝ := fun i j =>
    c + (2 * π / √pd.q * i + π * pd.ρ / √pd.q * j) with hval
  have key : ∀ (y : ℝ) (i j : ℤ), y ∈ Ioo (-1 : ℝ) 1 → ⌊(θ y + e.U u) / (2 * π)⌋ = i →
      ⌊(θ y + e.V u) / (2 * π)⌋ = j → cis (θ y + e.U u) ≠ 1 → cis (θ y + e.V u) ≠ 1 →
      Tendsto (chartRest e pd u F G Φ z0) (𝓝[halfDisk 1] (y : ℂ)) (𝓝 (val i j)) := by
    intro y i j hy hi hj hU hV
    have h3 := hlim y hy hU hV
    unfold stair at h3
    rw [hi, hj] at h3
    exact h3
  refine ⟨ρ, hρ0, val l1 l2, val q1 q2, fun y hy => ?_, fun y hy => ?_⟩
  · have a := h1l y ⟨by linarith [hy.1], hy.2⟩
    have b := h2l y ⟨by linarith [hy.1], hy.2⟩
    exact key y _ _ ⟨by linarith [hy.1], hy.2.trans hx0.2⟩ a.1 b.1 a.2 b.2
  · have a := h1r y ⟨hy.1, by linarith [hy.2]⟩
    have b := h2r y ⟨hy.1, by linarith [hy.2]⟩
    exact key y _ _ ⟨hx0.1.trans hy.1, by linarith [hy.2]⟩ a.1 b.1 a.2 b.2

end IGBlueprint.PrintedIV.P8d
