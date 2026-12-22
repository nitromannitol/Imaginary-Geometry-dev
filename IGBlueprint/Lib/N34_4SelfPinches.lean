import IGBlueprint.Lib.N34_4CofinalGeom
import IGBlueprint.Lib.N28_2LoopChart
import IGBlueprint.Lib.N29_1C
import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N29_1DyadicTip
import IGBlueprint.Lib.N29_2TipLogRead

/-! # Node 34.4: the first wall meets its own copy cofinally, for `8/3 < k`

A clean loop of 28.1 surrounds the origin, so its two ends differ by one turn in the logarithm.
Clean loops give such meetings arbitrarily early; the recurrence of the capacity shift gives them
arbitrarily late. -/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib N29_1 N28_2.Corner

/-- At time `s` the tip lies one turn above the tip at time `s'`. -/
def Pinch (e : PlaneRay) (s s' : ℝ) : Prop := e.tipLog s = deck 1 (e.tipLog s')

theorem pinch_of_clean {e : PlaneRay} (hl : LogProps e) (hc : Continuous e.tipLog) {t : ℝ}
    (h : e.clean t) : ∃ u < t, Pinch e t u ∨ Pinch e u t := by
  obtain ⟨-, u, -, hcl, -⟩ := h
  have hexp : ∀ s, Complex.exp (e.tipLog s) = e.η s := fun s => exp_tipLog (hl.tip s) (hl.ne s)
  have hη : Continuous e.η := by
    have h1 := Complex.continuous_exp.comp hc
    simpa only [Function.comp_def, hexp] using h1
  have hut := hcl.1
  obtain ⟨G, T, σ, hσ, hT, hG, hGb⟩ := exists_loop_chart hut hη.continuousOn hcl.2.1 hcl.2.2.1
  have hwind := winding (v := e.tipLog) hut hσ hT hG
    (by rw [hGb]; exact zero_mem_jordanIn hcl) hc.continuousOn fun s _ => hexp s
  have hre : (e.tipLog t).re = (e.tipLog u).re := by
    have h1 := congrArg norm (show Complex.exp (e.tipLog t) = Complex.exp (e.tipLog u) by
      rw [hexp, hexp, hcl.2.1])
    rw [Complex.norm_exp, Complex.norm_exp] at h1
    exact Real.exp_injective h1
  refine ⟨u, hut, ?_⟩
  rcases hσ with rfl | rfl
  · left
    apply Complex.ext
    · simp [deck, hre]
    · simp [deck]
      linarith
  · right
    apply Complex.ext
    · simp [deck, hre]
    · simp [deck]
      linarith

/-- Pinches of both times before any given time. -/
theorem ae_pinch_early {p : Seed} (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q) :
    ∀ᵐ e ∂p.rayLaw, ∀ T : ℝ, ∃ s < T, ∃ s' < T, Pinch e s s' := by
  obtain ⟨Z, -, hZ⟩ := (n28_1 p hp hk hc).1
  filter_upwards [hZ, ae_logProps hp hk, ae_continuous_tipLog hp hk] with e he hl hcont T
  obtain ⟨n, hn⟩ := (he.2.eventually_lt_atBot T).exists
  obtain ⟨u, hu, h | h⟩ := pinch_of_clean hl hcont (he.1 n)
  · exact ⟨_, hn, u, hu.trans hn, h⟩
  · exact ⟨u, hu.trans hn, _, hn, h⟩

def PinchWindow (N : ℕ) : Set PlaneRay :=
  {e | ∃ s ∈ Icc (-(N + 1 : ℝ)) 0, ∃ s' ∈ Icc (-(N + 1 : ℝ)) 0, Pinch e s s'}

theorem nullMeasurable_pinchWindow {p : Seed} (hp : p.good) (hk : p.q < 4) (N : ℕ) :
    NullMeasurableSet (PinchWindow N) p.rayLaw := by
  set a : ℝ := -(N + 1 : ℝ) with ha
  have ha0 : a < 0 := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [ha]; linarith
  let S : Set ℚ := {q | (q : ℝ) ∈ Icc a 0}
  choose M hM hMe using fun t : ℝ => N29_2.exists_measurable_tipLog_at t
  let F : Set PlaneRay := ⋂ k : ℕ, ⋃ q ∈ S, ⋃ r ∈ S,
    {e | ‖M q e - deck 1 (M r e)‖ < 1 / (k + 1)}
  have hF : MeasurableSet F := by
    refine MeasurableSet.iInter fun k => ?_
    refine MeasurableSet.biUnion (to_countable S) fun q _ => ?_
    refine MeasurableSet.biUnion (to_countable S) fun r _ => ?_
    exact measurableSet_lt ((hM q).sub ((hM r).add_const _)).norm measurable_const
  refine hF.nullMeasurableSet.congr ?_
  have hL := N24_5.planeLaw_rayLaw hp
  filter_upwards [hL.2.1, ae_logProps hp hk, ae_continuous_tipLog hp hk] with e he hl hcont
  have hval : ∀ t : ℝ, M t e = e.tipLog t := fun t => hMe t e he.1 (hl.ne t)
  let D : ℝ × ℝ → ℂ := fun x => e.tipLog x.1 - deck 1 (e.tipLog x.2)
  have hD : Continuous D :=
    (hcont.comp continuous_fst).sub ((hcont.comp continuous_snd).add continuous_const)
  apply propext
  show e ∈ F ↔ e ∈ PinchWindow N
  simp only [F, mem_iInter, mem_iUnion, mem_setOf_eq, hval, exists_prop]
  constructor
  · intro h
    have hcl : IsClosed (D '' (Icc a 0 ×ˢ Icc a 0)) :=
      ((isCompact_Icc.prod isCompact_Icc).image hD).isClosed
    have h0 : (0 : ℂ) ∈ closure (D '' (Icc a 0 ×ˢ Icc a 0)) := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨k, hk'⟩ := exists_nat_one_div_lt hε
      obtain ⟨q, hq, r, hr, hn⟩ := h k
      refine ⟨D (q, r), mem_image_of_mem D ⟨hq, hr⟩, ?_⟩
      rw [dist_zero_left]
      exact hn.trans hk'
    rw [hcl.closure_eq] at h0
    obtain ⟨x, hx, hx0⟩ := h0
    exact ⟨x.1, hx.1, x.2, hx.2, sub_eq_zero.1 hx0⟩
  · rintro ⟨s, hs, s', hs', h⟩ k
    have h0 : D (s, s') = 0 := sub_eq_zero.2 h
    have hk0 : (0 : ℝ) < 1 / (k + 1) := by positivity
    obtain ⟨δ, hδ, hδD⟩ := Metric.continuous_iff.1 hD (s, s') _ hk0
    have hrat : ∀ x ∈ Icc a 0, ∃ q : ℚ, (q : ℝ) ∈ Icc a 0 ∧ dist (q : ℝ) x < δ := by
      intro x hx
      have hlt : max a (x - δ) < min 0 (x + δ) :=
        max_lt (lt_min ha0 (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
      rw [max_lt_iff] at h1
      rw [lt_min_iff] at h2
      refine ⟨q, ⟨h1.1.le, h2.1.le⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [h1.2, h2.2]
    obtain ⟨q, hq, hqd⟩ := hrat s hs
    obtain ⟨r, hr, hrd⟩ := hrat s' hs'
    have h1 := hδD (q, r) (by rw [Prod.dist_eq]; exact max_lt hqd hrd)
    rw [h0, dist_zero_right] at h1
    exact ⟨q, hq, r, hr, h1⟩

/-- Pinches after any given time, by recurrence of the capacity shift. -/
theorem ae_pinch_late {p : Seed} (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q) :
    ∀ᵐ e ∂p.rayLaw, ∀ T : ℝ, ∃ s > T, ∃ s', Pinch e s s' := by
  have hL := N24_5.planeLaw_rayLaw hp
  have : IsProbabilityMeasure p.rayLaw := hL.1
  let f : PlaneRay → PlaneRay := fun e => e.viewedAt 1
  have hf : MeasurePreserving f p.rayLaw p.rayLaw :=
    ⟨N24_5.measurable_viewedAt 1, (hL.2.2 1).1⟩
  have hit : ∀ e : PlaneRay, e.generated → ∀ n : ℕ, (f^[n] e).generated ∧
      ∃ j : ℤ, ∀ s, (f^[n] e).tipLog s = deck j (e.tipLog (s + n) - n) := by
    intro e he n
    induction n with
    | zero => exact ⟨he, 0, fun s => by simp [deck]⟩
    | succ n ih =>
      obtain ⟨hg, j, hj⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨N24_5Scale.viewedAt_generated 1 hg, ?_⟩
      obtain ⟨j', -, hj'⟩ := tipLog_viewedAt hg 1
      refine ⟨j + j', fun s => ?_⟩
      show ((f^[n] e).viewedAt 1).tipLog s = _
      rw [hj', hj, show s + 1 + (n : ℝ) = s + ((n + 1 : ℕ) : ℝ) by push_cast; ring]
      unfold deck
      push_cast
      ring
  have hrec : ∀ N, ∀ᵐ e ∂p.rayLaw, e ∈ PinchWindow N → ∃ᶠ n in atTop, f^[n] e ∈ PinchWindow N :=
    fun N => hf.conservative.ae_mem_imp_frequently_image_mem (nullMeasurable_pinchWindow hp hk N)
  filter_upwards [ae_all_iff.2 hrec, ae_pinch_early hp hk hc, hL.2.1] with e hr he hg T
  obtain ⟨s, hs, s', hs', h⟩ := he 0
  obtain ⟨N, hN⟩ := exists_nat_ge (max (-s) (-s'))
  rw [max_le_iff] at hN
  have hmem : e ∈ PinchWindow N :=
    ⟨s, ⟨by linarith [hN.1], hs.le⟩, s', ⟨by linarith [hN.2], hs'.le⟩, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (T + N + 1)
  obtain ⟨n, ⟨s₁, hs₁, s₂, -, h'⟩, hmn⟩ :=
    ((hr N hmem).and_eventually (eventually_ge_atTop m)).exists
  obtain ⟨-, j, hj⟩ := hit e hg.1 n
  have hn : (m : ℝ) ≤ n := by exact_mod_cast hmn
  refine ⟨s₁ + n, by linarith [hs₁.1], s₂ + n, ?_⟩
  unfold Pinch at h' ⊢
  rw [hj, hj] at h'
  unfold deck at h' ⊢
  linear_combination h'

/-- **The self pinches of the first wall.** -/
theorem self_pinches (k : ℝ) (hk : 8/3 < k) (hu : k < 4) : SelfPinches k := by
  intro Ω _ P h γ _ hg
  have h0 : (Seed.flow k 0 0).ρ = 2 - k := by
    show 2 - k + fullTurn * 0 / lam k = 2 - k
    rw [mul_zero, zero_div, add_zero]
  have hp : (Seed.flow k 0 0).good := by
    refine ⟨show 0 < k by linarith, ?_⟩
    rw [h0]; linarith
  have hq : (Seed.flow k 0 0).q < 4 := hu
  have hc : (Seed.flow k 0 0).ρ < avoid (Seed.flow k 0 0).q := by
    rw [h0]
    show 2 - k < k / 2 - 2
    linarith
  have hQ : ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, LogProps e ∧
      (∀ T : ℝ, ∃ s < T, ∃ s' < T, Pinch e s s') ∧ ∀ T : ℝ, ∃ s > T, ∃ s', Pinch e s s' := by
    filter_upwards [ae_logProps hp hq, ae_pinch_early hp hq hc, ae_pinch_late hp hq hc]
      with e h1 h2 h3 using ⟨h1, h2, h3⟩
  filter_upwards [N29_1.ae_sample_shift hp hg hQ] with x hx
  obtain ⟨e, ⟨hl, he, hlate⟩, i, hi⟩ := hx 0
  have hpos : ∀ (j : ℤ) (t : ℝ), (sheets (Seed.flow k 0 0) (π/2) (γ x 0) j).pos t
      = deck j (deck i (e.tipLog t)) := by
    intro j t
    show deck j (Ray.logPath ⊤ (γ x 0) t) = _
    rw [hi, logPath_sequence hl.toTipProps]
  have key : ∀ t s', Pinch e t s' →
      (sheets (Seed.flow k 0 0) (π/2) (γ x 0) 0).pos t ∈
        range (sheets (Seed.flow k 0 0) (π/2) (γ x 0) 1).pos := by
    intro t s' h
    refine ⟨s', ?_⟩
    rw [hpos, hpos, h]
    unfold deck
    push_cast
    ring
  intro t
  obtain ⟨s, hs, s', -, h1⟩ := he t
  obtain ⟨u, hu', u', h2⟩ := hlate t
  exact ⟨⟨s, hs, key _ _ h1⟩, ⟨u, hu', key _ _ h2⟩⟩

end IGBlueprint.Lib.N34_4
