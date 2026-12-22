import IGBlueprint.Lib.N13_1FinCmp

/-!
# Node 13.1: the conditional law

`stubs_inside`: the end segments of a middle curve. `Two.inn_eq`: the weighted integral over the middle piece is the
weighted law of the node.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N9_3Fin (openTrace_simple trace_split)
open IGBlueprint.Lib.N7_2Fin (Shp Vals turnV resB)
open IGBlueprint.Lib.N31_6 (start_part finish_part start_rev finish_rev start_join finish_join)
open IGBlueprint.Lib.N17_2Chart (mem_half aff aff_pt pole_mem pt_zero_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-! ### The end segments of a middle curve -/

theorem first_gen {c : Curve} (hs : c.Simple) {A : Set Sph} (hA : IsClosed A) (h0 : c.start ∉ A)
    (h1 : c.finish ∉ A) (hm : (c.trace ∩ A).Nonempty) : (c.through A).Simple ∧ (c.through A).start = c.start ∧
      (c.through A).finish ∈ A ∧ (∀ u ∈ Ico (0 : ℝ) 1, (c.through A).run u ∉ A) ∧
      (c.through A).run '' Ioc 0 1 ⊆ c.openTrace := by
  obtain ⟨_, ⟨u, hu, rfl⟩, huA⟩ := hm
  set τ := c.firstTime A with hτ
  have t1 : τ ≤ u := csInf_le (N2_9.bdd_first c A) (.inr ⟨hu, huA⟩)
  have h2 : c.run τ ∈ A := by
    have := N15_4Fin.rep_ft hA (c := c) ⟨⟨u, hu⟩, by rw [← N1_2.run_eq_rep]; exact huA⟩
    rw [← N1_2.run_eq_rep] at this
    exact this
  have t2 : τ < 1 := (t1.trans hu.2).lt_of_ne fun h => h1 (by rw [h] at h2; exact h2)
  have t0 : 0 < τ := (N2_9.firstTime_nonneg _ _).lt_of_ne fun h => h0 (by rw [show τ = 0 from h.symm] at h2; exact h2)
  have hd : c.through A = c.part 0 τ := rfl
  have ds : (c.part 0 τ).Simple := N4_5B.simple_part hs le_rfl t0 t2.le
  have key : ∀ v ∈ Icc (0 : ℝ) 1, ∃ w ∈ Icc (0 : ℝ) τ, c.run w = (c.part 0 τ).run v := fun v hv => by
    have h3 : (c.part 0 τ).run v ∈ (c.part 0 τ).trace := ⟨v, hv, rfl⟩
    rwa [N15_1.trace_part c le_rfl t0.le t2.le] at h3
  rw [hd]
  refine ⟨ds, start_part c 0 τ, by rw [finish_part]; exact h2, fun v hv hvA => ?_, ?_⟩
  · obtain ⟨w, hw, e⟩ := key v ⟨hv.1, hv.2.le⟩
    rcases hw.2.eq_or_lt with h5 | h5
    · have h6 : (c.part 0 τ).run v = (c.part 0 τ).run 1 := by
        rw [← e, h5]; exact (finish_part c 0 τ).symm
      exact hv.2.ne (ds ⟨hv.1, hv.2.le⟩ ⟨zero_le_one, le_rfl⟩ h6)
    · rw [← e] at hvA
      exact absurd (csInf_le (N2_9.bdd_first c A) (.inr ⟨⟨hw.1, hw.2.trans t2.le⟩, hvA⟩)) (not_le.2 h5)
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, e⟩ := key v ⟨hv.1.le, hv.2⟩
    rw [← e]
    refine ⟨w, ⟨hw.1.lt_of_ne fun h => ?_, hw.2.trans_lt t2⟩, rfl⟩
    have h6 : (c.part 0 τ).run 0 = (c.part 0 τ).run v := by rw [← e, ← h]; exact start_part c 0 τ
    exact hv.1.ne (ds ⟨le_rfl, zero_le_one⟩ ⟨hv.1.le, hv.2⟩ h6)

/-- **The end segments of a middle curve.** -/
theorem stubs_inside {x : Curve} (hx : Middle x) {U : Region} (hU : x.openTrace ⊆ U) {n : ℝ} (hn : 0 < n) :
    (takeStubs n x).inside U n := by
  have lz : ∀ h, pt 0 ∉ atLevel h := fun h h' => h'.2 (.inl rfl)
  have lp : ∀ h, pole ∉ atLevel h := fun h h' => h'.1 (.inl rfl)
  have rs := N14_1.simple_rev hx.2.1
  have r0 : x.rev.start = pole := (start_rev x).trans hx.1.2.1
  have r1 : x.rev.finish = pt 0 := (finish_rev x).trans hx.1.1
  obtain ⟨a1, a2, a3, a4, a5⟩ := first_gen hx.2.1 (N14_1.isClosed_atLevel (-n)) (by rw [hx.1.1]; exact lz _)
    (by rw [hx.1.2.1]; exact lp _) (N14_1.trace_meets_level hx.1.1 hx.1.2.1 (-n))
  obtain ⟨b1, b2, b3, b4, b5⟩ := first_gen rs (N14_1.isClosed_atLevel n) (by rw [r0]; exact lp _)
    (by rw [r1]; exact lz _) (by rw [N10_7Fin.rev_trace]; exact N14_1.trace_meets_level hx.1.1 hx.1.2.1 n)
  have ro : x.rev.openTrace = x.openTrace := by
    rw [openTrace_simple rs, openTrace_simple hx.2.1, N10_7Fin.rev_trace, start_rev, finish_rev, pair_comm]
  rw [ro] at b5
  rw [hx.1.1] at a2
  rw [r0] at b2
  set a := x.through (atLevel (-n))
  set b := x.rev.through (atLevel n)
  have la : ∀ t ∈ Ico (0 : ℝ) 1, low (-n) (a.run t) := fun t ht => by
    refine (stay ht.1 (N17_2Window.continuous_run a).continuousOn fun u hu => a4 u ⟨hu.1, hu.2.trans_lt ht.2⟩).1 ?_
    rw [show a.run 0 = pt 0 from a2]; exact .inl rfl
  have lb : ∀ t ∈ Ico (0 : ℝ) 1, high n (b.run t) := fun t ht => by
    refine (stay ht.1 (N17_2Window.continuous_run b).continuousOn fun u hu => b4 u ⟨hu.1, hu.2.trans_lt ht.2⟩).2 ?_
    rw [show b.run 0 = pole from b2]; exact .inl rfl
  have da : ∀ p ∈ a.trace, low n p := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.2.eq_or_lt with h | h
    · rw [h]; exact low_of_level hn a3
    · rcases la t ⟨ht.1, h⟩ with h1 | ⟨h1, h2⟩
      · exact .inl h1
      · exact .inr ⟨h1, h2.trans (by linarith)⟩
  have db : ∀ p ∈ b.trace, ¬ low n p := by
    rintro _ ⟨t, ht, rfl⟩ hl
    rcases ht.2.eq_or_lt with h | h
    · rw [h] at hl; exact b3.2 hl
    · exact low_high hl (lb t ⟨ht.1, h⟩)
  exact ⟨hn, a1, b1, Set.disjoint_left.2 fun p hp hp' => db p hp' (da p hp), a2, b2, a3, b3,
    fun t ht => ⟨la t ht, lb t ht⟩, a5.trans hU, b5.trans hU⟩

theorem measurable_stubs (n : ℝ) : Measurable (takeStubs n) :=
  (N37_3.measurable_through (N14_1.isClosed_atLevel (-n))).prodMk
    ((N37_3.measurable_through (N14_1.isClosed_atLevel n)).comp N17_2Rev.continuous_rev.measurable)

/-! ### The weighted integral -/

section Inn

variable {G : Channel} {p : Profile} {k n : ℝ} {A B h₁ h₂ : SphereMap} {e : StubPair} {a b : Curve}
  {r₁ r₂ : Side → ℝ → ℝ}

/-- The weight of a path. -/
def tw (G : Channel) (p : Profile) (k : ℝ) (x : Curve) : ℝ≥0∞ := ENNReal.ofReal (G.tilt p k x)

/-- **The weighted integral is the weighted law of the node.** -/
theorem Two.inn_eq (hG : G.good) (hp : p.valid) (hw : p.one = none) (hk : ordinary k)
    (T : Two (fr G) e A B a b h₁ h₂ r₁ r₂) (he : e.inside G.region n) {B' : Set Curve} (hB : MeasurableSet B') :
    T.inn k (dV p hp k G) (B'.indicator (tw G p k)) = G.R p k e B' := by
  have hF := (fr_spec hG).img
  have hD := dat hp hw k hG
  have m3 := T.law_mid hk hD.ge
  have x3 := (T.aem_xi m3).2.2
  have hu := T.U_eq hG he hF hk hD
  obtain ⟨-, -, -, -, -, -, aW, -, hac⟩ := part_two hG hp hw hk he
  have aW' := (aW.mono_ac hac).ennreal_ofReal
  unfold Channel.R weight
  rw [withDensity_apply _ hB, ← lintegral_indicator hB]
  rw [hu] at aW' ⊢
  rw [lintegral_map' (aW'.indicator hB) x3]
  refine lintegral_congr_ae (m3.mono fun C hC => ?_)
  have h1 := (T.weight_xi hG he hF hD hC).1
  show rw' k _ _ _ * B'.indicator (tw G p k) (e.attach (C.map B)) =
    B'.indicator (fun x => ENNReal.ofReal (G.W p k e x)) (e.attach (C.map B))
  by_cases h : e.attach (C.map B) ∈ B'
  · rw [indicator_of_mem h, indicator_of_mem h, h1, mul_comm (G.tilt p k _), ENNReal.ofReal_mul (Real.exp_pos _).le]
    rfl
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

/-- The weighted integral only sees paths with the given end segments. -/
theorem Two.inn_congr (hG : G.good) (hp : p.valid) (hw : p.one = none) (hk : ordinary k)
    (T : Two (fr G) e A B a b h₁ h₂ r₁ r₂) (he : e.inside G.region n) {g g' : Curve → ℝ≥0∞}
    (h : ∀ x, takeStubs n x = e → g x = g' x) : T.inn k (dV p hp k G) g = T.inn k (dV p hp k G) g' := by
  have hD := dat hp hw k hG
  refine lintegral_congr_ae ((T.law_mid hk hD.ge).mono fun C hC => ?_)
  show _ * _ = _ * _
  rw [h _ (T.xi_adm hG he (fr_spec hG).img hC).1.2.2.2.2]

end Inn

end IGBlueprint.Lib.N13_1Fin
